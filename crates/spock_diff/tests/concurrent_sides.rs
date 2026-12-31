use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use spock_diff::{
    DiffOptions, PropertyStatus, SideWorkerBudgets, Verdict, Witness, diff_git, diff_pair_paths,
    diff_spock_strs, worst_exit_code,
};

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures").join(name)
}

fn to_json_lines(reports: &[spock_diff::DiffReport]) -> Vec<String> {
    reports
        .iter()
        .map(|r| serde_json::to_string(r).expect("serialize DiffReport to JSON"))
        .collect()
}

fn assert_pair_workers_parity(
    path_a: &Path,
    cfg_a: Option<&Path>,
    path_b: &Path,
    cfg_b: Option<&Path>,
    base_opts: &DiffOptions,
    expected_verdict: Verdict,
) {
    let mut seq_opts = base_opts.clone();
    seq_opts.workers = Some(1);
    let seq_reports = diff_pair_paths(path_a, cfg_a, path_b, cfg_b, &seq_opts);
    assert_eq!(seq_reports.len(), 1);
    assert_eq!(seq_reports[0].verdict, expected_verdict);
    let seq_json = to_json_lines(&seq_reports);
    let seq_exit = worst_exit_code(&seq_reports);

    for workers in [Some(2), Some(4), Some(8), None] {
        let mut opts = base_opts.clone();
        opts.workers = workers;
        let reports = diff_pair_paths(path_a, cfg_a, path_b, cfg_b, &opts);
        assert_eq!(
            to_json_lines(&reports),
            seq_json,
            "JSON mismatch for workers={workers:?} on {} vs {}",
            path_a.display(),
            path_b.display()
        );
        assert_eq!(worst_exit_code(&reports), seq_exit);
    }
}

fn assert_str_workers_parity(
    src_a: &str,
    src_b: &str,
    base_opts: &DiffOptions,
) -> Vec<spock_diff::DiffReport> {
    let mut seq_opts = base_opts.clone();
    seq_opts.workers = Some(1);
    let seq_reports = diff_spock_strs(src_a, src_b, &seq_opts);
    let seq_json = to_json_lines(&seq_reports);
    let seq_exit = worst_exit_code(&seq_reports);

    for workers in [Some(2), Some(4), Some(8), None] {
        let mut opts = base_opts.clone();
        opts.workers = workers;
        let reports = diff_spock_strs(src_a, src_b, &opts);
        assert_eq!(to_json_lines(&reports), seq_json, "JSON mismatch for workers={workers:?}");
        assert_eq!(worst_exit_code(&reports), seq_exit);
    }
    seq_reports
}

#[test]
fn diff_options_worker_budget_resolution_and_split() {
    let auto = DiffOptions::default();
    assert!(auto.effective_workers() >= 1);

    let zero = DiffOptions { workers: Some(0), ..DiffOptions::default() };
    assert_eq!(zero.effective_workers(), auto.effective_workers());

    let one = DiffOptions { workers: Some(1), ..DiffOptions::default() };
    assert_eq!(one.effective_workers(), 1);
    assert_eq!(one.side_worker_budgets(), SideWorkerBudgets { a: 1, b: 1 });

    let two = DiffOptions { workers: Some(2), ..DiffOptions::default() };
    assert_eq!(two.effective_workers(), 2);
    assert_eq!(two.side_worker_budgets(), SideWorkerBudgets { a: 1, b: 1 });

    let three = DiffOptions { workers: Some(3), ..DiffOptions::default() };
    assert_eq!(three.effective_workers(), 3);
    assert_eq!(three.side_worker_budgets(), SideWorkerBudgets { a: 2, b: 1 });

    let four = DiffOptions { workers: Some(4), ..DiffOptions::default() };
    assert_eq!(four.effective_workers(), 4);
    assert_eq!(four.side_worker_budgets(), SideWorkerBudgets { a: 2, b: 2 });

    let eight = DiffOptions { workers: Some(8), ..DiffOptions::default() };
    assert_eq!(eight.effective_workers(), 8);
    assert_eq!(eight.side_worker_budgets(), SideWorkerBudgets { a: 4, b: 4 });

    for total in 2..=32 {
        let opts = DiffOptions { workers: Some(total), ..DiffOptions::default() };
        let split = opts.side_worker_budgets();
        assert_eq!(split.a + split.b, total);
        assert!(split.a >= split.b && split.a - split.b <= 1);
        assert!(split.b >= 1);
    }
}

#[test]
fn byte_identical_json_across_workers_on_fixture_pairs() {
    let default = DiffOptions::default();

    assert_pair_workers_parity(
        &fixture("counter_base.spock"),
        None,
        &fixture("counter_base.spock"),
        None,
        &default,
        Verdict::Identical,
    );
    assert_pair_workers_parity(
        &fixture("counter_base.spock"),
        None,
        &fixture("counter_renamed.spock"),
        None,
        &default,
        Verdict::Identical,
    );
    assert_pair_workers_parity(
        &fixture("bisim_a.spock"),
        None,
        &fixture("bisim_b.spock"),
        None,
        &default,
        Verdict::Bisimilar,
    );
    assert_pair_workers_parity(
        &fixture("refine_concrete.spock"),
        None,
        &fixture("refine_abstract.spock"),
        None,
        &default,
        Verdict::RefinesAB,
    );
    assert_pair_workers_parity(
        &fixture("refine_abstract.spock"),
        None,
        &fixture("refine_concrete.spock"),
        None,
        &default,
        Verdict::RefinesBA,
    );
    assert_pair_workers_parity(
        &fixture("counter_base.spock"),
        None,
        &fixture("counter_guard_changed.spock"),
        None,
        &default,
        Verdict::Differs,
    );
    assert_pair_workers_parity(
        &fixture("branching_a.spock"),
        None,
        &fixture("branching_b.spock"),
        None,
        &default,
        Verdict::Differs,
    );
    assert_pair_workers_parity(
        &fixture("prop_pass.spock"),
        None,
        &fixture("prop_fail.spock"),
        None,
        &default,
        Verdict::Differs,
    );
    assert_pair_workers_parity(
        &fixture("tla_counter.tla"),
        Some(fixture("tla_counter.cfg").as_path()),
        &fixture("counter_base.spock"),
        None,
        &default,
        Verdict::Identical,
    );
}

#[test]
fn byte_identical_json_across_workers_on_wide_parallel_concurrent_sides() {
    // 200 initial states (> INLINE_FRONTIER_MAX=128) so workers=4 (2+2) and workers=8 (4+4)
    // run BOTH sides concurrently AND multi-worker parallel BFS inside each side!
    let wide_a = r#"
struct State { x: Int, phase: Int }
impl State {
    action init() -> State {
        any x in 0..=199 {
            State { x: x, phase: 0 }
        }
    }
    action next(self) -> State {
        if self.phase == 0 {
            any {
                State { x: self.x, phase: 0 },
                State { x: (self.x * 3 + 1) % 240, phase: 1 },
                State { x: (self.x * 5 + 2) % 240, phase: 1 },
            }
        } else {
            require self.x < 120;
            State { x: self.x, phase: 2 }
        }
    }
    fn inv_ok(self) -> Bool { self.phase < 2 || self.x < 90 }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv_ok];
}
"#;
    let wide_b = r#"
struct State { x: Int, phase: Int }
impl State {
    action init() -> State {
        any x in 0..=199 {
            State { x: x, phase: 0 }
        }
    }
    action next(self) -> State {
        if self.phase == 0 {
            any {
                State { x: self.x, phase: 0 },
                State { x: (self.x * 3 + 1) % 240, phase: 1 },
                State { x: (self.x * 5 + 2) % 240, phase: 1 },
            }
        } else {
            require self.x < 100;
            State { x: self.x, phase: 2 }
        }
    }
    fn inv_ok(self) -> Bool { self.phase < 2 || self.x < 90 }
}
model m {
    init = State::init;
    next = State::next;
    invariants = [State::inv_ok];
}
"#;

    let same = assert_str_workers_parity(wide_a, wide_a, &DiffOptions::default());
    assert_eq!(same[0].verdict, Verdict::Identical);

    let diff = assert_str_workers_parity(wide_a, wide_b, &DiffOptions::default());
    assert_eq!(diff[0].verdict, Verdict::Differs);
    assert!(matches!(diff[0].witness, Some(Witness::Trace { .. })));

    // Mid-level max_states truncation parity across concurrent parallel sides.
    let capped = assert_str_workers_parity(
        wide_a,
        wide_a,
        &DiffOptions { max_states: 315, ..DiffOptions::default() },
    );
    assert_eq!(capped[0].verdict, Verdict::Unknown);
    assert!(capped[0].behaviour.as_ref().expect("behaviour").a.truncated);
}

#[test]
fn byte_identical_json_across_workers_on_temporal_and_post_violation_pairs() {
    let temporal_pass = r#"
struct State { x: 0..=3 }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { State { x: (self.x + 1) % 4 } }
    fn reaches_three() -> Temporal { eventually(fn(s: State) { s.x == 3 }) }
}
model m {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::next)];
    properties = [State::reaches_three];
}
"#;
    let temporal_fail = r#"
struct State { x: 0..=3 }
impl State {
    action init() -> State { State { x: 0 } }
    action next(self) -> State { State { x: (self.x + 1) % 3 } }
    fn reaches_three() -> Temporal { eventually(fn(s: State) { s.x == 3 }) }
}
model m {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::next)];
    properties = [State::reaches_three];
}
"#;

    let reports = assert_str_workers_parity(temporal_pass, temporal_fail, &DiffOptions::default());
    assert_eq!(reports[0].verdict, Verdict::Differs);
    assert!(
        reports[0]
            .properties
            .iter()
            .any(|p| p.a == PropertyStatus::Pass && p.b == PropertyStatus::Fail)
    );

    // A-first error precedence when side B fails immediately before side A.
    let slow_fail_a = r#"
struct State { x: Int, step: Int }
impl State {
    action init() -> State {
        any x in 0..=159 { State { x: x, step: 0 } }
    }
    action next(self) -> State {
        if self.step == 0 {
            State { x: self.x, step: 1 }
        } else {
            State { x: 1 / (self.step - 1), step: 2 }
        }
    }
}
model m { init = State::init; next = State::next; }
"#;
    let instant_fail_b = r#"
struct State { y: 0..=2 }
impl State {
    action init() -> State {
        let impossible = choose v in {0} { v > 10 };
        State { y: impossible }
    }
    action next(self) -> State { State { y: self.y } }
}
model m { init = State::init; next = State::next; }
"#;

    let seq_opts = DiffOptions { workers: Some(1), ..DiffOptions::default() };
    let seq = diff_spock_strs(slow_fail_a, instant_fail_b, &seq_opts);
    assert_eq!(seq[0].verdict, Verdict::Error);
    assert_eq!(worst_exit_code(&seq), 150);
    assert!(seq[0].notes.iter().any(|n| n.starts_with("error exploring side a:")));
    assert!(seq[0].notes.iter().all(|n| !n.starts_with("error exploring side b:")));
    let seq_json = to_json_lines(&seq);

    for _ in 0..6 {
        for workers in [Some(2), Some(4), Some(8)] {
            let opts = DiffOptions { workers, ..DiffOptions::default() };
            let conc = diff_spock_strs(slow_fail_a, instant_fail_b, &opts);
            assert_eq!(
                to_json_lines(&conc),
                seq_json,
                "A-first error precedence violated under workers={workers:?}"
            );
        }
    }
}

#[test]
fn one_sided_git_diff_json_unchanged_across_workers_including_parallel_bfs() {
    let dir = tempfile::tempdir().expect("create tempdir");
    let root = dir.path();

    let run_git = |args: &[&str]| {
        let out = Command::new("git").current_dir(root).args(args).output().expect("run git");
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
    };

    run_git(&["init", "-b", "main"]);
    run_git(&["config", "user.email", "test@example.com"]);
    run_git(&["config", "user.name", "Test"]);

    let wide_src = r#"
struct State { x: Int, step: Int }
impl State {
    action init() -> State {
        any x in 0..=159 { State { x: x, step: 0 } }
    }
    action next(self) -> State {
        require self.step == 0;
        State { x: (self.x + 1) % 160, step: 1 }
    }
}
model m { init = State::init; next = State::next; }
"#;
    fs::write(root.join("removed.spock"), wide_src).expect("write removed.spock");
    run_git(&["add", "removed.spock"]);
    run_git(&["commit", "-m", "initial"]);

    fs::remove_file(root.join("removed.spock")).expect("remove removed.spock");
    fs::write(root.join("added.spock"), wide_src).expect("write added.spock");

    let seq =
        diff_git(root, Some("HEAD"), &DiffOptions { workers: Some(1), ..DiffOptions::default() })
            .expect("diff_git sequential");
    assert_eq!(seq.len(), 2);
    let seq_json = to_json_lines(&seq);

    for workers in [Some(2), Some(4), Some(8)] {
        let conc = diff_git(root, Some("HEAD"), &DiffOptions { workers, ..DiffOptions::default() })
            .expect("diff_git concurrent");
        assert_eq!(
            to_json_lines(&conc),
            seq_json,
            "one-sided JSON changed for workers={workers:?}"
        );
    }
}
