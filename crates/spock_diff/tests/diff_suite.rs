use std::{fs, path::PathBuf, process::Command};

use spock_diff::{
    DiffOptions, PropertyStatus, Verdict, Witness, diff_git, diff_pair_paths, diff_spock_strs,
    worst_exit_code,
};

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures").join(name)
}

#[test]
fn identical_same_file_and_json_contract() {
    let a = fixture("counter_base.spock");
    let reports = diff_pair_paths(&a, None, &a, None, &DiffOptions::default());
    assert_eq!(reports.len(), 1);
    let r = &reports[0];
    assert_eq!(r.verdict, Verdict::Identical);
    assert_eq!(worst_exit_code(&reports), 0);
    assert!(r.structural.is_empty());
    assert!(r.witness.is_none());

    let beh = r.behaviour.as_ref().expect("behaviour present");
    assert_eq!(beh.a.states, 5);
    assert_eq!(beh.b.states, 5);
    assert_eq!(beh.a.depth, 5);
    assert_eq!(beh.b.depth, 5);
    assert_eq!(beh.a.deadlocks, 0);
    assert_eq!(beh.b.deadlocks, 0);
    assert!(!beh.a.truncated);
    assert!(!beh.b.truncated);

    // Verify exact RFD0028 JSON schema keys.
    let v: serde_json::Value = serde_json::to_value(r).unwrap();
    assert_eq!(v["verdict"], "identical");
    assert!(v["a"]["path"].is_string());
    assert!(v["a"]["cfg"].is_null());
    assert_eq!(v["a"]["model"], "counter");
    assert!(v["structural"]["fields"]["added"].is_array());
    assert!(v["structural"]["actions"]["changed"].is_array());
    assert!(v["structural"]["properties"]["added"].is_array());
    assert!(v["structural"]["consts"]["changed"].is_array());
    assert_eq!(v["behaviour"]["a"]["states"], 5);
    assert!(v["witness"].is_null());
    assert!(v["notes"].is_array());
}

#[test]
fn renamed_copy_is_proven_identical() {
    let a = fixture("counter_base.spock");
    let b = fixture("counter_renamed.spock");
    let reports = diff_pair_paths(&a, None, &b, None, &DiffOptions::default());
    assert_eq!(reports.len(), 1);
    let r = &reports[0];
    assert_eq!(r.verdict, Verdict::Identical);
    assert_eq!(worst_exit_code(&reports), 0);
    assert!(r.witness.is_none());
    assert_eq!(r.structural.fields.added, vec!["count"]);
    assert_eq!(r.structural.fields.removed, vec!["x"]);
    let beh = r.behaviour.as_ref().unwrap();
    assert_eq!(beh.a.states, 5);
    assert_eq!(beh.b.states, 5);
    assert_eq!(beh.a.deadlocks, 0);
    assert_eq!(beh.b.deadlocks, 0);
}

#[test]
fn guard_change_differs_with_concrete_trace_witness_and_structural_guard_diff() {
    let a = fixture("counter_base.spock");
    let b = fixture("counter_guard_changed.spock");
    let reports = diff_pair_paths(&a, None, &b, None, &DiffOptions::default());
    assert_eq!(reports.len(), 1);
    let r = &reports[0];
    assert_eq!(r.verdict, Verdict::Differs);
    assert_eq!(worst_exit_code(&reports), 1);

    // Structural diff records the changed guard on State::next.
    assert_eq!(r.structural.actions.changed.len(), 1);
    let ch = &r.structural.actions.changed[0];
    assert_eq!(ch.name, "State::next");
    assert!(!ch.guard_changed.is_empty(), "expected guard_changed to be populated: {ch:?}");

    // Behaviour counts reflect exact deadlocks and reachable states.
    let beh = r.behaviour.as_ref().unwrap();
    assert_eq!(beh.a.states, 5);
    assert_eq!(beh.a.deadlocks, 0);
    assert_eq!(beh.b.states, 3);
    assert_eq!(beh.b.deadlocks, 1);

    // Verified shortest trace witness on side a reaching x == 3 (unreachable in b).
    match r.witness.as_ref().expect("trace witness required for differs") {
        Witness::Trace { side, trace } => {
            assert_eq!(side, "a");
            assert_eq!(trace.len(), 4);
            assert!(trace[0].contains("x: 0"));
            assert!(trace[3].contains("x: 3"));
        }
        other => panic!("expected trace witness, got {other:?}"),
    }
}

#[test]
fn bigger_model_differs_with_witness() {
    let a = fixture("counter_base.spock");
    let b = fixture("counter_bigger.spock");
    let reports = diff_pair_paths(&a, None, &b, None, &DiffOptions::default());
    assert_eq!(reports.len(), 1);
    let r = &reports[0];
    assert_eq!(r.verdict, Verdict::Differs);
    assert_eq!(worst_exit_code(&reports), 1);
    let beh = r.behaviour.as_ref().unwrap();
    assert_eq!(beh.a.states, 5);
    assert_eq!(beh.b.states, 8);
    assert!(matches!(r.witness, Some(Witness::Trace { .. })));
}

#[test]
fn tla_and_cfg_against_spock_is_identical() {
    let tla = fixture("tla_counter.tla");
    let cfg = fixture("tla_counter.cfg");
    let spk = fixture("counter_base.spock");
    let reports = diff_pair_paths(&tla, Some(&cfg), &spk, None, &DiffOptions::default());
    assert_eq!(reports.len(), 1);
    let r = &reports[0];
    assert_eq!(r.verdict, Verdict::Identical, "notes: {:?}", r.notes);
    assert_eq!(worst_exit_code(&reports), 0);
    assert!(r.a.cfg.is_some());
    assert!(r.b.cfg.is_none());
    let beh = r.behaviour.as_ref().unwrap();
    assert_eq!(beh.a.states, 5);
    assert_eq!(beh.b.states, 5);
}

#[test]
fn bisimilar_models_verdict_and_exit_code() {
    let a = fixture("bisim_a.spock");
    let b = fixture("bisim_b.spock");
    let reports = diff_pair_paths(&a, None, &b, None, &DiffOptions::default());
    assert_eq!(reports.len(), 1);
    let r = &reports[0];
    assert_eq!(r.verdict, Verdict::Bisimilar, "notes: {:?}", r.notes);
    assert_eq!(worst_exit_code(&reports), 0);
    let beh = r.behaviour.as_ref().unwrap();
    assert_eq!(beh.a.states, 2);
    assert_eq!(beh.b.states, 4);
    assert!(r.witness.is_none());
}

#[test]
fn refinement_directions_refines_a_b_and_refines_b_a() {
    let concrete = fixture("refine_concrete.spock");
    let abstract_spec = fixture("refine_abstract.spock");

    let fwd = diff_pair_paths(&concrete, None, &abstract_spec, None, &DiffOptions::default());
    assert_eq!(fwd.len(), 1);
    assert_eq!(fwd[0].verdict, Verdict::RefinesAB, "notes: {:?}", fwd[0].notes);
    assert_eq!(worst_exit_code(&fwd), 0);

    let rev = diff_pair_paths(&abstract_spec, None, &concrete, None, &DiffOptions::default());
    assert_eq!(rev.len(), 1);
    assert_eq!(rev[0].verdict, Verdict::RefinesBA, "notes: {:?}", rev[0].notes);
    assert_eq!(worst_exit_code(&rev), 0);
}

#[test]
fn same_traces_different_branching_distinguished_by_verified_hml_formula() {
    let a = fixture("branching_a.spock");
    let b = fixture("branching_b.spock");
    let reports = diff_pair_paths(&a, None, &b, None, &DiffOptions::default());
    assert_eq!(reports.len(), 1);
    let r = &reports[0];
    assert_eq!(r.verdict, Verdict::Differs, "notes: {:?}", r.notes);
    assert_eq!(worst_exit_code(&reports), 1);
    match r.witness.as_ref().expect("expected HML distinguishing formula") {
        Witness::Property { formula, side } => {
            assert!(side == "a" || side == "b");
            assert!(formula.contains("<>"), "expected modal formula, got `{formula}`");
        }
        other => panic!("expected property/formula witness, got {other:?}"),
    }
}

#[test]
fn shared_property_pass_vs_fail_produces_property_witness_and_table() {
    let a = fixture("prop_pass.spock");
    let b = fixture("prop_fail.spock");
    let reports = diff_pair_paths(&a, None, &b, None, &DiffOptions::default());
    assert_eq!(reports.len(), 1);
    let r = &reports[0];
    assert_eq!(r.verdict, Verdict::Differs);
    assert_eq!(worst_exit_code(&reports), 1);
    match r.witness.as_ref().expect("expected property witness") {
        Witness::Property { formula, side } => {
            assert_eq!(formula, "State::safe");
            assert_eq!(side, "a");
        }
        other => panic!("expected property witness, got {other:?}"),
    }
    let row = r.properties.iter().find(|p| p.name == "State::safe").expect("property row");
    assert_eq!(row.a, PropertyStatus::Pass);
    assert_eq!(row.b, PropertyStatus::Fail);
}

#[test]
fn max_states_cap_returns_unknown_never_guesses_identical() {
    let a = fixture("counter_base.spock");
    let opts = DiffOptions { max_states: 2, ..DiffOptions::default() };
    let reports = diff_pair_paths(&a, None, &a, None, &opts);
    assert_eq!(reports.len(), 1);
    let r = &reports[0];
    assert_eq!(r.verdict, Verdict::Unknown);
    assert_eq!(worst_exit_code(&reports), 15);
    let beh = r.behaviour.as_ref().unwrap();
    assert!(beh.a.truncated);
    assert!(beh.b.truncated);
    assert_eq!(beh.a.states, 2);
}

#[test]
fn depth_cap_returns_unknown_when_truncated_before_divergence() {
    let a = fixture("counter_base.spock");
    let b = fixture("counter_guard_changed.spock");
    // Depth 2 only explores x=0 and x=1 (identical up to depth 2; divergence is at x=2 -> x=3).
    let opts = DiffOptions { depth: Some(2), ..DiffOptions::default() };
    let reports = diff_pair_paths(&a, None, &b, None, &opts);
    assert_eq!(reports.len(), 1);
    assert_eq!(reports[0].verdict, Verdict::Unknown);
    assert_eq!(worst_exit_code(&reports), 15);
}

#[test]
fn structural_only_skips_behaviour_and_reports_unknown() {
    let a = fixture("counter_base.spock");
    let b = fixture("counter_guard_changed.spock");
    let opts = DiffOptions { structural_only: true, ..DiffOptions::default() };
    let reports = diff_pair_paths(&a, None, &b, None, &opts);
    assert_eq!(reports.len(), 1);
    let r = &reports[0];
    assert_eq!(r.verdict, Verdict::Unknown);
    assert!(r.behaviour.is_none());
    assert_eq!(r.structural.actions.changed.len(), 1);
}

#[test]
fn renamed_with_different_deadlock_produces_structural_trace_witness() {
    // Disjoint field names (`a` vs `b`) where side B deadlocks at depth 2 and side A doesn't.
    let src_a = r#"
struct S { a: 0..=2 }
impl S {
    action init() -> S { S { a: 0 } }
    action next(self) -> S { if self.a < 2 { S { a: self.a + 1 } } else { S { a: 0 } } }
}
model m { init = S::init; next = S::next; }
"#;
    let src_b = r#"
struct T { b: 0..=2 }
impl T {
    action init() -> T { T { b: 0 } }
    action next(self) -> T {
        require self.b < 1;
        T { b: self.b + 1 }
    }
}
model m { init = T::init; next = T::next; }
"#;
    let reports = diff_spock_strs(src_a, src_b, &DiffOptions::default());
    assert_eq!(reports.len(), 1);
    assert_eq!(reports[0].verdict, Verdict::Differs);
    assert!(matches!(reports[0].witness, Some(Witness::Trace { ref side, .. }) if side == "b"));
}

#[test]
fn git_mode_detects_modified_staged_untracked_and_committed_specs() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    let git = |args: &[&str]| {
        let out = Command::new("git").current_dir(root).args(args).output().expect("run git");
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
    };

    git(&["init", "-b", "main"]);
    git(&["config", "user.email", "test@example.com"]);
    git(&["config", "user.name", "Test"]);

    let base_src = fs::read_to_string(fixture("counter_base.spock")).unwrap();
    let renamed_src = fs::read_to_string(fixture("counter_renamed.spock")).unwrap();
    let guard_src = fs::read_to_string(fixture("counter_guard_changed.spock")).unwrap();

    fs::create_dir_all(root.join("specs")).unwrap();
    fs::write(root.join("specs/a.spock"), &base_src).unwrap();
    fs::write(root.join("specs/b.spock"), &base_src).unwrap();
    git(&["add", "."]);
    git(&["commit", "-m", "initial"]);

    // Clean tree vs HEAD -> 0 changed specs.
    let clean = diff_git(root, Some("HEAD"), &DiffOptions::default()).unwrap();
    assert!(clean.is_empty());

    // 1. Staged rename on specs/a.spock -> identical.
    fs::write(root.join("specs/a.spock"), &renamed_src).unwrap();
    git(&["add", "specs/a.spock"]);

    // 2. Unstaged guard change on specs/b.spock -> differs with witness.
    fs::write(root.join("specs/b.spock"), &guard_src).unwrap();

    // 3. Untracked new spec specs/c.spock -> differs (added on side b).
    fs::write(root.join("specs/c.spock"), &base_src).unwrap();

    let reports = diff_git(root, Some("HEAD"), &DiffOptions::default()).unwrap();
    assert_eq!(reports.len(), 3, "expected 3 spec reports, got {reports:?}");

    let by_b_path = |p: &str| reports.iter().find(|r| r.b.path == p).unwrap();
    assert_eq!(by_b_path("specs/a.spock").verdict, Verdict::Identical);
    assert_eq!(by_b_path("specs/b.spock").verdict, Verdict::Differs);
    assert!(matches!(by_b_path("specs/b.spock").witness, Some(Witness::Trace { .. })));
    assert_eq!(by_b_path("specs/c.spock").verdict, Verdict::Differs);
    assert!(
        matches!(by_b_path("specs/c.spock").witness, Some(Witness::Trace { ref side, .. }) if side == "b")
    );
    assert_eq!(worst_exit_code(&reports), 1);
}

#[test]
fn choose_failure_after_invariant_violation_degrades_to_unknown_not_error() {
    // x = 0 -> x = 1 (violates invariant `small: x < 1`) -> expanding x = 1 runs `choose` over
    // an empty set (`v in {0}` with `v > 10`). Because the runtime error occurs only *after* a
    // prior invariant violation, `spock diff` must degrade to `unknown` (exit 15), not `error`.
    let spec = r#"
struct State {
    x: 0..=2,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action next(self) -> State {
        if self.x == 0 {
            State { x: 1 }
        } else {
            let bad = choose v in {0} { v > 10 };
            State { x: bad }
        }
    }

    fn small(self) -> Bool {
        self.x < 1
    }
}

model m {
    init = State::init;
    next = State::next;
    invariants = [State::small];
}
"#;
    let reports = diff_spock_strs(spec, spec, &DiffOptions::default());
    assert_eq!(reports.len(), 1);
    let r = &reports[0];
    assert_eq!(r.verdict, Verdict::Unknown, "notes: {:?}", r.notes);
    assert_eq!(worst_exit_code(&reports), 15);
    assert!(r.witness.is_none());
    let beh = r.behaviour.as_ref().expect("partial behaviour preserved");
    assert!(beh.a.truncated);
    assert!(beh.b.truncated);
    assert!(
        r.notes
            .iter()
            .any(|n| n.contains("side a") && n.contains("choose") && n.contains("post-violation")),
        "expected side a post-violation choose note, got {:?}",
        r.notes
    );
    assert!(
        r.notes
            .iter()
            .any(|n| n.contains("side b") && n.contains("choose") && n.contains("post-violation")),
        "expected side b post-violation choose note, got {:?}",
        r.notes
    );
}

#[test]
fn choose_failure_after_deadlock_degrades_to_unknown_not_error() {
    // Mirrors apalache `etest8.tla`: initial state x = 0 deadlocks at depth 1 (with deadlock
    // checking enabled), then exploring sibling initial state x = 1 hits a failing `choose`.
    let spec = r#"
struct State {
    x: 0..=2,
}

impl State {
    action init() -> State {
        any {
            State { x: 0 },
            State { x: 1 },
        }
    }

    action next(self) -> State {
        require self.x != 0;
        let bad = choose v in {0} { v > 10 };
        State { x: bad }
    }
}

model m {
    init = State::init;
    next = State::next;
}
"#;
    let reports = diff_spock_strs(spec, spec, &DiffOptions::default());
    assert_eq!(reports.len(), 1);
    let r = &reports[0];
    assert_eq!(r.verdict, Verdict::Unknown, "notes: {:?}", r.notes);
    assert_eq!(worst_exit_code(&reports), 15);
    assert!(r.witness.is_none());
    let beh = r.behaviour.as_ref().expect("partial behaviour preserved");
    assert!(beh.a.truncated);
    assert_eq!(beh.a.deadlocks, 1);
    assert!(
        r.notes.iter().any(|n| n.contains("deadlock") && n.contains("choose")),
        "expected post-deadlock choose note, got {:?}",
        r.notes
    );
}

#[test]
fn choose_failure_before_any_violation_stays_hard_error() {
    // No invariant violation or deadlock precedes the failing `choose` — genuinely an `error`.
    let spec = r#"
struct State {
    x: 0..=2,
}

impl State {
    action init() -> State {
        State { x: 0 }
    }

    action next(self) -> State {
        let bad = choose v in {0} { v > 10 };
        State { x: bad }
    }
}

model m {
    init = State::init;
    next = State::next;
}
"#;
    let reports = diff_spock_strs(spec, spec, &DiffOptions::default());
    assert_eq!(reports.len(), 1);
    assert_eq!(reports[0].verdict, Verdict::Error, "notes: {:?}", reports[0].notes);
    assert_eq!(worst_exit_code(&reports), 150);
}

#[test]
fn choose_failure_in_init_stays_hard_error() {
    let spec = r#"
struct State {
    x: 0..=2,
}

impl State {
    action init() -> State {
        let bad = choose v in {0} { v > 10 };
        State { x: bad }
    }

    action next(self) -> State {
        State { x: self.x }
    }
}

model m {
    init = State::init;
    next = State::next;
}
"#;
    let reports = diff_spock_strs(spec, spec, &DiffOptions::default());
    assert_eq!(reports.len(), 1);
    assert_eq!(reports[0].verdict, Verdict::Error, "notes: {:?}", reports[0].notes);
    assert_eq!(worst_exit_code(&reports), 150);
}

#[test]
fn truncated_isomorphic_prefixes_note_while_staying_unknown() {
    let a = fixture("counter_base.spock");
    let b = fixture("counter_renamed.spock");
    let opts = DiffOptions { max_states: 3, ..DiffOptions::default() };
    let reports = diff_pair_paths(&a, None, &b, None, &opts);
    assert_eq!(reports.len(), 1);
    let r = &reports[0];
    assert_eq!(r.verdict, Verdict::Unknown);
    assert_eq!(worst_exit_code(&reports), 15);
    assert!(r.witness.is_none());
    assert!(
        r.notes.iter().any(|n| n.contains(
            "explored prefixes (3 states each) are isomorphic up to renaming; verdict stays unknown"
        )),
        "expected isomorphic-prefix note, got {:?}",
        r.notes
    );
}

#[test]
fn implicit_type_ok_distinguishes_failing_and_passing_sides() {
    // A side failing TypeOK must report `Differs` against a passing side, both when range
    // bounds match (`TypeOK(State.x: 0..=1)`) and when bounds differ (`0..=1` vs `0..=2` or `Int`
    // via aggregate `TypeOK`).
    let fail_same = r#"
        struct State { x: 0..=1 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { require self.x == 0; State { x: 2 } }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    "#;
    let pass_same = r#"
        struct State { x: 0..=1 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { require self.x == 0; State { x: 1 } }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    "#;
    let r = &diff_spock_strs(fail_same, pass_same, &DiffOptions::default())[0];
    assert_eq!(r.verdict, Verdict::Differs);
    assert_eq!(
        r.witness,
        Some(Witness::Property { formula: "TypeOK(State.x: 0..=1)".into(), side: "b".into() })
    );
    assert!(r.properties.iter().any(|p| p.name == "TypeOK(State.x: 0..=1)"
        && p.a == spock_diff::PropertyStatus::Fail
        && p.b == spock_diff::PropertyStatus::Pass));

    // Different range bounds (`0..=1` fails vs `0..=2` passes) -> aggregate `TypeOK` witness.
    let pass_wider = r#"
        struct State { x: 0..=2 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { require self.x == 0; State { x: 2 } }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    "#;
    let r_wide = &diff_spock_strs(fail_same, pass_wider, &DiffOptions::default())[0];
    assert_eq!(r_wide.verdict, Verdict::Differs);
    assert_eq!(
        r_wide.witness,
        Some(Witness::Property { formula: "TypeOK".into(), side: "b".into() })
    );

    // Passing vs unbounded `Int` -> aggregate `TypeOK` witness.
    let pass_int = r#"
        struct State { x: Int }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { require self.x == 0; State { x: 2 } }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    "#;
    let r_int = &diff_spock_strs(fail_same, pass_int, &DiffOptions::default())[0];
    assert_eq!(r_int.verdict, Verdict::Differs);
    assert_eq!(
        r_int.witness,
        Some(Witness::Property { formula: "TypeOK".into(), side: "b".into() })
    );

    // Both passing -> no spurious TypeOK rows polluting `properties`.
    let r_ok = &diff_spock_strs(pass_same, pass_same, &DiffOptions::default())[0];
    assert_eq!(r_ok.verdict, Verdict::Identical);
    assert!(r_ok.properties.is_empty());

    // Range-keyed map overflow vs in-range update reports `Differs`.
    let map_fail = r#"
        struct State { m: Map<0..=1, Int> }
        impl State {
            action init() -> State { State { m: {0 -> 10, 1 -> 20} } }
            action next(self) -> State {
                require !(2 in self.m.keys());
                State { m: self.m.update(2, 99) }
            }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    "#;
    let map_pass = r#"
        struct State { m: Map<0..=1, Int> }
        impl State {
            action init() -> State { State { m: {0 -> 10, 1 -> 20} } }
            action next(self) -> State {
                require self.m[0] == 10;
                State { m: self.m.update(0, 99) }
            }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    "#;
    let r_map = &diff_spock_strs(map_fail, map_pass, &DiffOptions::default())[0];
    assert_eq!(r_map.verdict, Verdict::Differs);
    assert_eq!(
        r_map.witness,
        Some(Witness::Property {
            formula: "TypeOK(State.m: Map<0..=1, Int>)".into(),
            side: "b".into()
        })
    );

    // A user-declared free invariant named `TypeOK` must NOT be overwritten by the implicit
    // range-check aggregate row (identical 1-state graphs, user `TypeOK` fails on A, passes on B).
    let user_typeok_a = r#"
        struct State { x: Int }
        fn TypeOK(s: State) -> Bool { false }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; invariants = [TypeOK]; deadlock = false; }
    "#;
    let user_typeok_b = user_typeok_a.replace("false", "true");
    let r_user = &diff_spock_strs(user_typeok_a, &user_typeok_b, &DiffOptions::default())[0];
    assert_eq!(
        r_user.verdict,
        Verdict::Differs,
        "user TypeOK invariant must distinguish A vs B: {r_user:?}"
    );
    assert_eq!(
        r_user.witness,
        Some(Witness::Property { formula: "TypeOK".into(), side: "b".into() })
    );
    assert!(
        r_user.properties.iter().any(|p| p.name == "TypeOK"
            && p.kind == "invariant"
            && p.a == PropertyStatus::Fail
            && p.b == PropertyStatus::Pass),
        "user TypeOK row missing or overwritten: {:?}",
        r_user.properties
    );
}

#[test]
fn inductive_invariants_and_temporal_recheck_outcomes_are_sound() {
    // `model.inductive` must be reported and compared in `spock diff`,
    // cleared during isolated temporal property rechecks, and temporal rechecks must never
    // attribute an unrelated `TypeOK` violation to the temporal property under test.
    let ind_a = r#"
        struct State { x: 0..=2 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { require self.x == 0; State { x: 1 } }
            fn my_ind(self) -> Bool { self.x == 0 }
            fn always_ok() -> Temporal { always(fn(s: State) { s.x >= 0 }) }
        }
        model m {
            init = State::init;
            next = State::next;
            inductive = [State::my_ind];
            properties = [State::always_ok];
            deadlock = false;
        }
    "#;
    let ind_b = r#"
        struct State { x: 0..=2 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { require self.x == 0; State { x: 1 } }
            fn my_ind(self) -> Bool { self.x <= 1 }
            fn always_ok() -> Temporal { always(fn(s: State) { s.x >= 0 }) }
        }
        model m {
            init = State::init;
            next = State::next;
            inductive = [State::my_ind];
            properties = [State::always_ok];
            deadlock = false;
        }
    "#;
    let r = &diff_spock_strs(ind_a, ind_b, &DiffOptions::default())[0];
    assert_eq!(r.verdict, Verdict::Differs);
    assert_eq!(
        r.witness,
        Some(Witness::Property { formula: "State::my_ind".into(), side: "b".into() })
    );
    assert!(r.properties.iter().any(|p| p.name == "State::my_ind"
        && p.kind == "inductive"
        && p.a == spock_diff::PropertyStatus::Fail
        && p.b == spock_diff::PropertyStatus::Pass));
    assert!(r.properties.iter().any(|p| p.name == "State::always_ok"
        && p.a == spock_diff::PropertyStatus::Pass
        && p.b == spock_diff::PropertyStatus::Pass));

    // TypeOK failure must not poison `always(true)` into `Fail`: it stays `Unknown` while
    // aggregate `TypeOK` distinguishes the two sides.
    let temp_a = r#"
        struct State { x: 0..=1 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { require self.x == 0; State { x: 2 } }
            fn always_ok() -> Temporal { always(fn(s: State) { s.x >= 0 }) }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [State::always_ok];
            deadlock = false;
        }
    "#;
    let temp_b = r#"
        struct State { x: 0..=2 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { require self.x == 0; State { x: 2 } }
            fn always_ok() -> Temporal { always(fn(s: State) { s.x >= 0 }) }
        }
        model m {
            init = State::init;
            next = State::next;
            properties = [State::always_ok];
            deadlock = false;
        }
    "#;
    let rt = &diff_spock_strs(temp_a, temp_b, &DiffOptions::default())[0];
    assert_eq!(rt.verdict, Verdict::Differs);
    assert_eq!(
        rt.witness,
        Some(Witness::Property { formula: "TypeOK".into(), side: "b".into() })
    );
    assert!(rt.properties.iter().any(|p| p.name == "State::always_ok"
        && p.a == spock_diff::PropertyStatus::Unknown
        && p.b == spock_diff::PropertyStatus::Pass));

    // Genuine failing safety temporal property (`always(self.x == 0)`, lowered to
    // `Outcome::InvariantViolated { name: "State::p" }`) must still report `Fail`.
    let always_fail = r#"
        struct State { x: 0..=2 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { require self.x == 0; State { x: 1 } }
            fn p() -> Temporal { always(fn(s: State) { s.x == 0 }) }
        }
        model m { init = State::init; next = State::next; properties = [State::p]; deadlock = false; }
    "#;
    let always_pass = r#"
        struct State { x: 0..=2 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { require self.x == 0; State { x: 1 } }
            fn p() -> Temporal { always(fn(s: State) { s.x <= 1 }) }
        }
        model m { init = State::init; next = State::next; properties = [State::p]; deadlock = false; }
    "#;
    let rp = &diff_spock_strs(always_fail, always_pass, &DiffOptions::default())[0];
    assert_eq!(rp.verdict, Verdict::Differs);
    assert_eq!(
        rp.witness,
        Some(Witness::Property { formula: "State::p".into(), side: "b".into() })
    );
}

#[test]
fn terminal_states_never_equate_to_unintended_deadlocks() {
    // A valid `terminal` sink (`deadlocks == 0`) and an unintended deadlock
    // sink (`deadlocks == 1`) share identical transitions and labels, yet MUST report `Differs`
    // (never `Bisimilar` or `Identical`), and swapped terminal vs deadlock positions with equal
    // aggregate `deadlocks == 1` must also be rejected by isomorphism, bisimulation, and simulation.
    let with_terminal = r#"
        struct State { x: 0..=1 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { require self.x == 0; State { x: 1 } }
            fn done(self) -> Bool { self.x == 1 }
        }
        model m { init = State::init; next = State::next; terminal = State::done; }
    "#;
    let without_terminal = r#"
        struct State { x: 0..=1 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { require self.x == 0; State { x: 1 } }
            fn done(self) -> Bool { self.x == 1 }
        }
        model m { init = State::init; next = State::next; }
    "#;
    let r = &diff_spock_strs(with_terminal, without_terminal, &DiffOptions::default())[0];
    assert_eq!(r.verdict, Verdict::Differs, "notes: {:?}", r.notes);
    assert!(r.witness.is_some(), "expected concrete witness distinguishing terminal vs deadlock");
    assert_eq!(r.structural.properties.removed, vec!["terminal(State::done)"]);

    // Equal aggregate deadlock count (`deadlocks == 1` on both sides) and identical unlabeled
    // digraph topology (`0 -> 1`, `0 -> 2 -> 3`), but terminal vs deadlock swapped between the
    // depth-2 and depth-3 sinks: no renaming isomorphism exists, so `spock diff` must report
    // `Differs` (never `Identical` or `Bisimilar`).
    let asym_a = r#"
        struct State { x: 0..=3 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State {
                any {
                    { require self.x == 0; State { x: 1 } },
                    { require self.x == 0; State { x: 2 } },
                    { require self.x == 2; State { x: 3 } },
                }
            }
            fn done(self) -> Bool { self.x == 1 }
        }
        model m { init = State::init; next = State::next; terminal = State::done; }
    "#;
    let asym_b = r#"
        struct State { x: 0..=3 }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State {
                any {
                    { require self.x == 0; State { x: 1 } },
                    { require self.x == 0; State { x: 2 } },
                    { require self.x == 2; State { x: 3 } },
                }
            }
            fn done(self) -> Bool { self.x == 3 }
        }
        model m { init = State::init; next = State::next; terminal = State::done; }
    "#;
    let rs = &diff_spock_strs(asym_a, asym_b, &DiffOptions::default())[0];
    assert_eq!(rs.verdict, Verdict::Differs, "asymmetric terminal/deadlock must differ: {:?}", rs.notes);
    assert!(rs.witness.is_some());
}

#[test]
fn symmetry_and_view_reductions_do_not_fabricate_self_loops_or_false_diffs() {
    // `spock diff` must ignore explicit `symmetry` and `view` reductions
    // during exploration so `view` cannot fabricate self-loops or collapse distinct behaviors
    // and `symmetry` cannot drop symmetric states into bogus trace witnesses.
    let view_a = r#"
        struct State { x: 0..=1, y: 0..=1 }
        impl State {
            action init() -> State { State { x: 0, y: 0 } }
            action next(self) -> State {
                any {
                    { require self.y == 0; Self { ..self, y: 1 } },
                    { require self.x == 0; Self { ..self, x: 1 } },
                }
            }
            fn v(self) -> 0..=1 { self.x }
        }
        model m { init = State::init; next = State::next; view = State::v; deadlock = false; }
    "#;
    let view_b = r#"
        struct State { x: 0..=1, y: 0..=1 }
        impl State {
            action init() -> State { State { x: 0, y: 0 } }
            action next(self) -> State {
                any {
                    Self { ..self },
                    { require self.x == 0; Self { ..self, x: 1 } },
                }
            }
            fn v(self) -> 0..=1 { self.x }
        }
        model m { init = State::init; next = State::next; view = State::v; deadlock = false; }
    "#;
    let view_a_unreduced = r#"
        struct State { x: 0..=1, y: 0..=1 }
        impl State {
            action init() -> State { State { x: 0, y: 0 } }
            action next(self) -> State {
                any {
                    { require self.y == 0; Self { ..self, y: 1 } },
                    { require self.x == 0; Self { ..self, x: 1 } },
                }
            }
            fn v(self) -> 0..=1 { self.x }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    "#;

    let r_ab = &diff_spock_strs(view_a, view_b, &DiffOptions::default())[0];
    assert_eq!(r_ab.verdict, Verdict::Differs, "notes: {:?}", r_ab.notes);
    assert!(r_ab.notes.iter().any(|n| n.contains("symmetry/view reductions ignored")));

    let r_same = &diff_spock_strs(view_a, view_a_unreduced, &DiffOptions::default())[0];
    assert_eq!(r_same.verdict, Verdict::Identical, "notes: {:?}", r_same.notes);

    // Explicit `symmetry` with permuted atom declaration order must not emit a bogus trace diff.
    let sym_a = r#"
        type Node;
        struct State { active: Set<Node> }
        impl State {
            action init() -> State { State { active: {} } }
            action next(self) -> State {
                any n: Node {
                    require !(n in self.active);
                    State { active: self.active | {n} }
                }
            }
        }
        model m {
            type Node = {n1, n2};
            symmetry = [Node];
            init = State::init;
            next = State::next;
            deadlock = false;
        }
    "#;
    let sym_b = r#"
        type Node;
        struct State { active: Set<Node> }
        impl State {
            action init() -> State { State { active: {} } }
            action next(self) -> State {
                any n: Node {
                    require !(n in self.active);
                    State { active: self.active | {n} }
                }
            }
        }
        model m {
            type Node = {n2, n1};
            symmetry = [Node];
            init = State::init;
            next = State::next;
            deadlock = false;
        }
    "#;
    let r_sym = &diff_spock_strs(sym_a, sym_b, &DiffOptions::default())[0];
    assert!(
        matches!(r_sym.verdict, Verdict::Identical | Verdict::Bisimilar),
        "symmetric models must not differ: {:?}, notes: {:?}",
        r_sym.verdict,
        r_sym.notes
    );

    // Infinite-state model with `view` must truncate cleanly to `Unknown` (never false `Identical`).
    let inf_view = r#"
        struct State { x: 0..=1, clock: Int }
        impl State {
            action init() -> State { State { x: 0, clock: 0 } }
            action next(self) -> State { State { x: self.x, clock: self.clock + 1 } }
            fn v(self) -> 0..=1 { self.x }
        }
        model m { init = State::init; next = State::next; view = State::v; deadlock = false; }
    "#;
    let r_inf = &diff_spock_strs(
        inf_view,
        inf_view,
        &DiffOptions { max_states: 20, ..DiffOptions::default() },
    )[0];
    assert_eq!(r_inf.verdict, Verdict::Unknown, "notes: {:?}", r_inf.notes);
}

#[test]
fn probabilistic_models_refuse_flattened_lts_equivalence_while_preserving_property_diffs() {
    // DTMC, trapping MDP, and purely demonic model share identical
    // flattened support graphs (`0 -> {0, 1}`, `1 -> {1}`), yet differ semantically on
    // `almost_surely(eventually(done))`. Without a distinguishing declared property, `spock diff`
    // must return `Unknown` (exit 15), never `Identical` (exit 0); with the declared property it
    // must still report `Differs` with `Witness::Property`.
    let dtmc = r#"
        struct State { done: Bool }
        impl State {
            action init() -> State { State { done: false } }
            action next(self) -> State {
                any {
                    { require self.done; Self { done: true } },
                    { require !self.done; random b in {false, true} { Self { done: b } } },
                }
            }
            fn is_done(self) -> Bool { self.done }
            fn reach_done() -> Temporal { almost_surely(eventually(State::is_done)) }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
        model m_prop {
            init = State::init;
            next = State::next;
            properties = [State::reach_done];
            deadlock = false;
        }
    "#;
    let mdp_trap = r#"
        struct State { done: Bool }
        impl State {
            action init() -> State { State { done: false } }
            action next(self) -> State {
                any {
                    { require self.done; Self { done: true } },
                    { require !self.done; random b in {false, true} { Self { done: b } } },
                    { require !self.done; Self { done: false } },
                }
            }
            fn is_done(self) -> Bool { self.done }
            fn reach_done() -> Temporal { almost_surely(eventually(State::is_done)) }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
        model m_prop {
            init = State::init;
            next = State::next;
            properties = [State::reach_done];
            deadlock = false;
        }
    "#;
    let demonic = r#"
        struct State { done: Bool }
        impl State {
            action init() -> State { State { done: false } }
            action next(self) -> State {
                any {
                    { require self.done; Self { done: true } },
                    { require !self.done; any b in {false, true} { Self { done: b } } },
                }
            }
            fn is_done(self) -> Bool { self.done }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    "#;

    let opts_m = DiffOptions { model: Some("m".into()), ..DiffOptions::default() };
    let r_dm = &diff_spock_strs(dtmc, mdp_trap, &opts_m)[0];
    assert_eq!(r_dm.verdict, Verdict::Unknown, "DTMC vs MDP trap must not be identical: {:?}", r_dm.notes);
    assert!(r_dm.notes.iter().any(|n| n.contains("probabilistic")));

    let r_dd = &diff_spock_strs(dtmc, demonic, &opts_m)[0];
    assert_eq!(r_dd.verdict, Verdict::Unknown, "DTMC vs demonic must not be identical: {:?}", r_dd.notes);
    assert!(r_dd.notes.iter().any(|n| n.contains("probabilistic")));

    let opts_prop = DiffOptions { model: Some("m_prop".into()), ..DiffOptions::default() };
    let r_prop = &diff_spock_strs(dtmc, mdp_trap, &opts_prop)[0];
    assert_eq!(r_prop.verdict, Verdict::Differs, "notes: {:?}", r_prop.notes);
    assert_eq!(
        r_prop.witness,
        Some(Witness::Property { formula: "State::reach_done".into(), side: "a".into() })
    );
}
