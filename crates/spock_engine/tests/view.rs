//! Views (RFD0007, slice 2): states with equal `view(self)` count as one state, as TLC's
//! `VIEW` does. Each model is checked with both machine code and the VM loop, and with 1 and 4
//! workers, verifying exact counts, deterministic representative selection, real shortest traces,
//! view + symmetry, view runtime errors, and view + liveness.

mod common;

use spock_engine::{Outcome, Report, Value};
use spock_ir::Program;

use common::{check_both, load};

fn spec(body: &str, model: &str) -> Program {
    load(&format!("{body}\nmodel m {{ {model} }}"), "m")
}

fn counts(report: &Report) -> (u64, u32) {
    assert_eq!(report.outcome, Outcome::Ok, "{:?}", report.outcome);
    (report.distinct, report.depth)
}

#[test]
fn view_projects_out_unbounded_history_counter() {
    // `x` cycles 0 -> 1 -> 2 -> 0 while `clock` grows without bound; `view` keeps only `x`.
    // Without `view` this state space is infinite; with `view` it has 3 distinct states, depth 2.
    let body = "struct State { x: Int, clock: Int }
    impl State {
        action init() -> State { State { x: 0, clock: 0 } }
        action next(self) -> State {
            Self { x: (self.x + 1) % 3, clock: self.clock + 1 }
        }
        fn v(self) -> Int { self.x }
    }";
    let model = "init = State::init; next = State::next; view = State::v;";
    assert_eq!(counts(&check_both(&spec(body, model))), (3, 3));
}

#[test]
fn view_keeps_first_found_state_and_reports_real_trace_on_violation() {
    // Two initial states share the same view `v = 0`: `(tag: 0, bad: false)` comes first in
    // one-worker order, `(tag: 1, bad: true)` second. The first is kept, so `ok` holds;
    // swapping their order makes the kept state violate `ok` with a real 1-state trace.
    let body = "struct State { tag: Int, bad: Bool }
    impl State {
        action init() -> State {
            any {
                State { tag: 0, bad: false },
                State { tag: 1, bad: true },
            }
        }
        action next(self) -> State { self }
        fn v(self) -> Int { 0 }
        fn ok(self) -> Bool { !self.bad }
    }";
    let model =
        "init = State::init; next = State::next; invariants = [State::ok]; view = State::v;";
    assert_eq!(counts(&check_both(&spec(body, model))), (1, 1));

    let body_fail = "struct State { tag: Int, bad: Bool }
    impl State {
        action init() -> State {
            any {
                State { tag: 1, bad: true },
                State { tag: 0, bad: false },
            }
        }
        action next(self) -> State { self }
        fn v(self) -> Int { 0 }
        fn ok(self) -> Bool { !self.bad }
    }";
    let report = check_both(&spec(body_fail, model));
    let Outcome::InvariantViolated { name, trace } = &report.outcome else {
        panic!("expected invariant violation, got {:?}", report.outcome);
    };
    assert_eq!(name, "State::ok");
    assert_eq!(trace.len(), 1);
    assert_eq!(trace[0].fields[0], Value::Int(1));
}

#[test]
fn view_combines_with_symmetry_by_viewing_least_renaming() {
    // 2 atoms {a, b}; `who` is an atom and `clk` increments. `symmetry = [P]` collapses
    // `who = a` and `who = b`, and `view` drops `clk`, leaving 1 distinct state!
    let body = "type P;
    struct State { who: P, clk: Int }
    impl State {
        action init() -> State {
            any p: P { State { who: p, clk: 0 } }
        }
        action next(self) -> State {
            any p: P { Self { who: p, clk: self.clk + 1 } }
        }
        fn v(self) -> P { self.who }
    }";
    let model =
        "type P = {a, b}; init = State::init; next = State::next; symmetry = [P]; view = State::v;";
    assert_eq!(counts(&check_both(&spec(body, model))), (1, 1));
}

#[test]
fn error_in_view_is_reported() {
    let body = "struct State { x: Int }
    impl State {
        action init() -> State { State { x: 0 } }
        action next(self) -> State { Self { x: self.x + 1 } }
        fn v(self) -> Int { 1 / self.x }
    }";
    let model = "init = State::init; next = State::next; view = State::v;";
    let report = check_both(&spec(body, model));
    assert!(matches!(report.outcome, Outcome::Error { .. }), "{:?}", report.outcome);
}

#[test]
fn view_supports_liveness_on_view_quotient() {
    let body = "struct State { x: Int, clk: Int }
    impl State {
        action init() -> State { State { x: 0, clk: 0 } }
        action next(self) -> State {
            Self { x: (self.x + 1) % 3, clk: self.clk + 1 }
        }
        fn v(self) -> Int { self.x }
        fn reaches_two() -> Temporal { eventually(State::is_two) }
        fn is_two(self) -> Bool { self.x == 2 }
    }";
    let model = "init = State::init; next = State::next; view = State::v; fairness = [weakly_fair(State::next)]; properties = [State::reaches_two];";
    assert_eq!(counts(&check_both(&spec(body, model))), (3, 3));
}

#[test]
fn view_liveness_keeps_changing_self_edge_under_weak_fairness() {
    // `b` toggles forever while `view` returns constant `false`.
    // Every step changes `b`, so `WF(next)` holds on the cycle and `eventually(false)` MUST fail
    // with a looping counterexample (`Ending::Back`), not `Ending::Stutters`.
    let body = "struct State { b: Bool }
    impl State {
        action init() -> State { State { b: false } }
        action next(self) -> State { State { b: !self.b } }
        fn key(self) -> Bool { false }
        fn progress() -> Temporal { eventually(fn(s: State) { false }) }
        fn wf_prop() -> Temporal { weakly_fair(State::next) }
    }";
    let model = "init = State::init; next = State::next; view = State::key; fairness = [weakly_fair(State::next)]; properties = [State::progress];";
    let report = check_both(&spec(body, model));
    assert!(
        matches!(
            &report.outcome,
            Outcome::TemporalViolated { name, ending: spock_engine::Ending::Back { .. }, .. }
                if name == "State::progress"
        ),
        "expected State::progress violation with Ending::Back under view self-edge, got {:?}",
        report.outcome
    );
    assert_eq!(report.distinct, 1);

    // Fairness assumption and fairness property must agree under a constant view.
    let self_consistent = "init = State::init; next = State::next; view = State::key; fairness = [weakly_fair(State::next)]; properties = [State::wf_prop];";
    assert_eq!(counts(&check_both(&spec(body, self_consistent))), (1, 1));
}

#[test]
fn view_liveness_matches_fair_action_target_modulo_view() {
    // `x` alternates false <-> true forever; `view` is `self.x`.
    // Representative of `x=false` is `(false, false)` while `back((true, true))` produces `(false, true)`.
    // Matching `back` modulo `view` preserves the strongly fair alternating cycle violating `<>[]!x`.
    let body = "struct State { x: Bool, b: Bool }
    impl State {
        action init() -> State { State { x: false, b: false } }
        action back(self) -> State {
            require self.x;
            State { x: false, b: true }
        }
        action next(self) -> State {
            if self.x { self.back() } else { State { x: true, b: true } }
        }
        fn key(self) -> Bool { self.x }
        fn settles() -> Temporal { eventually(always(!State::key)) }
    }";
    let model = "init = State::init; next = State::next; view = State::key; fairness = [strongly_fair(State::back)]; properties = [State::settles];";
    let report = check_both(&spec(body, model));
    assert!(
        matches!(&report.outcome, Outcome::TemporalViolated { name, .. } if name == "State::settles"),
        "expected State::settles violation under view-matched fairness, got {:?}",
        report.outcome
    );
    assert_eq!(report.distinct, 2);
}

#[test]
fn view_liveness_does_not_credit_external_action_not_in_next() {
    // `next` toggles `x` with `#g = false`, while `ack` toggles `x` with `#g = true`.
    // Under `view = self.x`, `ack` is NEVER a legal concrete `next` step, so `WF(ack)` has no
    // fair run and `eventually(false)` holds vacuously (matching exact unviewed semantics).
    let body = "struct State { x: Bool, #g: Bool }
    impl State {
        action init() -> State { State { x: false, #g: false } }
        action next(self) -> State { State { x: !self.x, #g: false } }
        action ack(self) -> State { State { x: !self.x, #g: true } }
        fn key(self) -> Bool { self.x }
        fn progress() -> Temporal { eventually(fn(s: State) { false }) }
    }";
    let model = "init = State::init; next = State::next; view = State::key; fairness = [weakly_fair(State::ack)]; properties = [State::progress];";
    assert_eq!(counts(&check_both(&spec(body, model))), (2, 2));
}
