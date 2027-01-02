//! A set fold must preserve the intermediate results and error order of the recursion.

mod common;

use spock_engine::{Backend, Options, Outcome, Report, check_on};

use common::load;

#[test]
fn a_recursive_sum_overflows_only_where_the_recursion_does() {
    let run = |extra: &str, holds: &str, backend: Backend| -> Report {
        let source = format!(
            "struct State {{ done: Bool, s: Set<Int> }}
            {extra}
            impl State {{
                action init() -> State {{ State {{ done: false, s: {{}} }} }}
                action next(self) -> State {{
                    require !self.done;
                    State {{ done: true, s: {{1, 2, 3}} }}
                }}
                fn holds(self) -> Bool {{ !self.done || {holds} }}
            }}
            model m {{
                init = State::init; next = State::next; invariants = [State::holds];
                deadlock = false;
            }}"
        );
        let options =
            Options { workers: 1, progress: false, max_distinct: Some(10), ..Options::default() };
        check_on(&load(&source, "m"), &options, backend)
    };

    let assert_ok = |label: &str, extra: &str, holds: &str| {
        for backend in [Backend::MachineCode, Backend::Vm] {
            let report = run(extra, holds, backend);
            assert_eq!(report.outcome, Outcome::Ok, "{label} on {backend:?}");
            assert_eq!(report.distinct, 2);
        }
    };
    let assert_err = |label: &str, extra: &str, holds: &str, msg: &str| {
        for backend in [Backend::MachineCode, Backend::Vm] {
            match run(extra, holds, backend).outcome {
                Outcome::Error { message, .. } => {
                    assert_eq!(
                        message,
                        format!("evaluating State::holds: {msg}"),
                        "{label} on {backend:?}"
                    );
                }
                outcome => panic!("{label} on {backend:?}: expected error {msg}, got {outcome:?}"),
            }
        }
    };

    // Row 1: f(1) = MAX, f(2) = 1, f(3) = -1.
    // Recursive: MAX + (1 + (-1 + 0)) = MAX (no overflow).
    assert_ok(
        "sum MAX, 1, -1",
        "fn f(i: Int) -> Int { if i == 1 { 9223372036854775807 } else if i == 2 { 1 } else { -1 } }
         fn sum(s: Set<Int>) -> Int {
             if s.is_empty() { 0 } else { let x = choose x in s { true }; f(x) + sum(s - {x}) }
         }",
        "sum(self.s) == 9223372036854775807",
    );

    // Row 2: f(1) = -1, f(2) = 1, f(3) = MAX.
    // Recursive: -1 + (1 + (MAX + 0)) -> 1 + MAX overflows.
    assert_err(
        "sum -1, 1, MAX",
        "fn f(i: Int) -> Int { if i == 1 { -1 } else if i == 2 { 1 } else { 9223372036854775807 } }
         fn sum(s: Set<Int>) -> Int {
             if s.is_empty() { 0 } else { let x = choose x in s { true }; f(x) + sum(s - {x}) }
         }",
        "sum(self.s) == 9223372036854775807",
        "integer overflow",
    );

    // Multiplication false overflow: 2 * (MAX * (0 * 1)) = 0 (no overflow).
    assert_ok(
        "mul 2, MAX, 0",
        "fn f(i: Int) -> Int { if i == 1 { 2 } else if i == 2 { 9223372036854775807 } else { 0 } }
         fn prod(s: Set<Int>) -> Int {
             if s.is_empty() { 1 } else { let x = choose x in s { true }; f(x) * prod(s - {x}) }
         }",
        "prod(self.s) == 0",
    );

    // Multiplication missed overflow: 0 * (MAX * (2 * 1)) -> MAX * 2 overflows.
    assert_err(
        "mul 0, MAX, 2",
        "fn f(i: Int) -> Int { if i == 1 { 0 } else if i == 2 { 9223372036854775807 } else { 2 } }
         fn prod(s: Set<Int>) -> Int {
             if s.is_empty() { 1 } else { let x = choose x in s { true }; f(x) * prod(s - {x}) }
         }",
        "prod(self.s) == 0",
        "integer overflow",
    );

    // Recursive term evaluated before base: term's error must fire before base's error.
    assert_err(
        "term error before base error",
        "fn f(i: Int) -> Int { let e: Set<Int> = {}; if i == 1 { e.min() } else { i } }
         fn sum(s: Set<Int>) -> Int {
             if s.is_empty() { 1 / 0 } else { let x = choose x in s { true }; f(x) + sum(s - {x}) }
         }",
        "sum(self.s) == 0",
        "min of an empty set",
    );

    // Left-recursive sum(s - {x}) + f(x) evaluates base then terms in descending order (3, 2, 1).
    assert_err(
        "left-rec descending term error order",
        "fn f(i: Int) -> Int {
             let e: Set<Int> = {};
             if i == 1 { 1 / 0 } else if i == 3 { e.min() } else { i }
         }
         fn sum(s: Set<Int>) -> Int {
             if s.is_empty() { 0 } else { let x = choose x in s { true }; sum(s - {x}) + f(x) }
         }",
        "sum(self.s) == 0",
        "min of an empty set",
    );

    // Small magnitudes stay on the fast loop and still match the exact recursive value.
    assert_ok(
        "small sum fast path",
        "fn f(i: Int) -> Int { i * 10 }
         fn sum(s: Set<Int>) -> Int {
             if s.is_empty() { 5 } else { let x = choose x in s { true }; f(x) + sum(s - {x}) }
         }",
        "sum(self.s) == 65",
    );
    assert_ok(
        "small mul fast path",
        "fn f(i: Int) -> Int { i + 1 }
         fn prod(s: Set<Int>) -> Int {
             if s.is_empty() { 1 } else { let x = choose x in s { true }; f(x) * prod(s - {x}) }
         }",
        "prod(self.s) == 24",
    );
}

#[test]
fn a_fold_over_max_depth_reports_the_recursion_error() {
    let run = |term: &str, backend: Backend| -> Report {
        let source = format!(
            "struct State {{ s: Set<Int> }}
            fn f(i: Int) -> Int {{ if i == 0 {{ 1 / 0 }} else {{ i }} }}
            fn total(s: Set<Int>) -> Int {{
                if s.is_empty() {{ 0 }} else {{
                    let x = choose x in s {{ true }};
                    {term}
                }}
            }}
            impl State {{
                action init() -> State {{ State {{ s: 0..100006 }} }}
                action next(self) -> State {{ self }}
                fn holds(self) -> Bool {{ total(self.s) == 0 }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::holds]; deadlock = false; }}"
        );
        let options =
            Options { workers: 1, progress: false, max_distinct: Some(10), ..Options::default() };
        check_on(&load(&source, "m"), &options, backend)
    };
    for backend in [Backend::MachineCode, Backend::Vm] {
        // The right-recursive fold used to run as a loop and skip MAX_DEPTH.
        let r = run("x + total(s - {x})", backend);
        match r.outcome {
            Outcome::Error { message, .. } => assert!(
                message.contains("a recursion deeper than 100000 calls"),
                "{backend:?}: {message}"
            ),
            other => panic!("{backend:?}: expected depth error, got {other:?}"),
        }
        // A fallible right-rec term still errors before the depth limit, as recursion does.
        let r = run("f(x) + total(s - {x})", backend);
        match r.outcome {
            Outcome::Error { message, .. } => {
                assert!(message.contains("division by zero"), "{backend:?}: {message}")
            }
            other => panic!("{backend:?}: expected division by zero, got {other:?}"),
        }
    }
}

#[test]
fn seq_from_loop_preserves_negative_base_and_max_depth() {
    // `n == 0` base with `n < 0` must never fabricate `[]`, must preserve
    // the exact `i64::MIN + MAX_DEPTH` overflow-vs-depth boundary, and both `n == 0` and
    // `n <= 0` must enforce `MAX_DEPTH` at `n >= 100_000`.
    let check_case = |src: &str, expect: &str| {
        for backend in [Backend::MachineCode, Backend::Vm] {
            let options = Options { workers: 1, progress: false, ..Options::default() };
            let r = check_on(&load(src, "m"), &options, backend);
            if expect == "ok" {
                assert_eq!(r.outcome, Outcome::Ok, "{backend:?}: {:?}", r.outcome);
            } else {
                match &r.outcome {
                    Outcome::Error { message, .. } => {
                        assert!(message.contains(expect), "{backend:?}: expected `{expect}`, got `{message}`")
                    }
                    other => panic!("{backend:?}: expected error `{expect}`, got {other:?}"),
                }
            }
        }
    };

    let eq_spec = |init_n: &str, elem: &str| {
        format!(
            "struct State {{ n: Int }}
            fn mk(n: Int) -> Seq<Int> {{ if n == 0 {{ [] }} else {{ mk(n - 1).push({elem}) }} }}
            impl State {{
                action init() -> State {{ State {{ n: {init_n} }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ mk(self.n).len() == self.n }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}"
        )
    };
    let le_spec = |init_n: &str, ok_expr: &str| {
        format!(
            "struct State {{ n: Int }}
            fn mk(n: Int) -> Seq<Int> {{ if n <= 0 {{ [] }} else {{ mk(n - 1).push(n) }} }}
            impl State {{
                action init() -> State {{ State {{ n: {init_n} }} }}
                action next(self) -> State {{ self }}
                fn ok(self) -> Bool {{ {ok_expr} }}
            }}
            model m {{ init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }}"
        )
    };

    check_case(&eq_spec("-1", "n"), "a recursion deeper than 100000 calls");
    check_case(&eq_spec("-9223372036854775807", "n"), "integer overflow");
    check_case(&eq_spec("-9223372036854675809", "n"), "integer overflow"); // i64::MIN + 99_999
    check_case(&eq_spec("-9223372036854675808", "n"), "a recursion deeper than 100000 calls"); // i64::MIN + 100_000
    check_case(&eq_spec("99999", "n"), "ok");
    check_case(&eq_spec("100000", "1 / 0"), "a recursion deeper than 100000 calls");
    check_case(&le_spec("-1", "mk(self.n).len() == 0"), "ok");
    check_case(&le_spec("-9223372036854775807", "mk(self.n).len() == 0"), "ok");
    check_case(&le_spec("100000", "mk(self.n).len() == 100000"), "a recursion deeper than 100000 calls");

    // Ambient depth guard: a recursive wrapper at depth 60_000 calling mk(50_000) exceeds MAX_DEPTH.
    let nested = r#"
        struct State { n: Int }
        fn mk(n: Int) -> Seq<Int> { if n <= 0 { [] } else { mk(n - 1).push(n) } }
        fn wrap(d: Int) -> Int { if d == 0 { mk(50000).len() } else { 0 + wrap(d - 1) } }
        impl State {
            action init() -> State { State { n: 60000 } }
            action next(self) -> State { self }
            fn ok(self) -> Bool { wrap(self.n) == 50000 }
        }
        model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
    "#;
    check_case(nested, "a recursion deeper than 100000 calls");

    // `try_set_extremum_fold` must also enforce MAX_DEPTH before evaluating fallible base.
    let extremum = r#"
        struct State { s: Set<Int> }
        fn rmax(s: Set<Int>) -> Int {
            if s.is_empty() { 1 / 0 } else {
                let x = choose x in s { true };
                if x >= rmax(s - {x}) { x } else { rmax(s - {x}) }
            }
        }
        impl State {
            action init() -> State { State { s: 0..100000 } }
            action next(self) -> State { self }
            fn ok(self) -> Bool { rmax(self.s) >= 0 }
        }
        model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
    "#;
    check_case(extremum, "a recursion deeper than 100000 calls");
}

#[test]
fn tail_rec_loop_enforces_max_depth_and_argument_error_order() {
    // `try_tail_rec_loop` must match un-lowered `CallFn` recursion on
    // `MAX_DEPTH` (99,999 nested calls succeed, 100,000th fails), terminate non-terminating
    // tail loops promptly with the depth error, evaluate call arguments before failing on
    // depth, and preserve ambient caller frame depth when invoked inside another recursion.
    let check_case = |src: &str, expect: &str| {
        for backend in [Backend::MachineCode, Backend::Vm] {
            let options = Options { workers: 1, progress: false, ..Options::default() };
            let r = check_on(&load(src, "m"), &options, backend);
            if expect == "ok" {
                assert_eq!(r.outcome, Outcome::Ok, "{backend:?}: {:?}", r.outcome);
            } else {
                match &r.outcome {
                    Outcome::Error { message, .. } => assert!(
                        message.contains(expect),
                        "{backend:?}: expected `{expect}`, got `{message}`"
                    ),
                    other => panic!("{backend:?}: expected error `{expect}`, got {other:?}"),
                }
            }
        }
    };

    let count_spec = |limit: i64| {
        format!(
            "struct State {{ x: Int }}
            fn count(i: Int, acc: Int) -> Int {{ if i >= {limit} {{ acc }} else {{ count(i + 1, acc + 2) }} }}
            impl State {{
                action init() -> State {{ State {{ x: 0 }} }}
                action next(self) -> State {{ require self.x < 1; Self {{ x: count(self.x, 0) }} }}
            }}
            model m {{ init = State::init; next = State::next; deadlock = false; }}"
        )
    };
    // Exact boundary: 99,999 nested tail calls succeed; 100,000 and 150,000 fail with MAX_DEPTH.
    check_case(&count_spec(99_999), "ok");
    check_case(&count_spec(100_000), "a recursion deeper than 100000 calls");
    check_case(&count_spec(150_000), "a recursion deeper than 100000 calls");

    // Non-terminating tail recursion must hit MAX_DEPTH immediately instead of spinning forever.
    let spin_spec = r#"
        struct State { x: Int }
        fn spin(i: Int) -> Int { if i < 0 { 0 } else { spin(i + 1) } }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { require self.x < 1; Self { x: self.x + 1 + spin(self.x) } }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    "#;
    check_case(spin_spec, "a recursion deeper than 100000 calls");

    // Argument error on the 100,000th nested tail call fires BEFORE the depth check (CallFn parity).
    let arg_err_spec = r#"
        struct State { x: Int }
        fn count(i: Int, acc: Int) -> Int {
            if i >= 100001 { acc }
            else if i == 99999 { count(i + 1, 1 / 0) }
            else { count(i + 1, acc + 1) }
        }
        impl State {
            action init() -> State { State { x: 0 } }
            action next(self) -> State { require self.x < 1; Self { x: count(self.x, 0) } }
        }
        model m { init = State::init; next = State::next; deadlock = false; }
    "#;
    check_case(arg_err_spec, "division by zero");

    // Seq-accumulator tail recursion (`Build::Seq` promotion) also enforces MAX_DEPTH.
    let seq_acc_spec = r#"
        struct State { n: Int }
        fn build(i: Int, acc: Seq<Int>) -> Seq<Int> {
            if i >= 100000 { acc } else { build(i + 1, acc.push(i)) }
        }
        impl State {
            action init() -> State { State { n: 0 } }
            action next(self) -> State { self }
            fn ok(self) -> Bool { build(self.n, []).len() == 100000 }
        }
        model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
    "#;
    check_case(seq_acc_spec, "a recursion deeper than 100000 calls");

    // Ambient depth guard: outer recursion at depth 60,000 calling a 50,000-step tail recursion.
    let ambient_spec = r#"
        struct State { n: Int }
        fn count(i: Int, acc: Int) -> Int { if i >= 50000 { acc } else { count(i + 1, acc + 1) } }
        fn wrap(d: Int) -> Int { if d == 0 { count(0, 0) } else { 0 + wrap(d - 1) } }
        impl State {
            action init() -> State { State { n: 60000 } }
            action next(self) -> State { self }
            fn ok(self) -> Bool { wrap(self.n) == 50000 }
        }
        model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
    "#;
    check_case(ambient_spec, "a recursion deeper than 100000 calls");

    // Tail recursion calling a nested recursive helper after 60,000 tail steps must preserve total depth.
    let nested_callee_spec = r#"
        struct State { n: Int }
        fn inner(d: Int) -> Int { if d == 0 { 0 } else { 0 + inner(d - 1) } }
        fn outer(i: Int) -> Int { if i >= 60000 { inner(50000) } else { outer(i + 1) } }
        impl State {
            action init() -> State { State { n: 0 } }
            action next(self) -> State { self }
            fn ok(self) -> Bool { outer(self.n) == 0 }
        }
        model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
    "#;
    check_case(nested_callee_spec, "a recursion deeper than 100000 calls");

    // Closed comprehension calling a recursive function inside a recursive body must NOT be
    // constant-folded in a fresh depth-0 VM and mask the caller's ambient recursion depth.
    let closed_comp_spec = r#"
        struct State { n: Int }
        fn g(k: Int) -> Int { if k == 0 { 0 } else { 1 + g(k - 1) } }
        fn f(n: Int) -> Int { if n == 0 { { g(0) for i in {0} }.len() } else { 0 + f(n - 1) } }
        impl State {
            action init() -> State { State { n: 99999 } }
            action next(self) -> State { self }
            fn ok(self) -> Bool { f(self.n) == 1 }
        }
        model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
    "#;
    check_case(closed_comp_spec, "a recursion deeper than 100000 calls");

    // Compiler-synthesized Seq HOF helpers (`map`/`fold`) stay loop-lowered even inside helper
    // functions and beyond `MAX_DEPTH` elements, while user recursion inside their closures still
    // enforces `MAX_DEPTH`.
    let seq_hof_spec = r#"
        struct State { n: Int }
        fn build_big(n: Int) -> Seq<Int> { if n == 0 { [] } else { build_big(n - 1).push(n) } }
        fn sum_doubled(xs: Seq<Int>) -> Int {
            xs.map(fn(x: Int) { x + 1 }).fold(0, fn(acc: Int, x: Int) { acc + x })
        }
        impl State {
            action init() -> State { State { n: 60000 } }
            action next(self) -> State { self }
            fn ok(self) -> Bool {
                let half = build_big(self.n);
                let big = half ++ half;
                big.len() == 120000 && sum_doubled(big) > 0
            }
        }
        model m { init = State::init; next = State::next; invariants = [State::ok]; deadlock = false; }
    "#;
    check_case(seq_hof_spec, "ok");
}
