//! Tests for traits, opaque `any Trait` fields, multi-impl model expansion, and linearity
//! (`&self` borrow vs `self` move).

const TOKEN_RING: &str = "
const N: Int;
type Node = 0..N;
type Sent = | Delivered | Lost;

trait Net {
    action init() -> Self;
    fn pending(&self) -> Int;
    spec fn in_flight(&self) -> Set<Node>;
    action send(self, to: Node) -> (Self, Sent);
    action recv(self) -> (Self, Node);
}

struct GoodNet {
    buf: Set<Node>,
}

impl GoodNet {
    fn secret(&self) -> Int { self.buf.len() }
}

impl Net for GoodNet {
    action init() -> Self { GoodNet { buf: {} } }
    fn pending(&self) -> Int { self.buf.len() }
    spec fn in_flight(&self) -> Set<Node> { self.buf }
    action send(self, to: Node) -> (Self, Sent) {
        (Self { buf: self.buf | {to} }, Sent::Delivered)
    }
    action recv(self) -> (Self, Node) {
        let to = one_of(self.buf);
        (Self { buf: self.buf - {to} }, to)
    }
}

struct ShittyNet {
    buf: Set<Node>,
}

impl Net for ShittyNet {
    action init() -> Self { ShittyNet { buf: {} } }
    fn pending(&self) -> Int { self.buf.len() }
    spec fn in_flight(&self) -> Set<Node> { self.buf }
    action send(self, to: Node) -> (Self, Sent) {
        any {
            (Self { buf: self.buf | {to} }, Sent::Delivered),
            (self, Sent::Lost),
        }
    }
    action recv(self) -> (Self, Node) {
        let to = one_of(self.buf);
        (Self { buf: self.buf - {to} }, to)
    }
}

struct State {
    has: Map<Node, Bool>,
    net: any Net,
}

impl State {
    action init() -> State {
        let net = Net::init();
        State {
            has: { n -> n == 0 for n: Node },
            net,
        }
    }

    action pass(self, n: Node) -> State {
        require self.has[n];
        require self.net.pending() == 0;
        let (net2, res) = self.net.send((n + 1) % N);
        match res {
            Delivered => Self { ..self, has: self.has.update(n, false), net: net2 },
            Lost => Self { ..self, net: net2 },
        }
    }

    action deliver(self) -> State {
        let (net2, to) = self.net.recv();
        Self { ..self, has: self.has.update(to, true), net: net2 }
    }

    action next(self) -> State {
        any {
            any n: Node { self.pass(n) },
            self.deliver(),
        }
    }

    fn one_token(self) -> Bool {
        let held = { n for n: Node if self.has[n] }.len();
        held + self.net.in_flight().len() == 1
    }
}

model ring {
    const N = 3;
    init = State::init;
    next = State::next;
    invariants = [State::one_token];
}

model good_only {
    ..ring;
    type Net = GoodNet;
}
";

fn err(source: &str, model: Option<&str>) -> String {
    spock_types::load("test.spock", source, model).expect_err("expected error").message
}

#[test]
fn models_expand_across_all_trait_implementations() {
    let file = spock_syntax::parse(TOKEN_RING).expect("parses");
    assert_eq!(
        spock_types::models(&file),
        vec!["ring[Net=GoodNet]", "ring[Net=ShittyNet]", "good_only"]
    );

    for m in ["ring[Net=GoodNet]", "ring[Net=ShittyNet]", "good_only"] {
        let prog = spock_types::load("ring.spock", TOKEN_RING, Some(m)).expect("lowers");
        assert_eq!(prog.validate(), Ok(()), "{m}");
        assert_eq!(prog.model.name, m);
    }

    // Bare `ring` with multiple impls gives a helpful error naming the choices.
    let msg = err(TOKEN_RING, Some("ring"));
    assert!(msg.contains("multiple implementations"), "{msg}");
}

#[test]
fn multiple_traits_expand_as_cartesian_product() {
    let source = "
        trait Net { action init() -> Self; }
        trait Disk { action init() -> Self; }
        struct NetA { x: 0..=1 }
        struct NetB { x: 0..=1 }
        struct DiskA { y: 0..=1 }
        struct DiskB { y: 0..=1 }
        impl Net for NetA { action init() -> Self { NetA { x: 0 } } }
        impl Net for NetB { action init() -> Self { NetB { x: 1 } } }
        impl Disk for DiskA { action init() -> Self { DiskA { y: 0 } } }
        impl Disk for DiskB { action init() -> Self { DiskB { y: 1 } } }
        struct State { net: any Net, disk: any Disk }
        impl State {
            action init() -> State {
                let net = Net::init();
                let disk = Disk::init();
                State { net, disk }
            }
            action next(self) -> State { self }
        }
        model all_combos { init = State::init; next = State::next; }
    ";
    let file = spock_syntax::parse(source).expect("parses");
    assert_eq!(
        spock_types::models(&file),
        vec![
            "all_combos[Net=NetA, Disk=DiskA]",
            "all_combos[Net=NetA, Disk=DiskB]",
            "all_combos[Net=NetB, Disk=DiskA]",
            "all_combos[Net=NetB, Disk=DiskB]",
        ]
    );
    for m in spock_types::models(&file) {
        let prog = spock_types::load("combo.spock", source, Some(&m)).expect("lowers");
        assert_eq!(prog.validate(), Ok(()));
    }
}

#[test]
fn opacity_forbids_field_access_inherent_methods_concrete_literals_eq_and_spec_fn_in_actions() {
    // 1. Direct field access on `any Net`
    let bad_field = TOKEN_RING.replace("self.net.pending() == 0", "self.net.buf.len() == 0");
    assert!(err(&bad_field, Some("good_only")).contains("is opaque"));

    // 2. Calling inherent method `GoodNet::secret` through `any Net`
    let bad_method = TOKEN_RING.replace("self.net.pending() == 0", "self.net.secret() == 0");
    assert!(err(&bad_method, Some("good_only")).contains("has no method `secret`"));

    // 3. Sneaking concrete `GoodNet` literal into `net: any Net` field
    let bad_ctor = TOKEN_RING.replace("let net = Net::init();", "let net = GoodNet { buf: {} };");
    assert!(err(&bad_ctor, Some("good_only")).contains("expects `any Net`, found concrete"));

    // 4. Comparing opaque `any Net` with `==`
    let bad_eq = TOKEN_RING.replace("self.net.pending() == 0", "self.net == self.net");
    assert!(err(&bad_eq, Some("good_only")).contains("cannot be compared"));

    // 5. Direct `spec fn` call in an action
    let bad_spec = TOKEN_RING.replace("self.net.pending() == 0", "self.net.in_flight().len() == 0");
    assert!(err(&bad_spec, Some("good_only")).contains("`spec fn`"));

    // 6. Indirect `spec fn` call through a helper `fn` from an action
    let bad_indirect_spec =
        TOKEN_RING.replace("require self.net.pending() == 0;", "require self.one_token();");
    assert!(err(&bad_indirect_spec, Some("good_only")).contains("uses a `spec fn`"));

    // 7. `any Net` inside `Set<any Net>`
    let bad_container = "
        trait Net { action init() -> Self; }
        struct G { x: 0..=1 }
        impl Net for G { action init() -> Self { G { x: 0 } } }
        struct State { nets: Set<any Net> }
        impl State {
            action init() -> State { State { nets: {} } }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; }
    ";
    assert!(err(bad_container, Some("m")).contains("cannot appear inside"));

    // 8. `enabled(self.net.recv())` inside an action
    let bad_enabled = TOKEN_RING
        .replace("require self.net.pending() == 0;", "require !enabled(self.net.recv());");
    assert!(err(&bad_enabled, Some("good_only")).contains("`enabled(..)` cannot inspect"));
}

#[test]
fn linearity_enforces_move_must_use_borrow_and_init_only() {
    // 1. Duplication: calling consuming `self.net.send` twice on `self.net`
    let dup = TOKEN_RING.replace(
        "let (net2, res) = self.net.send((n + 1) % N);",
        "let (net1, _) = self.net.send(n);\n        let (net2, res) = self.net.send((n + 1) % N);",
    );
    assert!(err(&dup, Some("good_only")).contains("use of moved value `self.net`"));

    // 2. Borrow after move: `self.net.pending()` after `self.net.send()`
    let borrow_after_move = TOKEN_RING.replace(
        "require self.net.pending() == 0;\n        let (net2, res) = self.net.send((n + 1) % N);",
        "let (net2, res) = self.net.send((n + 1) % N);\n        require self.net.pending() == 0;",
    );
    assert!(err(&borrow_after_move, Some("good_only")).contains("use of moved value `self.net`"));

    // 3. Forgot to replace `net` in `Self { ..self }` on one branch (`Lost => self`)
    let forgot_branch = TOKEN_RING.replace("Lost => Self { ..self, net: net2 },", "Lost => self,");
    assert!(err(&forgot_branch, Some("good_only")).contains("use of moved value `self.net`"));

    // 4. Forgot `net: net2` in struct update (`Self { ..self, has: ... }`)
    let forgot_update = TOKEN_RING.replace(
        "Delivered => Self { ..self, has: self.has.update(n, false), net: net2 },",
        "Delivered => Self { ..self, has: self.has.update(n, false) },",
    );
    assert!(err(&forgot_update, Some("good_only")).contains("use of moved value `self.net`"));

    // 5. Chained move works cleanly (`self.net -> n1 -> n2 -> State.net`)
    let chained = TOKEN_RING.replace(
        "let (net2, res) = self.net.send((n + 1) % N);",
        "let (net1, _) = self.net.send((n + 1) % N);\n        let (net2, res) = net1.send((n + 1) % N);",
    );
    let prog = spock_types::load("chained.spock", &chained, Some("good_only")).expect("chained ok");
    assert_eq!(prog.validate(), Ok(()));

    // 6. Calling `Net::init()` inside an action reachable from `next`
    let ctor_in_next = TOKEN_RING.replace(
        "let (net2, res) = self.net.send((n + 1) % N);",
        "let (net1, res) = self.net.send((n + 1) % N);\n        let net2 = Net::init();",
    );
    let msg = err(&ctor_in_next, Some("good_only"));
    assert!(msg.contains("dropped") || msg.contains("only allowed during `init`"), "{msg}");

    // 6b. Even if old net is consumed into a dead state via another action? Pure Net::init() in
    // `next` when `State` wasn't a carrier in `next`? Actually let's test direct `Net::init()`
    // replacing a field in an action that takes no carrier param!
    let ctor_in_next_clean = "
        trait Net { action init() -> Self; action drop_it(self) -> Bool; }
        struct G { x: 0..=1 }
        impl Net for G {
            action init() -> Self { G { x: 0 } }
            action drop_it(self) -> Bool { true }
        }
        struct State { net: any Net }
        impl State {
            action init() -> State { let net = Net::init(); State { net } }
            action next(self) -> State {
                let _ = self.net.drop_it();
                let fresh = Net::init();
                State { net: fresh }
            }
        }
        model m { init = State::init; next = State::next; }
    ";
    assert!(err(ctor_in_next_clean, Some("m")).contains("only allowed during `init`"));

    // 7. Moving out of `&self` borrowed receiver is rejected
    let move_from_borrow = "
        trait Net {
            action init() -> Self;
            action send(self) -> (Self, Bool);
        }
        struct G { x: 0..=1 }
        impl Net for G {
            action init() -> Self { G { x: 0 } }
            action send(self) -> (Self, Bool) { (self, true) }
        }
        struct State { net: any Net }
        impl State {
            action init() -> State { let net = Net::init(); State { net } }
            action peek(&self) -> (any Net, Bool) { self.net.send() }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; }
    ";
    assert!(err(move_from_borrow, Some("m")).contains("borrowed via `&self`"));
}

#[test]
fn trait_conformance_errors_are_clear() {
    let missing = "
        trait Net {
            action init() -> Self;
            fn pending(&self) -> Int;
        }
        struct G { x: 0..=1 }
        impl Net for G { action init() -> Self { G { x: 0 } } }
        struct State { net: any Net }
        impl State {
            action init() -> State { let net = Net::init(); State { net } }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; }
    ";
    assert!(err(missing, Some("m")).contains("is missing `pending`"));

    let wrong_self = "
        trait Net {
            action init() -> Self;
            fn pending(&self) -> Int;
        }
        struct G { x: 0..=1 }
        impl Net for G {
            action init() -> Self { G { x: 0 } }
            fn pending(self) -> Int { 0 }
        }
        struct State { net: any Net }
        impl State {
            action init() -> State { let net = Net::init(); State { net } }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; }
    ";
    assert!(err(wrong_self, Some("m")).contains("expects `&self`, found `self`"));

    let no_impls = "
        trait Net { action init() -> Self; }
        struct State { net: any Net }
        impl State {
            action init() -> State { let net = Net::init(); State { net } }
            action next(self) -> State { self }
        }
        model m { init = State::init; next = State::next; }
    ";
    assert!(err(no_impls, Some("m")).contains("has no implementations in scope"));
}

#[test]
fn commit_rule_forbids_require_after_consuming_trait_action() {
    let bad = TOKEN_RING.replace(
        "match res {\n            Delivered => Self { ..self, has: self.has.update(n, false), net: net2 },\n            Lost => Self { ..self, net: net2 },\n        }",
        "require res == Sent::Delivered;\n        Self { ..self, has: self.has.update(n, false), net: net2 }",
    );
    let msg = err(&bad, Some("good_only"));
    assert!(msg.contains("cannot guard with `require` after consuming trait action"), "got: {msg}");
}

#[test]
fn cross_module_traits_expand_and_pin_cleanly() {
    use std::collections::HashMap;
    struct MemFiles(HashMap<&'static str, &'static str>);
    impl spock_types::Files for MemFiles {
        fn read(&self, path: &str) -> Result<String, String> {
            self.0.get(path).map(|s| (*s).to_owned()).ok_or_else(|| "missing".into())
        }
        fn identity(
            &self,
            path: &str,
        ) -> Result<spock_types::FileIdentity, spock_types::FileIdentityError> {
            Ok(spock_types::FileIdentity::lexical(path))
        }
    }

    let db_mod = "
        type Key = 0..2;
        type Ack = | Ok | Failed;
        trait Db {
            action init() -> Self;
            action put(self, k: Key) -> (Self, Ack);
            fn has(&self, k: Key) -> Bool;
        }
        struct Mem { keys: Set<Key> }
        impl Db for Mem {
            action init() -> Self { Mem { keys: {} } }
            action put(self, k: Key) -> (Self, Ack) { (Self { keys: self.keys | {k} }, Ack::Ok) }
            fn has(&self, k: Key) -> Bool { k in self.keys }
        }
        struct Flaky { inner: Mem }
        impl Db for Flaky {
            action init() -> Self { let inner = Mem::init(); Flaky { inner } }
            action put(self, k: Key) -> (Self, Ack) {
                any {
                    { let (inner, ack) = self.inner.put(k); (Self { inner }, ack) },
                    (self, Ack::Failed),
                }
            }
            fn has(&self, k: Key) -> Bool { self.inner.has(k) }
        }
    ";

    let app_src = "
        use db;
        struct App { db: any db::Db }
        impl App {
            action init() -> App { let d = db::Db::init(); App { db: d } }
            action write(self, k: db::Key) -> App {
                let (d, _) = self.db.put(k);
                App { db: d }
            }
            action next(self) -> App { any k: db::Key { self.write(k) } }
        }
        model app { init = App::init; next = App::next; }
        model pinned { ..app; type db::Db = db::Mem; }
    ";

    let files = MemFiles(HashMap::from([("mem/db.spock", db_mod)]));
    let root = spock_types::SourceRoot::infer("mem/app.spock");
    let entry =
        spock_types::Entry { path: "mem/app.spock", source: app_src, root: &root, files: &files };
    let parsed = spock_syntax::parse(app_src).expect("parses");

    let expanded = spock_types::models_in_entry(&parsed, entry);
    assert_eq!(expanded, vec!["app[db::Db=db::Mem]", "app[db::Db=db::Flaky]", "pinned"]);

    for m in &expanded {
        let loaded = spock_types::load_entry(entry, Some(m), spock_types::Constants::Bound)
            .unwrap_or_else(|e| panic!("failed to lower {m}: {e:?}"));
        assert_eq!(loaded.program.validate(), Ok(()));
    }
}

#[test]
fn commit_rule_closes_interprocedural_one_of_and_partial_trait_loopholes() {
    let base = r#"
type Task = 0..=1;
type Ack = | Ok | Failed

trait Db {
    action init() -> Self;
    action put(self, t: Task) -> (Self, Ack);
    action take_any(self) -> (Self, Task);
}

struct Mem { done: Set<Task> }

impl Db for Mem {
    action init() -> Self { Mem { done: {} } }
    action put(self, t: Task) -> (Self, Ack) {
        any {
            (Mem { done: self.done | {t} }, Ack::Ok),
            (self, Ack::Failed),
        }
    }
    action take_any(self) -> (Self, Task) {
        let t = one_of(self.done);
        (Mem { done: self.done - {t} }, t)
    }
}

struct App { db: any Db, seen: Set<Task> }
"#;

    // 1. Direct `require` after consuming trait op -> rejected.
    let direct = format!(
        "{base}
impl App {{
    action init() -> App {{ let db = Db::init(); App {{ db, seen: {{}} }} }}
    action next(self) -> App {{
        let (db, ack) = self.db.put(0);
        require ack == Ack::Ok;
        App {{ db, seen: self.seen | {{0}} }}
    }}
}}
model m {{ init = App::init; next = App::next; }}"
    );
    let e = err(&direct, None);
    assert!(e.contains("cannot guard with `require`"), "{e}");

    // 2. `one_of(dynamic_set)` after consuming trait op -> rejected (empty set would drop failure).
    let one_of_bypass = format!(
        "{base}
impl App {{
    action init() -> App {{ let db = Db::init(); App {{ db, seen: {{}} }} }}
    action next(self) -> App {{
        let (db, ack) = self.db.put(0);
        let x = one_of(if ack == Ack::Ok {{ {{0}} }} else {{ {{}} }});
        App {{ db, seen: self.seen | {{x}} }}
    }}
}}
model m {{ init = App::init; next = App::next; }}"
    );
    let e = err(&one_of_bypass, None);
    assert!(e.contains("cannot choose from a set (`one_of`)"), "{e}");

    // 3. Helper performs effect, caller `require`s afterwards -> rejected.
    let helper_commits = format!(
        "{base}
impl App {{
    action init() -> App {{ let db = Db::init(); App {{ db, seen: {{}} }} }}
    action do_put(self, t: Task) -> (App, Ack) {{
        let (db, ack) = self.db.put(t);
        (App {{ ..self, db }}, ack)
    }}
    action next(self) -> App {{
        let (app, ack) = self.do_put(0);
        require ack == Ack::Ok;
        app
    }}
}}
model m {{ init = App::init; next = App::next; }}"
    );
    let e = err(&helper_commits, None);
    assert!(e.contains("cannot guard with `require`"), "{e}");

    // 4. Caller performs effect, then calls helper containing `require` -> rejected.
    let helper_guards = format!(
        "{base}
action guard_ok(ack: Ack) -> Bool {{
    require ack == Ack::Ok;
    true
}}
impl App {{
    action init() -> App {{ let db = Db::init(); App {{ db, seen: {{}} }} }}
    action next(self) -> App {{
        let (db, ack) = self.db.put(0);
        let _ = guard_ok(ack);
        App {{ db, seen: self.seen | {{0}} }}
    }}
}}
model m {{ init = App::init; next = App::next; }}"
    );
    let e = err(&helper_guards, None);
    assert!(e.contains("may fail"), "{e}");

    // 5. Partial second trait op (`take_any`, uses `one_of(set)`) after `put` -> rejected.
    let partial_second = format!(
        "{base}
impl App {{
    action init() -> App {{ let db = Db::init(); App {{ db, seen: {{}} }} }}
    action next(self) -> App {{
        let (db, _) = self.db.put(0);
        let (db2, t) = db.take_any();
        App {{ db: db2, seen: self.seen | {{t}} }}
    }}
}}
model m {{ init = App::init; next = App::next; }}"
    );
    let e = err(&partial_second, None);
    assert!(e.contains("may fail"), "{e}");

    // 6. Total second trait op (`put` followed by `put`) + explicit `match` -> ALLOWED!
    let total_second = format!(
        "{base}
impl App {{
    action init() -> App {{ let db = Db::init(); App {{ db, seen: {{}} }} }}
    action next(self) -> App {{
        require !(0 in self.seen);
        let (db, ack) = self.db.put(0);
        let (db2, _) = db.put(1);
        match ack {{
            Ack::Ok => App {{ db: db2, seen: self.seen | {{0}} }},
            Ack::Failed => App {{ ..self, db: db2 }},
        }}
    }}
}}
model m {{ init = App::init; next = App::next; }}"
    );
    let file = spock_syntax::parse(&total_second).expect("parses");
    let prog = spock_types::lower(&file, "test.spock", None).expect("total second op allowed");
    prog.validate().expect("validates with trait metadata");
    assert_eq!(prog.traits.len(), 1);
    assert_eq!(prog.traits[0].name, "Db");
    assert_eq!(prog.opaque_fields, vec![(0, 0)]);
    // `put` is total, `take_any` uses `one_of(self.rows)` so it is NOT total.
    let put_id = prog.actions.iter().position(|a| a.name.ends_with("::put")).unwrap() as u32;
    let take_id = prog.actions.iter().position(|a| a.name.ends_with("::take_any")).unwrap() as u32;
    assert!(prog.is_total_action(spock_ir::ActionId(put_id)));
    assert!(!prog.is_total_action(spock_ir::ActionId(take_id)));
}

#[test]
fn spec_fn_isolation_propagates_through_constants_holding_closures_and_fn_refs() {
    // `spec fn` usage stored in a constant (directly, via closure,
    // chained constant, container constant, or helper function) must be rejected inside actions,
    // while clean constants and invariant uses of `spec fn` constants stay allowed.
    let base = r#"
        struct State { x: 0..=1 }
        spec fn secret(s: State) -> 0..=1 { s.x }
        fn normal(s: State) -> 0..=1 { s.x }
        const F: fn(State) -> 0..=1 = secret;
        const F_CL: fn(State) -> 0..=1 = fn(s: State) { secret(s) };
        const F2: fn(State) -> 0..=1 = F;
        const FS: Seq<fn(State) -> 0..=1> = [secret];
        const CLEAN: fn(State) -> 0..=1 = normal;
        fn call_f(s: State) -> 0..=1 { F(s) }
    "#;

    for (label, body) in [
        ("direct fn-ref const", "Self { x: F(self) }"),
        ("closure const", "Self { x: F_CL(self) }"),
        ("chained const", "Self { x: F2(self) }"),
        ("seq const", "Self { x: FS[0](self) }"),
        ("helper calling const", "Self { x: call_f(self) }"),
    ] {
        let src = format!(
            "{base}
             impl State {{
                 action init() -> State {{ State {{ x: 0 }} }}
                 action next(self) -> State {{ {body} }}
             }}
             model m {{ init = State::init; next = State::next; }}"
        );
        let e = err(&src, None);
        assert!(e.contains("spec fn"), "{label}: {e}");
    }

    let ok_src = format!(
        "{base}
         impl State {{
             action init() -> State {{ State {{ x: 0 }} }}
             action next(self) -> State {{ Self {{ x: CLEAN(self) }} }}
             fn inv(self) -> Bool {{ F(self) == self.x }}
         }}
         model m {{ init = State::init; next = State::next; invariants = [State::inv]; }}"
    );
    let file = spock_syntax::parse(&ok_src).expect("parses");
    let prog = spock_types::lower(&file, "test.spock", None).expect("clean const allowed");
    prog.validate().expect("validates");

    // Single capture-free closure whose top-level body is a user `match` collapses `__apply_*`
    // without an outer constructor `Match`; `spec fn` isolation must still catch it.
    let collapsed_spec = r#"
        struct State { x: Bool }
        spec fn secret(s: State) -> Bool { s.x }
        const F: fn(State) -> Bool = fn(s: State) {
            match s.x { true => secret(s), false => secret(s) }
        };
        impl State {
            action init() -> State { State { x: false } }
            action next(self) -> State { Self { x: F(self) } }
        }
        model m { init = State::init; next = State::next; }
    "#;
    let e = err(collapsed_spec, None);
    assert!(e.contains("spec fn"), "collapsed match spec closure: {e}");
}

#[test]
fn any_trait_closes_let_block_container_alias_pattern_and_call_bypasses() {
    let base = r#"
        trait Boxed {
            action init() -> Self;
            fn val(&self) -> 0..=3;
            action bump(self) -> (Self, Bool);
        }
        struct Secret { hidden: 0..=3 }
        impl Boxed for Secret {
            action init() -> Self { Secret { hidden: 0 } }
            fn val(&self) -> 0..=3 { self.hidden }
            action bump(self) -> (Self, Bool) {
                (Secret { hidden: (self.hidden + 1) % 4 }, true)
            }
        }
        type Wrap = | W(Secret) | WNamed { x: Secret };
        fn leak(s: Secret) -> 0..=3 { s.hidden }
        fn id<T>(x: T) -> T { x }
        fn peek_box(b: any Boxed) -> 0..=3 { b.val() }
        struct State { b: any Boxed, out: 0..=3 }
    "#;

    let wrap_next = |next_body: &str| {
        format!(
            "{base}
             impl State {{
                 action init() -> State {{ let b = Boxed::init(); State {{ b, out: 0 }} }}
                 action next(self) -> State {{ {next_body} }}
             }}
             model m {{ init = State::init; next = State::next; }}"
        )
    };

    // 1. Let-block opacity, linearity, commit-rule, and struct-update bypasses.
    let e = err(&wrap_next("let _ = ({ let _ = 0; self.b }).hidden; self"), None);
    assert!(e.contains("is opaque"), "let-block field read: {e}");

    let e = err(
        &wrap_next(
            "let (b1, _) = ({ let _ = 0; self.b }).bump();
             let (b2, _) = ({ let _ = 0; self.b }).bump();
             let _ = b1;
             State { b: b2, out: 0 }",
        ),
        None,
    );
    assert!(e.contains("use of moved value"), "let-block double move: {e}");

    let e = err(
        &wrap_next(
            "let (b1, ok) = ({ let _ = 0; self.b }).bump();
             require ok;
             State { b: b1, out: 0 }",
        ),
        None,
    );
    assert!(e.contains("cannot guard with `require`"), "let-block commit rule: {e}");

    let e = err(
        &wrap_next(
            "let (b1, _) = ({ let _ = 0; self }).b.bump();
             let (b2, _) = ({ let _ = 0; self }).b.bump();
             let _ = b1;
             State { b: b2, out: 0 }",
        ),
        None,
    );
    assert!(e.contains("use of moved value"), "let-block carrier double move: {e}");

    let e = err(&wrap_next("let _ = Secret { ..self.b, hidden: 1 }; self"), None);
    assert!(e.contains("is opaque"), "struct update on opaque base: {e}");

    // 2. Expression-level containers, variant payloads, map probes, closures, and HOFs.
    for (label, body, needle) in [
        ("Some(self.b)", "let _ = Some(self.b); self", "cannot appear inside"),
        ("positional variant", "let _ = W(self.b); self", "cannot appear inside"),
        ("named variant", "let _ = WNamed { x: self.b }; self", "cannot appear inside"),
        ("set literal", "let _ = {self.b}; self", "cannot appear inside"),
        ("seq literal", "let _ = [self.b]; self", "cannot appear inside"),
        ("map value", "let _ = {0 -> self.b}; self", "cannot appear inside"),
        ("map key", "let _ = {self.b -> 0}; self", "cannot appear inside"),
        ("set comprehension", "let _ = {self.b for x in {0}}; self", "cannot appear inside"),
        ("map comprehension", "let _ = {x -> self.b for x in {0}}; self", "cannot appear inside"),
        ("typed seq push", "let _ = [Secret { hidden: 0 }].push(self.b); self", "cannot appear inside"),
        ("seq update", "let _ = [Secret { hidden: 0 }].update(0, self.b); self", "cannot appear inside"),
        ("map update", "let _ = {0 -> Secret { hidden: 0 }}.update(1, self.b); self", "cannot appear inside"),
        ("set membership oracle", "let _ = self.b in {Secret { hidden: 0 }}; self", "cannot be compared"),
        ("map index oracle", "let _ = {Secret { hidden: 0 } -> 1}[self.b]; self", "cannot appear inside"),
        ("map contains_key oracle", "let _ = {Secret { hidden: 0 } -> 1}.contains_key(self.b); self", "cannot appear inside"),
        ("seq fold", "let _ = [1].fold(self.b, fn(acc, _) { acc }); self", "cannot appear inside"),
        ("relation reachable", "let r: Set<(Secret, Secret)> = {}; let _ = r.reachable(self.b); self", "cannot appear inside"),
        ("option map", "let _ = Some(0).map(fn(_) { self.b }); self", "cannot appear inside"),
        ("closure capture read", "let b = self.b; let f = fn() { b.hidden }; let _ = f(); State { b, out: 0 }", "is opaque"),
        ("closure return", "let f = fn() { self.b }; let _ = f(); self", "cannot appear inside"),
    ] {
        let e = err(&wrap_next(body), None);
        assert!(e.contains(needle), "{label}: {e}");
    }

    // 3. Pattern destructuring, mixed branches, and call boundaries.
    for (label, body, needle) in [
        ("let struct destructure opaque", "let Secret { hidden } = self.b; State { ..self, out: hidden }", "cannot be destructured"),
        ("let struct destructure carrier", "let State { b, .. } = self; let h = b.hidden; State { b, out: h }", "is opaque"),
        ("match destructure opaque", "let h = match self.b { Secret { hidden } => hidden }; State { ..self, out: h }", "cannot be destructured"),
        ("match destructure carrier", "let h = match self { State { b, .. } => b.hidden }; State { ..self, out: h }", "is opaque"),
        ("if mixed opaque/concrete", "let _ = if true { self.b } else { Secret { hidden: 0 } }; self", "disagree on `any Trait` opacity"),
        ("if mixed concrete/opaque", "let _ = if true { Secret { hidden: 0 } } else { self.b }; self", "disagree on `any Trait` opacity"),
        ("call concrete fn", "let h = leak(self.b); State { ..self, out: h }", "found opaque"),
        ("call generic id", "let h = id(self.b).hidden; State { ..self, out: h }", "found opaque"),
        ("call generic id explicit", "let h = id::<Secret>(self.b).hidden; State { ..self, out: h }", "found opaque"),
    ] {
        let e = err(&wrap_next(body), None);
        assert!(e.contains(needle), "{label}: {e}");
    }

    // 4. Function return opacity checks (unwrap / forge).
    let unwrap_fn = format!(
        "{base}
         fn unwrap(b: any Boxed) -> Secret {{ b }}
         impl State {{
             action init() -> State {{ let b = Boxed::init(); State {{ b, out: 0 }} }}
             action next(self) -> State {{ self }}
         }}
         model m {{ init = State::init; next = State::next; }}"
    );
    let e = err(&unwrap_fn, None);
    assert!(e.contains("found opaque"), "unwrap fn: {e}");

    let forge_fn = format!(
        "{base}
         fn forge() -> any Boxed {{ Secret {{ hidden: 0 }} }}
         impl State {{
             action init() -> State {{ let b = Boxed::init(); State {{ b, out: 0 }} }}
             action next(self) -> State {{ self }}
         }}
         model m {{ init = State::init; next = State::next; }}"
    );
    let e = err(&forge_fn, None);
    assert!(e.contains("found concrete"), "forge fn: {e}");

    let empty_push_fn = format!(
        "{base}
         fn push_empty(s: State) -> Seq<Secret> {{ [].push(s.b) }}
         impl State {{
             action init() -> State {{ let b = Boxed::init(); State {{ b, out: 0 }} }}
             action next(self) -> State {{ self }}
         }}
         model m {{ init = State::init; next = State::next; }}"
    );
    let e = err(&empty_push_fn, None);
    assert!(e.contains("cannot appear inside"), "empty seq push in fn: {e}");

    // 5. Type alias `type BoxAlias = any Boxed;` rejected in containers and enforced in struct fields.
    let alias_base = r#"
        trait Boxed {
            action init() -> Self;
            fn val(&self) -> 0..=3;
            action bump(self) -> (Self, Bool);
        }
        struct Secret { hidden: 0..=3 }
        impl Boxed for Secret {
            action init() -> Self { Secret { hidden: 0 } }
            fn val(&self) -> 0..=3 { self.hidden }
            action bump(self) -> (Self, Bool) {
                (Secret { hidden: (self.hidden + 1) % 4 }, true)
            }
        }
        type BoxAlias = any Boxed;
        type GenericWrap<T> = | GW(T);
    "#;
    for (label, field_ty) in [
        ("Set<BoxAlias>", "Set<BoxAlias>"),
        ("Option<BoxAlias>", "Option<BoxAlias>"),
        ("(BoxAlias, Int)", "(BoxAlias, Int)"),
        ("GenericWrap<BoxAlias>", "GenericWrap<BoxAlias>"),
    ] {
        let src = format!(
            "{alias_base}
             struct Bad {{ f: {field_ty} }}
             impl Bad {{
                 action init() -> Bad {{ Bad {{ f: {{}} }} }}
                 action next(self) -> Bad {{ self }}
             }}
             model m {{ init = Bad::init; next = Bad::next; }}"
        );
        let e = err(&src, None);
        assert!(e.contains("cannot appear inside"), "{label}: {e}");
    }

    let alias_opaque_read = format!(
        "{alias_base}
         struct State {{ b: BoxAlias, out: 0..=3 }}
         impl State {{
             action init() -> State {{ let b = Boxed::init(); State {{ b, out: 0 }} }}
             action next(self) -> State {{ let h = self.b.hidden; State {{ ..self, out: h }} }}
         }}
         model m {{ init = State::init; next = State::next; }}"
    );
    let e = err(&alias_opaque_read, None);
    assert!(e.contains("is opaque"), "alias field read: {e}");

    let alias_double_move = format!(
        "{alias_base}
         struct State {{ b: BoxAlias, out: 0..=3 }}
         impl State {{
             action init() -> State {{ let b = Boxed::init(); State {{ b, out: 0 }} }}
             action next(self) -> State {{
                 let (b1, _) = self.b.bump();
                 let (b2, _) = self.b.bump();
                 let _ = b1;
                 State {{ b: b2, out: 0 }}
             }}
         }}
         model m {{ init = State::init; next = State::next; }}"
    );
    let e = err(&alias_double_move, None);
    assert!(e.contains("use of moved value"), "alias double move: {e}");

    // 6. Controls: valid `BoxAlias` usage + valid `peek_box(self.b)` helper pass cleanly.
    let alias_ok = format!(
        "{alias_base}
         fn peek_alias(b: BoxAlias) -> 0..=3 {{ b.val() }}
         struct State {{ b: BoxAlias, out: 0..=3 }}
         impl State {{
             action init() -> State {{ let b = Boxed::init(); State {{ b, out: 0 }} }}
             action next(self) -> State {{
                 let v = peek_alias(self.b);
                 let (b, _) = self.b.bump();
                 State {{ b, out: v }}
             }}
         }}
         model m {{ init = State::init; next = State::next; }}"
    );
    let file = spock_syntax::parse(&alias_ok).expect("parses");
    let prog = spock_types::lower(&file, "test.spock", None).expect("valid BoxAlias allowed");
    prog.validate().expect("validates");

    let helper_ok = wrap_next("let v = peek_box(self.b); let (b, _) = self.b.bump(); State { b, out: v }");
    let file = spock_syntax::parse(&helper_ok).expect("parses");
    let prog = spock_types::lower(&file, "test.spock", None).expect("valid peek_box allowed");
    prog.validate().expect("validates");

    // Per-arm linear move in `match`: arm 1 moves `b` from `self`, arm 2 keeps `self` whole.
    let match_per_arm_ok = wrap_next(
        "match self {
             State { b, out: 0 } => State { b, out: 1 },
             State { out: _, .. } => self,
         }",
    );
    let file = spock_syntax::parse(&match_per_arm_ok).expect("parses");
    let prog = spock_types::lower(&file, "test.spock", None).expect("per-arm linear match allowed");
    prog.validate().expect("validates");

    // Using both the destructured `b` AND `self.b` in the same arm is still rejected.
    let match_double_move = wrap_next(
        "match self {
             State { b, out: 0 } => {
                 let (b1, _) = b.bump();
                 let (b2, _) = self.b.bump();
                 let _ = b1;
                 State { b: b2, out: 1 }
             },
             State { out: _, .. } => self,
         }",
    );
    let e = err(&match_double_move, None);
    assert!(e.contains("use of moved value"), "match arm double move: {e}");
}
