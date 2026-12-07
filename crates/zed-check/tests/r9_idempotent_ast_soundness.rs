#![forbid(unsafe_code)]
//! Non-vacuous soundness regression tests for unit-level `idempotentWrite` AST inference:
//! - Receiver variable names never establish static port disjointness.
//! - External-read arguments mark writes non-deterministic (`NonDeterministicArguments`).
//! - Calls and UFCS method sets classify strictly by resolved verified `DefId`s, never by name.
//! - Indexed family definitions (`a[i in 0..<n] = ...`) treat writes as loop-enclosed.
//! - Two-phase verification rejects bodied `@idempotent` declarations whose bodies are non-idempotent.

use zed_check::{IdempotencyReason, check_module_source};
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_span::FileId;

fn find_def(resolved: &zed_resolve::ResolvedUnit, interner: &Interner, name: &str) -> DefId {
    let found = resolved
        .defs
        .iter_enumerated()
        .find(|(_, d)| interner.resolve(d.name) == Some(name))
        .map(|(id, _)| id);
    assert!(found.is_some(), "missing definition `{name}`");
    found.unwrap_or(DefId(0))
}

#[test]
fn receiver_name_aliasing_and_external_read_arguments_fail_closed() {
    let src = r#"
@foreign(writesExternal: true, idempotentWrite: true)
kv_put(k: int, v: int) -> int;

alias_ufcs(a: int, b: int) -> int = {
    _ = a.kv_put(1);
    b.kv_put(2)
};

mixed_style(k: int) -> int = {
    _ = kv_put(k, 1);
    k.kv_put(2)
};

read_env_only(k: int) -> int = env[k];

stamp(k: int) -> int = kv_put(k, env[k]);

method_stamp(k: int) -> int = env[k].kv_put(1);
"#;

    let mut interner = Interner::new();
    let (_parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);

    for name in ["alias_ufcs", "mixed_style"] {
        let def = find_def(&resolved, &interner, name);
        assert!(
            typed.def_writes_external(def),
            "`{name}` must record writesExternal"
        );
        assert!(
            !typed.def_idempotent_write(def),
            "`{name}` must fail closed; got {:?}",
            typed.def_idempotency_summary(def)
        );
        assert!(
            matches!(
                typed.def_idempotency_summary(def).reason,
                IdempotencyReason::OverlappingWriteOrderConflict { .. }
            ),
            "expected OverlappingWriteOrderConflict for `{name}`, got {:?}",
            typed.def_idempotency_summary(def)
        );
    }

    // Non-vacuity precondition: `env[k]` reads external state in an order-independent way.
    let env_def = find_def(&resolved, &interner, "read_env_only");
    assert!(typed.def_reads_external(env_def));
    assert!(!typed.def_reads_order_dependent_external(env_def));

    for name in ["stamp", "method_stamp"] {
        let def = find_def(&resolved, &interner, name);
        assert!(typed.def_writes_external(def));
        assert!(!typed.def_idempotent_write(def));
        assert_eq!(
            typed.def_idempotency_summary(def).reason,
            IdempotencyReason::NonDeterministicArguments {
                op_name: "kv_put".to_owned(),
            },
            "expected NonDeterministicArguments for `{name}`"
        );
    }
}

#[test]
fn resolved_def_classification_blocks_name_spoofing_and_cross_type_method_leaks() {
    let src = r#"
@foreign(writesExternal: true)
release(s: int) -> int;

@foreign(writesExternal: true)
patch(u: int, b: int) -> int;

@foreign(writesExternal: true)
close(h: int) -> int;

@foreign(writesExternal: true)
send(t: int, b: int) -> int;

@foreign(writesExternal: true, idempotentWrite: true)
kv_put(k: int, v: int) -> int;

struct MyCache {
    id: int,
}

@idempotent
MyCache.send(b: int) -> int = kv_put(this.id, b);

sem_rel(s: int) -> int = release(s);

http_patch(u: int, b: int) -> int = patch(u, b);

m_rel(s: int) -> int = s.release();

raw_close2(a: int, b: int) -> int = {
    _ = close(a);
    close(b)
};

tcp_send(t: int, b: int) -> int = t.send(b);
"#;

    let mut interner = Interner::new();
    let (_parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);

    for (fn_name, expected_op) in [
        ("sem_rel", "release"),
        ("http_patch", "patch"),
        ("m_rel", "release"),
        ("raw_close2", "close"),
        ("tcp_send", "send"),
    ] {
        let def = find_def(&resolved, &interner, fn_name);
        assert!(
            typed.def_writes_external(def),
            "`{fn_name}` must record writesExternal"
        );
        assert!(
            !typed.def_idempotent_write(def),
            "`{fn_name}` must fail closed; got {:?}",
            typed.def_idempotency_summary(def)
        );
        assert_eq!(
            typed.def_idempotency_summary(def).reason,
            IdempotencyReason::NonIdempotentWriteCall {
                op_name: expected_op.to_owned(),
            },
            "unexpected rejection reason for `{fn_name}`"
        );
    }
}

#[test]
fn indexed_family_writes_are_treated_as_loop_writes() {
    let src = r#"
@foreign(writesExternal: true, idempotentWrite: true)
kv_put(k: int, v: int) -> int;

fam(k: int, n: int) -> int = {
    a[i in 0..<n] = kv_put(k, i);
    0
};

local_fam(k: int, n: int) -> int = {
    local b[i in 0..<n] = kv_put(k, i);
    0
};

fam_with_boundary(k: int, n: int) -> int = {
    c[i in 1..<n] = kv_put(k, i) with {
        c[0] = 0;
    };
    0
};
"#;
    let mut interner = Interner::new();
    let (_parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    for name in ["fam", "local_fam", "fam_with_boundary"] {
        let def = find_def(&resolved, &interner, name);
        assert!(typed.def_writes_external(def), "`{name}` writes external");
        assert!(
            !typed.def_idempotent_write(def),
            "`{name}` must treat indexed-family writes as loop-enclosed"
        );
        assert_eq!(
            typed.def_idempotency_summary(def).reason,
            IdempotencyReason::NonIdempotentWriteCall {
                op_name: "kv_put".to_owned(),
            }
        );
    }
}

#[test]
fn unverified_idempotent_bodies_fail_closed_while_verified_bodies_pass() {
    let src = r#"
@foreign(writesExternal: true, idempotentWrite: true)
kv_put(k: int, v: int) -> int;

@foreign(writesExternal: true)
log_append(x: int) -> int;

@idempotent
pay(id: int, amt: int) -> int = log_append(id + amt);

call_lying_pay(id: int, amt: int) -> int = pay(id, amt);

@idempotent
verified_wrap(k: int, v: int) -> int = kv_put(k, v);

call_verified_wrap(k: int, v: int) -> int = verified_wrap(k, v);

@idempotent
pure_annot(x: int) -> int = x + 1;
"#;
    let mut interner = Interner::new();
    let (_parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);

    let pay_def = find_def(&resolved, &interner, "pay");
    assert!(typed.def_writes_external(pay_def));
    assert!(!typed.def_idempotent_write(pay_def));
    assert_eq!(
        typed.def_idempotency_summary(pay_def).reason,
        IdempotencyReason::NonIdempotentWriteCall {
            op_name: "log_append".to_owned(),
        }
    );

    let call_pay_def = find_def(&resolved, &interner, "call_lying_pay");
    assert!(typed.def_writes_external(call_pay_def));
    assert!(!typed.def_idempotent_write(call_pay_def));

    let wrap_def = find_def(&resolved, &interner, "verified_wrap");
    assert!(typed.def_writes_external(wrap_def));
    assert!(typed.def_idempotent_write(wrap_def));

    let call_wrap_def = find_def(&resolved, &interner, "call_verified_wrap");
    assert!(typed.def_writes_external(call_wrap_def));
    assert!(typed.def_idempotent_write(call_wrap_def));

    let pure_def = find_def(&resolved, &interner, "pure_annot");
    assert!(!typed.def_writes_external(pure_def));
    assert!(typed.def_idempotent_write(pure_def));
}

#[test]
fn method_read_overload_stub_and_walk_edge_coverage() {
    let src = r#"
@foreign(writesExternal: true, idempotentWrite: true)
kv_put(k: int, v: int) -> int;

@foreign(writesExternal: true)
raw_stub(x: int) -> int = 0;

@foreign(readsExternal: true, writesExternal: false)
kv_read(h: int) -> int;

@foreign(writesExternal: true, idempotentWrite: true)
ov_put(k: int) -> int;

@foreign(writesExternal: true, idempotentWrite: true)
ov_put(k: int, v: int) -> int;

top_bind = kv_put(1, 2);

method_read_then_write(h: int, k: int) -> int = {
    cur = h.kv_read();
    kv_put(k, cur)
};

block_taint_and_until(k: int) -> int = {
    v = { kv_read(k) };
    loop {
        initial a, b = (v, 0);
        a' = kv_put(k, a);
        b' = b + 1;
        until b > 0;
        break;
    }
};

overloaded_ok(k: int) -> int = ov_put(k, 1);

indirect_and_nested(k: int) -> int = {
    type LocalAlias = int;
    fn_val = (x: int) -> kv_put(k, x);
    _ = fn_val(1);
    kv_put(k, 2)
};
"#;
    let mut interner = Interner::new();
    let (_parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);

    let stub = find_def(&resolved, &interner, "raw_stub");
    assert!(typed.def_writes_external(stub));
    assert!(!typed.def_idempotent_write(stub));

    let m_rmw = find_def(&resolved, &interner, "method_read_then_write");
    assert!(typed.def_writes_external(m_rmw));
    assert!(!typed.def_idempotent_write(m_rmw));
    assert!(matches!(
        typed.def_idempotency_summary(m_rmw).reason,
        IdempotencyReason::ReadModifyWriteSelfInterference { .. }
    ));

    let blk = find_def(&resolved, &interner, "block_taint_and_until");
    assert!(typed.def_writes_external(blk));
    assert!(!typed.def_idempotent_write(blk));

    let ov = find_def(&resolved, &interner, "overloaded_ok");
    assert!(typed.def_writes_external(ov));
    assert!(typed.def_idempotent_write(ov));

    let top = find_def(&resolved, &interner, "top_bind");
    assert!(typed.def_writes_external(top));
    assert!(typed.def_idempotent_write(top));
}
