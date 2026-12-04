//! Round-2 adversarial `#1077` regression tests for `R5-03/ddg-static-gen-b`
//! (`F-09`, `F-10`, `F-11`, `F-12`) covering every defect from `#1458` + `#1461`:
//! - `F-09`: non-monotone `{ x }` / `s.insert(x)` (`2a`), dual-order `BoolAnd`/`IntMin`
//!   separation (`2b`), bitwise `BitOr`/`BitAnd` order separation (`2c`), and
//!   definedness gen-var values & competing updates (`2d`).
//! - `F-10`: primed-var conflation (`3a`), dropped implicit `else` & stale overwrites
//!   (`3b`), `CondKey` `Else` pattern & `Field`/`SafeField` separation (`3c`), local
//!   mutually-recursive / unannotated SCCs (`3d`), and anonymous `@total` exprs (`3e`).
//! - `F-11`: `DistinctKeys` multi-gen / nested-region / shadowed-binder injectivity (`4a`),
//!   lexical port scoping & shadowing (`4b`), exhaustive AST walk (`4c`), and end-to-end
//!   surface `with mustConsume(...)` ZIR + Kernel lowering with real violation coordinates (`4d`).
//! - `F-12`: user atom collections vs `#exists`/`#missing` (`5a`), ranked delta `(L, U)`
//!   pruning (`5b`), mixed tail-gap splice OOB (`5c`), and `FnPatch` key subtyping +
//!   lazy `#set` evaluation (`5d`).

#![forbid(unsafe_code)]

mod t4_zir_vm;

use std::collections::BTreeMap;
use std::error::Error;

use t4_zir_vm::{V, assert_zir_kernel_parity};
use zed_check::elab::{ElabError, elaborate_module_source};
use zed_check::{
    E_PORT_CONTRACT, E_TOTAL_UNPROVED_TERMINATION, FixDomainKind, IterationOrder, TypedUnit,
    check_module_source,
};
use zed_intern::Interner;
use zed_resolve::ResolvedUnit;
use zed_span::FileId;
use zed_syntax::ParseOutput;
use zed_syntax::ast::{Expr, ExprId};
use zed_types::{TypeNode, atom_tags};
use zed_zir::{NodeId, ValueId, ZirError};

type TestRes = Result<(), Box<dyn Error>>;

fn check(src: &str) -> (Interner, ParseOutput, ResolvedUnit, TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse failed for:\n{src}\nerrors: {:?}",
        parsed.errors
    );
    (interner, parsed, resolved, typed)
}

fn check_ok(src: &str) -> (Interner, ParseOutput, ResolvedUnit, TypedUnit) {
    let (interner, parsed, resolved, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "unexpected typecheck errors for:\n{src}\ndiags: {:?}",
        typed.diags
    );
    (interner, parsed, resolved, typed)
}

fn diag_codes(typed: &TypedUnit) -> Vec<&str> {
    typed.diags.as_slice().iter().map(|d| d.code.0).collect()
}

fn loop_order_raw(src: &str) -> Option<IterationOrder> {
    let (_, parsed, _, typed) = check(src);
    let mut found = None;
    for raw in 0..parsed.arena.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        if matches!(parsed.arena.expr(eid), Some(Expr::Loop { .. })) {
            found = typed.fix_classifications().get(&eid).map(|c| c.order);
        }
    }
    found
}

fn find_def(
    r: &ResolvedUnit,
    i: &Interner,
    name: &str,
) -> Result<zed_resolve::DefId, Box<dyn Error>> {
    let sym = i.get(name).ok_or_else(|| format!("missing sym {name}"))?;
    for (def_id, info) in r.defs.iter_enumerated() {
        if info.name == sym {
            return Ok(def_id);
        }
    }
    Err(format!("missing def {name}").into())
}

fn map_ret_val_atoms(
    src: &str,
    fn_name: &str,
) -> Result<(Interner, Vec<zed_intern::SymId>), Box<dyn Error>> {
    let (i, _, r, t) = check_ok(src);
    let def = find_def(&r, &i, fn_name)?;
    let fn_ty = *t.def_types.get(def).ok_or("missing def type")?;
    let ret = match t.arena.get(fn_ty) {
        Some(TypeNode::Fn { ret, .. }) => *ret,
        other => return Err(format!("expected Fn for {fn_name}, got {other:?}").into()),
    };
    let val = match t.arena.get(ret) {
        Some(TypeNode::Morphism { val, .. }) => *val,
        other => return Err(format!("expected Morphism for {fn_name}, got {other:?}").into()),
    };
    let tags = atom_tags(&t.arena, val);
    Ok((i, tags))
}

fn loop_order(src: &str) -> Option<IterationOrder> {
    let _ = check_ok(src);
    loop_order_raw(src)
}

#[test]
fn r2_f09_2a_set_singleton_and_insert_reject_gen_vars() {
    for bad in [
        r#"f() { loop { initial x: int[0..=5] = 0; initial s: Set(int[0..=5]) = Set(); x' = max(x, 5); s' = s.union({ x }); until x' == x && s' == s; } }"#,
        r#"f() { loop { initial x: int[0..=5] = 0; initial s: Set(int[0..=5]) = Set(); x' = max(x, 5); s' = s.insert(x); until x' == x && s' == s; } }"#,
        r#"f() { loop { initial x: int[0..=5] = 0; initial s: Set((int[0..=5], int[0..=1])) = Set(); x' = max(x, 5); s' = s.union({ (x, 1) }); until x' == x && s' == s; } }"#,
        r#"f() { loop { initial x: int[0..=5] = 0; initial s: Set([int[0..=5]]) = Set(); x' = max(x, 5); s' = s.union({ [x] }); until x' == x && s' == s; } }"#,
    ] {
        assert_eq!(
            loop_order(bad),
            Some(IterationOrder::Gen),
            "non-monotone set element dependency must be Gen:\n{bad}"
        );
    }

    for ok in [
        r#"f(k: int[0..=5]) { loop { initial s: Set(int[0..=5]) = Set(); s' = s.union({ k }); until s' == s; } }"#,
        r#"f(k: int[0..=5]) { loop { initial s: Set(int[0..=5]) = Set(); s' = s.insert(k); until s' == s; } }"#,
        r#"f() { loop { initial a: Set(bool) = Set(); initial b: Set(bool) = Set(); a' = a.union({ true }); b' = b.union(a); until a' == a && b' == b; } }"#,
    ] {
        assert_eq!(
            loop_order(ok),
            Some(IterationOrder::Fix(FixDomainKind::Lattice)),
            "monotone set union/insert must be Fix(Lattice):\n{ok}"
        );
    }
}

#[test]
fn r2_f09_2b_2c_dual_order_and_bitwise_order_separation() {
    for bad in [
        r#"f() { loop { initial b = true; initial s: Set(bool) = Set(); b' = b && false; s' = if b { s.union({ true }) } else { s }; until b' == b && s' == s; } }"#,
        r#"f() { loop { initial n: int[0..=5] = 5; initial b = false; n' = min(n, 0); b' = b || (n >= 1); until n' == n && b' == b; } }"#,
        r#"f() { loop { initial n: int[0..=5] = 5; initial m: int[0..=5] = 0; n' = min(n, 0); m' = max(m, n); until n' == n && m' == m; } }"#,
        r#"bitOr(a: int[0..=15], b: int[0..=16]) -> int[0..=15] = a; f() { loop { initial x: int[0..=15] = 0; initial y: int[0..=15] = 0; x' = bitOr(x, 2); y' = bitOr(y, x + 1); until x' == x && y' == y; } }"#,
        r#"bitOr(a: int[0..=15], b: int[0..=15]) -> int[0..=15] = a; f() { loop { initial x: int[0..=15] = 0; initial b = false; x' = bitOr(x, 2); b' = b || (x >= 1); until x' == x && b' == b; } }"#,
        r#"bitOr(a: int[0..=15], b: int[0..=15]) -> int[0..=15] = a; bitAnd(a: int[0..=15], b: int[0..=15]) -> int[0..=15] = a; f() { loop { initial x: int[0..=15] = 7; initial y: int[0..=15] = 0; x' = bitAnd(x, 3); y' = bitOr(y, x); until x' == x && y' == y; } }"#,
        r#"f() { loop { initial x: int[0..=5] = 2; x' = max(x, 3); x' = min(x, 1); until x' == x; } }"#,
    ] {
        assert_eq!(
            loop_order(bad),
            Some(IterationOrder::Gen),
            "order-mismatched loop must be Gen:\n{bad}"
        );
    }

    for ok in [
        r#"f() { loop { initial b = true; initial s: Set(bool) = Set(); b' = b && false; s' = if !b { s.union({ true }) } else { s }; until b' == b && s' == s; } }"#,
        r#"f() { loop { initial n: int[0..=5] = 5; initial b = false; n' = min(n, 0); b' = b || (n <= 1); until n' == n && b' == b; } }"#,
        r#"f() { loop { initial n: int[0..=5] = 5; initial m: int[0..=5] = 5; n' = min(n, 0); m' = min(m, n); until n' == n && m' == m; } }"#,
        r#"bitOr(a: int[0..=15], b: int[0..=15]) -> int[0..=15] = a; f() { loop { initial x: int[0..=15] = 0; initial y: int[0..=15] = 0; x' = bitOr(x, 2); y' = bitOr(y, bitOr(x, 4)); until x' == x && y' == y; } }"#,
        r#"bitAnd(a: int[0..=15], b: int[0..=15]) -> int[0..=15] = a; f() { loop { initial x: int[0..=15] = 7; initial y: int[0..=15] = 7; x' = bitAnd(x, 3); y' = bitAnd(y, bitAnd(x, 1)); until x' == x && y' == y; } }"#,
        r#"f(flag: bool) { loop { initial x: int[0..=5] = 5; x' = if flag { min(x, 1) } else { x }; until x' == x; } }"#,
    ] {
        assert_eq!(
            loop_order(ok),
            Some(IterationOrder::Fix(FixDomainKind::Lattice)),
            "order-preserving dual/bitwise loop must be Fix(Lattice):\n{ok}"
        );
    }
}

#[test]
fn r2_f09_2d_definedness_rejects_gen_var_values_and_competing_writes() {
    for bad in [
        r#"f() { loop { initial x: int[0..=5] = 0; initial m: Map(int[0..=1], int[0..=5]) = Map(); x' = max(x, 5); m' = m.insertIfAbsent(0, x); until x' == x && m' == m; } }"#,
        r#"f() { loop { initial x: int[0..=5] = 0; initial m: Map(int[0..=1], int[0..=5]) = Map(); x' = max(x, 5); m'[0] <- x; until x' == x && m' == m; } }"#,
        r#"f() { loop { initial x: int[0..=5] = 0; initial m: Map(int[0..=1], int[0..=5]) = Map(); x' = max(x, 5); m' = if !m.contains(0) { m.set(0, x) } else { m }; until x' == x && m' == m; } }"#,
        r#"f() { loop { initial m: Map(int[0..=1], int[0..=5]) = Map(); m' = m.insertIfAbsent(0, 1); m' = m.insertIfAbsent(0, 2); until m' == m; } }"#,
        r#"f() { loop { initial m: Map(int[0..=1], int[0..=5]) = Map(); initial m2: Map(int[0..=1], int[0..=5]) = Map(); m2' = m2.insertIfAbsent(0, 1); m'[0] <- 2; m' = m.mergeNew(m2); until m' == m && m2' == m2; } }"#,
    ] {
        assert_eq!(
            loop_order_raw(bad),
            Some(IterationOrder::Gen),
            "non-confluent Definedness loop must be Gen:\n{bad}"
        );
    }

    for ok in [
        r#"f(v: int[0..=5]) { loop { initial m: Map(int[0..=1], int[0..=5]) = Map(); m' = m.insertIfAbsent(0, v); until m' == m; } }"#,
        r#"f(v: int[0..=5]) { loop { initial m: Map(int[0..=1], int[0..=5]) = Map(); initial m2: Map(int[0..=1], int[0..=5]) = Map(); m' = m.insertIfAbsent(0, v); m2' = m2.mergeNew(m); until m' == m && m2' == m2; } }"#,
        r#"f(v: int[0..=5]) { loop { initial m: Map(int[0..=1], int[0..=5]) = Map(); initial b = false; m' = m.insertIfAbsent(0, v); b' = b || (0 in m); until m' == m && b' == b; } }"#,
    ] {
        assert_eq!(
            loop_order_raw(ok),
            Some(IterationOrder::Fix(FixDomainKind::Definedness)),
            "confluent Definedness loop must be Fix(Definedness):\n{ok}"
        );
    }
}

#[test]
fn r2_f10_3a_3b_3c_primed_conflation_missing_else_and_condkey_distinct() {
    let hang_primed = r#"
@total hang_primed() -> int {
    r = loop {
        initial a = 1;
        initial b = 5;
        while b > 0;
        a' = a + 2;
        b' = b + (a' - a) - 1;
    };
    r.b
}
"#;
    let (_, _, _, t1) = check(hang_primed);
    assert!(
        diag_codes(&t1).contains(&E_TOTAL_UNPROVED_TERMINATION),
        "hang_primed must be rejected, got {:?}",
        t1.diags
    );

    let hang_until_diff = r#"
@total hang_until() -> int {
    r = loop {
        initial a = 1;
        a' = a + 1;
        until a' - a < 0;
    };
    r.a
}
"#;
    let (_, _, _, t2) = check(hang_until_diff);
    assert!(
        diag_codes(&t2).contains(&E_TOTAL_UNPROVED_TERMINATION),
        "until a' - a < 0 must be rejected, got {:?}",
        t2.diags
    );

    let ok_until = r#"
@total ok_until(n: int[0..]) -> int {
    r = loop {
        initial i = 0;
        i' = i + 1;
        until i' >= n;
    };
    r.i
}
"#;
    let _ = check_ok(ok_until);

    for bad in [
        r#"@total hang_no_else(n: int[0..]) -> int { r = loop { initial k = n; while k > 0; if false { k' = k - 1; }; }; r.k }"#,
        r#"@total hang_stale(n: int[0..]) -> int { r = loop { initial k = n; while k > 0; local d = k - 1; local d = k * k; k' = d; }; r.k }"#,
        r#"@total hang_overwrite(n: int[0..]) -> int { r = loop { initial k = n; while k > 0; k' = k - 1; k' = k + 1; }; r.k }"#,
        r#"@total hang_mixed_until() -> int { r = loop { initial a = 10; initial b = 0; a' = 2 * a; b' = a + b + 1; until a' - b <= 0; }; r.a }"#,
        r#"@total hang_rebound_local(n: int[0..]) -> int { r = loop { initial k = n; while k > 0; local d = k * k; k' = d; local d = k - 1; }; r.k }"#,
        r#"@total hang_multi_rebind(n: int[0..]) -> int { r = loop { initial k = n; while k > 0; local d = k - 1; d, _ = (k * k, 0); k' = d; }; r.k }"#,
        r#"@total hang_if_multi_rebind(flag: bool, n: int[0..]) -> int { r = loop { initial k = n; while k > 0; if flag { local d = k - 1; d, _ = (k * k, 0); k' = d; } else { k' = k - 1; }; }; r.k }"#,
        r#"@total hang_match_shadow(n: int[0..]) -> int { r = loop { initial k = n; while k > 0; k' = match (k + 10) { k -> k - 1 }; }; r.k }"#,
        r#"@total hang_match_shadow_bound(n: int[0..]) -> int { r = loop { initial k = 0; while k < n; k' = match (k - 1) { n -> n }; }; r.k }"#,
    ] {
        let (_, _, _, t) = check(bad);
        assert!(
            diag_codes(&t).contains(&E_TOTAL_UNPROVED_TERMINATION),
            "unsound loop variant must be rejected:\n{bad}\ngot: {:?}",
            t.diags
        );
    }

    let distinct_else_pats = r#"
probe(x: int) -> int | #a | #b = if x == 0 { #a } else { #b };
@total cond_collision_else(n: int[0..]) -> int {
    r = loop {
        initial lo = 0;
        initial hi = n;
        while lo < hi;
        local mid = (lo + hi) div 2;
        lo' = if (probe(mid) else #a -> 0 else #b -> 1) == 0 { mid + 1 } else { lo };
        hi' = if (probe(mid) else #b -> 0 else #a -> 1) == 0 { hi } else { mid };
    };
    r.lo
}
"#;
    let (_, _, _, t3) = check(distinct_else_pats);
    assert!(
        diag_codes(&t3).contains(&E_TOTAL_UNPROVED_TERMINATION),
        "distinct Else arm patterns must not collide in CondKey, got {:?}",
        t3.diags
    );

    let field_vs_safefield = r#"
@total cond_collision_field(rec: { x: int } | #none, n: int[0..]) -> int {
    r = loop {
        initial lo = 0;
        initial hi = n;
        while lo < hi;
        local mid = (lo + hi) div 2;
        lo' = if (rec?.x else #none -> 0) == 0 { mid + 1 } else { lo };
        hi' = if ({ x: mid }.x) == 0 { hi } else { mid };
    };
    r.lo
}
"#;
    let (_, _, _, t4) = check(field_vs_safefield);
    assert!(
        diag_codes(&t4).contains(&E_TOTAL_UNPROVED_TERMINATION),
        "Field vs SafeField must not collide in CondKey, got {:?}",
        t4.diags
    );
}

#[test]
fn r2_f10_3d_3e_local_sccs_unannotated_callees_and_anon_total_exprs() {
    let mutual_local = r#"
outer(n: int) -> int {
    @total a(x: int) -> int = b(x);
    @total b(x: int) -> int = a(x);
    a(n)
}
"#;
    let (_, _, _, t1) = check(mutual_local);
    assert!(
        diag_codes(&t1).contains(&E_TOTAL_UNPROVED_TERMINATION),
        "mutually recursive @total local fns must be rejected, got {:?}",
        t1.diags
    );

    let unannot_local = r#"
@total f(n: int) -> int {
    inf(x: int) -> int = inf(x + 1);
    inf(n)
}
"#;
    let (_, _, _, t2) = check(unannot_local);
    assert!(
        diag_codes(&t2).contains(&E_TOTAL_UNPROVED_TERMINATION),
        "@total calling unannotated diverging local fn must be rejected, got {:?}",
        t2.diags
    );

    let ok_local = r#"
@total ok_outer(n: int[0..]) -> int {
    countdown(k: int[0..]) -> int = if k <= 0 { 0 } else { countdown(k - 1) };
    countdown(n)
}
"#;
    let _ = check_ok(ok_local);

    let anon_bind = r#"
diverge(x: int) -> int = diverge(x + 1);
@total _ = diverge(0);
"#;
    let (_, _, _, t3) = check(anon_bind);
    assert!(
        diag_codes(&t3).contains(&E_TOTAL_UNPROVED_TERMINATION),
        "@total _ = diverge(0) must be rejected, got {:?}",
        t3.diags
    );

    let anon_expr = r#"
diverge(x: int) -> int = diverge(x + 1);
@total diverge(0);
"#;
    let (_, _, _, t4) = check(anon_expr);
    assert!(
        diag_codes(&t4).contains(&E_TOTAL_UNPROVED_TERMINATION),
        "@total diverge(0) must be rejected, got {:?}",
        t4.diags
    );

    let _ = check_ok("@total _ = 1 + 2;\n@total 42;\n");
}

#[test]
fn r2_f11_4a_4b_4c_distinct_keys_scoping_and_exhaustive_walk() {
    for bad in [
        r#"f(raw: int) -> int | #ioError { p = raw with commutes(#distinctKeys); _ = for i in 0..<4, j in 0..<4 { p[i] <- j; }; 0 }"#,
        r#"f(raw: int, xs: [int]) -> int | #ioError { p = raw with commutes(#distinctKeys); _ = for i in 0..<4 { _ = xs.map((v: int) -> p[i]); }; 0 }"#,
        r#"f(raw: int) -> int | #ioError { p = raw with commutes(#distinctKeys); _ = for i in 0..<4 { i = 0; p[i] <- 1; }; 0 }"#,
        r#"f(raw: int) -> int | #ioError { p = raw with commutes(#distinctKeys); _ = for i in 0..<4 { _ = match 0 { i -> { p[i] <- 1; 0 } }; }; 0 }"#,
        r#"f(raw: [int]) -> int | #ioError { bad_port = raw with commutes(#none); _ = for i in 0..<4 { _ = for j in bad_port { j }; }; 0 }"#,
    ] {
        let (_, _, _, t) = check(bad);
        assert!(
            diag_codes(&t).contains(&E_PORT_CONTRACT),
            "DistinctKeys / g.iter bypass must be rejected:\n{bad}\ngot: {:?}",
            t.diags
        );
    }

    let ok_2d = r#"
f(raw: int) -> int | #ioError {
    p = raw with commutes(#distinctKeys);
    _ = for i in 0..<4, j in 0..<4 {
        p[i][j] <- 1;
    };
    0
}
"#;
    let _ = check_ok(ok_2d);

    let no_leak = r#"
f1(raw: int) -> int {
    p = raw with commutes(#none);
    0
}
f2(p: [int]) -> [int] = for i in 0..<3 { p[i] else #outOfBounds -> 0 };
"#;
    let _ = check_ok(no_leak);

    let mod_preserved = r#"
raw0 = 0;
p = raw0 with commutes(#none);
f1(raw: int) -> int {
    p = raw with commutes(#all);
    _ = for i in 0..<3 { p };
    0
}
f3(p: [int]) -> [int] = for i in 0..<3 { p[i] else #outOfBounds -> 0 };
f2() -> [int] = for i in 0..<3 { p };
"#;
    let (_, _, _, t_mod) = check(mod_preserved);
    assert!(
        diag_codes(&t_mod).contains(&E_PORT_CONTRACT),
        "module-level Commutes::None port must still be caught in f2 after f1/f3, got {:?}",
        t_mod.diags
    );

    let self_shadow = r#"
f(raw: int) -> int {
    p = raw with commutes(#none);
    _ = for i in 0..<3 {
        p = p with commutes(#all);
        0
    };
    0
}
"#;
    let (_, _, _, t_self) = check(self_shadow);
    assert!(
        diag_codes(&t_self).contains(&E_PORT_CONTRACT),
        "self-shadow RHS inside `for` must still catch outer port read, got {:?}",
        t_self.diags
    );

    for bad in [
        r#"f(raw: int) -> int { bad_port = raw with commutes(#none); _ = for i in 0..<3 { _ = { a: bad_port }; 0 }; 0 }"#,
        r#"f(raw: int) -> int { bad_port = raw with commutes(#none); _ = for i in 0..<3 { _ = { bad_port: }; 0 }; 0 }"#,
        r#"f(raw: int) -> int { bad_port = raw with commutes(#none); _ = for i in 0..<3 { _ = { bad_port }; 0 }; 0 }"#,
        r#"f(raw: int) -> int { bad_port = raw with commutes(#none); _ = for i in 0..<3 { _ = { 1 -> bad_port }; 0 }; 0 }"#,
        r#"f(raw: int) -> int { bad_port = raw with commutes(#none); _ = for i in 0..<3 { _ = { a: 0 } with { a = bad_port }; 0 }; 0 }"#,
        r#"f(raw: int) -> int { bad_port = raw with commutes(#none); _ = for i in 0..<3 { _ = "${bad_port}"; 0 }; 0 }"#,
        r#"f(raw: int) -> int { bad_port = raw with commutes(#none); _ = for i in 0..<3 { _ = bad_port with bound(4); 0 }; 0 }"#,
        r#"f(raw: int) -> int { bad_port = raw with commutes(#none); _ = for i in 0..<3 { _ = match 0 { x where bad_port == 0 -> x, _ -> 0 }; 0 }; 0 }"#,
    ] {
        let (_, _, _, t) = check(bad);
        assert!(
            diag_codes(&t).contains(&E_PORT_CONTRACT),
            "exhaustive AST walk must catch port inside expr:\n{bad}\ngot: {:?}",
            t.diags
        );
    }
}

#[test]
fn r2_f11_4d_end_to_end_must_consume_zir_lowering_and_parity() -> TestRes {
    let leak_src = r#"
release_h(x: int) -> int = 0;
main() -> int {
    h = 1 with mustConsume(by: [release_h], else: "close");
    _ = h;
    0
}
"#;
    let (_, lp, lr, lt) = check(leak_src);
    assert!(
        lp.errors.is_empty() && lr.errors.is_empty() && !lt.has_errors(),
        "leak_src frontend failed: p={:?} r={:?} t={:?}",
        lp.errors,
        lr.errors,
        lt.diags
    );
    let mut i1 = Interner::new();
    let leak_res = elaborate_module_source(FileId(0), leak_src, &mut i1);
    assert!(
        matches!(
            leak_res,
            Err(ElabError::Zir(ZirError::PortStateViolation {
                node,
                value,
                reason,
                ..
            })) if (node != NodeId(0) || value != ValueId(0)) && reason.contains("unconsumed")
        ),
        "leaked mustConsume resource must fail with real violation coordinates, got {leak_res:?}"
    );

    let branch_leak_src = r#"
release_h(x: int) -> int = 0;
main(flag: bool) -> int {
    h = 1 with mustConsume(by: [release_h], else: "close");
    if flag { release_h(h) } else { 0 }
}
"#;
    let mut i1b = Interner::new();
    let branch_res = elaborate_module_source(FileId(0), branch_leak_src, &mut i1b);
    assert!(
        matches!(
            branch_res,
            Err(ElabError::Zir(ZirError::PortStateViolation { .. }))
        ),
        "branch-leaked mustConsume resource must fail, got {branch_res:?}"
    );

    let unauth_src = r#"
release_h(x: int) -> int = 0;
main() -> int {
    h = 1 with mustConsume(by: [release_h], else: "close");
    other(h)
}
other(x: int) -> int = 0;
"#;
    let mut i2 = Interner::new();
    let unauth_res = elaborate_module_source(FileId(0), unauth_src, &mut i2);
    assert!(
        matches!(
            unauth_res,
            Err(ElabError::Zir(ZirError::PortStateViolation { reason, .. }))
                if reason.contains("unauthorized")
        ),
        "unauthorized consumer must fail, got {unauth_res:?}"
    );

    let abort_src = r#"
release_h(x: int) -> int = 0;
abort_h(x: int) -> int = 0;
main() -> int {
    h = 1 with mustConsume(by: [release_h], else: "close") with onAbort(abort_h);
    abort_h(h)
}
"#;
    let mut i3 = Interner::new();
    let abort_res = elaborate_module_source(FileId(0), abort_src, &mut i3);
    assert!(
        matches!(
            abort_res,
            Err(ElabError::Zir(ZirError::PortStateViolation { reason, .. }))
                if reason.contains("onAbort")
        ),
        "calling onAbort handler directly must fail, got {abort_res:?}"
    );

    let dbl_src = r#"
release_h(x: int) -> int = 0;
main() -> int {
    h = 1 with mustConsume(by: [release_h], else: "close");
    _ = release_h(h);
    release_h(h)
}
"#;
    let mut i4 = Interner::new();
    let dbl_res = elaborate_module_source(FileId(0), dbl_src, &mut i4);
    assert!(
        matches!(
            dbl_res,
            Err(ElabError::Zir(ZirError::PortStateViolation { .. }))
        ),
        "double consumption must fail, got {dbl_res:?}"
    );

    let (v1, _) = assert_zir_kernel_parity(
        r#"
release_h(x: int) -> int = x;
main() -> int {
    h = 42 with mustConsume(by: [release_h], else: "close");
    release_h(h)
}
"#,
    )?;
    assert_eq!(v1, V::Int(42));

    let (v2, _) = assert_zir_kernel_parity(
        r#"
release_h(x: int) -> int = 7;
main() -> int {
    h = 1 with mustConsume(by: [release_h], else: "close");
    release_h(h)
}
"#,
    )?;
    assert_eq!(v2, V::Int(7));

    let (v3, _) = assert_zir_kernel_parity(
        r#"
release_h(x: int) -> int = x;
h = 9 with mustConsume(by: [release_h], else: "close");
main() -> int = release_h(h);
"#,
    )?;
    assert_eq!(v3, V::Int(9));

    let (v4, _) = assert_zir_kernel_parity(
        r#"
release_h(x: int) -> int = x;
main() -> int = release_h(11 with mustConsume(by: [release_h], else: "close"));
"#,
    )?;
    assert_eq!(v4, V::Int(11));
    Ok(())
}

#[test]
fn r2_f12_5a_5b_5c_5d_user_atoms_ranked_pruning_splice_and_lazy_fnpatch() -> TestRes {
    // 5a: User atoms `#red`, `#green`, `#blue` must NOT be treated as sticky patch failures!
    let (v_del, _) =
        assert_zir_kernel_parity(r#"main() = { 1 -> #red }.patch({ 1 -> #delete });"#)?;
    assert_eq!(v_del, V::Map(BTreeMap::new()));

    let (v_ins, i_ins) =
        assert_zir_kernel_parity(r#"main() = { 1 -> #red }.patch({ 1 -> #insert(#blue) });"#)?;
    let ex = i_ins.get("exists").ok_or("exists")?;
    let mut exp_ins = BTreeMap::new();
    exp_ins.insert(V::Int(1), V::Atom(ex, None));
    assert_eq!(v_ins, V::Map(exp_ins));

    let (v_mupd, i_mupd) = assert_zir_kernel_parity(
        r#"main() = { 1 -> #red }.patch({ 1 -> #update((c: #red | #blue) -> #blue) });"#,
    )?;
    let blue = i_mupd.get("blue").ok_or("blue")?;
    let mut exp_mupd = BTreeMap::new();
    exp_mupd.insert(V::Int(1), V::Atom(blue, None));
    assert_eq!(v_mupd, V::Map(exp_mupd));

    let (v_ap, i_ap) = assert_zir_kernel_parity(
        r#"main() = [#red, #green].patch({ 0 -> #update((c: #red | #green | #blue) -> #blue) });"#,
    )?;
    let (blue_a, green_a) = (
        i_ap.get("blue").ok_or("blue")?,
        i_ap.get("green").ok_or("green")?,
    );
    assert_eq!(
        v_ap,
        V::Array(vec![V::Atom(blue_a, None), V::Atom(green_a, None)])
    );

    let (v_as, i_as) = assert_zir_kernel_parity(
        r#"main() = [#red, #green].splice({ 0 -> #update((c: #red | #green | #blue) -> #blue) });"#,
    )?;
    let (blue_s, green_s) = (
        i_as.get("blue").ok_or("blue")?,
        i_as.get("green").ok_or("green")?,
    );
    assert_eq!(
        v_as,
        V::Array(vec![V::Atom(blue_s, None), V::Atom(green_s, None)])
    );

    let (v_fp, i_fp) = assert_zir_kernel_parity(
        r#"
color(x: int) -> #red | #blue = #red;
main() = color.patch({ 1 -> #update((c: #red | #blue) -> #blue) })(1);
"#,
    )?;
    let blue_f = i_fp.get("blue").ok_or("blue")?;
    assert_eq!(v_fp, V::Atom(blue_f, None));

    // 5b: Ranked deltas MUST retain `#exists` / `#missing` even when `(L, U)` alone would prune!
    let ranked_exists_src =
        r#"main() = Map().patch({ 1 -> { 0 -> #insert(1), 1 -> #insert(2) } });"#;
    let (ri1, tags1) = map_ret_val_atoms(ranked_exists_src, "main")?;
    let ex1 = ri1.get("exists").ok_or("exists")?;
    assert!(
        tags1.contains(&ex1),
        "ranked double `#insert` on empty Map() must retain `#exists` in static value type"
    );
    let (v_re, i_re) = assert_zir_kernel_parity(ranked_exists_src)?;
    let ex_re = i_re.get("exists").ok_or("exists")?;
    let mut exp_re = BTreeMap::new();
    exp_re.insert(V::Int(1), V::Atom(ex_re, None));
    assert_eq!(v_re, V::Map(exp_re));

    let ranked_missing_src = r#"main() = { 1 -> 10 }.patch({ 1 -> { 0 -> #delete, 1 -> #update((x: int) -> x + 1) } });"#;
    let (ri2, tags2) = map_ret_val_atoms(ranked_missing_src, "main")?;
    let ms2 = ri2.get("missing").ok_or("missing")?;
    assert!(
        tags2.contains(&ms2),
        "ranked `#delete` then `#update` on present key must retain `#missing` in static value type"
    );
    let (v_rm, i_rm) = assert_zir_kernel_parity(ranked_missing_src)?;
    let ms_rm = i_rm.get("missing").ok_or("missing")?;
    let mut exp_rm = BTreeMap::new();
    exp_rm.insert(V::Int(1), V::Atom(ms_rm, None));
    assert_eq!(v_rm, V::Map(exp_rm));

    // 5c: Mixed tail-gap splice `{ 3 -> #insert(99) | #set(88) }` on `[1, 2, 3]` must NOT fail at compile time!
    let mixed_tail_ok = r#"
run(flag: bool) = [1, 2, 3].splice(if flag { { 3 -> #insert(99) } } else { { 3 -> #set(88) } });
main() = (run(true), run(false));
"#;
    let (v_mix, i_mix) = assert_zir_kernel_parity(mixed_tail_ok)?;
    let oob = i_mix.get("outOfBounds").ok_or("outOfBounds")?;
    assert_eq!(
        v_mix,
        V::Tuple(vec![
            V::Array(vec![V::Int(1), V::Int(2), V::Int(3), V::Int(99)]),
            V::Atom(oob, None),
        ])
    );

    let (_, _, _, t_oob) = check(r#"main() = [1, 2, 3].splice({ 3 -> #set(88) });"#);
    assert!(
        t_oob.has_errors(),
        "pure #set at index n must fail statically"
    );

    // 5d: `FnPatch` rejects non-subtype key `"bad"` for `int -> int`!
    let (_, _, _, t_fn_key) = check(
        r#"
inc(x: int) -> int = x + 1;
main() = inc.patch({ "bad" -> #set(99) });
"#,
    );
    assert!(
        t_fn_key.has_errors(),
        "FnPatch with incompatible key type must fail statically"
    );

    // 5d: `FnPatch` `#set(99)` (unranked AND ranked leading `#set`) must NOT eagerly evaluate diverging `f(x)`!
    let (v_lazy1, _) = assert_zir_kernel_parity(
        r#"
diverge(x: int) -> int = diverge(x);
main() -> int = diverge.patch({ 1 -> #set(99) })(1);
"#,
    )?;
    assert_eq!(v_lazy1, V::Int(99));

    let (v_lazy2, _) = assert_zir_kernel_parity(
        r#"
diverge(x: int) -> int = diverge(x);
main() -> int = diverge.patch({ 1 -> { 0 -> #set(90), 1 -> #update((y: int) -> y + 9) } })(1);
"#,
    )?;
    assert_eq!(v_lazy2, V::Int(99));

    let (v_stk, i_stk) = assert_zir_kernel_parity(
        r#"
inc(x: int) -> int = x + 1;
main() = (
    inc.patch({ 1 -> { 0 -> #delete, 1 -> #update((y: int) -> y + 10) } })(1),
    inc.patch({ 1 -> { 0 -> #delete, 1 -> #set(42) } })(1),
    inc.patch({ 1 -> { 0 -> #insert(5), 1 -> #delete } })(1)
);
"#,
    )?;
    let (ms_s, ex_s) = (
        i_stk.get("missing").ok_or("missing")?,
        i_stk.get("exists").ok_or("exists")?,
    );
    assert_eq!(
        v_stk,
        V::Tuple(vec![V::Atom(ms_s, None), V::Int(42), V::Atom(ex_s, None),])
    );

    // Also exercise packing a `mustConsume` resource into a record literal end-to-end.
    let mut ci = Interner::new();
    let rec_mc_res = elaborate_module_source(
        FileId(0),
        r#"
release_h(x: int) -> int = x;
main() -> int {
    h = 1 with mustConsume(by: [release_h], else: "close");
    r = { h: h };
    release_h(r.h)
}
"#,
        &mut ci,
    );
    assert!(
        matches!(
            rec_mc_res,
            Err(ElabError::Zir(ZirError::PortStateViolation { .. }))
        ),
        "packing mustConsume resource inside a record literal must be rejected, got {rec_mc_res:?}"
    );
    Ok(())
}

#[test]
fn r2_coverage_closure_edge_cases() {
    // 1. `coll_ops/patch_splice.rs`: union delta with non-map branch, inconsistent ranked/unranked
    //    union delta branches, and non-destructive ranked patch on guaranteed key.
    for bad_union in [
        r#"f(flag: bool, m: Map(int, int)) = m.patch(if flag { { 1 -> #set(2) } } else { 42 });"#,
        r#"f(flag: bool, m: Map(int, int)) = m.patch(if flag { { 1 -> #set(2) } } else { { 1 -> { 0 -> #set(2) } } });"#,
    ] {
        let (_, _, _, t) = check(bad_union);
        assert!(
            t.has_errors(),
            "malformed union delta must fail:\n{bad_union}"
        );
    }
    let _ = check_ok(
        r#"main() = { 1 -> 10 }.patch({ 1 -> { 0 -> #set(20), 1 -> #update((x: int) -> x + 1) } });"#,
    );

    // 2. `descent/loops/variant_extract.rs` & `variant_linear.rs`: `with carryForward`
    //    binary search (positive + stagnant/non-linear negative controls), stale local in `if`,
    //    and `FloorDiv`/block in `until`.
    let _ = check_ok(
        r#"
@total bsearch_cf(xs: [int], target: int) -> int {
    r = loop {
        initial lo: int = 0 with carryForward;
        initial hi = xs.len() with carryForward;
        while lo < hi;
        local mid = (lo + hi) div 2;
        if (xs[mid] else 0) < target {
            lo' = mid + 1;
        } else {
            hi' = mid;
        };
    };
    r.lo
}
"#,
    );
    for bad_cf in [
        r#"
@total bad_cf_stagnant(flag: bool, n: int[0..]) -> int {
    r = loop {
        initial k = n with carryForward;
        while k > 0;
        if flag {
            k' = k - 1;
        };
    };
    r.k
}
"#,
        r#"
@total bad_cf_nonlinear(flag: bool, n: int[0..]) -> int {
    r = loop {
        initial k = n with carryForward;
        while k > 0;
        if flag {
            k' = k * k;
        } else {
            k' = k - 1;
        };
    };
    r.k
}
"#,
    ] {
        let (_, _, _, typed) = check(bad_cf);
        assert!(
            diag_codes(&typed).contains(&E_TOTAL_UNPROVED_TERMINATION),
            "carryForward negative control must fail @total: {:?}",
            typed.diags
        );
    }
    for bad_loop in [
        r#"@total div_until(n: int[0..]) -> int { r = loop { initial i = 0; i' = i + 1; until (i + 1) div 2 >= n; }; r.i }"#,
        r#"@total div_until_rhs(n: int[0..]) -> int { r = loop { initial i = 0; i' = i + 1; until n <= (i + 1) div 2; }; r.i }"#,
        r#"@total block_until(n: int[0..]) -> int { r = loop { initial i = n; i' = i - 1; until { i } <= 0; }; r.i }"#,
        r#"@total if_stale_local(flag: bool, n: int[0..]) -> int { r = loop { initial k = n; while k > 0; if flag { local d = k - 1; local d = k * k; k' = d; } else { k' = k - 1; }; }; r.k }"#,
    ] {
        let _ = check(bad_loop);
    }

    // 3. `descent/loops/variant_fp.rs`: bare `else`, `Pat::Or`, `Pat::Atom` fields, `Pat::Name`, `Pat::Wild`, `Pat::Int`.
    let fp_src = r#"
probe(x: int) -> int | #a(val: int) | #b = if x == 0 { #b } else { #a(val: x) };
@total fp_patterns(n: int[0..]) -> int {
    r = loop {
        initial lo = 0;
        initial hi = n;
        while lo < hi;
        local mid = (lo + hi) div 2;
        lo' = if (probe(mid) else #a(val: v) -> v else #b -> 0) == 0 { mid + 1 } else { lo };
        hi' = if (probe(mid) else (#a | #b) -> 0 else 1) == 0 { hi } else { mid };
    };
    r.lo
}
@total fp_wild_and_bare(xs: [int], n: int[0..]) -> int {
    r = loop {
        initial lo = 0;
        initial hi = n;
        while lo < hi;
        local mid = (lo + hi) div 2;
        lo' = if (xs[mid] else 0) < 5 { mid + 1 } else { lo };
        hi' = if (probe(mid) else #a(val: 1) -> 0 else #a(val: _) -> 1 else #b -> 2) < 5 { hi } else { mid };
    };
    r.lo
}
"#;
    let _ = check(fp_src);

    // 4. `fix_check/polarity.rs`: `BitMonotone`/`BitAntiMonotone` `.invert()`, nested `s.insert(1)`,
    //    `x.max(1)`, `max(x, 1)`, and unannotated call / unknown method polarity fallback.
    for pol_case in [
        r#"bitOr(a: int[0..=15], b: int[0..=15]) -> int[0..=15] = a; f() { loop { initial x: int[0..=15] = 0; initial y: int[0..=15] = 0; x' = bitOr(x, 2); y' = bitOr(y, 10 - x); until x' == x && y' == y; } }"#,
        r#"bitAnd(a: int[0..=15], b: int[0..=15]) -> int[0..=15] = a; f() { loop { initial x: int[0..=15] = 7; initial y: int[0..=15] = 7; x' = bitAnd(x, 3); y' = bitAnd(y, 10 - x); until x' == x && y' == y; } }"#,
        r#"f() { loop { initial s: Set(int[0..=5]) = Set(); s' = s.union(s.insert(1)); until s' == s; } }"#,
        r#"f() { loop { initial x: int[0..=5] = 0; initial y: int[0..=5] = 0; x' = max(x, 2); y' = max(y, max(x, 1)); until x' == x && y' == y; } }"#,
        r#"f() { loop { initial x: int[0..=5] = 0; initial y: int[0..=5] = 0; x' = max(x, 2); y' = max(y, x.max(1)); until x' == x && y' == y; } }"#,
        r#"unk(v: int) -> int = v; f() { loop { initial x: int[0..=5] = 0; initial y: int[0..=5] = 0; x' = max(x, 2); y' = max(y, unk(x)); until x' == x && y' == y; } }"#,
        r#"unk(x: int) -> int = x; f() { loop { initial x: int[0..=5] = 0; initial y: int[0..=5] = 0; x' = max(x, 2); y' = max(y, unk(x:)); until x' == x && y' == y; } }"#,
        r#"f() { loop { initial x: int[0..=5] = 0; initial y: int[0..=5] = 0; x' = max(x, 2); y' = max(y, x.foo(y:)); until x' == x && y' == y; } }"#,
        r#"bitOr(a: int[0..=15], b: int[0..=15]) -> int[0..=15] = a; f() { loop { initial x: int[0..=15] = 0; initial y: int[0..=15] = 0; x' = bitOr(x, 2); y' = max(y, max(x, 1)); until x' == x && y' == y; } }"#,
        r#"bitOr(a: int[0..=15], b: int[0..=15]) -> int[0..=15] = a; f() { loop { initial x: int[0..=15] = 0; initial y: int[0..=15] = 0; x' = bitOr(x, 2); y' = max(y, x.max(1)); until x' == x && y' == y; } }"#,
        r#"f() { loop { initial x: int[0..=5] = 0; initial y: int[0..=5] = 0; x' = max(x, 2); y' = max(y, x.foo(1)); until x' == x && y' == y; } }"#,
    ] {
        let _ = check(pol_case);
    }

    // 5. `ports_consume/walk.rs`: `for` with guard in `collect_unit_must_consume_decls`,
    //    multi-target facet bind, `match` with list/record/atom/is patterns, and `break`.
    let walk_src = r#"
release_h(x: int) -> int = x;
walk_all(raw: int, xs: [int], rec: { a: int, b: int }, val: int | #ok(v: int)) -> int {
    p = raw with commutes(#none);
    a, b = (1, 2) with bound(4);
    _ = for i in 0..<3 where i > 0 {
        _ = match xs {
            [h, ..rest] -> h + rest.len(),
            _ -> 0,
        };
        _ = match rec {
            { a: x, b: } -> x + b,
        };
        _ = match val {
            (n is int) -> n,
            #ok(v: y) -> y,
        };
        h = 1 with mustConsume(by: [release_h], else: "close");
        release_h(h)
    };
    _ = loop {
        initial k = 0;
        if k == 0 { break; };
        k' = k + 1;
    };
    a + b + p
}
"#;
    let _ = check(walk_src);
    let mut fi = Interner::new();
    let _ = elaborate_module_source(
        FileId(0),
        "main() = for i in 0..<3 where i > 0 { i };\n",
        &mut fi,
    );
}
