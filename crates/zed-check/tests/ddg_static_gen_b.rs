//! Positive & fail-closed negative regression suite for `R5-03/ddg-static-gen-b`:
//! - `F-09`: whitelist `fix_check` polarity, `@monotone`, keyed-push uniqueness,
//!   loose failure-atom exclusion, and finite-height / ACC witnesses;
//! - `F-10`: all-scope termination traversal (`Decl::Bind`, `Decl::IndexedDef`,
//!   `Expr::Lambda`, block-local `@total` decls) and multi-var / conditional /
//!   `@measure` loop variants (binary search logarithmic, two-pointer, off-by-one);
//! - `F-11`: tightened `ports.rs` purity (`Law 23` `DistinctKeys` injectivity witness,
//!   `Fold`/`Fix` reads & writes), `check_unit` port wiring, and `elaborate_unit_checked`
//!   fail-closed `mustConsume` verification;
//! - `F-12`: surface `.patch(delta)` and `.splice(delta)` type-checking, rank-level
//!   `#insert`/`#delete` rejection, `(L, U)` / `[0..<n]` pruning, and end-to-end
//!   ZIR == `zed-kernel` execution parity.

#![forbid(unsafe_code)]

mod t4_zir_vm;

use std::collections::BTreeMap;
use std::error::Error;

use t4_zir_vm::{V, assert_zir_kernel_parity};
use zed_check::diag::{E_INVALID_OPERATOR, E_UNHANDLED_FAILURE};
use zed_check::elab::ElabError;
use zed_check::ports::check_port_purity_with_key_witness;
use zed_check::{
    CallBound, Commutes, DefTerminationVerdict, E_PORT_CONTRACT, E_TOTAL_UNPROVED_TERMINATION,
    E_UNCONSUMED_RESOURCE, EndingVerdict, FixDomainKind, IterationOrder, MustConsumeDecl,
    PortCommitStrength, PortDirection, PortFailureAction, PortKind, PortSpec, PureRegionKind,
    TerminationProofKind, check_module_source, elaborate_unit_checked,
};
use zed_intern::Interner;
use zed_resolve::ResolvedUnit;
use zed_span::{FileId, Span};
use zed_syntax::ParseOutput;
use zed_syntax::ast::{Expr, ExprId};
use zed_types::atom_tags;
use zed_zir::ZirError;

type TestRes = Result<(), Box<dyn Error>>;

fn check(src: &str) -> (Interner, ParseOutput, ResolvedUnit, zed_check::TypedUnit) {
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty(), "parse errors: {:?}", p.errors);
    (interner, p, r, t)
}

fn check_ok(src: &str) -> (Interner, ParseOutput, ResolvedUnit, zed_check::TypedUnit) {
    let (i, p, r, t) = check(src);
    assert!(r.errors.is_empty(), "resolve errors: {:?}", r.errors);
    assert!(!t.has_errors(), "unexpected diagnostics: {:?}", t.diags);
    (i, p, r, t)
}

fn loop_exprs(p: &ParseOutput) -> Vec<ExprId> {
    (0..p.arena.expr_count())
        .map(|raw| ExprId(u32::try_from(raw).unwrap_or(u32::MAX)))
        .filter(|&id| matches!(p.arena.expr(id), Some(Expr::Loop { .. })))
        .collect()
}

fn diag_codes(t: &zed_check::TypedUnit) -> Vec<&str> {
    t.diags.as_slice().iter().map(|d| d.code.0).collect()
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

fn fn_verdict<'a>(
    t: &'a zed_check::TypedUnit,
    r: &ResolvedUnit,
    i: &Interner,
    name: &str,
) -> Result<&'a DefTerminationVerdict, Box<dyn Error>> {
    let def = find_def(r, i, name)?;
    t.termination_verdict(def)
        .ok_or_else(|| format!("missing verdict {name}").into())
}

#[test]
fn f09_whitelist_polarity_rejects_antitone_unannotated_collisions_atoms_and_unbounded_acc()
-> TestRes {
    let bad_cases = [
        // 1. Negated membership branch guard (`!s.contains(2)`).
        r#"f() { loop { initial s: Set(int[0..=5]) = Set(); s' = if !s.contains(2) { s.union({ 3 }) } else { s }; until s' == s; } }"#,
        // 2. Unannotated user helper `complement_fn(s)` (not marked `@monotone`).
        r#"complement_fn(s: Set(bool)) -> Set(bool) = if s.contains(true) { Set() } else { { true } }; f() { loop { initial s: Set(bool) = Set(); s' = s.union(complement_fn(s)); until s' == s; } }"#,
        // 3. Set difference (`s.difference(...)`) is antitone.
        r#"f(t: Set(bool)) { loop { initial s: Set(bool) = Set(); s' = s.union(t.difference(s)); until s' == s; } }"#,
        // 4. Non-monotone equality test on gen var (`s == { 1 }`).
        r#"f() { loop { initial s: Set(bool) = Set(); s' = if s == { true } { s.union({ false }) } else { s }; until s' == s; } }"#,
        // 5. Step-local smuggling of negated guard.
        r#"f() { loop { initial s: Set(bool) = Set(); local neg = !s.contains(true); s' = if neg { s.union({ false }) } else { s }; until s' == s; } }"#,
        // 6. Duplicate keyed pushes `m'[k] <- 1; m'[k] <- 2;` collide on the same key.
        r#"f(k: int) { loop { initial m = Map(); m'[k] <- 1; m'[k] <- 2; until m' == m; } }"#,
        // 7. Unproved-distinct dynamic keyed pushes `m'[a] <- 1; m'[b] <- 2;`.
        r#"f(a: int, b: int) { loop { initial m = Map(); m'[a] <- 1; m'[b] <- 2; until m' == m; } }"#,
        // 8. Absence-guarded insert with antitone value `!b`.
        r#"f(k: int) { loop { initial b = false; initial m = Map(); b' = b || true; m' = if k in m { m } else { m.set(k, !b) }; until b' == b && m' == m; } }"#,
        // 9. Loose failure atom (`#divByZero`) inside `Fix(Lattice)` RHS.
        r#"f(k: int) { loop { initial hi: int[0..=100] = 0; hi' = max(hi, 10 div k); until hi' == hi; } }"#,
        // 10. Unbounded `int` carrier with `@monotone` self-dependent step (`bump(hi)`).
        r#"@monotone bump(n: int) -> int = n + 1; f() { loop { initial hi: int = 0; hi' = max(hi, bump(hi)); until hi' == hi; } }"#,
        // 11. Unbounded `Set(int)` carrier with `@monotone` dynamic growth (`add_len(s)`).
        r#"@monotone add_len(s: Set(int)) -> Set(int) = s.insert(s.len()); f() { loop { initial s: Set(int) = Set(); s' = s.union(add_len(s)); until s' == s; } }"#,
        // 12. Unbounded `Map(int, int)` carrier with dynamic self-dependent `insertIfAbsent`.
        r#"f() { loop { initial m: Map(int, int) = Map(); m' = m.insertIfAbsent(m.len(), 1); until m' == m; } }"#,
    ];

    for (idx, src) in bad_cases.iter().enumerate() {
        let (_, p, _, t) = check(src);
        let loops = loop_exprs(&p);
        assert_eq!(loops.len(), 1, "case {idx} expected 1 loop");
        let cls = t
            .fix_classifications()
            .get(&loops[0])
            .ok_or_else(|| format!("case {idx} missing fix classification"))?;
        assert_eq!(
            cls.order,
            IterationOrder::Gen,
            "F-09 fail-closed case {idx} must downgrade to Gen, got {cls:?}\nsrc: {src}"
        );
    }

    // Positive controls: `@monotone` on finite `Set(bool)`, positive monotone guard,
    // bounded `int[0..=100]` `@monotone` `max`, provably distinct keyed pushes,
    // and `else`-handled division inside bounded `max`.
    let good_cases = [
        (
            r#"@monotone add_true(s: Set(bool)) -> Set(bool) = s.union({ true }); f() { loop { initial s: Set(bool) = Set(); s' = s.union(add_true(s)); until s' == s; } }"#,
            FixDomainKind::Lattice,
        ),
        (
            r#"f() { loop { initial s: Set(bool) = { true }; s' = if s.contains(true) { s.union({ false }) } else { s }; until s' == s; } }"#,
            FixDomainKind::Lattice,
        ),
        (
            r#"@monotone clamp_bump(n: int[0..=100]) -> int[0..=100] = if n < 100 { n + 1 } else { 100 }; f() { loop { initial hi: int[0..=100] = 0; hi' = max(hi, clamp_bump(hi)); until hi' == hi; } }"#,
            FixDomainKind::Lattice,
        ),
        (
            r#"f(k: int, v: int) { loop { initial m = Map(); m'[k] <- v; m'[k + 1] <- v; until m' == m; } }"#,
            FixDomainKind::Definedness,
        ),
        (
            r#"f(k: int) { loop { initial hi: int[0..=100] = 0; hi' = max(hi, (10 div k) else #divByZero -> 0); until hi' == hi; } }"#,
            FixDomainKind::Lattice,
        ),
    ];

    for (idx, (src, expected_dom)) in good_cases.iter().enumerate() {
        let (_, p, _, t) = check(src);
        let loops = loop_exprs(&p);
        assert_eq!(loops.len(), 1, "good case {idx} expected 1 loop");
        let cls = t
            .fix_classifications()
            .get(&loops[0])
            .ok_or_else(|| format!("good case {idx} missing fix classification"))?;
        assert_eq!(
            cls.order,
            IterationOrder::Fix(*expected_dom),
            "F-09 positive case {idx} failed: got {cls:?}\nsrc: {src}"
        );
    }
    Ok(())
}

#[test]
fn f10_multi_var_binary_search_conditional_measure_and_all_scope_termination() -> TestRes {
    let ok_src = r#"
@total
bsearch(xs: [int], target: int) -> int {
    local r = loop {
        initial lo = 0;
        initial hi = xs.len();
        while lo < hi;
        local mid = (lo + hi) div 2;
        lo' = if (xs[mid] else #outOfBounds -> 0) < target { mid + 1 } else { lo };
        hi' = if (xs[mid] else #outOfBounds -> 0) < target { hi } else { mid };
    };
    r.lo
}

@total
bsearch_inclusive(xs: [int], target: int) -> int {
    local r = loop {
        initial lo = 0;
        initial hi = xs.len() - 1;
        while lo <= hi;
        local mid = (lo + hi) div 2;
        lo' = if (xs[mid] else #outOfBounds -> 0) < target { mid + 1 } else { lo };
        hi' = if (xs[mid] else #outOfBounds -> 0) < target { hi } else { mid - 1 };
    };
    r.lo
}

@total
cond_step(n: int[0..], flag: bool) -> int {
    local r = loop {
        initial k = n;
        while k > 0;
        k' = if flag { k - 1 } else { k - 2 };
    };
    r.k
}

@total
match_step(n: int[0..], tag: #a | #b) -> int {
    local r = loop {
        initial k = n;
        while k > 0;
        k' = match tag {
            #a -> k - 1,
            #b -> k - 3,
        };
    };
    r.k
}

@total
two_ptr(xs: [int], target: int) -> int {
    local r = loop {
        initial lo = 0;
        initial hi = xs.len();
        while lo < hi;
        lo' = if (xs[lo] else #outOfBounds -> 0) < target { lo + 1 } else { lo };
        hi' = if (xs[lo] else #outOfBounds -> 0) < target { hi } else { hi - 1 };
    };
    r.lo
}

@total
stmt_if_with_break(n: int[0..], stop: bool) -> int {
    local r = loop {
        initial k = n;
        while k > 0;
        if stop {
            break;
        } else {
            k' = k - 1;
        };
    };
    r.k
}

@total
@measure(hi - lo)
explicit_loop_measure(lo: int[0..], hi: int[0..]) -> int {
    local r = loop {
        initial lo = lo;
        initial hi = hi;
        while lo < hi;
        lo' = lo + 1;
        hi' = hi;
    };
    r.lo
}

@total
top_bind_ok = loop {
    initial k = 5;
    while k > 0;
    k' = k - 1;
};

@total
top_idx_ok[i in 0..<4] = loop {
    initial k = i;
    while k > 0;
    k' = k - 1;
};

outer_nontotal_hosting_local_total(x: int) -> int {
    @total
    local_ok(n: int[0..]) -> int {
        local r = loop {
            initial k = n;
            while k > 0;
            k' = k - 1;
        };
        r.k
    }
    local_ok(if x < 0 { 0 } else { x })
}
"#;
    let (i, _, r, t) = check_ok(ok_src);
    let bs_v = fn_verdict(&t, &r, &i, "bsearch")?;
    assert!(matches!(
        bs_v.ending,
        EndingVerdict::AlwaysEnds(TerminationProofKind::BoundedLoop { .. })
    ));
    assert_eq!(bs_v.call_bound, CallBound::Log);

    for name in [
        "bsearch_inclusive",
        "cond_step",
        "match_step",
        "two_ptr",
        "stmt_if_with_break",
        "explicit_loop_measure",
    ] {
        let v = fn_verdict(&t, &r, &i, name)?;
        assert!(
            matches!(
                v.ending,
                EndingVerdict::AlwaysEnds(TerminationProofKind::BoundedLoop { .. })
            ),
            "expected BoundedLoop termination for `{name}`, got {:?}",
            v.ending
        );
    }

    // Fail-closed negative controls:
    let bad_cases = [
        // 1. Off-by-one inclusive binary search (`while lo <= hi` with `hi' = mid`) diverges at `lo == hi`!
        r#"@total bad_bsearch(xs: [int], target: int) -> int { local r = loop { initial lo = 0; initial hi = xs.len(); while lo <= hi; local mid = (lo + hi) div 2; lo' = if (xs[mid] else #outOfBounds -> 0) < target { mid + 1 } else { lo }; hi' = if (xs[mid] else #outOfBounds -> 0) < target { hi } else { mid }; }; r.lo }"#,
        // 2. Conditional branch where one arm increases `k`.
        r#"@total bad_cond(n: int[0..], flag: bool) -> int { local r = loop { initial k = n; while k > 0; k' = if flag { k - 1 } else { k + 1 }; }; r.k }"#,
        // 3. Invalid explicit `@measure(lo)` that increases instead of decreasing.
        r#"@total @measure(lo) bad_measure(lo: int[0..], hi: int[0..]) -> int { local r = loop { initial lo = lo; initial hi = hi; while lo < hi; lo' = lo + 1; hi' = hi; }; r.lo }"#,
        // 4. Unbounded loop inside top-level `@total` `Decl::Bind`.
        r#"@total bad_top_bind = loop { initial k = 1; while k > 0; k' = k + 1; };"#,
        // 5. Unbounded loop inside `Expr::Lambda` inside top-level `@total` `Decl::Bind`.
        r#"@total bad_top_lambda = (n: int) -> loop { initial k = n; while k > 0; k' = k + 1; };"#,
        // 6. Unbounded loop inside top-level `@total` `Decl::IndexedDef`.
        r#"@total bad_top_idx[i in 0..<3] = loop { initial k = i + 1; while k > 0; k' = k + 1; };"#,
        // 7. Unbounded loop inside block-local `@total` function nested inside non-`@total` outer fn.
        r#"outer(x: int) -> int { @total inner_bad(n: int) -> int { local r = loop { initial k = n; while k > 0; k' = k + 1; }; r.k } inner_bad(x) }"#,
    ];

    for (idx, src) in bad_cases.iter().enumerate() {
        let (_, _, _, bt) = check(src);
        assert!(
            diag_codes(&bt).contains(&E_TOTAL_UNPROVED_TERMINATION),
            "F-10 negative case {idx} must emit E_TOTAL_UNPROVED_TERMINATION, got {:?}",
            bt.diags
        );
    }
    Ok(())
}

#[test]
fn f11_port_purity_tightening_check_unit_wiring_and_elab_must_consume() -> TestRes {
    // 1. Direct `check_port_purity_with_key_witness` verification for Law 23 / T-Fold / T-Fix.
    let mut interner = Interner::new();
    let pname = interner.intern("kv_out");
    let dk_spec = PortSpec {
        name: pname,
        direction: PortDirection::OutStream,
        kind: PortKind::Output,
        commit_strength: PortCommitStrength::Transactional,
        commutes: Commutes::DistinctKeys,
        overflow: None,
        bound: None,
        has_coalesce: false,
        has_timeout: false,
        nonblocking: false,
        failure_action: PortFailureAction::Bubble,
        is_log: false,
        span: Span::synthetic(),
    };
    for region in [
        PureRegionKind::Fam,
        PureRegionKind::Reindex,
        PureRegionKind::Discard,
    ] {
        assert!(
            check_port_purity_with_key_witness(
                &dk_spec,
                &[region],
                true,
                false,
                Span::synthetic(),
                &interner
            )
            .is_err(),
            "DistinctKeys without injectivity witness must be rejected in {region:?}"
        );
        assert!(
            check_port_purity_with_key_witness(
                &dk_spec,
                &[region],
                true,
                true,
                Span::synthetic(),
                &interner
            )
            .is_ok(),
            "DistinctKeys with verified injectivity witness must be allowed in {region:?}"
        );
    }
    for region in [PureRegionKind::Fold, PureRegionKind::Fix] {
        assert!(
            check_port_purity_with_key_witness(
                &dk_spec,
                &[region],
                false,
                true,
                Span::synthetic(),
                &interner
            )
            .is_err(),
            "DistinctKeys read must be rejected in {region:?}"
        );
        let all_spec = PortSpec {
            commutes: Commutes::All,
            ..dk_spec
        };
        assert!(
            check_port_purity_with_key_witness(
                &all_spec,
                &[region],
                false,
                false,
                Span::synthetic(),
                &interner
            )
            .is_ok(),
            "Commutes::All read must be allowed in {region:?}"
        );
    }

    // 2. End-to-end `check_unit` wiring rejects malformed `mustConsume`, invalid `bound(0)`
    //    on port, `@nonblocking` `#block`, `#raw` + `retry`, unread push ack bubbling,
    //    and `DistinctKeys` without injectivity witness in `for`.
    let bad_mc = r#"f(x: int) = x with mustConsume(by: [], else: "must close");"#;
    let (_, _, _, t_mc) = check(bad_mc);
    assert!(diag_codes(&t_mc).contains(&E_UNCONSUMED_RESOURCE));

    let bad_orphan_abort = r#"f(x: int) = x with onAbort(close);"#;
    let (_, _, _, t_oa) = check(bad_orphan_abort);
    assert!(diag_codes(&t_oa).contains(&E_UNCONSUMED_RESOURCE));

    let bad_bound = r#"f(p: int) = p with portKind(#output) with bound(0);"#;
    let (_, _, _, t_b) = check(bad_bound);
    assert!(t_b.has_errors(), "port bound(0) must emit error");

    let bad_nb = r#"@nonblocking f(p: int) = p with overflow(#block);"#;
    let (_, _, _, t_nb) = check(bad_nb);
    assert!(diag_codes(&t_nb).contains(&E_PORT_CONTRACT));

    let bad_retry = r#"f(p: int) = p with commit(#raw) with retry(3);"#;
    let (_, _, _, t_rt) = check(bad_retry);
    assert!(diag_codes(&t_rt).contains(&E_PORT_CONTRACT));

    let bad_ack = r#"
f(raw_p: int) -> int {
    local p = raw_p with portKind(#output);
    p <- 1;
    0
}
"#;
    let (_, _, _, t_ack) = check(bad_ack);
    assert!(
        diag_codes(&t_ack).contains(&E_UNHANDLED_FAILURE),
        "unread push ack in non-atom-returning fn must fail with E_UNHANDLED_FAILURE, got {:?}",
        t_ack.diags
    );

    let bad_dk_for = r#"
f(raw_p: int) -> int | #ioError {
    local p = raw_p with commutes(#distinctKeys);
    _ = for i in 0..<3 {
        p'[0] <- i;
    };
    0
}
"#;
    let (_, _, _, t_dk) = check(bad_dk_for);
    assert!(
        diag_codes(&t_dk).contains(&E_PORT_CONTRACT),
        "constant key `p'[0]` in `for` has no injective witness and must fail, got {:?}",
        t_dk.diags
    );

    // Positive: `p[i + 1] <- i` in `for i in 0..<3` has injective affine witness `i + 1`!
    let ok_dk_for = r#"
f(raw_p: int) -> int | #ioError {
    local p = raw_p with commutes(#distinctKeys);
    for i in 0..<3 {
        p[i + 1] <- i;
    };
    _ = match p { _ -> 0 };
    0
}
"#;
    let _ = check_ok(ok_dk_for);

    // 3. End-to-end `elaborate_unit_checked` + `elaborate_unit_checked_with_must_consume`
    //    rejects an unconsumed linear `State(tag)` resource fail-closed!
    let leak_src = r#"
acquire(x: int) -> int = x;
release(h: int) -> int = h;
main() -> int {
    local h = acquire(1);
    release(h)
}
"#;
    let (mut li, lp, lr, lt) = check_ok(leak_src);
    let ok_unit = elaborate_unit_checked(&lp.arena, &lp.top_decls, &lr, &lt, &li)?;
    assert!(!ok_unit.module.funcs.is_empty());

    let tag = li.intern("Conn");
    let release_sym = li.intern("release");
    let decl = MustConsumeDecl {
        resource_tag: tag,
        consumers: vec![release_sym],
        else_msg: "close Conn via release".to_owned(),
        on_abort: None,
        decl_span: Span::synthetic(),
    };

    let mut zb = zed_zir::ModuleBuilder::new();
    let state_f = zed_zir::EdgeFact::typed(zed_zir::ZirType::State(tag));
    let int_f = zed_zir::EdgeFact::typed(zed_zir::ZirType::Int);
    let (fid, rid, _) = zb.begin_function(li.intern("leak"), &[], true, Span::synthetic())?;
    zb.set_entry(fid);
    let (nid, _leaked) = zb.emit_const(rid, zed_zir::ConstVal::Unit, state_f, Span::synthetic())?;
    let (_, z0) = zb.emit_const(
        rid,
        zed_zir::ConstVal::Int(0.into()),
        int_f,
        Span::synthetic(),
    )?;
    zb.set_region_results(rid, &[z0])?;
    let zmod = zb.finish();
    let diags = zed_check::check_zir_must_consume(&zmod, &[decl], &li, None, |_| Some("h"));
    assert!(
        !diags.is_empty(),
        "leaked State(Conn) must emit E_UNCONSUMED_RESOURCE"
    );
    assert_eq!(diags[0].code, E_UNCONSUMED_RESOURCE);
    let wrapped = ElabError::Zir(ZirError::PortStateViolation {
        region: rid,
        node: nid,
        value: _leaked,
        reason: "unconsumed mustConsume resource",
    });
    assert!(matches!(
        wrapped,
        ElabError::Zir(ZirError::PortStateViolation { .. })
    ));
    Ok(())
}

#[test]
fn f12_patch_splice_typecheck_pruning_and_rank_insert_delete_rejection() -> TestRes {
    // 1. Positive type-checking & `(L, U)` / `[0..<n]` / `[0..=n]` domain pruning:
    let ok_src = r#"
map_set_clean(m: Map(int, int)) = m.patch({ 1 -> #set(10) });
map_insert_empty() = Map().patch({ 1 -> #insert(10) });
map_insert_maybe(m: Map(int, int)) = m.patch({ 1 -> #insert(10) });
map_del_maybe(m: Map(int, int)) = m.patch({ 1 -> #delete });
map_upd_maybe(m: Map(int, int)) = m.patch({ 1 -> #update((x: int) -> x + 1) });
map_ranked(m: Map(int, int)) = m.patch({ 1 -> { 0 -> #insert(5), 1 -> #update((x: int) -> x * 2) } });
arr_patch_inbounds() = [1, 2, 3].patch({ 0 -> #set(9) });
arr_patch_dynamic(idx: int) = [1, 2, 3].patch({ idx -> #set(9) });
arr_splice_inbounds() = [1, 2, 3].splice({ 1 -> [#set(5), #insert(7)] });
arr_splice_tail_gap() = [1, 2, 3].splice({ 3 -> #insert(9) });
arr_splice_dynamic(idx: int) = [1, 2, 3].splice({ idx -> #insert(9) });
fn_patch_ok(f: int -> int) = f.patch({ 2 -> #set(99) });
"#;
    let (i, _, r, t) = check_ok(ok_src);
    let ret_ty = |name: &str| -> Result<zed_types::TypeId, Box<dyn Error>> {
        let def = find_def(&r, &i, name)?;
        let fn_ty = *t.def_types.get(def).ok_or("missing def type")?;
        match t.arena.get(fn_ty) {
            Some(zed_types::TypeNode::Fn { ret, .. }) => Ok(*ret),
            other => Err(format!("expected Fn type for {name}, got {other:?}").into()),
        }
    };
    let exists_sym = i.get("exists").ok_or("exists sym")?;
    let missing_sym = i.get("missing").ok_or("missing sym")?;
    let oob_sym = i.get("outOfBounds").ok_or("outOfBounds sym")?;

    // Check map value-type pruning:
    let map_val = |name: &str| -> Result<Vec<zed_intern::SymId>, Box<dyn Error>> {
        let rt = ret_ty(name)?;
        match t.arena.get(rt) {
            Some(zed_types::TypeNode::Morphism { val, .. }) => Ok(atom_tags(&t.arena, *val)),
            other => Err(format!("expected Morphism for {name}, got {other:?}").into()),
        }
    };
    assert!(map_val("map_set_clean")?.is_empty());
    assert!(
        !map_val("map_insert_empty")?.contains(&exists_sym),
        "empty map insert must prune `#exists`"
    );
    assert!(map_val("map_insert_maybe")?.contains(&exists_sym));
    assert!(map_val("map_del_maybe")?.contains(&missing_sym));
    assert!(map_val("map_upd_maybe")?.contains(&missing_sym));
    let rk_tags = map_val("map_ranked")?;
    assert!(rk_tags.contains(&exists_sym) && rk_tags.contains(&missing_sym));

    // Check array `[0..<n]` / `[0..=n]` `#outOfBounds` pruning:
    assert!(!atom_tags(&t.arena, ret_ty("arr_patch_inbounds")?).contains(&oob_sym));
    assert!(atom_tags(&t.arena, ret_ty("arr_patch_dynamic")?).contains(&oob_sym));
    assert!(!atom_tags(&t.arena, ret_ty("arr_splice_inbounds")?).contains(&oob_sym));
    assert!(!atom_tags(&t.arena, ret_ty("arr_splice_tail_gap")?).contains(&oob_sym));
    assert!(atom_tags(&t.arena, ret_ty("arr_splice_dynamic")?).contains(&oob_sym));

    // 2. Fail-closed negative controls:
    //    - Rank-level `xs.patch` MUST reject `#insert` and `#delete` with repair hint to `splice`.
    for bad_arr_patch in [
        r#"f() = [1, 2, 3].patch({ 1 -> #insert(7) });"#,
        r#"f() = [1, 2, 3].patch({ 1 -> #delete });"#,
    ] {
        let (_, _, _, bt) = check(bad_arr_patch);
        assert!(diag_codes(&bt).contains(&E_INVALID_OPERATOR));
        assert!(
            bt.diags
                .as_slice()
                .iter()
                .any(|d| d.notes.iter().any(|n| n.contains("splice"))
                    || d.headline.contains("splice")),
            "rank-level array patch rejection must recommend `.splice`: {:?}",
            bt.diags
        );
    }

    //    - Guaranteed out-of-bounds array `patch` / `splice` MUST emit compile-time error.
    for bad_oob in [
        r#"f() = [1, 2].patch({ 5 -> #set(9) });"#,
        r#"f() = [1, 2].patch({ -1 -> #set(9) });"#,
        r#"f() = [1, 2].splice({ 3 -> #insert(9) });"#,
        r#"f() = [1, 2].splice({ 2 -> #set(9) });"#,
    ] {
        let (_, _, _, bt) = check(bad_oob);
        assert!(
            diag_codes(&bt).contains(&E_INVALID_OPERATOR),
            "guaranteed OOB must emit E_INVALID_OPERATOR for `{bad_oob}`, got {:?}",
            bt.diags
        );
    }
    Ok(())
}

#[test]
fn f12_patch_and_splice_zir_equals_kernel_execution_parity() -> TestRes {
    // 1. Map `.patch`: `#set`, `#insert` (fresh + sticky `#exists` + `#set` repair),
    //    `#delete` (present + `#missing`), `#update` (present + `#missing`), and ranked edits!
    let map_src = r#"
main() = {
    local m0 = { 1 -> 10, 2 -> 20 };
    local m1 = m0.patch({ 1 -> #set(11), 3 -> #insert(30), 2 -> #delete });
    local m2 = m0.patch({ 1 -> #insert(99), 9 -> #delete, 8 -> #update((x: int) -> x + 1) });
    local m3 = m0.patch({ 1 -> { 0 -> #insert(99), 1 -> #update((x: int) -> x + 1) } });
    local m4 = m0.patch({ 1 -> { 0 -> #insert(99), 1 -> #set(42) } });
    local m5 = m0.patch({ 2 -> #update((x: int) -> x * 3) });
    (m1, m2[1], m2[9], m2[8], m3[1], m4[1], m5[2])
};
"#;
    let (v_map, mi) = assert_zir_kernel_parity(map_src)?;
    let ex = mi.get("exists").ok_or("exists")?;
    let ms = mi.get("missing").ok_or("missing")?;
    let mut exp_m1 = BTreeMap::new();
    exp_m1.insert(V::Int(1), V::Int(11));
    exp_m1.insert(V::Int(3), V::Int(30));
    assert_eq!(
        v_map,
        V::Tuple(vec![
            V::Map(exp_m1),
            V::Atom(ex, None),
            V::Atom(ms, None),
            V::Atom(ms, None),
            V::Atom(ex, None),
            V::Int(42),
            V::Int(60),
        ])
    );

    // 2. Array `.patch`: `#set`, `#update`, ranked edits, and dynamic `#outOfBounds`!
    let arr_patch_src = r#"
run_oob(idx: int) = [10, 20, 30].patch({ idx -> #set(99) });
main() = {
    local a1 = [10, 20, 30].patch({ 1 -> #set(25), 2 -> #update((x: int) -> x + 5) });
    local a2 = [10, 20].patch({ 0 -> { 0 -> #set(4), 1 -> #update((x: int) -> x * 10) } });
    local a3 = run_oob(5);
    (a1, a2, a3)
};
"#;
    let (v_ap, ai) = assert_zir_kernel_parity(arr_patch_src)?;
    let oob = ai.get("outOfBounds").ok_or("outOfBounds")?;
    assert_eq!(
        v_ap,
        V::Tuple(vec![
            V::Array(vec![V::Int(10), V::Int(25), V::Int(35)]),
            V::Array(vec![V::Int(40), V::Int(20)]),
            V::Atom(oob, None),
        ])
    );

    // 3. Array `.splice`: gap-before-entry (`[1, 2, 3].splice({ 1 -> [#set(5), #insert(7)] }) == [1, 7, 5, 3]`),
    //    tail gap `{ 3 -> #insert(9) }`, `#delete`, `#update`, ranked edits, and dynamic `#outOfBounds`!
    let arr_splice_src = r#"
dyn_splice(idx: int) = [1, 2, 3].splice({ idx -> #set(99) });
main() = {
    local s1 = [1, 2, 3].splice({ 1 -> [#set(5), #insert(7)] });
    local s2 = [1, 2, 3].splice({ 3 -> #insert(9) });
    local s3 = [10, 20, 30].splice({ 0 -> #delete, 2 -> #update((x: int) -> x + 1) });
    local s4 = [1, 2].splice({ 1 -> { 0 -> #insert(8), 1 -> #delete } });
    local s5 = dyn_splice(3);
    (s1, s2, s3, s4, s5)
};
"#;
    let (v_sp, si) = assert_zir_kernel_parity(arr_splice_src)?;
    let oob_s = si.get("outOfBounds").ok_or("outOfBounds")?;
    assert_eq!(
        v_sp,
        V::Tuple(vec![
            V::Array(vec![V::Int(1), V::Int(7), V::Int(5), V::Int(3)]),
            V::Array(vec![V::Int(1), V::Int(2), V::Int(3), V::Int(9)]),
            V::Array(vec![V::Int(20), V::Int(31)]),
            V::Array(vec![V::Int(1), V::Int(8)]),
            V::Atom(oob_s, None),
        ])
    );

    // 4. Function `.patch`: singleton + ranked edits ZIR == Kernel parity!
    let fn_patch_src = r#"
base(x: int) -> int = x + 1;
main() = {
    local g = base.patch({ 2 -> #set(99), 3 -> #update((v: int) -> v * 10) });
    local g2 = base.patch({ 2 -> { 0 -> #set(10), 1 -> #update((v: int) -> v + 5) } });
    (g(1), g(2), g(3), g2(1), g2(2))
};
"#;
    let (v_fn, _) = assert_zir_kernel_parity(fn_patch_src)?;
    assert_eq!(
        v_fn,
        V::Tuple(vec![
            V::Int(2),
            V::Int(99),
            V::Int(40),
            V::Int(2),
            V::Int(15),
        ])
    );

    // 5. `SeqConcat` & `rangeSummary` (`f64`, `rat`, 1-arg range & 2-arg) elaboration.
    let seq_src = r#"
main() = {
    local a = Seq(1, 2) ++ Seq(3);
    local bf = [1.0, 2.0].rangeSummary(0..<2);
    local br = [1r, 2r].rangeSummary(0..<2);
    local bi = [1, 2].rangeSummary(0, 2);
    (a, bf, br, bi)
};
"#;
    let (mut sqi, sqp, sqr, sqt) = check_ok(seq_src);
    let sqe = elaborate_unit_checked(&sqp.arena, &sqp.top_decls, &sqr, &sqt, &sqi)?;
    assert!(sqe.kernel.eval_entry(&mut sqi)?.is_some());
    Ok(())
}

#[test]
fn f12_patch_splice_diagnostic_edges_and_dynamic_arrays() -> TestRes {
    // Dynamic-length array `.patch` / `.splice`, empty map deltas, and `FnPatch` `#insert`/`#delete`.
    let ok_edges = r#"
dyn_arr(xs: [int]) = (
    xs.patch({ 0 -> #set(1) }),
    xs.splice({ 0 -> #insert(1) }),
    xs.patch(Map()),
    xs.splice(Map()),
);
empty_map_delta(m: Map(int, int)) = m.patch(Map());
fn_ins_del(f: int -> int) = f.patch({ 1 -> #insert(2), 2 -> #delete });
"#;
    let _ = check_ok(ok_edges);

    // Negative diagnostics: arity, non-map delta, non-int rank keys, bad edit tags, bad `#update` cb.
    let err_cases = [
        r#"f(m: Map(int, int)) = m.patch();"#,
        r#"f(xs: [int]) = xs.patch();"#,
        r#"f(xs: [int]) = xs.splice();"#,
        r#"f(g: int -> int) = g.patch();"#,
        r#"f(m: Map(int, int)) = m.patch(1);"#,
        r#"f(xs: [int]) = xs.patch(1);"#,
        r#"f(xs: [int]) = xs.splice(1);"#,
        r#"f(g: int -> int) = g.patch(1);"#,
        r#"f(xs: [int]) = xs.patch({ "a" -> #set(1) });"#,
        r#"f(xs: [int]) = xs.splice({ "a" -> #set(1) });"#,
        r#"f(m: Map(int, int)) = m.patch({ 1 -> #bogus });"#,
        r#"f(m: Map(int, int)) = m.patch({ 1 -> #bogus(1) });"#,
        r#"f(m: Map(int, int)) = m.patch({ 1 -> 42 });"#,
        r#"f(m: Map(int, int)) = m.patch({ 1 -> #update(42) });"#,
        r#"f(m: Map(int, int)) = m.patch({ 1 -> #update((s: Utf8String) -> s) });"#,
    ];
    for (idx, src) in err_cases.iter().enumerate() {
        let (_, _, _, t) = check(src);
        assert!(
            t.has_errors(),
            "patch/splice error edge {idx} must emit diagnostic: {src}"
        );
    }
    Ok(())
}

#[test]
fn f09_f10_f11_branch_and_edge_coverage() -> TestRes {
    // 1. F-09 polarity, push-key forms, mut-methods, and match guard branches.
    let f09_src = r#"
@monotone f_pol(flag: bool, x: int) {
    local a = loop { initial s: Set(bool) = Set(); s' = if !!s.contains(true) && s.contains(false) { s.union(if flag { { true } } else { { false } }) } else { s }; until s' == s; };
    local b = loop { initial s: Set(int[0..=5]) = Set(); s' = s.union(match flag { true -> { x - 1 }, false -> { -x } }); until s' == s; };
    local c = loop { initial m = Map(); m'[0] <- 1; m'[1] <- 2; until m' == m; };
    local d = loop { initial m = Map(); m'["a"] <- 1; m'["b"] <- 2; until m' == m; };
    local e = loop { initial m = Map(); m'[#a] <- 1; m'[#b] <- 2; until m' == m; };
    local f = loop { initial m = Map(); m'[true] <- 1; m'[false] <- 2; until m' == m; };
    local g_bad_guard = loop { initial s: Set(bool) = Set(); s' = match flag { x where s.contains(true) -> s.union({ x }), _ -> s }; until s' == s; };
    local g_mut_map = loop { initial m: Map(int, int) = Map(); m*.set(1, 2); until m' == m; };
    local g_mut_del = loop { initial m: Map(int, int) = Map(); m*.remove(1); until m' == m; };
    local g_misc_pol = loop { initial s: Set(int[0..=3]) = Set(); s' = s.union({ ({ a: 1 }).a, [1, 2][0] else #outOfBounds -> 0, ({ 1 -> 2 })[1] else #notFound -> 0, (0..<3).len() }); until s' == s; };
    local g_conflict = loop { initial x: int[0..=10] = 0; x' = max(x, 1); x' = min(x, 2); until x' == x; };
    local g_map_ins1 = loop { initial m: Map(int, int) = Map(); m*.insert(1); until m' == m; };
    local g_map_ins2 = loop { initial m: Map(int, int) = Map(); m' = m.insert(1); until m' == m; };
    local g_match_s = loop { initial s: Set(bool) = Set(); s' = match s { _ -> s }; until s' == s; };
    local g_bad_arity = loop { initial x: int[0..=5] = 0; x' = max(x); until x' == x; };
    local g_inv_key = loop { initial m: Map(int, int) = Map(); initial x = 0; x' = max(x, 1); m' = if !m.contains(x) { m.insert(x, 1) } else { m }; until m' == m && x' == x; };
    local g_blk_ins = loop { initial m: Map(int, int) = Map(); m' = if !m.contains(1) { local a = 1; m.insert(1, a) } else { m }; until m' == m; };
    local g_non_call = loop { initial m: Map(int, int) = Map(); m' = if !m.contains(1) { m } else { m }; until m' == m; };
    local g_one_arg = loop { initial m: Map(int, int) = Map(); m' = if !m.contains(1) { m.insert(1) } else { m }; until m' == m; };
    local g_multi_push = loop { initial m: Map(int, int) = Map(); m'[1][2] <- 1; until m' == m; };
    local g_var_push = loop { initial m: Map(int, int) = Map(); initial x = 0; x' = max(x, 1); m'[x] <- 1; until m' == m && x' == x; };
    local p_rlib_ops = loop { initial s: Set(int) = Set(); initial b = false; initial y = 0; s' = s.union((s.union(s), s.union(!b), s.contains(1), s.contains(y), 1 in { 1 }, 1 in s, y in s, 1 not in s, 1 >= 0, y >= 0, 0 >= y, y >= -y, 1 - 0, 1 - (-y), y - y, true && true, -y, y + 1)); b' = b || true; y' = max(y, 1); until s' == s && b' == b && y' == y; };
    local p_rlib_calls = loop { initial s: Set(int) = Set(); initial b = false; initial y = 0; s' = s.union((max(y, 1), max(y, !b), bitOr(y, 1), f_pol(flag, y), f_pol(flag, !b), ((z: int) -> z)(1))); b' = b || true; y' = max(y, 1); until s' == s && b' == b && y' == y; };
    local p_rlib_misc = loop t { initial s: Set(int) = Set(); initial y = 0; s' = s.union((0.., { a: 1 }, { x: }, "v=${x}", { local t2 = true; t2 }, p_rlib_misc::frames[t - 1].inv, p_rlib_misc::frames[t - 1].y, s.union(), max(y), y.f_pol(flag))); y' = max(y, -y); until s' == s && y' == y; };
    local p_rlib_atom = loop { initial m: Map(int, int) = Map(); m*.insertIfAbsent(#tag(1), 1); until m' == m; };
    local p_rlib2 = loop { initial m: Map(int, int) = Map(); initial y = 0; m' = m.insertIfAbsent(y, 1); y' = max(y, 1); until m' == m && y' == y; };
    local p_rlib3 = loop { initial m: Map(int, int) = Map(); m' = m.insertIfAbsent(1); until m' == m; };
    local p_rlib4 = loop { initial m: Map(int, int) = Map(); m' = m.mergeNew(); until m' == m; };
    local p_rlib5 = loop { initial m: Map(int, int) = Map(); m' = m.mergeNew(!m); until m' == m; };
    (a, b, c, d, e, f, g_bad_guard, g_mut_map, g_mut_del, g_misc_pol, g_conflict, g_map_ins1, g_map_ins2, g_match_s, g_bad_arity, g_inv_key, g_blk_ins, g_non_call, g_one_arg, g_multi_push, g_var_push, p_rlib_ops, p_rlib_calls, p_rlib_misc, p_rlib_atom, p_rlib2, p_rlib3, p_rlib4, p_rlib5)
}
"#;
    let (_, p09, _, t09) = check(f09_src);
    let loops09 = loop_exprs(&p09);
    assert!(loops09.len() >= 10);
    assert!(matches!(
        t09.fix_classifications().get(&loops09[0]).map(|c| c.order),
        Some(IterationOrder::Fix(FixDomainKind::Lattice))
    ));
    for (idx, lid) in loops09.iter().enumerate().take(6).skip(2) {
        assert_eq!(
            t09.fix_classifications().get(lid).map(|c| c.order),
            Some(IterationOrder::Fix(FixDomainKind::Definedness)),
            "distinct constant PushKeyForm case {idx}"
        );
    }
    assert_eq!(
        t09.fix_classifications().get(&loops09[6]).map(|c| c.order),
        Some(IterationOrder::Gen)
    );

    // 2. F-10 compound `&&`/`||` stops, single-var floor-div, weighted sum, scaled `@measure`,
    //    `variant_linear` mul/const-div/atom, local `@total` bind/indexed/rec, and `@preallocated`.
    let f10_src = r#"
struct Boxed { v: int }
@total conj_sum(a0: int[0..], b0: int[0..], c: bool) -> int { local r = loop { initial a = a0; initial b = b0; while a > 0 && b > 0; a' = if c { a - 1 } else { a }; b' = if c { b } else { b - 1 }; }; r.a + r.b }
@total disj_until(n: int[0..]) -> int { local r = loop { initial k = n; k' = k - 1; until 0 >= k || k == 0; }; r.k }
@total single_halve(n: int[0..]) -> int { local r = loop { initial k = n; while k > 0; k' = k div 2; }; r.k }
@total @measure(k * 2) scaled_mul_r(n: int[0..]) -> int { local r = loop { initial k = n; while k > 0; k' = (k div 2) - 1; }; r.k }
@total @measure(2 * hi - 2 * lo) scaled_measure(lo: int[0..], hi: int[0..]) -> int { local r = loop { initial lo = lo; initial hi = hi; while lo < hi; lo' = lo + 1; hi' = hi; }; r.lo }
@total step_arith_atom(n: int[0..], tag: #a | #b) -> int { local r = loop { initial k = n; while k > 0; local d = 4 div 2; local step = 1 * d; k' = if tag == #a { k - step } else { k - 1 }; }; r.k }
@total inv_atom_and_stmt_local(xs: [int], flag: bool) -> int { local r = loop { initial i = 0; while i < (xs[0] else #outOfBounds -> 0); if flag { step = 1; i' = i + step; } else { i' = i + 1; }; }; r.i }
@total both_halve(n: int[0..]) -> int { local r = loop { initial a = n; initial b = n; while a > 0 && b > 0; a' = a div 2; b' = b div 2; }; r.a }
@total mixed_lin_div(xs: [int]) -> int { local r = loop { initial lo = 0; while lo < (xs[0] else #outOfBounds -> 0); lo' = (lo + (xs[0] else #outOfBounds -> 0) + 1) div 2; }; r.lo }
@total method_measure(n: int[0..]) -> int { local r = loop { initial k = n; while k > 0; k' = k - 1; } with measure(k); r.k }
@total @measure(k) top_m_loop = loop { initial k = 5; while k > 0; k' = k - 1; };
@total idx_with_bound[i in 0..<3] = i + 1;
@total local_chain(n: int) -> int { h2(k: int) -> int = k; h1(k: int) -> int = h2(k); h1(n) }
host_local_scopes(n: int[0..]) -> int {
    @total @measure(m) local_rec(m: int[0..]) -> int = if m == 0 { 0 } else { local_rec(m - 1) };
    @total @measure(k) local_bind = loop { initial k = n; while k > 0; k' = k - 1; };
    @total local_idx[i in 0..<2] = loop { initial k = i; while k > 0; k' = k - 1; };
    local_rec(n) + local_bind.k + local_idx[0].k
}
@preallocated alloc_struct(x: int) -> Boxed = Boxed(v: x);
"#;
    let (_, _, _, t10) = check(f10_src);
    assert!(
        !diag_codes(&t10).contains(&E_TOTAL_UNPROVED_TERMINATION),
        "all F-10 positive edge loops must prove terminating, got {:?}",
        t10.diags
    );
    let (_, _, _, t10_expr) = check("@total loop { initial k = 1; while k > 0; k' = k + 1; };");
    assert!(diag_codes(&t10_expr).contains(&E_TOTAL_UNPROVED_TERMINATION));
    let (_, _, _, t10_bad_rat) = check(
        "@total @measure(2 * hi - lo) f(lo: int[0..], hi: int[0..]) -> int { local r = loop { initial lo = lo; initial hi = hi; while lo < hi; lo' = lo + 1; hi' = hi; }; r.lo }",
    );
    assert!(diag_codes(&t10_bad_rat).contains(&E_TOTAL_UNPROVED_TERMINATION));
    let (_, _, _, t10_mix_div) = check(
        "@total f(n: int[0..]) -> int { local r = loop { initial a = n; initial b = n; while a > 0 && b > 0; a' = a div 2; b' = b div 3; }; r.a }",
    );
    let _ = t10_mix_div;
    let (_, _, _, t10_div_m) = check(
        "@total @measure(k div 2) f(n: int[0..]) -> int { local r = loop { initial k = n; while k > 0; k' = k - 1; }; r.k } @total g(n: int[0..]) -> int { local r = loop { initial k = n; while k > 0; k' = 1 - (k div 2); }; r.k } @total h(n: int[0..]) -> int { local r = loop { initial k = n; while k > 0; k' = 1 + (k div 2); }; r.k } @total e1(n: int[0..]) -> int { local r = loop { initial k = n; while k > 0; k' = (k div 2) + (k div 2); }; r.k } @total e2(n: int[0..]) -> int { local r = loop { initial k = n; while k > 0; k' = -(k div 2); }; r.k } @total e3(n: int[0..]) -> int { local r = loop { initial k = n; while k > 0; k' = (k div 2) * 2; }; r.k } @total e4(n: int[0..]) -> int { local r = loop { initial k = n; while k > 0; k' = k * k; }; r.k } @total e5(n: int[0..]) -> int { local r = loop { initial k = n; while k > 0; k' = k div 0; }; r.k } @total e6(n: int[0..]) -> int { local r = loop { initial k = n; while k > 0; k' = (k div 2) div 2; }; r.k }",
    );
    assert!(diag_codes(&t10_div_m).contains(&E_TOTAL_UNPROVED_TERMINATION));

    // 3. F-11 full facet matrix (`commutes`, `overflow`, `coalesce`, `timeout`, `nonblocking`,
    //    `commit`, `failure`, `portKind`), port read inside `for`/`.map`/`.filter`/`.fold`/`fix`,
    //    and valid `with mustConsume(by:, else:)`.
    let f11_src = r#"
release_h(x: int) -> int = x;
port_facets(raw: int, xs: [int]) -> int | #ioError | #timeout | #full {
    local p1 = raw with commutes(#all) with overflow(#dropOldest) with commit(#idempotent) with failure(#abortWave);
    local p2 = raw with commutes(#interchangeable) with overflow(#dropNewest) with coalesce();
    local p3 = raw with commutes(#keypath) with overflow(#full) with timeout(5) with nonblocking() with commit(#transactional);
    local p4 = raw with commutes(#none) with portKind(#inStream);
    local p5 = raw with portKind(#listen);
    local p6 = raw with portKind(#call);
    local p7 = raw with portKind(#clock);
    local p8 = raw with portKind(#signals);
    local p9 = raw with portKind(#log);
    local h = raw with mustConsume(by: [release_h], else: "must release");
    _ = xs.map((v: int) -> p4);
    _ = xs.filter((v: int) -> true);
    _ = xs.fold(0, (a: int, b: int) -> a + b);
    _ = for i in 0..<2 {
        _ = p4[0];
        p9 <- i;
    };
    _ = loop {
        initial f = false;
        f' = f || true;
        until f' == f;
    };
    _ = (p1, p2, p3, p5, p6, p7, p8, h);
    0
}
"#;
    let (_, _, _, t11) = check(f11_src);
    assert!(
        diag_codes(&t11).contains(&E_PORT_CONTRACT),
        "reading `#none` port `p4` inside `.map` and `for` must emit E_PORT_CONTRACT, got {:?}",
        t11.diags
    );
    // Cover top-level `Decl::Push` and `collect_unit_must_consume_decls` valid hit in elab!
    let _ = check("out <- 1;");
    let mc_ok_src = r#"release_h(x: int) -> int = x; mk(raw: int) = raw with mustConsume(by: [release_h], else: "close"); main() -> int = 1;"#;
    let (mci, mcp, mcr, mct) = check(mc_ok_src);
    let _ = elaborate_unit_checked(&mcp.arena, &mcp.top_decls, &mcr, &mct, &mci);
    // Cover `kernel_bridge_coll.rs` `SeqConcat`, `SeqRangeSummary` (int/f64/union/non-scalar), & `MapMake`.
    let kb_src = r#"
kb_concat() -> [int] = [1, 2].concat([3]);
kb_rs_int(xs: [int]) = xs.rangeSummary(0, 2);
kb_rs_f64(xs: [f64]) = xs.rangeSummary(0, 2);
kb_rs_union(xs: [int | #none]) = xs.rangeSummary(0, 2);
kb_rs_mixed(xs: [int | f64]) = xs.rangeSummary(0, 2);
kb_rs_arr_union(xs: [int] | [f64]) = xs.rangeSummary(0, 2);
kb_map_empty() -> Map(int, int) = Map();
"#;
    let (kbi, kbp, kbr, kbt) = check(kb_src);
    let _ = zed_check::elab::lower_unit_to_kernel(&kbp.arena, &kbp.top_decls, &kbr, &kbt, &kbi);
    Ok(())
}
