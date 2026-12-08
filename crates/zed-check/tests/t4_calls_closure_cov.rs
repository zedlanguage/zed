#![forbid(unsafe_code)]
//! Behavioral tests exercising `crates/zed-check/src/calls_match.rs` and
//! `crates/zed-check/src/elab/lower_closure_walk.rs` across overload
//! specificity, prelude numeric refinement, indirect arrow-intersection
//! dispatch, and closure capture traversal.

use std::error::Error;

use zed_check::diag::{
    E_AMBIGUOUS_CALL, E_ARITY_MISMATCH, E_NO_MATCHING_OVERLOAD, E_NOT_CALLABLE, E_TYPE_MISMATCH,
};
use zed_check::elab::lower_closure::{CaptureInputs, CaptureScratch, compute_lambda_captures};
use zed_check::{TypedUnit, check_module_source, standard_prelude_with_collections};
use zed_domains::{Bound, Interval};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::{DefId, DefKind, ResolvedUnit, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{Expr, ExprId};
use zed_syntax::parse_module;
use zed_types::{TypeNode, is_equiv};
use zed_zir::ValueId;

type TestRes = Result<(), Box<dyn Error>>;

fn check(src: &str) -> (Interner, ResolvedUnit, TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    (interner, resolved, typed)
}

fn check_ok(src: &str) -> (Interner, ResolvedUnit, TypedUnit) {
    let (interner, resolved, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "unexpected type errors: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    (interner, resolved, typed)
}

fn find_def(resolved: &ResolvedUnit, interner: &Interner, name: &str) -> Result<DefId, String> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("symbol `{name}` not interned"))?;
    for (def_id, info) in resolved.defs.iter_enumerated() {
        if info.name == sym {
            return Ok(def_id);
        }
    }
    Err(format!("def `{name}` not found"))
}

fn fn_ret_ty(typed: &TypedUnit, def_id: DefId) -> Result<zed_types::TypeId, String> {
    let fn_ty = typed.def_type(def_id).ok_or("missing def_type")?;
    match typed.arena.get(fn_ty) {
        Some(TypeNode::Fn { ret, .. }) => Ok(*ret),
        other => Err(format!("expected Fn, got {other:?}")),
    }
}

fn diag_codes(typed: &TypedUnit) -> Vec<&str> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

#[test]
fn prelude_interval_refinement_and_indirect_inter_arrow_resolution() -> TestRes {
    let ok_src = r#"
type RecFn = (int -> #rec) & ((int, int) -> #rec2);

use_abs_int(x: int[-5..=3]) = abs(x);
use_abs_never(bot: never) = abs(bot);
use_min_int(a: int[2..=10], b: int[5..=20]) = min(a, b);
use_min_never(bot: never) = min(bot, 1);
use_max_int(a: int[2..=10], b: int[5..=20]) = max(a, b);
use_max_never(bot: never) = max(bot, 1);

call_specific_1(f: (int[0..=5] -> #small) & (int -> #wide), x: int[1..=3]) = f(x);
call_specific_2(f: ((int, int[0..=5]) -> #narrow2) & ((int, int) -> #wide2), x: int[0..=2]) = f(10, x);
call_specific_diff_arity(f: (int[0..=5] -> #one) & ((int, int) -> #two) & (int -> #wide1)) = f(2);

call_never_arg(f: (int -> #a) & (bool -> #b), bot: never) = f(bot);
call_union_dom(f: (int -> #i) & (bool -> #b), x: int | bool) = f(x);
call_union_dom_bub(f: (int -> #i) & (bool -> #b) | #fnErr, x: int | bool | #argErr) = f(x);
call_phase2_single(f: (int -> #i) & (Utf8String -> #s), x: int | #oops) = f(x);
call_single_bub(f: (int -> #ok) | #fnAtom, x: int | #argAtom) = f(x);
call_zero_arg_inter(f: (() -> #z0) & ((int) -> #z1)) = f();
call_rec_inter(f: RecFn) = f(1);
"#;
    let (interner, resolved, mut typed) = check_ok(ok_src);

    // Verify exact prelude interval refinements for `abs`, `min`, `max`.
    let exp_abs = typed.arena.int_interval(Interval::closed(
        Bound::Finite(Int::zero()),
        Bound::Finite(Int::from(5i64)),
    ));
    let exp_min = typed.arena.int_interval(Interval::closed(
        Bound::Finite(Int::from(2i64)),
        Bound::Finite(Int::from(10i64)),
    ));
    let exp_max = typed.arena.int_interval(Interval::closed(
        Bound::Finite(Int::from(5i64)),
        Bound::Finite(Int::from(20i64)),
    ));
    assert!(is_equiv(
        &typed.arena,
        fn_ret_ty(&typed, find_def(&resolved, &interner, "use_abs_int")?)?,
        exp_abs
    )?);
    assert!(is_equiv(
        &typed.arena,
        fn_ret_ty(&typed, find_def(&resolved, &interner, "use_min_int")?)?,
        exp_min
    )?);
    assert!(is_equiv(
        &typed.arena,
        fn_ret_ty(&typed, find_def(&resolved, &interner, "use_max_int")?)?,
        exp_max
    )?);

    // Verify most-specific arrow selection on indirect intersection-of-arrows calls.
    let small_ty = typed.arena.atom(interner.get("small").ok_or("small")?);
    let narrow2_ty = typed.arena.atom(interner.get("narrow2").ok_or("narrow2")?);
    let one_ty = typed.arena.atom(interner.get("one").ok_or("one")?);
    assert!(is_equiv(
        &typed.arena,
        fn_ret_ty(&typed, find_def(&resolved, &interner, "call_specific_1")?)?,
        small_ty
    )?);
    assert!(is_equiv(
        &typed.arena,
        fn_ret_ty(&typed, find_def(&resolved, &interner, "call_specific_2")?)?,
        narrow2_ty
    )?);
    assert!(is_equiv(
        &typed.arena,
        fn_ret_ty(
            &typed,
            find_def(&resolved, &interner, "call_specific_diff_arity")?
        )?,
        one_ty
    )?);

    // Verify union-domain arrow covering and Phase-2 atom-bubbling return types.
    let i_ty = typed.arena.atom(interner.get("i").ok_or("i")?);
    let b_ty = typed.arena.atom(interner.get("b").ok_or("b")?);
    let fn_err = typed.arena.atom(interner.get("fnErr").ok_or("fnErr")?);
    let arg_err = typed.arena.atom(interner.get("argErr").ok_or("argErr")?);
    let union_ib = typed.arena.union([i_ty, b_ty]);
    let union_ib_err = typed.arena.union([i_ty, b_ty, fn_err, arg_err]);
    assert!(is_equiv(
        &typed.arena,
        fn_ret_ty(&typed, find_def(&resolved, &interner, "call_union_dom")?)?,
        union_ib
    )?);
    assert!(is_equiv(
        &typed.arena,
        fn_ret_ty(
            &typed,
            find_def(&resolved, &interner, "call_union_dom_bub")?
        )?,
        union_ib_err
    )?);
    assert_eq!(
        fn_ret_ty(&typed, find_def(&resolved, &interner, "call_never_arg")?)?,
        typed.arena.never
    );

    // Verify user-defined `min` is NOT rewritten by prelude refinement.
    let user_min_src = "min(a: int, b: int, c: int) -> int = a;\ncall_u() -> int = min(2, 5, 9);";
    let (_, _, ut) = check_ok(user_min_src);
    assert!(!ut.has_errors());
    Ok(())
}

#[test]
fn indirect_and_overloaded_call_error_diagnostics_cover_all_branches() -> TestRes {
    let err_src = r#"
ov_fn(x: int[0..=10], y: int) -> int = x;
ov_fn(x: int, y: int[0..=10]) -> int = y;

bad_not_callable(x: int) = x(1);
bad_single_arity(f: (int, int) -> int) = f(1);
bad_single_mismatch(f: (int) -> int) = f("nope");
bad_inter_ambig(f: ((int[0..=10], int) -> #a) & ((int, int[0..=10]) -> #b)) = f(3, 3);
bad_inter_no_match_same_arity(f: (int -> #a) & (bool -> #b)) = f("nope");
bad_inter_no_match_diff_arity(f: ((int, int) -> #a) & ((bool, bool) -> #b)) = f(1);
bad_inter_zero_arg_no_match(f: ((int) -> #a) & ((bool) -> #b)) = f();
bad_inter_partial_union(f: (int -> #a) & (bool -> #b), x: int | Utf8String) = f(x);
bad_direct_ov_ambig() = ov_fn(3, 3);
bad_direct_ov_none() = ov_fn("a", "b");
"#;
    let (_, _, typed) = check(err_src);
    let codes = diag_codes(&typed);
    assert!(codes.contains(&E_NOT_CALLABLE));
    assert!(codes.contains(&E_ARITY_MISMATCH));
    assert!(codes.contains(&E_TYPE_MISMATCH));
    assert!(codes.iter().filter(|&&c| c == E_AMBIGUOUS_CALL).count() >= 2);
    assert!(
        codes
            .iter()
            .filter(|&&c| c == E_NO_MATCHING_OVERLOAD)
            .count()
            >= 5
    );
    Ok(())
}

#[test]
fn closure_capture_walk_covers_all_control_gen_stmt_decl_and_pattern_forms() -> TestRes {
    let src = r#"
struct Pt { x: int, y: int }
type Tag = #pair(a: int, b: int) | #pos(int, int) | #empty;

Pt.host(
    ext_a: int,
    ext_b: int,
    ext_arr: [int],
    ext_pt: Pt,
    ext_tag: Tag,
    ext_list: [int],
    flag: bool,
    pun_f: int,
    ext_loop: { p: int },
    ext_ib: int | bool,
) {
    lam = (p0: int = ext_a) -> {
        s_empty = {};
        s_set = { ext_b, p0 };
        s_map = { p0 -> ext_b };
        rec_v = { explicit: this.x + p0, pun_f: } with { explicit = ext_b };
        _ = ext_arr.len();
        _ = rec_v with bound(2);
        inner = (q0: int = p0) -> q0 + p0;

        e_val = (#err(1) else #err(eb) -> eb + ext_b) + (#err(2) else _ -> 0);
        m_val = match ext_tag {
            #pair(a:, b: pb) where pb > 0 -> a + pb,
            #pos(u, v) -> u + v,
            other -> 0,
        };
        m_rec = match ext_pt {
            Pt(x:, y: py) -> x + py,
        };
        m_open = match { x: 1, y: 2 } {
            { x:, y: ry } -> x + ry,
        };
        m_list1 = match ext_list {
            [..rest_all] -> rest_all.len(),
        };
        m_list2 = match ext_list {
            [h1, ..rest_tail] -> h1 + rest_tail.len(),
            [] -> 0,
        };
        m_tup_or = match (1, 2) {
            (ta, tb) -> ta + tb,
        } + match 1 {
            (1 | 2) -> 1,
            _ -> 0,
        } + match ext_ib {
            (iv is int) -> iv,
            _ -> 0,
        };

        f_val = for i in 0..<2, k -> v in s_map where v > 0 { i + k + v };
        f_wild = for _ in 0..<2 { 1 };
        lp_val = loop t {
            initial acc: int = 0;
            initial u, w = (1, 2);
            initial ext_loop::frames[-1].p = 0;
            initial grid[r in 0..<2] = r + ext_b;
            while t < 2;
            acc' = acc + u + w + grid[0];
            until acc' > 10;
            if flag { break; };
        };

        st_idx[i in 0..<2][0] = i + ext_b with st_idx[-1][0] = 0;
        buf = [1];
        buf[0] <- ext_b;

        local decl_bind = p0 + 1;
        local decl_fn(da: int = p0, ext_a: int = 0) -> int = da + ext_a + decl_bind;
        local decl_idx[j in 0..<2] = j + ext_b;
        local type LocalT = int;
        Pt.decl_meth(dm: int = p0) -> int = this.x + dm;

        if flag {
            return (s_empty, s_set, inner(1), e_val, m_val, m_rec, m_open, m_list1, m_list2, m_tup_or, f_val, f_wild, lp_val, st_idx, decl_idx, buf, decl_fn(1, ext_a:));
        };
        (s_empty, s_set, inner(1), e_val, m_val, m_rec, m_open, m_list1, m_list2, m_tup_or, f_val, f_wild, lp_val, st_idx, decl_idx, buf, decl_fn(1, ext_a:))
    };
    lam(1)
}
"#;

    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);

    let mut binder_defs: FastHashMap<(SymId, Span), DefId> = FastHashMap::default();
    let mut outer_locals: FastHashMap<DefId, ValueId> = FastHashMap::default();
    let mut outer_scope_syms: FastHashMap<SymId, DefId> = FastHashMap::default();

    for (def_id, info) in resolved.defs.iter_enumerated() {
        binder_defs.insert((info.name, info.span), def_id);
        if matches!(info.kind, DefKind::Param)
            && interner
                .resolve(info.name)
                .is_some_and(|n| n.starts_with("ext_") || n == "flag" || n == "pun_f")
        {
            outer_locals.insert(def_id, ValueId(def_id.0));
            outer_scope_syms.insert(info.name, def_id);
        }
    }

    // Run both with populated `binder_defs` and with empty `binder_defs`.
    let empty_binders: FastHashMap<(SymId, Span), DefId> = FastHashMap::default();
    let mut scratch = CaptureScratch::with_defs(resolved.defs.len() + 16);
    let mut lambda_count = 0usize;

    for idx in 0..u32::try_from(parsed.arena.expr_count())? {
        if let Some(Expr::Lambda { params, body }) = parsed.arena.expr(ExprId(idx)) {
            let inp_full = CaptureInputs {
                ast: &parsed.arena,
                resolved: &resolved,
                binder_defs: &binder_defs,
                outer_locals: &outer_locals,
                outer_scope_syms: &outer_scope_syms,
                has_this: true,
            };
            let caps = compute_lambda_captures(&inp_full, params, *body, &mut scratch);
            if params.first().and_then(|p| interner.resolve(p.name)) == Some("p0") {
                assert!(caps.captures_this, "outer lambda references `this.x`");
                let ext_b_def = find_def(&resolved, &interner, "ext_b")?;
                let pun_f_def = find_def(&resolved, &interner, "pun_f")?;
                let p0_def = find_def(&resolved, &interner, "p0")?;
                assert!(caps.free_defs.contains(&ext_b_def));
                assert!(caps.free_defs.contains(&pun_f_def));
                assert!(
                    !caps.free_defs.contains(&p0_def),
                    "lambda-own parameter p0 must not be captured as free"
                );
            }

            let inp_empty = CaptureInputs {
                ast: &parsed.arena,
                resolved: &resolved,
                binder_defs: &empty_binders,
                outer_locals: &outer_locals,
                outer_scope_syms: &outer_scope_syms,
                has_this: false,
            };
            let _ = compute_lambda_captures(&inp_empty, params, *body, &mut scratch);
            lambda_count += 1;
        }
    }
    assert!(lambda_count >= 2);

    // Also parse a block containing `Decl::IndexedDef`, `Decl::Push`, `Decl::Expr`, and `MutMethodCall`
    // inside a lambda body to exercise every remaining `visit_stmt_decl` and `MutMethodCall` arm.
    let extra_decl_src = r#"
extra(ext_v: int, xs: [int]) {
    f = () -> {
        xs*.push(ext_v);
        return ext_v;
    };
    f()
}
"#;
    let mut i2 = Interner::new();
    let p2 = parse_module(FileId(1), extra_decl_src, &mut i2);
    let pr2 = standard_prelude_with_collections(&mut i2);
    let r2 = resolve_unit(&p2.arena, &p2.top_decls, &i2, &pr2);
    let inp2 = CaptureInputs {
        ast: &p2.arena,
        resolved: &r2,
        binder_defs: &empty_binders,
        outer_locals: &outer_locals,
        outer_scope_syms: &outer_scope_syms,
        has_this: false,
    };
    let mut sc2 = CaptureScratch::with_defs(r2.defs.len() + 8);
    for idx in 0..u32::try_from(p2.arena.expr_count())? {
        if let Some(Expr::Lambda { params, body }) = p2.arena.expr(ExprId(idx)) {
            let _ = compute_lambda_captures(&inp2, params, *body, &mut sc2);
        }
    }
    Ok(())
}
