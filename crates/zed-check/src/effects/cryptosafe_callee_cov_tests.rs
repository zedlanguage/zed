//! Unit and end-to-end tests covering all branches of `cryptosafe_callee.rs`
//! and `@erased` `Expr::Remap` block return-origin propagation (`recv_block.rs`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::{
    Annot, AstArena, BinOp, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, Param, PushTarget,
    Stmt,
};
use zed_syntax::parse_module;

use super::super::collect_cryptosafe_and_secrets;
use super::{
    CalleeTarget, CryptoCtx, CryptoFnInfo, CryptoScan, DeadBranchTable, drain_callee_decl_stack,
    eval_arg_slice, eval_call_arg_masks, flush_rev_dep_queue, lookup_target_info, map_arg_to_param,
    mark_callee_body, or_secret_def_raw, propagate_intrinsic_fn_captures,
    propagate_lexical_bindings, propagate_one_call_site, propagate_secret_defs,
    propagate_transitive_callees, push_res_targets, resolve_crypto_call_targets,
    set_target_active_mask,
};
use crate::effects::{
    DeadBranchReason, E_CRYPTOSAFE_SECRET_INDEX, E_CRYPTOSAFE_SECRET_LOOP,
    E_CRYPTOSAFE_UNBOUNDED_INT,
};
use crate::env::TypeEnv;
use crate::erased::check_unit_erased;
use crate::{CheckConfig, check_module_source_with_config, standard_prelude_with_collections};

fn crypto_diag_codes(src: &str) -> Vec<String> {
    let mut interner = Interner::new();
    let (parsed, _, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code.as_str().starts_with("E_CRYPTOSAFE_"))
        .map(|d| d.code.as_str().to_owned())
        .collect()
}

#[test]
fn cryptosafe_e2e_top_lambdas_ufcs_free_fns_lexical_splits_and_empty_guards() {
    for snippet in [
        "@cryptosafe\ntop_val: int = 1 + 2;",
        "@cryptosafe\ntop_builtin: int = bitAnd(3, 1);",
        "@cryptosafe\ntop_lam_call: int = ((a: int) -> a)(1);",
        "@cryptosafe\nno_calls(s: int[0..=3] with taint(#secret)) -> int = s;",
    ] {
        assert!(crypto_diag_codes(snippet).is_empty());
    }
    let rich_src = r#"
struct KeyBox { idx: int[0..=7] }
g_sec: int[0..=3] with taint(#secret) = 1;
@secret
already_tagged_sec() -> int = g_sec;
top_lam = (tbl: [int], k: int) -> (tbl[k] else #outOfBounds -> 0);
ufcs_free_lookup(kb: KeyBox, tbl: [int]) -> int = tbl[kb.idx] else #outOfBounds -> 0;
ufcs_free_arg(kb: KeyBox, tbl: [int], pos: int) -> int =
    (tbl[kb.idx] else #outOfBounds -> 0) + (tbl[pos] else #outOfBounds -> 0);
KeyBox.pub_recv_sec_arg(tbl: [int], pos: int) -> int =
    (tbl[this.idx] else #outOfBounds -> 0) + (tbl[pos] else #outOfBounds -> 0);
callee_with_block(tbl: [int], k: int, big: int) -> int {
    @pure
    nested_id(z: int) -> int = z;
    inner_lam = (d: int = 1) -> d;
    dead_v = if false { 99 } else { inner_lam(1) };
    spin = loop i {
        initial acc = 0;
        while i < k;
        acc' = acc + 1;
    }.acc;
    nested_id(dead_v) + spin + (big * big) + (tbl[k] else #outOfBounds -> 0)
}
@cryptosafe
entry_rich(tbl: [int], s: int[0..=7] with taint(#secret), big: int with taint(#secret)) -> int {
    a, b = (s, s);
    nested_b = { inner_s = b; inner_s };
    expr_sec = (1 with secret());
    kb_sec = KeyBox(idx: a);
    kb_pub = KeyBox(idx: 0);
    r1 = top_lam(tbl, nested_b);
    r2 = top_lam(tbl, expr_sec);
    r3 = kb_sec.ufcs_free_lookup(tbl);
    r4 = kb_pub.ufcs_free_arg(tbl, s);
    r5 = kb_pub.pub_recv_sec_arg(tbl, s);
    r6 = callee_with_block(tbl, already_tagged_sec(), big);
    r1 + r2 + r3 + r4 + r5 + r6 + bitAnd(s, 1)
}
"#;
    let codes = crypto_diag_codes(rich_src);
    let idx_cnt = codes
        .iter()
        .filter(|c| c.as_str() == E_CRYPTOSAFE_SECRET_INDEX)
        .count();
    assert!(
        idx_cnt >= 5,
        "expected >= 5 secret-index diags, got {codes:?}"
    );
    assert!(codes.contains(&E_CRYPTOSAFE_SECRET_LOOP.to_owned()));
    assert!(codes.contains(&E_CRYPTOSAFE_UNBOUNDED_INT.to_owned()));
}

#[test]
fn cryptosafe_unselected_calls_cover_infix_overload_mut_method_and_unresolved() {
    let src = r#"
struct KeyBox { idx: int[0..=7] }
KeyBox.read_m(tbl: [int]) -> int = tbl[this.idx] else #outOfBounds -> 0;
KeyBox.mut_m(tbl: [int]) -> int = tbl[this.idx] else #outOfBounds -> 0;
infix_op(lhs: [int], rhs: int) -> int = lhs[rhs] else #outOfBounds -> 0;
ov_callee(x: int) -> int = x;
ov_callee(tbl: [int], x: int) -> int = tbl[x] else #outOfBounds -> 0;
single_callee(tbl: [int], x: int) -> int = tbl[x] else #outOfBounds -> 0;
@cryptosafe
driver(tbl: [int], s: int[0..=7] with taint(#secret)) -> int {
    lam_local = (t: [int], k: int) -> (t[k] else #outOfBounds -> 0);
    inline_v = ((k: int) -> k)(s);
    kb = KeyBox(idx: s);
    v1 = single_callee(tbl, s) + lam_local(tbl, s) + ov_callee(tbl, s);
    v2 = (tbl ~infix_op~ s) + kb.read_m(tbl) + kb*.mut_m(tbl);
    v3 = kb.no_such_method(s) + unresolved_fn(s);
    v4 = single_callee(wrong_label: tbl, missing_pun:) + single_callee(tbl, s, s);
    inline_v + v1 + v2 + v3 + v4
}
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let read_sym = interner.intern("read_m");
    env.ufcs_by_name
        .entry(read_sym)
        .or_default()
        .push(DefId(99_998));

    let mut scan = CryptoScan::new();
    let ctx = CryptoCtx {
        env: &env,
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
    };
    collect_cryptosafe_and_secrets(&ctx, &parsed.top_decls, &mut scan);
    propagate_secret_defs(&ctx, &DeadBranchTable::new(), &mut scan);
    assert!(scan.fn_infos.values().any(|info| info.active_cs_mask != 0));
}

struct SynthFixture {
    interner: Interner,
    resolved: zed_resolve::ResolvedUnit,
    env: TypeEnv,
    ast: AstArena,
    e_lit: ExprId,
    e_this: ExprId,
    e_dead: ExprId,
    e_dup_bin: ExprId,
    e_lam: ExprId,
    e_blk: ExprId,
    e_call: ExprId,
    decls: Vec<DeclId>,
}

fn mk_param(name: SymId, default: Option<ExprId>) -> Param {
    Param {
        name,
        ty: None,
        default,
        span: Span::synthetic(),
    }
}

fn build_synth_fixture() -> SynthFixture {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), "main() -> int = 0;", &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let sp = Span::synthetic();
    let mut ast = AstArena::default();
    let (sa, sb, sann) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("pure"),
    );

    let e_lit = ast.alloc_expr(Expr::Int(interner.intern("1")), sp);
    let e_this = ast.alloc_expr(Expr::This, sp);
    let e_dead = ast.alloc_expr(Expr::Int(interner.intern("2")), sp);
    let e_dup_bin = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_lit,
            rhs: e_lit,
        },
        sp,
    );
    let params = vec![mk_param(sa, Some(e_lit)), mk_param(sb, None)];
    let e_lam = ast.alloc_expr(
        Expr::Lambda {
            params,
            body: e_this,
        },
        sp,
    );
    let decls = alloc_synth_decls(&mut ast, sa, sb, sann, e_lit, e_this);
    let mut stmts: Vec<_> = decls
        .iter()
        .map(|&d| ast.alloc_stmt(Stmt::Decl(d), sp))
        .collect();
    stmts.push(ast.alloc_stmt(Stmt::Expr(e_dead), sp));
    let e_blk = ast.alloc_expr(Expr::Block { stmts, tail: None }, sp);
    let arg = CallArg {
        label: Some(sb),
        value: Some(e_this),
        span: sp,
    };
    let e_call = ast.alloc_expr(
        Expr::Call {
            callee: e_lit,
            args: vec![arg],
        },
        sp,
    );
    let _ = env.selected_calls.insert(e_call.0, DefId(77_777));
    SynthFixture {
        interner,
        resolved,
        env,
        ast,
        e_lit,
        e_this,
        e_dead,
        e_dup_bin,
        e_lam,
        e_blk,
        e_call,
        decls,
    }
}

fn alloc_synth_decls(
    ast: &mut AstArena,
    sa: SymId,
    sb: SymId,
    sann: SymId,
    e_lit: ExprId,
    e_this: ExprId,
) -> Vec<DeclId> {
    let sp = Span::synthetic();
    let d_bind = ast.alloc_decl(
        Decl::Bind {
            local: true,
            targets: vec![BindTarget::Name(sa)],
            ty: None,
            value: e_lit,
        },
        sp,
    );
    let ann = Annot {
        name: sann,
        args: Vec::new(),
        has_parens: false,
        span: sp,
    };
    let d_annot = ast.alloc_decl(
        Decl::Annotated {
            annots: vec![ann],
            decl: d_bind,
        },
        sp,
    );
    let d_expr = ast.alloc_decl(Decl::Expr(e_lit), sp);
    let d_idx = ast.alloc_decl(
        Decl::IndexedDef {
            local: true,
            name: sb,
            keys: Vec::new(),
            value: e_lit,
            boundaries: Vec::new(),
        },
        sp,
    );
    let target = PushTarget {
        path: vec![sa],
        port: None,
        keys: vec![e_lit],
    };
    let d_push = ast.alloc_decl(
        Decl::Push {
            target,
            value: e_this,
        },
        sp,
    );
    let d_err = ast.alloc_decl(Decl::Error, sp);
    vec![d_annot, d_expr, d_idx, d_push, d_err]
}

#[test]
fn cryptosafe_callee_synthetic_lexical_and_call_fallbacks() {
    let mut fx = build_synth_fixture();
    let (sa, sb) = (fx.interner.intern("a"), fx.interner.intern("b"));
    let ctx = CryptoCtx {
        env: &fx.env,
        ast: &fx.ast,
        resolved: &fx.resolved,
        interner: &fx.interner,
    };
    let dead = DeadBranchTable::new();
    let mut sc = CryptoScan::new();
    let (d0, d1, d2) = (DefId(50_000), DefId(50_001), DefId(50_002));

    assert!(!or_secret_def_raw(&mut sc.secret_defs, d0, 0));
    assert!(or_secret_def_raw(&mut sc.secret_defs, d0, 1));
    assert!(!or_secret_def_raw(&mut sc.secret_defs, d0, 1));

    sc.direct_secret_exprs.insert(fx.e_lit, 1);
    sc.direct_secret_exprs.insert(fx.e_this, 1);
    sc.bind_rhss
        .extend([(d0, fx.e_dup_bin), (d1, fx.e_dup_bin)]);
    sc.def_rev_deps.insert(d1, vec![d2]);
    sc.def_rev_deps.insert(d2, vec![d1]);
    propagate_lexical_bindings(&ctx, &mut sc);
    flush_rev_dep_queue(&mut sc, vec![(DefId(60_000), 1)]);
    assert_eq!(sc.secret_defs.get(&d2).copied(), Some(1));

    propagate_intrinsic_fn_captures(&ctx, &mut sc);
    propagate_transitive_callees(&ctx, &dead, &mut sc);

    let mut out = Vec::new();
    for eid in [fx.e_lit, fx.e_call, ExprId(99_999)] {
        resolve_crypto_call_targets(&ctx, &sc, eid, &mut out);
    }
    push_res_targets(&ctx, &sc, None, &mut out);
    assert!(out.is_empty());

    let mut memo: DenseMap<u32, u64> = DenseMap::new();
    assert_eq!(
        eval_call_arg_masks(&ctx, &sc, fx.e_this, &Expr::This, 1, &mut memo),
        (0, Vec::new(), Vec::new())
    );
    let pun = CallArg {
        label: Some(sa),
        value: None,
        span: Span::synthetic(),
    };
    assert_eq!(
        eval_arg_slice(&ctx, &sc, fx.e_call, &[pun], 1, &mut memo),
        (vec![0], vec![Some(sa)])
    );
    assert_eq!(map_arg_to_param(&[(sa, Some(d0))], 0, 0, Some(sb)), 0);
}

#[test]
fn cryptosafe_callee_synthetic_mark_body_and_missing_targets() {
    let mut fx = build_synth_fixture();
    let sb = fx.interner.intern("b");
    let ctx = CryptoCtx {
        env: &fx.env,
        ast: &fx.ast,
        resolved: &fx.resolved,
        interner: &fx.interner,
    };
    let mut dead = DeadBranchTable::new();
    dead.record_dead_branch(fx.e_dead, DeadBranchReason::IfConditionPruned, None);

    let mut sc = CryptoScan::new();
    sc.direct_secret_exprs.insert(fx.e_this, 1);
    let mut m: DenseMap<u32, u64> = DenseMap::new();
    let tgts = [
        CalleeTarget::FnDef(DefId(88_888)),
        CalleeTarget::Lambda(ExprId(88_888)),
    ];
    assert_eq!(
        propagate_one_call_site(&ctx, &dead, &mut sc, ExprId(99_999), 1, &tgts, &mut m),
        (false, false)
    );
    for tgt in tgts {
        assert!(lookup_target_info(&sc, tgt).is_none());
        set_target_active_mask(&mut sc, tgt, 1);
    }
    assert_eq!(
        propagate_one_call_site(&ctx, &dead, &mut sc, fx.e_call, 1, &tgts, &mut m),
        (false, false)
    );

    let (mut dstack, mut estack) = (fx.decls.clone(), Vec::new());
    drain_callee_decl_stack(&ctx, &mut dstack, &mut estack);
    assert!(!estack.is_empty());

    assert!(!mark_callee_body(
        &ctx,
        &dead,
        &mut sc,
        ExprId(99_999),
        1,
        1
    ));
    assert!(mark_callee_body(&ctx, &dead, &mut sc, fx.e_blk, 1, 1));
    assert!(!mark_callee_body(&ctx, &dead, &mut sc, fx.e_blk, 1, 1));
    assert!(mark_callee_body(&ctx, &dead, &mut sc, fx.e_lam, 2, 2));
    assert!(!mark_callee_body(&ctx, &dead, &mut sc, fx.e_lam, 2, 2));

    sc.lambda_infos.insert(
        fx.e_lam,
        CryptoFnInfo {
            is_method: false,
            params: vec![(sb, Some(DefId(50_002)))],
            body: fx.e_lam,
            active_cs_mask: 0,
        },
    );
    set_target_active_mask(&mut sc, CalleeTarget::Lambda(fx.e_lam), 1);
    assert_eq!(
        lookup_target_info(&sc, CalleeTarget::Lambda(fx.e_lam)).map(|i| i.active_cs_mask),
        Some(1)
    );
}

#[test]
fn erased_remap_early_return_and_block_origin_coverage() {
    let ok_src = r#"
apply_fn(f: int -> int) -> int = f(1);
@erased
pure_remap_in_block_stmt() -> int {
    f = { _ = { 1 -> 2 } as k -> v into k -> v; (x: int) -> x + 1 };
    apply_fn(f)
}
"#;
    let mut int_ok = Interner::new();
    let p_ok = parse_module(FileId(0), ok_src, &mut int_ok);
    assert!(p_ok.errors.is_empty(), "{:?}", p_ok.errors);
    let rep_ok = check_unit_erased(&p_ok.arena, &p_ok.top_decls, &int_ok);
    assert!(rep_ok.is_ok(), "unexpected refusals: {:?}", rep_ok.refusals);

    let bad_src = r#"
imp_fn(x: int) -> int { println("impure"); x }
apply_fn(f: int -> int) -> int = f(1);
@erased
bad_remap_early_return(c: bool) -> (int -> int) {
    f = {
        _ = { 1 -> 2 } as k -> v into k -> { if c { return imp_fn; }; v };
        (x: int) -> x
    };
    _ = apply_fn(f);
    f
}
"#;
    let mut int_bad = Interner::new();
    let p_bad = parse_module(FileId(0), bad_src, &mut int_bad);
    assert!(p_bad.errors.is_empty(), "{:?}", p_bad.errors);
    let rep_bad = check_unit_erased(&p_bad.arena, &p_bad.top_decls, &int_bad);
    assert!(
        !rep_bad.is_ok(),
        "impure early return in remap stmt must fail closed"
    );
}
