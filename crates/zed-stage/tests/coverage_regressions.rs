//! Targeted edge-case regression tests covering AST walking, transitive purity
//! across overloads/UFCS/indirect calls, DAG guard/alias/unannotated edges,
//! float/ZIR prim folding, and pipeline error/atom/1-arm narrowing paths.

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_stage::{
    PeEvalOutcome, PureFnTable, ResidualReason, StageLimits, build_residual_zir,
    compile_unit_interleaved, eval_r1_expr,
};
use zed_syntax::ast::{Decl, ExprId};
use zed_syntax::parse_module;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, Purity, RegionKind, ZirType,
};

#[test]
fn ast_walk_and_dag_build_cover_all_expr_stmt_decl_and_role_edges() {
    let mut interner = Interner::new();
    // Covers: Range, Lambda (with default), With, For (with guard), Stmt::Return,
    // Stmt::Decl (nested fn + bind), Overload resolution, FnGuard calling external
    // and same-SCC callees, unannotated FnBody/TopExpr deps, TypeAlias ref.
    let src = "\
type MyInt = int;
k = 3;
unann(x: int) = x + 1;
ann(x: int) -> int = x * 2;
ov(x: int) -> int = x + 1;
ov(x: bool) -> int = 0;
ext_guard(x: int) -> int = if ann(k) > 0 { x + 1 } else { x };
rec_guard(n: int) -> int = if n > 0 && rec_guard(n - 1) >= 0 { n } else { 0 };
call_unann(x: int) -> int = unann(x);
all_forms(a: int) -> int = {
  _ = 1..10;
  local r = { x: k };
  _ = r with { x = k };
  _ = (y: int = k) -> y + k;
  _ = for i in 1..5 where k > 0 { k };
  _ = a is MyInt;
  nested_fn(z: int = k) -> int = z + k;
  local nested_bind = k + 1;
  type LocalT = int;
  _ = ov(a);
  return nested_fn(nested_bind);
};
ann(1);
unann(2);
";
    let res = compile_unit_interleaved(FileId(30), src, &mut interner, StageLimits::default());
    // `all_forms` contains record/for so elaboration either returns Elab error or
    // type errors skip elaboration; either way DAG building + checking ran cleanly!
    assert!(res.is_ok() || matches!(res, Err(zed_stage::StageError::Elab(_))));
}

#[test]
fn purity_covers_overloads_ufcs_indirect_calls_and_pure_prelude() {
    let mut interner = Interner::new();
    let src = "\
pure_pre(x: int) -> int = abs(x);
ov_p(x: int) -> int = x + 1;
ov_p(x: bool) -> int = 0;
use_ov(x: int) -> int = ov_p(x);
int.m_imp() -> int = this + 1;
use_ufcs(x: int) -> int = x.m_imp();
use_indirect(f: (int) -> int, x: int) -> int = f(x);
use_paren_call(x: int) -> int = (pure_pre)(x);
use_unknown(x: int) -> int = missing_callee(x);
use_if_callee(x: int) -> int = (if true { pure_pre } else { pure_pre })(x);
";
    let parsed = parse_module(FileId(31), src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut table = PureFnTable::default();
    for &d in &parsed.top_decls {
        table.register_decl(&parsed.arena, &resolved, d);
    }
    table.finalize_transitive_purity(&parsed.arena, &resolved, &interner);

    let purity_at = |i: usize| {
        let d = resolved.decl_def(parsed.top_decls[i]).expect("def");
        table.purity.get(&d).copied()
    };
    assert_eq!(purity_at(0), Some(Purity::Pure));
    assert_eq!(purity_at(3), Some(Purity::Pure));
    assert_eq!(purity_at(5), Some(Purity::Impure));
    assert_eq!(purity_at(6), Some(Purity::Impure));
    assert_eq!(purity_at(7), Some(Purity::Pure));
    assert_eq!(purity_at(8), Some(Purity::Impure));
    assert_eq!(purity_at(9), Some(Purity::Impure));
}

#[test]
fn eval_ops_and_r1_cover_float_arith_f32_eq_mixed_labels_wildcards_and_prelude_labels() {
    let mut interner = Interner::new();
    let src = "\
sub(a: int, b: int) -> int = a - b;
e_fadd = 1.5 + 2.5;
e_fsub = 5.0 - 1.5;
e_fmul = 2.0 * 3.5;
e_f32eq = (1.5f32 == 1.5f32) && (1.5f32 != 2.5f32);
e_mix_lbl = sub(a: 10, 4);
e_pre_lbl = abs(x: -5);
e_wild = { _ = 1; 2 };
";
    let parsed = parse_module(FileId(32), src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut pure_fns = PureFnTable::default();
    for &d in &parsed.top_decls {
        pure_fns.register_decl(&parsed.arena, &resolved, d);
    }
    pure_fns.finalize_transitive_purity(&parsed.arena, &resolved, &interner);

    let known = FastHashMap::default();
    let lim = StageLimits::default();
    let eval_at = |idx: usize| {
        let value = match parsed.arena.decl(parsed.top_decls[idx]) {
            Some(Decl::Bind { value, .. }) => *value,
            _ => ExprId(u32::MAX),
        };
        assert_ne!(value, ExprId(u32::MAX));
        eval_r1_expr(
            &parsed.arena,
            &resolved,
            &interner,
            value,
            &known,
            &pure_fns,
            lim,
        )
    };
    assert_eq!(
        eval_at(1),
        PeEvalOutcome::Evaluated(ConstVal::F64(CanonF64::new(4.0)))
    );
    assert_eq!(
        eval_at(2),
        PeEvalOutcome::Evaluated(ConstVal::F64(CanonF64::new(3.5)))
    );
    assert_eq!(
        eval_at(3),
        PeEvalOutcome::Evaluated(ConstVal::F64(CanonF64::new(7.0)))
    );
    assert_eq!(eval_at(4), PeEvalOutcome::Evaluated(ConstVal::Bool(true)));
    assert_eq!(
        eval_at(5),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(6)))
    );
    assert_eq!(
        eval_at(6),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::NonStaticOperand
        }
    );
    assert_eq!(
        eval_at(7),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::NonStaticOperand
        }
    );
}

#[test]
fn pipeline_covers_poisoned_decls_arms_guards_cond_atoms_and_one_arm_narrow_else() {
    let mut interner = Interner::new();
    let src = "\
bad_fn(x: int) -> int = true;
bad_arm(x: int) -> int = if x > 0 { 1 + true } else { 0 };
bad_guard() -> int = if 42 { 1 } else { 2 };
cond_atom(x: int) = if (10 / x) == 0 { 1 } else { 2 };
one_arm_pruned(x: int[1..=5]) = if x > 10 { 1 };
1 + true;
";
    let staged = compile_unit_interleaved(FileId(33), src, &mut interner, StageLimits::default())
        .expect("returns StagedUnit");
    assert!(staged.typed.has_errors());
    assert!(staged.metrics.poisoned_nodes >= 3);
    assert!(staged.metrics.pruned_nodes >= 1);

    // Also test a clean unit with `cond_atom` + `one_arm_pruned` to check no errors
    let ok_src = "\
cond_atom(x: int) = if (10 / x) == 0 { 1 } else { 2 };
one_arm_pruned(x: int[1..=5]) = if x > 10 { 1 };
";
    let st_ok = compile_unit_interleaved(FileId(34), ok_src, &mut interner, StageLimits::default())
        .expect("ok");
    assert!(!st_ok.typed.has_errors());
    assert!(st_ok.metrics.pruned_nodes >= 1);
}

#[test]
fn residual_zir_folds_abs_and_or_and_rejects_outer_live_in_capture() {
    let mut interner = Interner::new();
    let f_ops = interner.intern("ops");
    let f_outer = interner.intern("outer");
    let f_cap = interner.intern("cap");
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // Function exercising PrimOp::Abs, PrimOp::And, PrimOp::Or constant folding
    let (r_ops, _) = b.create_region(RegionKind::Function, &[]).unwrap();
    let (_, cm5) = b
        .emit_const(
            r_ops,
            ConstVal::Int(Int::from(-5)),
            int_f.clone(),
            Span::synthetic(),
        )
        .unwrap();
    let (_, abs_v) = b
        .emit_prim(r_ops, PrimOp::Abs, &[cm5], int_f.clone(), Span::synthetic())
        .unwrap();
    let (_, ct) = b
        .emit_const(
            r_ops,
            ConstVal::Bool(true),
            bool_f.clone(),
            Span::synthetic(),
        )
        .unwrap();
    let (_, cf) = b
        .emit_const(
            r_ops,
            ConstVal::Bool(false),
            bool_f.clone(),
            Span::synthetic(),
        )
        .unwrap();
    let (_, and_v) = b
        .emit_prim(
            r_ops,
            PrimOp::And,
            &[ct, cf],
            bool_f.clone(),
            Span::synthetic(),
        )
        .unwrap();
    let (_, or_v) = b
        .emit_prim(r_ops, PrimOp::Or, &[and_v, ct], bool_f, Span::synthetic())
        .unwrap();
    let (_, tup_v) = b
        .emit_prim(
            r_ops,
            PrimOp::TupleMake,
            &[abs_v, or_v],
            EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Bool])),
            Span::synthetic(),
        )
        .unwrap();
    b.set_region_results(r_ops, &[tup_v]).unwrap();
    let _ = b
        .add_function(f_ops, r_ops, true, Span::synthetic())
        .unwrap();

    // Direct callee whose single PrimOp returns an outer-region value (must NOT fold!)
    let (r_out, p_out) = b
        .create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])
        .unwrap();
    let (r_cap, p_cap) = b
        .create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])
        .unwrap();
    let (_, add_cap) = b
        .emit_prim(
            r_cap,
            PrimOp::Add,
            &[p_cap[0], p_out[0]],
            int_f.clone(),
            Span::synthetic(),
        )
        .unwrap();
    b.set_region_results(r_cap, &[add_cap]).unwrap();
    let fid_cap = b
        .add_function(f_cap, r_cap, false, Span::synthetic())
        .unwrap();
    let (_, c1) = b
        .emit_const(
            r_out,
            ConstVal::Int(Int::from(1)),
            int_f.clone(),
            Span::synthetic(),
        )
        .unwrap();
    let (_, call_outs) = b
        .emit_apply(
            r_out,
            ApplyTarget::Direct(fid_cap),
            &[c1],
            std::slice::from_ref(&int_f),
            Span::synthetic(),
        )
        .unwrap();
    b.set_region_results(r_out, &[call_outs[0]]).unwrap();
    let _ = b
        .add_function(f_outer, r_out, true, Span::synthetic())
        .unwrap();

    // Build residual directly: outer-region ref fails structural validation,
    // so test both valid folding on a clean module and outer-capture rejection
    // inside a clean region where result value is owned by outer region!
    let mut b_clean = ModuleBuilder::new();
    let (rc, _) = b_clean.create_region(RegionKind::Function, &[]).unwrap();
    let (_, m5) = b_clean
        .emit_const(
            rc,
            ConstVal::Int(Int::from(-5)),
            int_f.clone(),
            Span::synthetic(),
        )
        .unwrap();
    let (_, av) = b_clean
        .emit_prim(rc, PrimOp::Abs, &[m5], int_f.clone(), Span::synthetic())
        .unwrap();
    let (_, bt) = b_clean
        .emit_const(
            rc,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .unwrap();
    let (_, bf) = b_clean
        .emit_const(
            rc,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .unwrap();
    let (_, a_and) = b_clean
        .emit_prim(
            rc,
            PrimOp::And,
            &[bt, bf],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .unwrap();
    let (_, a_or) = b_clean
        .emit_prim(
            rc,
            PrimOp::Or,
            &[a_and, bt],
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .unwrap();
    let (_, t_out) = b_clean
        .emit_prim(
            rc,
            PrimOp::TupleMake,
            &[av, a_or],
            EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Bool])),
            Span::synthetic(),
        )
        .unwrap();
    b_clean.set_region_results(rc, &[t_out]).unwrap();
    let _ = b_clean
        .add_function(f_ops, rc, true, Span::synthetic())
        .unwrap();
    let clean_res = build_residual_zir(&b_clean.finish(), &FastHashMap::default(), &interner)
        .expect("abs/and/or fold ok");
    assert_eq!(clean_res.folded_values, 3);

    // Outer-capture module is rejected (does NOT mis-fold and validation catches it)
    let bad_mod = b.finish();
    assert!(build_residual_zir(&bad_mod, &FastHashMap::default(), &interner).is_err());
}

#[test]
fn guard_pe_always_typechecks_condition_before_folding_pure_calls() {
    let mut interner = Interner::new();

    // Ill-typed refined argument in pure-call guard must be rejected (Rule 1).
    let bad_ref = "\
g(x: int[0..=5]) -> bool = true;
f() -> int = if g(99) { 1 } else { 2 };
";
    let st_ref =
        compile_unit_interleaved(FileId(35), bad_ref, &mut interner, StageLimits::default())
            .expect("returns StagedUnit");
    assert!(st_ref.typed.has_errors());
    assert!(st_ref.elaborated.is_none());

    // Short-circuit `false && (1 + true)` must still be typechecked before PE.
    let bad_sc = "f() -> int = if (false && (1 + true)) { 1 } else { 2 };\n";
    let st_sc = compile_unit_interleaved(FileId(36), bad_sc, &mut interner, StageLimits::default())
        .expect("returns StagedUnit");
    assert!(st_sc.typed.has_errors());
    assert!(st_sc.elaborated.is_none());

    // Valid pure-call guards check cleanly, fold via PE, and prune dead arms (0 checks).
    let ok_src = "\
g_true(x: int[0..=5]) -> bool = x <= 5;
g_false(x: int[0..=5]) -> bool = x > 5;
f_ok() -> int = if g_true(3) { 1 } else { 1 / 0 };
f_one() = if g_false(3) { 1 / 0 };
";
    let st_ok = compile_unit_interleaved(FileId(37), ok_src, &mut interner, StageLimits::default())
        .expect("ok");
    assert!(!st_ok.typed.has_errors());
    assert!(st_ok.elaborated.is_some());
    assert_eq!(st_ok.metrics.max_check_executions, 1);
    assert_eq!(st_ok.metrics.pruned_nodes, 2);
}

#[test]
fn string_interp_pe_folds_pure_holes_and_residualizes_overloads_and_atoms() {
    let mut interner = Interner::new();

    // 1. Pure prelude-only interpolation folds at compile time and prunes dead guard branch.
    let pure_src = "\
tag = \"zed\";
label(s: Utf8String) -> Utf8String = \"[${s}]\";
main() -> Utf8String = if label(tag) == \"[zed]\" { \"ok:${Utf8String(tag)}\" } else { \"bad\" };
";
    let st_pure =
        compile_unit_interleaved(FileId(38), pure_src, &mut interner, StageLimits::default())
            .expect("pure interp stages");
    assert!(!st_pure.typed.has_errors(), "{:?}", st_pure.typed.diags);
    assert!(st_pure.elaborated.is_some());
    assert!(st_pure.metrics.pruned_nodes >= 1);

    // 2. Impure `Utf8String` overload transitively marks caller impure; user overload residualizes cleanly.
    let impure_src = "\
Utf8String(n: int) -> Utf8String = { local r = { v: n }; if r.v > 0 { \"pos\" } else { \"neg\" } };
fmt_n(n: int) -> Utf8String = \"n=${n}\";
main() -> Utf8String = fmt_n(5);
";
    let st_imp = compile_unit_interleaved(
        FileId(39),
        impure_src,
        &mut interner,
        StageLimits::default(),
    )
    .expect("impure interp stages");
    assert!(!st_imp.typed.has_errors(), "{:?}", st_imp.typed.diags);
    assert!(st_imp.elaborated.is_some());

    // 3. Atom-valued hole residualizes safely without mis-folding.
    let atom_src = "\
maybe(b: bool) -> Utf8String | #err = if b { #err } else { \"ok\" };
main() -> Utf8String = (\"v=${maybe(true)}\") else #err -> \"caught\";
";
    let st_atom =
        compile_unit_interleaved(FileId(40), atom_src, &mut interner, StageLimits::default())
            .expect("atom interp stages");
    assert!(!st_atom.typed.has_errors(), "{:?}", st_atom.typed.diags);
    assert!(st_atom.elaborated.is_some());
}
