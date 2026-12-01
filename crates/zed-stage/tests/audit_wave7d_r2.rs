//! Round-2 verification regression tests for `eval_r1` 3-way atom-param
//! bubbling (including omitted defaults and fail-closed aliases) and
//! cumulative `StageLimits::mem_limit_bytes` charging in `ResidualZir`.

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_stage::{
    PeEvalOutcome, PureFnTable, ResidualReason, StageLimits, StageTag,
    build_residual_zir_with_limits, eval_r1_expr,
};
use zed_syntax::ast::{Decl, ExprId};
use zed_syntax::parse_module;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, ZirType};

#[test]
fn eval_r1_atom_bubbling_rejects_mismatched_refined_union_alias_and_defaults() {
    let mut interner = Interner::new();
    let src = "\
type MyInt = int;
accept_ok(x: #ok) -> int = 7;
ignore_range(x: int[0..=10]) -> int = 7;
ignore_union(x: int | bool) -> int = 7;
ignore_ok_or_int(x: int | #ok) -> int = 7;
ignore_alias(x: MyInt) -> int = 7;
def_bubble(a: int = 1, b: int = #bad) -> int = a + b;
def_accept(x: #ok = #ok) -> int = 7;
def_unknown(x: MyInt = #bad) -> int = 7;
r_mismatch = accept_ok(#bad);
r_range = ignore_range(#bad);
r_union = ignore_union(#bad);
r_ok_or_int_bad = ignore_ok_or_int(#bad);
r_ok_or_int_ok = ignore_ok_or_int(#ok);
r_alias = ignore_alias(#bad);
r_def_bub = def_bubble();
r_def_acc = def_accept();
r_def_unk = def_unknown();
";
    let parsed = parse_module(FileId(307), src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut pf = PureFnTable::default();
    for &d in &parsed.top_decls {
        pf.register_decl(&parsed.arena, &resolved, d);
    }
    pf.finalize_transitive_purity(&parsed.arena, &resolved, &interner);

    let bad = ConstVal::Atom(interner.intern("bad"));
    let eval_at = |idx: usize| {
        let eid = match parsed.arena.decl(parsed.top_decls[idx]) {
            Some(Decl::Bind { value, .. }) => *value,
            _ => ExprId(u32::MAX),
        };
        eval_r1_expr(
            &parsed.arena,
            &resolved,
            &interner,
            eid,
            &FastHashMap::default(),
            &pf,
            StageLimits::default(),
        )
    };
    assert_eq!(eval_at(9), PeEvalOutcome::Evaluated(bad.clone()));
    assert_eq!(eval_at(10), PeEvalOutcome::Evaluated(bad.clone()));
    assert_eq!(eval_at(11), PeEvalOutcome::Evaluated(bad.clone()));
    assert_eq!(eval_at(12), PeEvalOutcome::Evaluated(bad.clone()));
    assert_eq!(
        eval_at(13),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(7)))
    );
    assert_eq!(
        eval_at(14),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::NonStaticOperand
        }
    );
    assert_eq!(eval_at(15), PeEvalOutcome::Evaluated(bad));
    assert_eq!(
        eval_at(16),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(7)))
    );
    assert_eq!(
        eval_at(17),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::NonStaticOperand
        }
    );
}

#[test]
fn residual_cumulative_mem_limit_caps_multiple_folded_pows() {
    let mut interner = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b
        .begin_function(
            interner.intern("multi_pow"),
            &[ParamSpec::new(int_f.clone())],
            true,
            Span::synthetic(),
        )
        .expect("fn");
    let (_, c2) = b
        .emit_const(
            body,
            ConstVal::Int(Int::from(2)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("2");
    let (_, c512) = b
        .emit_const(
            body,
            ConstVal::Int(Int::from(512)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("512");
    let mut pow_vals = Vec::new();
    let mut acc = params[0];
    for _ in 0..4 {
        let (_, pv) = b
            .emit_prim(
                body,
                PrimOp::Pow,
                &[c2, c512],
                int_f.clone(),
                Span::synthetic(),
            )
            .expect("pow");
        pow_vals.push(pv);
        let (_, next) = b
            .emit_prim(
                body,
                PrimOp::Add,
                &[acc, pv],
                int_f.clone(),
                Span::synthetic(),
            )
            .expect("add");
        acc = next;
    }
    b.set_region_results(body, &[acc]).expect("res");
    let module = b.finish();

    // Each 2^512 BigInt is 105 bytes (24B Box + 16B tag + 65B payload); mem_limit = 220 allows 2 folds, not 4.
    let limits = StageLimits {
        work_limit: 1_000,
        mem_limit_bytes: 220,
    };
    let res = build_residual_zir_with_limits(&module, &FastHashMap::default(), &interner, limits)
        .expect("cumulative mem_limit succeeds cleanly");
    assert!(matches!(
        res.side_table.get(pow_vals[0]),
        Some(StageTag::StaticConst(_))
    ));
    assert!(matches!(
        res.side_table.get(pow_vals[1]),
        Some(StageTag::StaticConst(_))
    ));
    assert_eq!(res.side_table.get(pow_vals[2]), Some(&StageTag::Dynamic));
    assert_eq!(res.side_table.get(pow_vals[3]), Some(&StageTag::Dynamic));
    let remaining_pows = res
        .residual_module
        .nodes
        .values()
        .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::Pow)))
        .count();
    assert_eq!(remaining_pows, 2);
}
