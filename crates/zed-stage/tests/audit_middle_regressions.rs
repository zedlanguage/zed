//! Middle-end audit regression tests for `zed-stage`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::standard_prelude_with_collections;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::resolve_unit;
use zed_span::{FileId, Span};
use zed_stage::reactive::{ReactiveAction, ReactivityProfile, WaveRootSpec, plan_reactivity};
use zed_stage::{
    BtaSeeds, MixConfig, MixResidualCache, PeEvalOutcome, PureFnTable, ResidualReason, SpecArg,
    SpecId, StageLimits, compile_unit_interleaved, eval_r1_expr, mix_module,
};
use zed_syntax::ast::Decl;
use zed_syntax::parse_module;
use zed_zir::{
    ConstVal, CostHint, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, NodeKind,
    ParamSpec, PrimOp, RegionKind, ValueOrigin, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

/// BUG-01: `eval_shift_metered` must not fold `shr(a, b)` to `0`/`-1` when the
/// shift count `b` exceeds `max_pow_bits` under a tight memory budget yet is
/// strictly smaller than `a.bit_len()`.
#[test]
fn bug01_shr_tight_memory_budget_does_not_mis_fold_to_zero() -> TestRes {
    let mut interner = Interner::new();
    let src = "e = { big = shl(shl(1, 600000), 600000); shr(big, 1048577) };";
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let expr_id = parsed
        .top_decls
        .iter()
        .find_map(|&did| match parsed.arena.decl(did) {
            Some(Decl::Bind { value, .. }) => Some(*value),
            _ => None,
        })
        .ok_or("missing bind decl")?;
    let out = eval_r1_expr(
        &parsed.arena,
        &resolved,
        &interner,
        expr_id,
        &FastHashMap::default(),
        &PureFnTable::default(),
        StageLimits::default(),
    );
    match out {
        PeEvalOutcome::Residualized {
            reason: ResidualReason::MemoryLimitExceeded,
        } => {}
        other => {
            return Err(format!(
                "soundness violation for shr(2^1200000, 1048577): expected Residualized(MemoryLimitExceeded), got {other:?}"
            )
            .into());
        }
    }
    Ok(())
}

/// BUG-02: `#untrusted` parameters must never be specialized into `SpecId::Clone`
/// in AST call-site specialization (`spec`) or `spec_dedup`.
#[test]
fn bug02_untrusted_param_not_specialized() -> TestRes {
    let mut interner = Interner::new();
    let src = "\
target(u: int with taint(#untrusted), x: int) -> int = if u == 42 { x + 1 } else { x - 1 };
caller(x: int) -> int = target(42, x);
";
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(
        !staged.typed.has_errors(),
        "type errors: {:?}",
        staged.typed.diags
    );
    for outcome in &staged.spec.specs {
        if let Some(SpecArg::Const(_)) = outcome.projected_args.first() {
            return Err(format!(
                "untrusted parameter was specialized into clone {:?}: {:?}",
                outcome.id, outcome.projected_args
            )
            .into());
        }
    }
    for &target in staged.spec.callsite_targets.values() {
        if matches!(target, SpecId::Clone(_)) {
            return Err(format!(
                "callsite with untrusted parameter was redirected to specialized clone {target:?}"
            )
            .into());
        }
    }
    Ok(())
}

/// BUG-03: `mix::theta_unroll` must not rewind before materializing a non-Bool
/// constant continue value (which previously passed bogus `ValueId(0)` as the
/// `Gamma` predicate).
#[test]
fn bug03_theta_unroll_non_bool_const_cont_does_not_emit_bogus_pred() -> TestRes {
    let mut interner = Interner::new();
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("theta_non_bool_cont");
    let (_, body, params) =
        b.begin_function(f_sym, &[ParamSpec::new(int_f.clone())], true, span)?;
    let _p_x = params[0];
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::from(0)), int_f.clone(), span)?;

    let (theta_body, theta_params) =
        b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let carry = theta_params[0];
    let (_, c_non_bool) =
        b.emit_const(theta_body, ConstVal::Int(Int::from(7)), int_f.clone(), span)?;
    let (_, c_one) = b.emit_const(
        theta_body,
        ConstVal::Int(Int::from(53)),
        int_f.clone(),
        span,
    )?;
    let (_, next_carry) = b.emit_prim(
        theta_body,
        PrimOp::Add,
        &[carry, c_one],
        int_f.clone(),
        span,
    )?;
    b.set_region_results(theta_body, &[c_non_bool, next_carry])?;

    let (_, theta_outs) = b.emit_theta(body, theta_body, &[c0], &[int_f], span)?;
    b.set_region_results(body, &[theta_outs[0]])?;
    let module = b.finish();

    let mut cache = MixResidualCache::default();
    let out = mix_module(
        &module,
        &BtaSeeds::default(),
        &mut interner,
        MixConfig::default(),
        &mut cache,
    )?;
    let out_func = out
        .residual
        .residual_module
        .funcs
        .get(FuncId(0))
        .ok_or("missing func")?;
    let out_body = out
        .residual
        .residual_module
        .regions
        .get(out_func.body)
        .ok_or("missing body")?;
    let gamma_nid = out_body
        .nodes
        .iter()
        .copied()
        .find(|&nid| {
            matches!(
                out.residual.residual_module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::Gamma { .. })
            )
        })
        .ok_or("expected residual Gamma from non-Bool theta continue")?;
    let gamma_ins = out
        .residual
        .residual_module
        .node_inputs(gamma_nid)
        .ok_or("missing gamma inputs")?;
    let pred_vid = gamma_ins[0];
    let pred_origin = out
        .residual
        .residual_module
        .values
        .get(pred_vid)
        .ok_or("missing pred value")?
        .origin;
    let is_const_seven = matches!(
        pred_origin,
        ValueOrigin::NodeOutput { node, .. }
            if matches!(
                out.residual.residual_module.nodes.get(node).map(|n| n.kind),
                Some(NodeKind::Const(idx))
                    if matches!(
                        out.residual.residual_module.const_val(idx),
                        Some(ConstVal::Int(v)) if *v == Int::from(7)
                    )
            )
    );
    assert!(
        is_const_seven,
        "Gamma predicate must be materialized Const(7), got {pred_vid:?} with origin {pred_origin:?}"
    );
    Ok(())
}

/// BUG-04: `reactive::planner` must enforce `profile.max_untrusted_entries` on
/// untrusted finite-domain LUTs (Rule 2B) and static nodes (Rule 1).
#[test]
fn bug04_reactive_planner_blocks_untrusted_lut_when_cap_zero() -> TestRes {
    let mut interner = Interner::new();
    let span = Span::synthetic();
    let mut finite_int = EdgeFact::typed(ZirType::Int);
    finite_int.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(15),
    )));
    let mut expensive_int = EdgeFact::typed(ZirType::Int);
    expensive_int.cost = CostHint::WorkSpan {
        work_lb: 600,
        work_ub: 600,
        depth_ub: 64,
        alloc_bytes_ub: 0,
        super_constant: false,
    };
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("untrusted_lut");
    let (_, body, params) = b.begin_function(f_sym, &[ParamSpec::new(finite_int)], true, span)?;
    let p0 = params[0];
    let (_, c3) = b.emit_const(
        body,
        ConstVal::Int(Int::from(3)),
        EdgeFact::typed(ZirType::Int),
        span,
    )?;
    let (mul_nid, mul_out) = b.emit_prim(body, PrimOp::Mul, &[p0, c3], expensive_int, span)?;
    b.set_region_results(body, &[mul_out])?;
    let module = b.finish();

    let mut spec = WaveRootSpec::default();
    spec.untrusted_values.insert(p0);
    spec.wave_values.insert(p0);
    spec.finite_domain_cards.insert(mul_nid, 16);

    let mut profile = ReactivityProfile::throughput();
    profile.max_untrusted_entries = 0;

    let plan = plan_reactivity(&module, &spec, &profile)?;
    let mul_remark = plan
        .remarks
        .iter()
        .find(|r| r.node == mul_nid)
        .ok_or("missing remark for mul node")?;
    assert!(
        !matches!(mul_remark.action, ReactiveAction::EmitStaticLut { .. }),
        "untrusted node must not emit static LUT when max_untrusted_entries == 0, got {:?}",
        mul_remark.action
    );
    Ok(())
}
