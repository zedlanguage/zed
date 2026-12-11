//! Unit tests exercising fail-closed AD finalization error paths in [`super`].

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::ExprId;
use zed_types::TypeId;
use zed_zir::{EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, VjpConfig, ZirError, ZirType};

use crate::ad::wire::{AdCallPlan, AdInvokeMode, AdSurfaceKind, AdTarget};
use crate::elab::ElabError;
use crate::elab::lower_ad::PendingAdElab;

use super::{ad_plan_err, finalize_pending_ad_sites, splice_eager_vjp};

fn dummy_plan(kind: AdSurfaceKind) -> AdCallPlan {
    AdCallPlan {
        kind,
        mode: AdInvokeMode::Applied,
        target: AdTarget::InlineLambda(ExprId(0)),
        target_expr: ExprId(0),
        arg_exprs: Vec::new(),
        arg_tys: Vec::new(),
        param_tys: Vec::new(),
        ret_ty: TypeId(0),
        result_ty: TypeId(0),
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        may_kink: false,
        span: Span::synthetic(),
    }
}

#[test]
fn ad_fin_error_paths_propagate_structured_invalid_attached_plan() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f64_fact = EdgeFact::typed(ZirType::F64);

    // `ad_plan_err` wraps any Display error into `InvalidAttachedPlan`.
    let wrapped: Result<(), ElabError> = ad_plan_err(Err("boom"), "ad_jvp", FuncId(7));
    assert!(matches!(
        wrapped,
        Err(ElabError::Zir(ZirError::InvalidAttachedPlan {
            kind: "ad_jvp",
            index: 7,
            ..
        }))
    ));

    // Out-of-bounds primal function fails closed in `finalize_pending_ad_sites`.
    let mut empty_mod = ModuleBuilder::new().finish();
    let bad_entry = PendingAdElab {
        ad_fid: FuncId(0),
        primal_fid: FuncId(99),
        plan: dummy_plan(AdSurfaceKind::Jvp),
    };
    let err = finalize_pending_ad_sites(&mut empty_mod, &[bad_entry], None, &interner).unwrap_err();
    assert!(matches!(err, ElabError::Zir(_)));

    // Build a module whose primal function uses a non-differentiable prim (`SeqConcat`) so
    // `jvp_function` fails closed via `ad_plan_err`.
    let mut b = ModuleBuilder::new();
    let s_fact = EdgeFact::typed(ZirType::Unknown);
    let (primal_fid, p_rid, ps) = b
        .begin_function(
            interner.intern("bad_primal"),
            &[ParamSpec::new(s_fact.clone())],
            false,
            sp,
        )
        .expect("primal fn");
    let (_, out) = b
        .emit_prim(p_rid, PrimOp::SeqConcat, &[ps[0], ps[0]], s_fact, sp)
        .expect("seq concat");
    b.set_region_results(p_rid, &[out]).expect("primal res");
    let (ad_fid, a_rid, aps) = b
        .begin_function(
            interner.intern("ad_stub"),
            &[ParamSpec::new(f64_fact)],
            false,
            sp,
        )
        .expect("ad fn");
    b.set_region_results(a_rid, &[aps[0]]).expect("ad res");
    let mut zir_mod = b.finish();

    let jvp_entry = PendingAdElab {
        ad_fid,
        primal_fid,
        plan: dummy_plan(AdSurfaceKind::Jvp),
    };
    let jvp_err =
        finalize_pending_ad_sites(&mut zir_mod, &[jvp_entry], None, &interner).unwrap_err();
    assert!(matches!(
        jvp_err,
        ElabError::Zir(ZirError::InvalidAttachedPlan { kind: "ad_jvp", .. })
    ));

    // Direct `splice_eager_vjp` error path on out-of-bounds `sub_root`.
    let mut helper_sym = 1000u32;
    let sub_mod = ModuleBuilder::new().finish();
    let vjp_cfg = VjpConfig::strict_ieee(SymId(0));
    let vjp_err = splice_eager_vjp(
        &mut zir_mod,
        &sub_mod,
        (ad_fid, FuncId(42)),
        false,
        &vjp_cfg,
        &mut helper_sym,
    )
    .unwrap_err();
    assert!(matches!(
        vjp_err,
        ElabError::Zir(ZirError::InvalidAttachedPlan { kind: "ad_vjp", .. })
    ));
}
