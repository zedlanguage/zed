//! Comprehensive unit & negative-control tests for `live_debug` (`nan_ops`,
//! `nan_trace`, `nan_origin`, and `LiveDebugSession`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int};
use zed_rt::{MockPortHost, PortCaps, ReplayWaveStamp};
use zed_span::{SourceMap, Span};
use zed_syntax::SyntaxMode;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind,
    ZirModule, ZirType,
};

use crate::port_replay::{ContinueTier, WaveBatch};
use crate::{CompileConfig, compile_source_with_mode};

use super::nan_ops::{TraceVal, canon_f64_bits, eval_trace_prim, prim_op_label, topo_sort_region};
use super::nan_trace::trace_module_entry;
use super::{
    FloatClass, LiveDebugConfig, LiveDebugError, LiveDebugSession, NanOriginConfig,
    ReplayContinueMode, continue_tier_label, inspect_nan_origin_source, inspect_nan_origin_unit,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn nan_ops_covers_all_prims_labels_canon_and_topo_edge_cases() -> TestRes {
    assert_eq!(TraceVal::Unit.as_f64(), None);
    assert_eq!(TraceVal::F64(1.5).as_f64(), Some(1.5));

    let f_ops = [
        (PrimOp::Add, vec![TraceVal::F64(2.0), TraceVal::F64(3.0)]),
        (PrimOp::Sub, vec![TraceVal::F64(5.0), TraceVal::F64(2.0)]),
        (PrimOp::Mul, vec![TraceVal::F64(2.0), TraceVal::F64(4.0)]),
        (PrimOp::Div, vec![TraceVal::F64(8.0), TraceVal::F64(2.0)]),
        (PrimOp::Mod, vec![TraceVal::F64(7.0), TraceVal::F64(3.0)]),
        (PrimOp::Pow, vec![TraceVal::F64(2.0), TraceVal::F64(3.0)]),
        (PrimOp::Neg, vec![TraceVal::F64(2.0)]),
        (PrimOp::Abs, vec![TraceVal::F64(-2.0)]),
        (PrimOp::CastToF64, vec![TraceVal::Int(4)]),
        (PrimOp::CastToF64, vec![TraceVal::F64(4.0)]),
        (PrimOp::CastToF32, vec![TraceVal::F64(4.0)]),
        (PrimOp::CastToF32, vec![TraceVal::Int(4)]),
        (PrimOp::Add, vec![TraceVal::Int(2), TraceVal::Int(3)]),
        (PrimOp::Sub, vec![TraceVal::Int(5), TraceVal::Int(2)]),
        (PrimOp::Mul, vec![TraceVal::Int(2), TraceVal::Int(3)]),
        (PrimOp::Eq, vec![TraceVal::F64(1.0), TraceVal::F64(1.0)]),
        (PrimOp::Ne, vec![TraceVal::F64(1.0), TraceVal::F64(2.0)]),
        (PrimOp::Lt, vec![TraceVal::F64(1.0), TraceVal::F64(2.0)]),
        (PrimOp::Le, vec![TraceVal::F64(1.0), TraceVal::F64(1.0)]),
        (PrimOp::Gt, vec![TraceVal::F64(2.0), TraceVal::F64(1.0)]),
        (PrimOp::Ge, vec![TraceVal::F64(2.0), TraceVal::F64(2.0)]),
        (PrimOp::Eq, vec![TraceVal::Int(1), TraceVal::Int(1)]),
        (PrimOp::Ne, vec![TraceVal::Int(1), TraceVal::Int(2)]),
        (PrimOp::Lt, vec![TraceVal::Int(1), TraceVal::Int(2)]),
        (PrimOp::Le, vec![TraceVal::Int(1), TraceVal::Int(1)]),
        (PrimOp::Gt, vec![TraceVal::Int(2), TraceVal::Int(1)]),
        (PrimOp::Ge, vec![TraceVal::Int(2), TraceVal::Int(2)]),
        (PrimOp::Not, vec![TraceVal::Bool(false)]),
        (
            PrimOp::And,
            vec![TraceVal::Bool(true), TraceVal::Bool(true)],
        ),
        (
            PrimOp::Or,
            vec![TraceVal::Bool(false), TraceVal::Bool(true)],
        ),
        (PrimOp::StrLen, vec![TraceVal::Unit]),
    ];
    for (op, args) in f_ops {
        let _ = eval_trace_prim(op, &args);
        assert!(!prim_op_label(op).is_empty());
    }
    assert!(matches!(
        eval_trace_prim(PrimOp::Ne, &[TraceVal::Int(1), TraceVal::Int(2)]),
        TraceVal::Bool(true)
    ));
    assert!(matches!(
        eval_trace_prim(PrimOp::Ne, &[TraceVal::Int(3), TraceVal::Int(3)]),
        TraceVal::Bool(false)
    ));
    assert_eq!(canon_f64_bits(f64::NAN), zed_rt::CANON_NAN_BITS);
    assert_eq!(canon_f64_bits(2.5), 2.5f64.to_bits());

    // topo_sort_region on missing region & empty module
    let m = ZirModule::new();
    assert!(topo_sort_region(&m, RegionId(99)).is_empty());
    Ok(())
}

#[test]
fn nan_trace_covers_consts_gamma_theta_else_params_and_errors() -> TestRes {
    let mut syms = Interner::new();
    let main_sym = syms.intern("main");
    let helper_sym = syms.intern("helper");
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    // Helper function with LoadParam + F32 const + Subnormal anomaly
    let (h_fid, h_reg, h_ps) = b.begin_function(
        helper_sym,
        &[ParamSpec::new(EdgeFact::typed(ZirType::F64))],
        false,
        sp,
    )?;
    let (_, lp) = b.emit_node(
        h_reg,
        NodeKind::LoadParam { index: 0 },
        &[],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, cf32) = b.emit_const(
        h_reg,
        ConstVal::F32(CanonF32::new(1.0)),
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, csub) = b.emit_const(
        h_reg,
        ConstVal::F64(CanonF64::new(5e-324)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, sum_h) = b.emit_prim(
        h_reg,
        PrimOp::Add,
        &[lp[0], cf32],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let _ = (h_ps, csub);
    b.set_region_results(h_reg, &[sum_h])?;

    // Entry with Unit/Bool/Int/F64 consts, Gamma (bool + int), Theta loop, ElseHandle, Apply
    let (m_fid, body, _) = b.begin_function(main_sym, &[], true, sp)?;
    b.set_entry(m_fid);
    let (_, _cu) = b.emit_const(body, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, cb) = b.emit_const(
        body,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, ci0) = b.emit_const(
        body,
        ConstVal::Int(Int::from(0)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cf0) = b.emit_const(
        body,
        ConstVal::F64(CanonF64::new(0.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;

    // Bool Gamma
    let (gf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, vgf) = b.emit_const(
        gf,
        ConstVal::F64(CanonF64::new(1.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    b.set_region_results(gf, &[vgf])?;
    let (gt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, vgt) = b.emit_const(
        gt,
        ConstVal::F64(CanonF64::new(2.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    b.set_region_results(gt, &[vgt])?;
    let (_, g_outs) = b.emit_gamma(
        body,
        cb,
        &[],
        &[gf, gt],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;

    // Int Gamma (3 branches, selects index 0)
    let (gi0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, vgi0) = b.emit_const(
        gi0,
        ConstVal::F64(CanonF64::new(3.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    b.set_region_results(gi0, &[vgi0])?;
    let (gi1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gi1, &[vgi0])?;
    let (gi2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gi2, &[vgi0])?;
    let (_, gi_outs) = b.emit_gamma(
        body,
        ci0,
        &[],
        &[gi0, gi1, gi2],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;

    // Theta loop: runs 2 iterations (i = 0 -> 1 -> stop)
    let (th_body, th_ps) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    let (_, c1) = b.emit_const(
        th_body,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c2) = b.emit_const(
        th_body,
        ConstVal::Int(Int::from(2)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, next_i) = b.emit_prim(
        th_body,
        PrimOp::Add,
        &[th_ps[0], c1],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, _anc_add) = b.emit_prim(
        th_body,
        PrimOp::Add,
        &[cf0, cf0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, cond) = b.emit_prim(
        th_body,
        PrimOp::Lt,
        &[next_i, c2],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(th_body, &[cond, next_i])?;
    let (_, _th_outs) =
        b.emit_theta(body, th_body, &[ci0], &[EdgeFact::typed(ZirType::Int)], sp)?;

    // ElseHandle wrapping body region
    let (eh_body, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, veh) = b.emit_const(
        eh_body,
        ConstVal::F64(CanonF64::new(4.0)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    b.set_region_results(eh_body, &[veh])?;
    let (eh_arm, _) = b.create_region(RegionKind::ElseHandler, &[])?;
    b.set_region_results(eh_arm, &[veh])?;
    let (_, eh_outs) = b.emit_else_handle(
        body,
        eh_body,
        &[],
        Some(eh_arm),
        &[],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;

    // Direct Apply to helper + 0.0 / 0.0 -> NaN
    let (_, h_outs) = b.emit_apply(
        body,
        zed_zir::ApplyTarget::Direct(h_fid),
        &[g_outs[0]],
        &[EdgeFact::typed(ZirType::F64)],
        sp,
    )?;
    let (_, nan_v) = b.emit_prim(
        body,
        PrimOp::Div,
        &[cf0, cf0],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let _ = (gi_outs, eh_outs, h_outs);
    b.set_region_results(body, &[nan_v])?;
    let module = b.finish();
    let smap = SourceMap::new();

    // Missing entry error + budget exceeded error + valid full trace
    assert_eq!(
        trace_module_entry(
            &module,
            &syms,
            &smap,
            FuncId(99),
            NanOriginConfig::enabled()
        ),
        Err(LiveDebugError::MissingEntry)
    );
    let tight = NanOriginConfig {
        enabled: true,
        track_anomalies: true,
        max_steps: 2,
    };
    assert!(matches!(
        trace_module_entry(&module, &syms, &smap, m_fid, tight),
        Err(LiveDebugError::TraceBudgetExceeded { .. })
    ));
    let rep = trace_module_entry(&module, &syms, &smap, m_fid, NanOriginConfig::enabled())?;
    assert!(rep.first_nan.is_some());
    assert!(rep.first_anomaly.is_some());
    assert_eq!(rep.final_class, Some(FloatClass::Nan));
    Ok(())
}

#[test]
fn nan_origin_and_live_debug_session_error_edges() -> TestRes {
    assert_eq!(FloatClass::classify(5e-324), FloatClass::Subnormal);
    for c in [
        FloatClass::Normal,
        FloatClass::Zero,
        FloatClass::Subnormal,
        FloatClass::Inf,
        FloatClass::Nan,
    ] {
        assert!(!c.as_str().is_empty());
    }
    assert!(!NanOriginConfig::default().enabled);
    assert_eq!(continue_tier_label(ContinueTier::ExactReuse), "exact_reuse");
    assert_eq!(
        continue_tier_label(ContinueTier::RecomputeDownstream),
        "recompute_downstream"
    );
    assert_eq!(
        continue_tier_label(ContinueTier::RequiresMigration),
        "requires_migration"
    );

    // inspect_nan_origin_source disabled + compile error + inspect_nan_origin_unit MissingZir/MissingEntry
    let dis = inspect_nan_origin_source(
        "a.zed",
        "main() -> int = 1;",
        NanOriginConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(!dis.enabled);
    assert!(matches!(
        inspect_nan_origin_source(
            "bad.zed",
            "main( ->",
            NanOriginConfig::enabled(),
            SyntaxMode::Legacy
        ),
        Err(LiveDebugError::CompileFailed { .. })
    ));
    let err_unit = compile_source_with_mode(
        "err.zed",
        "main( ->",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert_eq!(
        inspect_nan_origin_unit(&err_unit, NanOriginConfig::enabled()),
        Err(LiveDebugError::MissingZir)
    );
    let mut no_entry = compile_source_with_mode(
        "no_main.zed",
        "helper(x: int) -> int = x;",
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    if let Some(elab) = no_entry.staged.elaborated.as_mut() {
        elab.module.entry = None;
    }
    assert_eq!(
        inspect_nan_origin_unit(&no_entry, NanOriginConfig::enabled()),
        Err(LiveDebugError::MissingEntry)
    );

    // LiveDebugSession::default, EmptyTimeline, UnknownCheckpoint, CompileFailed, find_checkpoint_by_epoch
    let mut sess = LiveDebugSession::new(LiveDebugConfig::default());
    assert!(matches!(
        sess.apply_live_edit_and_resume(
            "a.zed",
            "main() -> int = 1;",
            ReplayContinueMode::Replay,
            &[],
            None
        ),
        Err(LiveDebugError::EmptyTimeline)
    ));
    assert!(matches!(
        sess.record_run(
            "bad.zed",
            "main( ->",
            1,
            &[],
            MockPortHost::new(PortCaps::stdio())
        ),
        Err(LiveDebugError::CompileFailed { .. })
    ));
    let w0 = WaveBatch {
        stamp: ReplayWaveStamp::new(10, 0),
        input_digest: 0,
        steps: Vec::new(),
    };
    let tl = sess.record_run(
        "ok.zed",
        "main() -> int = 1;",
        7,
        std::slice::from_ref(&w0),
        MockPortHost::new(PortCaps::stdio()),
    )?;
    assert!(tl.find_checkpoint_by_epoch(10).is_some());
    assert!(tl.find_checkpoint_by_epoch(999).is_none());
    assert!(matches!(
        sess.apply_live_edit_and_resume(
            "ok.zed",
            "main() -> int = 2;",
            ReplayContinueMode::Continue {
                checkpoint_wave: 999,
                new_schema_hash: 7,
                migration_ok: None,
            },
            std::slice::from_ref(&w0),
            None,
        ),
        Err(LiveDebugError::UnknownCheckpoint { wave: 999 })
    ));
    let cont_ok = sess.apply_live_edit_and_resume(
        "ok.zed",
        "main() -> int = 2;",
        ReplayContinueMode::Continue {
            checkpoint_wave: 0,
            new_schema_hash: 7,
            migration_ok: None,
        },
        std::slice::from_ref(&w0),
        Some(MockPortHost::new(PortCaps::stdio())),
    )?;
    assert!(cont_ok.render_json().contains("continue_tier"));
    assert!(
        sess.apply_live_edit_and_resume(
            "ok.zed",
            "main( -> broken",
            ReplayContinueMode::Replay,
            &[w0],
            None,
        )
        .is_err()
    );

    // Sandboxed stdio + pre-execution atomic schema migration rejection (`None` and `Some(false)`).
    let mut sb_sess = LiveDebugSession::new(LiveDebugConfig::default());
    let w_io = WaveBatch {
        stamp: ReplayWaveStamp::new(1, 0),
        input_digest: 11,
        steps: Vec::new(),
    };
    let _ = sb_sess.record_run(
        "io.zed",
        "main(m: MainArgs) {\n  m.stdout <- \"sandboxed\\n\";\n}\n",
        10,
        std::slice::from_ref(&w_io),
        MockPortHost::new(PortCaps::stdio()),
    )?;
    for mig in [None, Some(false)] {
        assert!(matches!(
            sb_sess.apply_live_edit_and_resume(
                "io.zed",
                "main(m: MainArgs) {\n  m.stdout <- \"never_executed\\n\";\n}\n",
                ReplayContinueMode::Continue {
                    checkpoint_wave: 1,
                    new_schema_hash: 99,
                    migration_ok: mig,
                },
                std::slice::from_ref(&w_io),
                None,
            ),
            Err(LiveDebugError::MigrationRejected { .. })
        ));
    }
    Ok(())
}
