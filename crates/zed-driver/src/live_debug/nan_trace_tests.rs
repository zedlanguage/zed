//! Unit tests for `live_debug::nan_trace` covering real source spans (line/col),
//! non-float entry returns, forwarded Gamma inputs, single-output Theta steps,
//! ancestor stack lookup, and defensive missing-ID / wildcard paths.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int};
use zed_span::{BytePos, SourceMap, Span};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, NodeKind, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ZirType,
};

use super::{
    FrameAction, TraceFrame, collect_region_results, finish_trace_frame, lookup_trace_val,
    make_frame, push_gamma_frame, step_trace_ctrl, step_trace_leaf, step_trace_node,
    trace_module_entry,
};
use crate::live_debug::nan_ops::TraceVal;
use crate::live_debug::{FloatClass, NanOriginConfig};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn nan_trace_real_source_spans_gamma_fwd_and_non_float_return() -> TestRes {
    // 1. Real SourceMap with non-synthetic Span on NaN-producing div node covers line/col closures.
    let mut sources = SourceMap::new();
    let src_text = "main() -> f64 =\n    0.0 / 0.0;\n";
    let fid = sources.add_file("nan_probe.zed", src_text)?;
    let div_span = Span::new(fid, BytePos(20), BytePos(29));

    let mut syms = Interner::new();
    let mut b = ModuleBuilder::new();
    let (main_fid, body, _) = b.begin_function(syms.intern("main"), &[], true, div_span)?;
    b.set_entry(main_fid);
    let (_, z1) = b.emit_const(
        body,
        ConstVal::F64(CanonF64::new(0.0)),
        EdgeFact::typed(ZirType::F64),
        div_span,
    )?;
    let (_, z2) = b.emit_const(
        body,
        ConstVal::F64(CanonF64::new(0.0)),
        EdgeFact::typed(ZirType::F64),
        div_span,
    )?;
    let (_, nan_v) = b.emit_prim(
        body,
        PrimOp::Div,
        &[z1, z2],
        EdgeFact::typed(ZirType::F64),
        div_span,
    )?;
    b.set_region_results(body, &[nan_v])?;
    let module = b.finish();

    let rep = trace_module_entry(
        &module,
        &syms,
        &sources,
        main_fid,
        NanOriginConfig::enabled(),
    )?;
    let origin = rep.first_nan.as_ref().ok_or("expected first_nan")?;
    assert_eq!(origin.line, 2);
    assert!(origin.col >= 1);
    assert_eq!(rep.final_class, Some(FloatClass::Nan));

    // 2. Non-float return with Str/Atom const + Gamma forwarding an input (args.len() > 1)
    //    and non-Bool/non-Int Gamma discriminant + empty-carried Theta + unknown Apply + PortCall.
    let mut b2 = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (m2, body2, _) = b2.begin_function(syms.intern("main2"), &[], true, sp)?;
    b2.set_entry(m2);
    let (_, str_v) = b2.emit_const(
        body2,
        ConstVal::Str("hi".to_owned()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (_, flag_v) = b2.emit_const(
        body2,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, int_v) = b2.emit_const(
        body2,
        ConstVal::Int(Int::from(7)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;

    // Gamma with 1 forwarded input (args = [flag_v, int_v] -> args.len() > 1)
    let (br_f, pf) = b2.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    b2.set_region_results(br_f, &[pf[0]])?;
    let (br_t, pt) = b2.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    // Reference outer `int_v` from inner non-call Gamma branch (exercises ancestor lookup!)
    let (_, sum_t) = b2.emit_prim(
        br_t,
        PrimOp::Add,
        &[pt[0], int_v],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b2.set_region_results(br_t, &[sum_t])?;
    let (_, g_outs) = b2.emit_gamma(
        body2,
        flag_v,
        &[int_v],
        &[br_f, br_t],
        &[EdgeFact::typed(ZirType::Int)],
        sp,
    )?;

    // Theta with 0 carried state (only 1 result = Bool(false))
    let (th_body, _) = b2.create_region(RegionKind::ThetaBody, &[])?;
    let (_, th_done) = b2.emit_const(
        th_body,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b2.set_region_results(th_body, &[th_done])?;
    let (_, _th_outs) = b2.emit_theta(body2, th_body, &[], &[], sp)?;

    let _ = str_v;
    b2.set_region_results(body2, &[g_outs[0]])?;
    let mod2 = b2.finish();
    let rep2 = trace_module_entry(&mod2, &syms, &sources, m2, NanOriginConfig::enabled())?;
    assert_eq!(rep2.final_bits, None);
    assert_eq!(rep2.final_class, None);
    Ok(())
}

#[test]
fn nan_trace_defensive_missing_ids_stack_lookup_and_ctrl_edges() -> TestRes {
    let syms = Interner::new();
    let sources = SourceMap::new();
    let b = ModuleBuilder::new();
    let module = b.finish();
    let cfg = NanOriginConfig::enabled();

    // 1. make_frame & collect_region_results on missing RegionId(99)
    let bad_frame = make_frame(
        &module,
        "missing".to_owned(),
        RegionId(99),
        &[],
        FrameAction::Root,
        false,
    );
    assert!(collect_region_results(&module, &bad_frame, &[]).is_empty());

    // 2. step_trace_node on missing NodeId(999) pushes frame back untouched.
    let mut stack = Vec::new();
    let mut stages = 0usize;
    let mut first_nan = None;
    let mut first_anom = None;
    step_trace_node(
        &module,
        &syms,
        &sources,
        cfg,
        bad_frame,
        NodeId(999),
        &mut stack,
        &mut stages,
        &mut first_nan,
        &mut first_anom,
    );
    assert_eq!(stack.len(), 1);

    // 3. step_trace_leaf wildcard arm + empty outputs (`outs = &[]`)
    let f_leaf = stack.pop().ok_or("expected frame")?;
    step_trace_leaf(
        &module,
        &sources,
        cfg,
        f_leaf,
        NodeId(0),
        NodeKind::Theta { body: RegionId(0) },
        &[],
        &[],
        &mut stack,
        &mut stages,
        &mut first_nan,
        &mut first_anom,
    );
    assert_eq!(stack.len(), 1);

    // 4. step_trace_ctrl: Direct Apply to missing FuncId(999), and wildcard NodeKind::PortCall.
    let f_ctrl = stack.pop().ok_or("expected frame")?;
    step_trace_ctrl(
        &module,
        &syms,
        f_ctrl,
        NodeKind::Apply {
            target: ApplyTarget::Direct(FuncId(999)),
        },
        &[],
        &[],
        &mut stack,
    );
    assert_eq!(stack.len(), 1);

    let f_ctrl2 = stack.pop().ok_or("expected frame")?;
    step_trace_ctrl(
        &module,
        &syms,
        f_ctrl2,
        NodeKind::PortCall {
            port: SymId(0),
            op: zed_zir::PortOp::Read,
        },
        &[],
        &[],
        &mut stack,
    );
    assert_eq!(stack.len(), 1);

    // 5. push_gamma_frame with non-Bool/non-Int discriminant (TraceVal::Unit) -> no frame pushed.
    let before = stack.len();
    push_gamma_frame(
        &module,
        "g".to_owned(),
        zed_zir::IdSpan { start: 0, len: 0 },
        &[TraceVal::Unit],
        Vec::new(),
        &mut stack,
    );
    assert_eq!(stack.len(), before);

    // 6. finish_trace_frame with empty stack for WriteOutputs and non-continuing ThetaStep.
    let mut empty_stack = Vec::new();
    let mut root_res = TraceVal::Unit;
    finish_trace_frame(
        &module,
        &mut empty_stack,
        "f",
        FrameAction::WriteOutputs {
            parent_outs: vec![ValueId(0)],
        },
        &[TraceVal::Int(1)],
        &mut root_res,
    );
    finish_trace_frame(
        &module,
        &mut empty_stack,
        "f",
        FrameAction::ThetaStep {
            body: RegionId(0),
            parent_outs: vec![ValueId(0)],
        },
        &[TraceVal::Bool(false)],
        &mut root_res,
    );

    // 7. lookup_trace_val stopping at `anc.is_call == true` and falling through to TraceVal::Unit.
    let call_anc = TraceFrame {
        func_name: "caller".to_owned(),
        region: RegionId(0),
        order: Vec::new(),
        cursor: 0,
        locals: FastHashMap::default(),
        action: FrameAction::Root,
        is_call: true,
    };
    let mid_non_call = TraceFrame {
        func_name: "mid".to_owned(),
        region: RegionId(1),
        order: Vec::new(),
        cursor: 0,
        locals: FastHashMap::default(),
        action: FrameAction::Root,
        is_call: false,
    };
    let inner = TraceFrame {
        func_name: "inner".to_owned(),
        region: RegionId(2),
        order: Vec::new(),
        cursor: 0,
        locals: FastHashMap::default(),
        action: FrameAction::Root,
        is_call: false,
    };
    assert!(matches!(
        lookup_trace_val(&inner, &[call_anc, mid_non_call], ValueId(77)),
        TraceVal::Unit
    ));
    Ok(())
}
