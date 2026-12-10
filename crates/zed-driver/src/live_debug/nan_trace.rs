//! Iterative topological ZIR numerical tracer backing `--debug-nan-origin`
//! (`R9-01b/live-debug`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_span::SourceMap;
use zed_zir::{ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, RegionId, ValueId, ZirModule};

use super::nan_ops::{TraceVal, canon_f64_bits, eval_trace_prim, prim_op_label, topo_sort_region};
use super::nan_origin::{FloatClass, NanOriginConfig, NanOriginReport, NanStageOrigin};
use crate::live_debug::LiveDebugError;

enum FrameAction {
    Root,
    WriteOutputs {
        parent_outs: Vec<ValueId>,
    },
    ThetaStep {
        body: RegionId,
        parent_outs: Vec<ValueId>,
    },
}

struct TraceFrame {
    func_name: String,
    region: RegionId,
    order: Vec<NodeId>,
    cursor: usize,
    locals: FastHashMap<ValueId, TraceVal>,
    action: FrameAction,
    is_call: bool,
}

pub(super) fn trace_module_entry(
    module: &ZirModule,
    interner: &Interner,
    sources: &SourceMap,
    entry: FuncId,
    config: NanOriginConfig,
) -> Result<NanOriginReport, LiveDebugError> {
    let Some(fdef) = module.funcs.get(entry) else {
        return Err(LiveDebugError::MissingEntry);
    };
    let fname = interner.resolve(fdef.name).unwrap_or("main").to_owned();
    let mut stack = vec![make_frame(
        module,
        fname,
        fdef.body,
        &[],
        FrameAction::Root,
        true,
    )];
    let mut steps = 0u64;
    let mut stages_evaluated = 0usize;
    let mut first_nan: Option<NanStageOrigin> = None;
    let mut first_anomaly: Option<NanStageOrigin> = None;
    let mut root_res = TraceVal::Unit;

    while let Some(mut frame) = stack.pop() {
        if frame.cursor >= frame.order.len() {
            let results = collect_region_results(module, &frame, &stack);
            finish_trace_frame(
                module,
                &mut stack,
                &frame.func_name,
                frame.action,
                &results,
                &mut root_res,
            );
            continue;
        }
        steps = steps.saturating_add(1);
        if steps > config.max_steps {
            return Err(LiveDebugError::TraceBudgetExceeded {
                max_steps: config.max_steps,
            });
        }
        let nid = frame.order[frame.cursor];
        frame.cursor += 1;
        step_trace_node(
            module,
            interner,
            sources,
            config,
            frame,
            nid,
            &mut stack,
            &mut stages_evaluated,
            &mut first_nan,
            &mut first_anomaly,
        );
    }

    let (final_bits, final_class) = match root_res {
        TraceVal::F64(x) => (Some(canon_f64_bits(x)), Some(FloatClass::classify(x))),
        _ => (None, None),
    };
    Ok(NanOriginReport {
        enabled: true,
        stages_evaluated,
        final_bits,
        final_class,
        first_nan,
        first_anomaly,
    })
}

fn make_frame(
    module: &ZirModule,
    func_name: String,
    region: RegionId,
    args: &[TraceVal],
    action: FrameAction,
    is_call: bool,
) -> TraceFrame {
    let mut locals = FastHashMap::default();
    if let Some(reg) = module.regions.get(region) {
        for (&pvid, &val) in reg.params.iter().zip(args.iter()) {
            locals.insert(pvid, val);
        }
    }
    let order = topo_sort_region(module, region);
    TraceFrame {
        func_name,
        region,
        order,
        cursor: 0,
        locals,
        action,
        is_call,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "advances one iterative ZIR trace step while recording NaN and anomaly origins"
)]
fn step_trace_node(
    module: &ZirModule,
    interner: &Interner,
    sources: &SourceMap,
    config: NanOriginConfig,
    frame: TraceFrame,
    nid: NodeId,
    stack: &mut Vec<TraceFrame>,
    stages: &mut usize,
    first_nan: &mut Option<NanStageOrigin>,
    first_anomaly: &mut Option<NanStageOrigin>,
) {
    let Some(node) = module.nodes.get(nid) else {
        stack.push(frame);
        return;
    };
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    let outs = module.node_outputs(nid).unwrap_or(&[]);
    match node.kind {
        NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Prim(_) => step_trace_leaf(
            module,
            sources,
            config,
            frame,
            nid,
            node.kind,
            ins,
            outs,
            stack,
            stages,
            first_nan,
            first_anomaly,
        ),
        kind => step_trace_ctrl(module, interner, frame, kind, ins, outs, stack),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "evaluates Const/LoadParam/Prim leaves and logs first NaN/anomaly origin"
)]
fn step_trace_leaf(
    module: &ZirModule,
    sources: &SourceMap,
    config: NanOriginConfig,
    mut frame: TraceFrame,
    nid: NodeId,
    kind: NodeKind,
    ins: &[ValueId],
    outs: &[ValueId],
    stack: &mut Vec<TraceFrame>,
    stages: &mut usize,
    first_nan: &mut Option<NanStageOrigin>,
    first_anomaly: &mut Option<NanStageOrigin>,
) {
    let (val, label, in_a, in_b) = match kind {
        NodeKind::Const(cid) => {
            let v = match module.const_val(cid) {
                Some(ConstVal::Unit) => TraceVal::Unit,
                Some(ConstVal::Bool(b)) => TraceVal::Bool(*b),
                Some(ConstVal::Int(n)) => n.to_i64().map_or(TraceVal::Other, TraceVal::Int),
                Some(ConstVal::F64(f)) => TraceVal::F64(f.get()),
                Some(ConstVal::F32(f)) => TraceVal::F64(f64::from(f.get())),
                _ => TraceVal::Other,
            };
            (v, "const", None, None)
        }
        NodeKind::LoadParam { index } => {
            let v = module
                .regions
                .get(frame.region)
                .and_then(|r| r.params.get(index as usize).copied())
                .map_or(TraceVal::Unit, |p| lookup_trace_val(&frame, stack, p));
            (v, "param", None, None)
        }
        NodeKind::Prim(op) => {
            let args: Vec<TraceVal> = ins
                .iter()
                .map(|&v| lookup_trace_val(&frame, stack, v))
                .collect();
            let v = eval_trace_prim(op, &args);
            let a = args.first().copied().and_then(TraceVal::as_f64);
            let b = args.get(1).copied().and_then(TraceVal::as_f64);
            (v, prim_op_label(op), a, b)
        }
        _ => (TraceVal::Other, "other", None, None),
    };
    if let TraceVal::F64(x) = val
        && label != "param"
    {
        *stages += 1;
        record_float_stage(
            module,
            sources,
            config,
            &frame.func_name,
            frame.region,
            nid,
            label,
            *stages - 1,
            in_a,
            in_b,
            x,
            first_nan,
            first_anomaly,
        );
    }
    if let Some(&o) = outs.first() {
        frame.locals.insert(o, val);
    }
    stack.push(frame);
}

fn step_trace_ctrl(
    module: &ZirModule,
    interner: &Interner,
    frame: TraceFrame,
    kind: NodeKind,
    ins: &[ValueId],
    outs: &[ValueId],
    stack: &mut Vec<TraceFrame>,
) {
    let args: Vec<TraceVal> = ins
        .iter()
        .map(|&v| lookup_trace_val(&frame, stack, v))
        .collect();
    let fname = frame.func_name.clone();
    let parent_outs = outs.to_vec();
    stack.push(frame);
    match kind {
        NodeKind::Gamma { branches } => {
            push_gamma_frame(module, fname, branches, &args, parent_outs, stack);
        }
        NodeKind::Theta { body } => {
            stack.push(make_frame(
                module,
                fname,
                body,
                &args,
                FrameAction::ThetaStep { body, parent_outs },
                false,
            ));
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            if let Some(callee) = module.funcs.get(fid) {
                let cname = interner.resolve(callee.name).unwrap_or("<fn>").to_owned();
                stack.push(make_frame(
                    module,
                    cname,
                    callee.body,
                    &args,
                    FrameAction::WriteOutputs { parent_outs },
                    true,
                ));
            }
        }
        NodeKind::ElseHandle { body, .. } => {
            stack.push(make_frame(
                module,
                fname,
                body,
                &args,
                FrameAction::WriteOutputs { parent_outs },
                false,
            ));
        }
        _ => {}
    }
}

fn push_gamma_frame(
    module: &ZirModule,
    fname: String,
    branches: zed_zir::IdSpan,
    args: &[TraceVal],
    parent_outs: Vec<ValueId>,
    stack: &mut Vec<TraceFrame>,
) {
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    let chosen = match args.first().copied() {
        Some(TraceVal::Bool(b)) if brs.len() == 2 => Some(usize::from(b)),
        Some(TraceVal::Int(i)) => usize::try_from(i).ok().filter(|&k| k < brs.len()),
        _ => None,
    };
    if let Some(bi) = chosen {
        let fwd = if args.len() > 1 { &args[1..] } else { &[] };
        stack.push(make_frame(
            module,
            fname,
            brs[bi],
            fwd,
            FrameAction::WriteOutputs { parent_outs },
            false,
        ));
    }
}

fn finish_trace_frame(
    module: &ZirModule,
    stack: &mut Vec<TraceFrame>,
    func_name: &str,
    action: FrameAction,
    results: &[TraceVal],
    root_res: &mut TraceVal,
) {
    match action {
        FrameAction::Root => {
            *root_res = results.first().copied().unwrap_or(TraceVal::Unit);
        }
        FrameAction::WriteOutputs { parent_outs } => {
            if let Some(parent) = stack.last_mut() {
                for (&oid, &val) in parent_outs.iter().zip(results.iter()) {
                    parent.locals.insert(oid, val);
                }
            }
        }
        FrameAction::ThetaStep { body, parent_outs } => {
            let cont = matches!(results.first(), Some(TraceVal::Bool(true)));
            let carried = if results.len() > 1 {
                &results[1..]
            } else {
                &[]
            };
            if cont {
                stack.push(make_frame(
                    module,
                    func_name.to_owned(),
                    body,
                    carried,
                    FrameAction::ThetaStep { body, parent_outs },
                    false,
                ));
            } else if let Some(parent) = stack.last_mut() {
                for (&oid, &val) in parent_outs.iter().zip(carried.iter()) {
                    parent.locals.insert(oid, val);
                }
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "records exact first NaN and numerical anomaly provenance with source line/col"
)]
fn record_float_stage(
    module: &ZirModule,
    sources: &SourceMap,
    config: NanOriginConfig,
    func_name: &str,
    region: RegionId,
    nid: NodeId,
    op_label: &'static str,
    stage_index: usize,
    in_a: Option<f64>,
    in_b: Option<f64>,
    out: f64,
    first_nan: &mut Option<NanStageOrigin>,
    first_anomaly: &mut Option<NanStageOrigin>,
) {
    let out_class = FloatClass::classify(out);
    let in_a_class = in_a.map_or(FloatClass::Zero, FloatClass::classify);
    let in_b_class = in_b.map_or(FloatClass::Zero, FloatClass::classify);
    let need_nan = out_class == FloatClass::Nan
        && first_nan.is_none()
        && in_a_class != FloatClass::Nan
        && in_b_class != FloatClass::Nan;
    let need_anom = config.track_anomalies
        && first_anomaly.is_none()
        && matches!(out_class, FloatClass::Inf | FloatClass::Subnormal);
    if !need_nan && !need_anom {
        return;
    }
    let (line, col) = module
        .node_spans
        .get(nid.0 as usize)
        .filter(|sp| !sp.is_synthetic())
        .and_then(|sp| sources.get(sp.file).map(|sf| sf.line_col(sp.start)))
        .map_or((0, 0), |lc| (lc.line as usize, lc.col as usize));
    let rec = NanStageOrigin {
        stage_index,
        func_name: func_name.to_owned(),
        node_id: nid,
        op_label,
        line,
        col,
        keypath: format!("fn:{func_name}/r{}/n{}", region.0, nid.0),
        in_a_bits: in_a.map_or(0, canon_f64_bits),
        in_b_bits: in_b.map_or(0, canon_f64_bits),
        out_bits: canon_f64_bits(out),
        in_a_class,
        in_b_class,
        out_class,
    };
    if need_nan {
        *first_nan = Some(rec.clone());
    }
    if need_anom {
        *first_anomaly = Some(rec);
    }
}

fn lookup_trace_val(frame: &TraceFrame, stack: &[TraceFrame], vid: ValueId) -> TraceVal {
    if let Some(&v) = frame.locals.get(&vid) {
        return v;
    }
    if !frame.is_call {
        for anc in stack.iter().rev() {
            if let Some(&v) = anc.locals.get(&vid) {
                return v;
            }
            if anc.is_call {
                break;
            }
        }
    }
    TraceVal::Unit
}

fn collect_region_results(
    module: &ZirModule,
    frame: &TraceFrame,
    stack: &[TraceFrame],
) -> Vec<TraceVal> {
    let Some(reg) = module.regions.get(frame.region) else {
        return Vec::new();
    };
    reg.results
        .iter()
        .map(|&vid| lookup_trace_val(frame, stack, vid))
        .collect()
}

#[cfg(test)]
#[path = "nan_trace_tests.rs"]
mod tests;
