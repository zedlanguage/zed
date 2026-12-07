//! Terminal consumer builder emitters (`ThetaLoop`, `PrefixScan`, `HighGroup`,
//! `HighAppender`) invoked at the leaf of [`super::emit_stages::emit_pipeline_body`].

use zed_span::Span;
use zed_zir::{EdgeFact, IdSpan, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule};

use crate::laws::clone::{inline_region_filtered, set_region_results};
use crate::laws::index::{ModuleIndex, RewriteBatch};

use super::analyze::CountedLoop;
use super::emit_common::eval_lambda_in_region;

/// Boxed payload for [`TerminalBuilder::PrefixScan`] (keeps enum compact).
pub(crate) struct ScanTerminalSpec {
    pub(crate) step_fn: ValueId,
    pub(crate) exclusive: bool,
    pub(crate) acc_fact: EdgeFact,
    pub(crate) arr_fact: EdgeFact,
}

/// Boxed payload for [`TerminalBuilder::HighGroup`] (keeps enum compact).
pub(crate) struct GroupTerminalSpec {
    pub(crate) key_fn: ValueId,
    pub(crate) key_arity: usize,
    pub(crate) key_fact: EdgeFact,
    pub(crate) bucket_fact: EdgeFact,
    pub(crate) map_fact: EdgeFact,
}

/// Terminal consumer builder step executed at the innermost active stage region.
pub(crate) enum TerminalBuilder<'a> {
    ThetaLoop(&'a CountedLoop),
    PrefixScan(Box<ScanTerminalSpec>),
    HighGroup(Box<GroupTerminalSpec>),
    HighAppender {
        is_map_out: bool,
        out_fact: Box<EdgeFact>,
    },
}

#[expect(
    clippy::too_many_arguments,
    reason = "terminal builder step dispatches across Theta, PrefixScan, Group, and HighAppender"
)]
pub(crate) fn emit_terminal_step(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    idx: &ModuleIndex,
    region: RegionId,
    cur_idx: ValueId,
    cur_key: ValueId,
    cur_elem: ValueId,
    cur_accs: &[ValueId],
    terminal: &TerminalBuilder<'_>,
    span: Span,
) -> Vec<ValueId> {
    match terminal {
        TerminalBuilder::ThetaLoop(cl) => {
            let mut args = Vec::with_capacity(cur_accs.len() + 1);
            args.push(cur_idx);
            args.extend_from_slice(cur_accs);
            inline_region_filtered(
                batch,
                module,
                idx,
                cl.theta_body,
                region,
                None,
                &args,
                &[(cl.elem_val, cur_elem)],
                &cl.skip_nodes,
                &cl.acc_nexts,
            )
        }
        TerminalBuilder::PrefixScan(spec) => {
            emit_scan_terminal(module, batch, idx, region, cur_elem, cur_accs, spec, span)
        }
        TerminalBuilder::HighGroup(spec) => emit_group_terminal(
            module,
            batch,
            idx,
            region,
            cur_key,
            cur_elem,
            cur_accs[0],
            spec,
            span,
        ),
        TerminalBuilder::HighAppender {
            is_map_out,
            out_fact,
        } => emit_high_app_terminal(
            module,
            batch,
            region,
            cur_key,
            cur_elem,
            cur_accs[0],
            *is_map_out,
            out_fact,
            span,
        ),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "scan terminal emits inclusive or exclusive sequence scan step"
)]
fn emit_scan_terminal(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    idx: &ModuleIndex,
    region: RegionId,
    cur_elem: ValueId,
    cur_accs: &[ValueId],
    spec: &ScanTerminalSpec,
    span: Span,
) -> Vec<ValueId> {
    if spec.exclusive {
        let (_, next_arr) = batch.emit_prim(
            module,
            region,
            None,
            PrimOp::ArrayPush,
            &[cur_accs[1], cur_accs[0]],
            spec.arr_fact.clone(),
            span,
        );
        let next_a = eval_lambda_in_region(
            module,
            batch,
            idx,
            region,
            spec.step_fn,
            &[cur_accs[0], cur_elem],
            spec.acc_fact.clone(),
            span,
        );
        vec![next_a, next_arr]
    } else {
        let next_a = eval_lambda_in_region(
            module,
            batch,
            idx,
            region,
            spec.step_fn,
            &[cur_accs[0], cur_elem],
            spec.acc_fact.clone(),
            span,
        );
        let (_, next_arr) = batch.emit_prim(
            module,
            region,
            None,
            PrimOp::ArrayPush,
            &[cur_accs[1], next_a],
            spec.arr_fact.clone(),
            span,
        );
        vec![next_a, next_arr]
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "high group terminal builds MapGet + ElseHandle + ArrayPush + MapSet bucket update"
)]
fn emit_group_terminal(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    idx: &ModuleIndex,
    region: RegionId,
    cur_key: ValueId,
    cur_elem: ValueId,
    cur_map: ValueId,
    spec: &GroupTerminalSpec,
    span: Span,
) -> Vec<ValueId> {
    let args: &[ValueId] = if spec.key_arity == 2 {
        &[cur_key, cur_elem]
    } else {
        &[cur_elem]
    };
    let gk = eval_lambda_in_region(
        module,
        batch,
        idx,
        region,
        spec.key_fn,
        args,
        spec.key_fact.clone(),
        span,
    );
    let bucket =
        emit_lookup_or_empty_bucket(module, batch, region, cur_map, gk, &spec.bucket_fact, span);
    let (_, next_bucket) = batch.emit_prim(
        module,
        region,
        None,
        PrimOp::MapSet,
        &[bucket, cur_key, cur_elem],
        spec.bucket_fact.clone(),
        span,
    );
    let (_, next_map) = batch.emit_prim(
        module,
        region,
        None,
        PrimOp::MapSet,
        &[cur_map, gk, next_bucket],
        spec.map_fact.clone(),
        span,
    );
    vec![next_map]
}

fn emit_lookup_or_empty_bucket(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    region: RegionId,
    cur_map: ValueId,
    gk: ValueId,
    bucket_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    let (eb, _) = batch.create_region(module, RegionKind::ElseBody, &[]);
    let (_, got) = batch.emit_prim(
        module,
        eb,
        None,
        PrimOp::MapGet,
        &[cur_map, gk],
        EdgeFact::default(),
        span,
    );
    set_region_results(module, eb, vec![got]);
    let (def_h, _) = batch.create_region(module, RegionKind::ElseHandler, &[EdgeFact::default()]);
    let (_, empty_b) = batch.emit_prim(
        module,
        def_h,
        None,
        PrimOp::MapMake,
        &[],
        bucket_fact.clone(),
        span,
    );
    set_region_results(module, def_h, vec![empty_b]);
    batch
        .emit_node(
            module,
            region,
            None,
            NodeKind::ElseHandle {
                body: eb,
                arms: IdSpan::new(0, 0),
                default_arm: Some(def_h),
            },
            &[],
            std::slice::from_ref(bucket_fact),
            span,
        )
        .1[0]
}

#[expect(
    clippy::too_many_arguments,
    reason = "high appender terminal emits MapSet for maps and ArrayPush for sequences"
)]
fn emit_high_app_terminal(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    region: RegionId,
    cur_key: ValueId,
    cur_elem: ValueId,
    cur_acc: ValueId,
    is_map_out: bool,
    out_fact: &EdgeFact,
    span: Span,
) -> Vec<ValueId> {
    let (op, args): (PrimOp, &[ValueId]) = if is_map_out {
        (PrimOp::MapSet, &[cur_acc, cur_key, cur_elem])
    } else {
        (PrimOp::ArrayPush, &[cur_acc, cur_elem])
    };
    vec![
        batch
            .emit_prim(module, region, None, op, args, out_fact.clone(), span)
            .1,
    ]
}
