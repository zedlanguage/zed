//! Strictly iterative Weld stage-chain body emitter.
//!
//! Lowers arbitrary chains of `Map`, `FilterMap`, `FlatMap`, `HighReindex`
//! (with Entry-10 `is_affine` guard), and `HighDiscard` stages feeding any
//! [`TerminalBuilder`] into ONE fused `Theta` body using an explicit
//! `Vec<OpenFrame>` stack (zero native recursion).

use zed_hash::FxHashMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{
    EdgeFact, NodeKind, NodeRemapInfo, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
};

use crate::laws::clone::{
    inline_region_filtered, inline_region_filtered_with_map, set_region_results,
};
use crate::laws::index::{ModuleIndex, RewriteBatch};

use super::analyze::{AppShape, CountedLoop, FilterMapShape, LoopRole};
use super::emit_common::{emit_step_advance, emit_two_branch_gamma, eval_lambda_in_region};
use super::emit_stages_ext::{emit_flat_map_stage, emit_reindex_key};
use super::emit_terminal::{TerminalBuilder, emit_terminal_step};

/// One producer stage in a vertical fusion pipeline (ordered source -> consumer).
pub(crate) enum ProducerStage<'a> {
    ThetaApp(&'a CountedLoop),
    HighReindex {
        key_fn: ValueId,
        val_fn: Option<ValueId>,
        info: NodeRemapInfo,
        affine_stride_ok: bool,
        is_array_out: bool,
    },
    HighDiscard {
        pred_fn: ValueId,
        pred_arity: usize,
        is_array_out: bool,
    },
    HighWhereMap {
        map_fn: ValueId,
        map_arity: usize,
        skip_sym: SymId,
        is_array_out: bool,
    },
}

pub(crate) struct FlatMapFrame {
    pub(crate) parent_region: RegionId,
    pub(crate) has_sub: ValueId,
    pub(crate) skip_br: RegionId,
    pub(crate) loop_br: RegionId,
    pub(crate) inner_theta_body: RegionId,
    pub(crate) inner_zero: ValueId,
    pub(crate) inner_len: ValueId,
    pub(crate) inner_idx_param: ValueId,
    pub(crate) outer_accs: Vec<ValueId>,
}

pub(crate) enum OpenFrame {
    FilterGamma {
        parent_region: RegionId,
        sel: ValueId,
        skip_br: RegionId,
        keep_br: RegionId,
    },
    FlatMapTheta(Box<FlatMapFrame>),
}

pub(crate) fn lookup_mapped(
    val_map: &FxHashMap<ValueId, ValueId>,
    batch: &RewriteBatch,
    v: ValueId,
) -> ValueId {
    match val_map.get(&v) {
        Some(&mv) => mv,
        None => batch.resolve(v),
    }
}

pub(crate) struct StageCursor {
    pub(crate) region: RegionId,
    /// Ordinal loop index (`0..len-1`) passed to `ThetaLoop` `idx_param` (`arg_vals[0]`).
    pub(crate) idx: ValueId,
    /// Logical collection key passed to High-ZIR `Reindex`/`Discard`/`Group`/`MapSet`.
    pub(crate) key: ValueId,
    pub(crate) elem: ValueId,
    pub(crate) accs: Vec<ValueId>,
    pub(crate) frames: Vec<OpenFrame>,
}

/// Iteratively emits `stages` followed by `terminal` inside `outer_body`,
/// returning the updated accumulator values for the enclosing `Theta` loop.
#[expect(
    clippy::too_many_arguments,
    reason = "iterative stage emitter threads module, batch, index, cursor, stages, and span"
)]
pub(crate) fn emit_pipeline_body(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    idx: &ModuleIndex,
    outer_body: RegionId,
    init_idx: ValueId,
    init_key: ValueId,
    init_elem: ValueId,
    init_accs: &[ValueId],
    acc_facts: &[EdgeFact],
    stages: &[ProducerStage<'_>],
    terminal: &TerminalBuilder<'_>,
    span: Span,
) -> Vec<ValueId> {
    let mut cur = StageCursor {
        region: outer_body,
        idx: init_idx,
        key: init_key,
        elem: init_elem,
        accs: init_accs.to_vec(),
        frames: Vec::new(),
    };
    for stage in stages {
        apply_one_stage(module, batch, idx, stage, acc_facts, &mut cur, span);
    }
    let leaf_accs = emit_terminal_step(
        module, batch, idx, cur.region, cur.idx, cur.key, cur.elem, &cur.accs, terminal, span,
    );
    unwind_open_frames(module, batch, cur.frames, leaf_accs, acc_facts, span)
}

fn apply_one_stage(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    idx: &ModuleIndex,
    stage: &ProducerStage<'_>,
    acc_facts: &[EdgeFact],
    cur: &mut StageCursor,
    span: Span,
) {
    match stage {
        ProducerStage::ThetaApp(cl) => {
            emit_theta_app_stage(module, batch, idx, cl, acc_facts, cur, span);
        }
        ProducerStage::HighReindex {
            key_fn,
            val_fn,
            info,
            affine_stride_ok,
            ..
        } => {
            cur.key = emit_reindex_key(
                module,
                batch,
                idx,
                cur.region,
                cur.key,
                *key_fn,
                info,
                *affine_stride_ok,
                span,
            );
            if let Some(vf) = val_fn {
                cur.elem = eval_lambda_in_region(
                    module,
                    batch,
                    idx,
                    cur.region,
                    *vf,
                    &[cur.elem],
                    EdgeFact::default(),
                    span,
                );
            }
        }
        ProducerStage::HighDiscard {
            pred_fn,
            pred_arity,
            ..
        } => emit_high_discard_stage(module, batch, idx, *pred_fn, *pred_arity, cur, span),
        ProducerStage::HighWhereMap {
            map_fn,
            map_arity,
            skip_sym,
            ..
        } => emit_high_where_map_stage(
            module, batch, idx, *map_fn, *map_arity, *skip_sym, cur, span,
        ),
    }
}

fn emit_high_discard_stage(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    idx: &ModuleIndex,
    pred_fn: ValueId,
    pred_arity: usize,
    cur: &mut StageCursor,
    span: Span,
) {
    let args: &[ValueId] = if pred_arity == 2 {
        &[cur.key, cur.elem]
    } else {
        &[cur.elem]
    };
    let cond = eval_lambda_in_region(
        module,
        batch,
        idx,
        cur.region,
        pred_fn,
        args,
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    let (skip_br, keep_br) = open_filter_branches(module, batch, &cur.accs);
    cur.frames.push(OpenFrame::FilterGamma {
        parent_region: cur.region,
        sel: cond,
        skip_br,
        keep_br,
    });
    cur.region = keep_br;
}

#[expect(
    clippy::too_many_arguments,
    reason = "whereMap stage emitter threads module, batch, index, lambda, arity, skip atom, cursor, and span"
)]
fn emit_high_where_map_stage(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    idx: &ModuleIndex,
    map_fn: ValueId,
    map_arity: usize,
    skip_sym: SymId,
    cur: &mut StageCursor,
    span: Span,
) {
    let args: &[ValueId] = if map_arity == 2 {
        &[cur.key, cur.elem]
    } else {
        &[cur.elem]
    };
    let mapped = eval_lambda_in_region(
        module,
        batch,
        idx,
        cur.region,
        map_fn,
        args,
        EdgeFact::default(),
        span,
    );
    let (_, is_skip) = batch.emit_prim(
        module,
        cur.region,
        None,
        PrimOp::AtomIs(skip_sym),
        &[mapped],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    let (_, keep_cond) = batch.emit_prim(
        module,
        cur.region,
        None,
        PrimOp::Not,
        &[is_skip],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    let (skip_br, keep_br) = open_filter_branches(module, batch, &cur.accs);
    cur.frames.push(OpenFrame::FilterGamma {
        parent_region: cur.region,
        sel: keep_cond,
        skip_br,
        keep_br,
    });
    cur.region = keep_br;
    cur.elem = mapped;
}

fn unwind_open_frames(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    mut frames: Vec<OpenFrame>,
    mut leaf_accs: Vec<ValueId>,
    acc_facts: &[EdgeFact],
    span: Span,
) -> Vec<ValueId> {
    while let Some(frame) = frames.pop() {
        leaf_accs = match frame {
            OpenFrame::FilterGamma {
                parent_region,
                sel,
                skip_br,
                keep_br,
            } => {
                set_region_results(module, keep_br, leaf_accs);
                emit_two_branch_gamma(
                    module,
                    batch,
                    parent_region,
                    None,
                    sel,
                    skip_br,
                    keep_br,
                    acc_facts,
                    span,
                )
            }
            OpenFrame::FlatMapTheta(flat) => {
                unwind_flat_map_frame(module, batch, *flat, leaf_accs, acc_facts, span)
            }
        };
    }
    leaf_accs
}

fn unwind_flat_map_frame(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    frame: FlatMapFrame,
    leaf_accs: Vec<ValueId>,
    acc_facts: &[EdgeFact],
    span: Span,
) -> Vec<ValueId> {
    let FlatMapFrame {
        parent_region,
        has_sub,
        skip_br,
        loop_br,
        inner_theta_body,
        inner_zero,
        inner_len,
        inner_idx_param,
        outer_accs,
    } = frame;
    let (next_j, cont_j) = emit_step_advance(
        module,
        batch,
        inner_theta_body,
        inner_idx_param,
        inner_len,
        span,
    );
    let mut t_res = Vec::with_capacity(leaf_accs.len() + 2);
    t_res.push(cont_j);
    t_res.push(next_j);
    t_res.extend(leaf_accs);
    set_region_results(module, inner_theta_body, t_res);

    let mut t_in = Vec::with_capacity(outer_accs.len() + 1);
    t_in.push(inner_zero);
    t_in.extend_from_slice(&outer_accs);
    let mut t_facts = Vec::with_capacity(acc_facts.len() + 1);
    t_facts.push(EdgeFact::typed(ZirType::Int));
    t_facts.extend(acc_facts.iter().cloned());
    let (_, t_outs) = batch.emit_node(
        module,
        loop_br,
        None,
        NodeKind::Theta {
            body: inner_theta_body,
        },
        &t_in,
        &t_facts,
        span,
    );
    set_region_results(module, loop_br, t_outs[1..].to_vec());
    emit_two_branch_gamma(
        module,
        batch,
        parent_region,
        None,
        has_sub,
        skip_br,
        loop_br,
        acc_facts,
        span,
    )
}

pub(crate) fn open_filter_branches(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    cur_accs: &[ValueId],
) -> (RegionId, RegionId) {
    let (skip_br, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    set_region_results(module, skip_br, cur_accs.to_vec());
    let (keep_br, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    (skip_br, keep_br)
}

fn emit_theta_app_stage(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    idx: &ModuleIndex,
    cl: &CountedLoop,
    acc_facts: &[EdgeFact],
    cur: &mut StageCursor,
    span: Span,
) {
    if let LoopRole::Appender { shape, .. } = &cl.role {
        match shape {
            AppShape::Map { push_node, yielded } => {
                let mut skip = cl.skip_nodes.clone();
                skip.push(*push_node);
                cur.elem = inline_region_filtered(
                    batch,
                    module,
                    idx,
                    cl.theta_body,
                    cur.region,
                    None,
                    &[cur.idx, cl.acc_params[0]],
                    &[(cl.elem_val, cur.elem)],
                    &skip,
                    &[*yielded],
                )[0];
                // `ThetaApp(Map)` materializes a dense `Array` keyed by `0..len-1`.
                cur.key = cur.idx;
            }
            AppShape::FilterMap(fm) => {
                emit_filter_map_stage(module, batch, idx, cl, fm, cur, span);
            }
            AppShape::FlatMap(fm) => {
                emit_flat_map_stage(module, batch, idx, cl, fm, acc_facts, cur, span);
            }
        }
    }
}

fn emit_filter_map_stage(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    idx: &ModuleIndex,
    cl: &CountedLoop,
    shape: &FilterMapShape,
    cur: &mut StageCursor,
    span: Span,
) {
    let mut skip = cl.skip_nodes.clone();
    skip.push(shape.gamma_node);
    let mut val_map = FxHashMap::default();
    inline_region_filtered_with_map(
        batch,
        module,
        idx,
        cl.theta_body,
        cur.region,
        None,
        &[cur.idx, cl.acc_params[0]],
        &[(cl.elem_val, cur.elem)],
        &skip,
        &mut val_map,
    );
    let mapped_pred = lookup_mapped(&val_map, batch, shape.pred);
    let sel = if shape.invert_pred {
        batch
            .emit_prim(
                module,
                cur.region,
                None,
                PrimOp::Not,
                &[mapped_pred],
                EdgeFact::typed(ZirType::Bool),
                span,
            )
            .1
    } else {
        mapped_pred
    };
    let (skip_br, keep_br) = open_filter_branches(module, batch, &cur.accs);
    cur.frames.push(OpenFrame::FilterGamma {
        parent_region: cur.region,
        sel,
        skip_br,
        keep_br,
    });
    cur.region = keep_br;
    inline_region_filtered_with_map(
        batch,
        module,
        idx,
        shape.keep_branch,
        keep_br,
        None,
        &[],
        &[],
        &[shape.push_node],
        &mut val_map,
    );
    cur.elem = lookup_mapped(&val_map, batch, shape.yielded);
}
