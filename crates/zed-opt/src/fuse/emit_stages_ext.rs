//! FlatMap and `HighReindex` (with Entry-10 `is_affine` guard) stage emitters
//! backing [`super::emit_stages`].

use zed_hash::FxHashMap;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, NodeRemapInfo, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
    ZirWitnessDetail,
};

use crate::laws::clone::inline_region_filtered_with_map;
use crate::laws::index::{ModuleIndex, RewriteBatch};

use super::analyze::{CountedLoop, FlatMapShape};
use super::emit_common::eval_lambda_in_region;
use super::emit_stages::{
    FlatMapFrame, OpenFrame, StageCursor, lookup_mapped, open_filter_branches,
};

#[expect(
    clippy::too_many_arguments,
    reason = "flatMap stage lowers inner guarded Theta over sub_seq into outer accumulator stream"
)]
pub(crate) fn emit_flat_map_stage(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    idx: &ModuleIndex,
    cl: &CountedLoop,
    shape: &FlatMapShape,
    acc_facts: &[EdgeFact],
    cur: &mut StageCursor,
    span: Span,
) {
    let mut skip = cl.skip_nodes.clone();
    skip.push(shape.inner_outer);
    skip.push(shape.inner_cond_node);
    if let Some(ln) = shape.inner_len_node {
        skip.push(ln);
    }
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
    let mapped_sub = lookup_mapped(&val_map, batch, shape.sub_seq);
    emit_flat_map_inner_theta(
        module,
        batch,
        idx,
        shape,
        mapped_sub,
        &mut val_map,
        acc_facts,
        cur,
        span,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "inner flatMap Theta setup builds guard, loop region, element read, and frame push"
)]
fn emit_flat_map_inner_theta(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    idx: &ModuleIndex,
    shape: &FlatMapShape,
    mapped_sub: ValueId,
    val_map: &mut FxHashMap<ValueId, ValueId>,
    acc_facts: &[EdgeFact],
    cur: &mut StageCursor,
    span: Span,
) {
    let (inner_zero, inner_len, has_sub, skip_br, loop_br, it_body, it_params) =
        open_flat_map_header(
            module,
            batch,
            cur.region,
            mapped_sub,
            shape.sub_is_range,
            &cur.accs,
            acc_facts,
            span,
        );
    let j_param = it_params[0];
    let sub_elem_fact = match module.edge_fact(mapped_sub).map(|f| &f.ty) {
        Some(ZirType::Array(inner) | ZirType::Range(inner)) => EdgeFact::typed((**inner).clone()),
        _ => EdgeFact::default(),
    };
    let get_op = if shape.sub_is_range {
        PrimOp::RangeGet
    } else {
        PrimOp::ArrayGet
    };
    let (_, z_val) = batch.emit_prim(
        module,
        it_body,
        None,
        get_op,
        &[mapped_sub, j_param],
        sub_elem_fact,
        span,
    );
    inline_region_filtered_with_map(
        batch,
        module,
        idx,
        shape.inner_body,
        it_body,
        None,
        &[j_param, shape.inner_acc_param],
        &[
            (shape.inner_idx_param, j_param),
            (shape.inner_elem_val, z_val),
        ],
        &shape.inner_skip_nodes,
        val_map,
    );
    let mapped_y = lookup_mapped(val_map, batch, shape.inner_yielded);
    cur.frames
        .push(OpenFrame::FlatMapTheta(Box::new(FlatMapFrame {
            parent_region: cur.region,
            has_sub,
            skip_br,
            loop_br,
            inner_theta_body: it_body,
            inner_zero,
            inner_len,
            inner_idx_param: j_param,
            outer_accs: cur.accs.clone(),
        })));
    cur.region = it_body;
    cur.idx = j_param;
    cur.key = if shape.sub_is_range { z_val } else { j_param };
    cur.elem = mapped_y;
    cur.accs = it_params[1..].to_vec();
}

type FlatMapHeader = (
    ValueId,
    ValueId,
    ValueId,
    RegionId,
    RegionId,
    RegionId,
    Vec<ValueId>,
);

#[expect(
    clippy::too_many_arguments,
    reason = "flatMap header emits ArrayLen/RangeLen, guard Lt, skip/loop branches, and ThetaBody"
)]
fn open_flat_map_header(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    parent_region: RegionId,
    mapped_sub: ValueId,
    sub_is_range: bool,
    cur_accs: &[ValueId],
    acc_facts: &[EdgeFact],
    span: Span,
) -> FlatMapHeader {
    let int_fact = EdgeFact::typed(ZirType::Int);
    let len_op = if sub_is_range {
        PrimOp::RangeLen
    } else {
        PrimOp::ArrayLen
    };
    let (_, inner_len) = batch.emit_prim(
        module,
        parent_region,
        None,
        len_op,
        &[mapped_sub],
        int_fact.clone(),
        span,
    );
    let (_, inner_zero) = batch.emit_const(
        module,
        parent_region,
        None,
        ConstVal::Int(Int::zero()),
        int_fact.clone(),
        span,
    );
    let (_, has_sub) = batch.emit_prim(
        module,
        parent_region,
        None,
        PrimOp::Lt,
        &[inner_zero, inner_len],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    let (skip_br, loop_br) = open_filter_branches(module, batch, cur_accs);
    let mut it_facts = Vec::with_capacity(acc_facts.len() + 1);
    it_facts.push(int_fact);
    it_facts.extend(acc_facts.iter().cloned());
    let (it_body, it_params) = batch.create_region(module, RegionKind::ThetaBody, &it_facts);
    (
        inner_zero, inner_len, has_sub, skip_br, loop_br, it_body, it_params,
    )
}

/// Computes the remapped key for a `HighReindex` stage, strictly honoring the
/// §4.3 `is_affine` guard: linear affine stride arithmetic (`k * slope + offset`)
/// is emitted ONLY when `affine_stride_ok` is `true`; Entry-10 non-affine GF(2)
/// XOR bit-swizzles ALWAYS invoke exact `key_fn`.
#[expect(
    clippy::too_many_arguments,
    reason = "reindex key emitter inspects certificate affine eligibility before choosing stride vs closure"
)]
pub(crate) fn emit_reindex_key(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    idx: &ModuleIndex,
    dst_region: RegionId,
    cur_key: ValueId,
    key_fn: ValueId,
    info: &NodeRemapInfo,
    affine_stride_ok: bool,
    span: Span,
) -> ValueId {
    let key_is_int = module
        .edge_fact(cur_key)
        .is_some_and(|f| f.ty == ZirType::Int);
    if affine_stride_ok && let Some(cert) = info.cert.as_ref() {
        match &cert.detail {
            ZirWitnessDetail::Identity => return cur_key,
            ZirWitnessDetail::MonotoneIntAffine { slope, offset } if key_is_int => {
                return emit_affine_key(module, batch, dst_region, cur_key, slope, offset, span);
            }
            _ => {}
        }
    }
    eval_lambda_in_region(
        module,
        batch,
        idx,
        dst_region,
        key_fn,
        &[cur_key],
        EdgeFact::default(),
        span,
    )
}

fn emit_affine_key(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    dst_region: RegionId,
    cur_key: ValueId,
    slope: &Int,
    offset: &Int,
    span: Span,
) -> ValueId {
    let int_fact = EdgeFact::typed(ZirType::Int);
    let (_, c_slope) = batch.emit_const(
        module,
        dst_region,
        None,
        ConstVal::Int(slope.clone()),
        int_fact.clone(),
        span,
    );
    let (_, scaled) = batch.emit_prim(
        module,
        dst_region,
        None,
        PrimOp::Mul,
        &[cur_key, c_slope],
        int_fact.clone(),
        span,
    );
    if offset.is_zero() {
        return scaled;
    }
    let (_, c_off) = batch.emit_const(
        module,
        dst_region,
        None,
        ConstVal::Int(offset.clone()),
        int_fact.clone(),
        span,
    );
    batch
        .emit_prim(
            module,
            dst_region,
            None,
            PrimOp::Add,
            &[scaled, c_off],
            int_fact,
            span,
        )
        .1
}
