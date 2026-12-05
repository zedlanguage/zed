//! Reverse-mode cotangent value representation, cotangent accumulator map,
//! type computation, materialization, and tuple packing/unpacking helpers.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;

use crate::ad_jvp::carrier::{
    ScalarCarrier, attach_not_diff_atom, is_differentiable_zir_type, tangent_zir_type,
};
use crate::ad_jvp::emit::JvpBuilder;
use crate::ad_jvp::zero::emit_zero_for_type;
use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, ZirType};
use crate::ir::{ConstVal, PrimOp, RegionId, RegionKind, ValueId};

use super::array_ops::{emit_is_nonempty_arr, emit_zero_array_by_len};
use super::cotan_add::emit_cotan_add;
use super::ctrl::VjpState;

/// Representation of a source value's accumulated reverse-mode cotangent.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CotanVal {
    /// No reverse contribution yet (additive zero).
    Zero,
    /// Discrete non-differentiable value whose cotangent is `()`.
    Unit,
    /// Materialized SSA cotangent value in the current reverse region.
    Val(ValueId),
}

/// Per-region cotangent accumulator mapping original [`ValueId`]s to their
/// running reverse-mode cotangent value and static [`ZirType`].
pub(crate) struct CotanMap {
    vals: FastHashMap<ValueId, CotanVal>,
    tys: FastHashMap<ValueId, ZirType>,
}

impl CotanMap {
    pub(crate) fn new() -> Self {
        Self {
            vals: FastHashMap::default(),
            tys: FastHashMap::default(),
        }
    }

    pub(crate) fn get(&self, orig: ValueId) -> (CotanVal, Option<&ZirType>) {
        let v = self.vals.get(&orig).copied().unwrap_or(CotanVal::Zero);
        (v, self.tys.get(&orig))
    }

    pub(crate) fn get_with_ty(
        &self,
        st: &VjpState<'_>,
        orig: ValueId,
        fallback_orig_ty: &ZirType,
    ) -> (CotanVal, ZirType) {
        let v = self.vals.get(&orig).copied().unwrap_or(CotanVal::Zero);
        let ty = match self.tys.get(&orig) {
            Some(t) => t.clone(),
            None => cotan_type_for(
                fallback_orig_ty,
                st.slice_has_kinks,
                st.config.not_diff_atom(),
            ),
        };
        (v, ty)
    }

    pub(crate) fn seed(&mut self, orig: ValueId, val: CotanVal, ty: ZirType) {
        self.vals.insert(orig, val);
        self.tys.insert(orig, ty);
    }

    /// Accumulates `contrib` (of type `contrib_ty`) into `orig`'s running cotangent.
    pub(crate) fn add_contrib(
        &mut self,
        st: &mut VjpState<'_>,
        rev_rid: RegionId,
        orig: ValueId,
        contrib: CotanVal,
        contrib_ty: ZirType,
        span: Span,
    ) {
        let orig_ty = st
            .src
            .edge_fact(orig)
            .map_or(ZirType::Unknown, |f| f.ty.clone());
        if !is_differentiable_zir_type(&orig_ty) {
            return;
        }
        match contrib {
            CotanVal::Zero => {
                st.stats.zero_cotangents_elided += 1;
            }
            CotanVal::Unit => {}
            CotanVal::Val(new_v) => {
                let existing = self.vals.get(&orig).copied().unwrap_or(CotanVal::Zero);
                match existing {
                    CotanVal::Zero | CotanVal::Unit => {
                        self.vals.insert(orig, CotanVal::Val(new_v));
                        self.tys.insert(orig, contrib_ty);
                    }
                    CotanVal::Val(old_v) => {
                        let old_ty = self.tys.get(&orig).unwrap_or(&contrib_ty).clone();
                        let (sum_v, sum_ty) = emit_cotan_add(
                            &mut st.builder,
                            rev_rid,
                            old_v,
                            &old_ty,
                            new_v,
                            &contrib_ty,
                            st.config.not_diff_atom(),
                            span,
                        );
                        self.vals.insert(orig, CotanVal::Val(sum_v));
                        self.tys.insert(orig, sum_ty);
                        st.stats.fanout_accumulations += 1;
                    }
                }
            }
        }
    }
}

/// Computes the canonical cotangent [`ZirType`] for a source type `orig_ty`,
/// attaching `| #notDifferentiable` at every differentiable scalar leaf iff
/// `may_kink` is `true`.
#[must_use]
pub(crate) fn cotan_type_for(
    orig_ty: &ZirType,
    may_kink: bool,
    not_diff_atom: Option<SymId>,
) -> ZirType {
    let base = tangent_zir_type(orig_ty);
    if may_kink {
        attach_not_diff_atom(base, not_diff_atom)
    } else {
        base
    }
}

/// Materializes `cotan` into a concrete [`ValueId`] of type `target_ty`.
pub(crate) fn materialize_cotan(
    builder: &mut JvpBuilder,
    region: RegionId,
    cotan: CotanVal,
    target_ty: &ZirType,
    span: Span,
) -> ValueId {
    match cotan {
        CotanVal::Val(v) => v,
        CotanVal::Unit => builder.emit_const_ty(region, ConstVal::Unit, ZirType::Unit, span),
        CotanVal::Zero => emit_zero_for_type(builder, region, target_ty, span),
    }
}

/// Materializes `cotan` using the live primal `primal_v` so any sparse empty
/// `Array` cotangent `[]` (top-level or nested inside `Tuple`/`Record`) is
/// dynamically zero-expanded to match `ArrayLen(primal_v)`.
pub(crate) fn materialize_cotan_for_primal(
    builder: &mut JvpBuilder,
    region: RegionId,
    cotan: CotanVal,
    target_ty: &ZirType,
    primal_v: ValueId,
    span: Span,
) -> ValueId {
    if cotan == CotanVal::Zero
        && let ZirType::Array(elem_ty) = target_ty
    {
        let len_v = builder.emit_prim_ty(region, PrimOp::ArrayLen, &[primal_v], ZirType::Int, span);
        return emit_zero_array_by_len(builder, region, len_v, elem_ty, span);
    }
    let mat = materialize_cotan(builder, region, cotan, target_ty, span);
    if !type_contains_array(target_ty) {
        return mat;
    }
    normalize_sparse_array_cotan(builder, region, mat, target_ty, primal_v, span)
}

fn type_contains_array(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Array(_) => return true,
            ZirType::Tuple(es) => stack.extend(es.iter()),
            ZirType::Record(fs) => stack.extend(fs.iter().map(|(_, t)| t)),
            _ => {}
        }
    }
    false
}

enum NormFrame {
    Visit(ValueId, ZirType, ValueId, ZirType),
    PackTuple(Vec<ZirType>),
    PackRecord(Vec<(SymId, ZirType)>),
}

fn normalize_sparse_array_cotan(
    builder: &mut JvpBuilder,
    region: RegionId,
    cotan_v: ValueId,
    ty: &ZirType,
    primal_v: ValueId,
    span: Span,
) -> ValueId {
    let primal_ty = if let Some(f) = builder.module().edge_fact(primal_v) {
        f.ty.clone()
    } else {
        ty.clone()
    };
    let mut stack = vec![NormFrame::Visit(cotan_v, ty.clone(), primal_v, primal_ty)];
    let mut vals: Vec<ValueId> = Vec::new();
    while let Some(frame) = stack.pop() {
        match frame {
            NormFrame::Visit(cv, cur_ty, pv, cur_pty) => {
                if !type_contains_array(&cur_ty) {
                    vals.push(cv);
                    continue;
                }
                match (&cur_ty, &cur_pty) {
                    (ZirType::Array(elem_ty), _) => {
                        vals.push(expand_empty_arr_cotan(
                            builder, region, cv, elem_ty, pv, span,
                        ));
                    }
                    (ZirType::Tuple(es), ZirType::Tuple(pes)) => {
                        push_norm_tuple(
                            builder, region, cv, es, pv, pes, &cur_pty, &mut stack, span,
                        );
                    }
                    (ZirType::Record(fs), ZirType::Record(pfs)) => {
                        push_norm_record(
                            builder, region, cv, fs, pv, pfs, &cur_pty, &mut stack, span,
                        );
                    }
                    _ => vals.push(cv),
                }
            }
            NormFrame::PackTuple(es) => pack_norm_tuple(builder, region, es, &mut vals, span),
            NormFrame::PackRecord(fs) => pack_norm_record(builder, region, fs, &mut vals, span),
        }
    }
    vals.pop().unwrap_or(cotan_v)
}

#[expect(clippy::too_many_arguments, reason = "tuple sparse-array normalizer")]
fn push_norm_tuple(
    builder: &mut JvpBuilder,
    region: RegionId,
    cv: ValueId,
    es: &[ZirType],
    pv: ValueId,
    pes: &[ZirType],
    cur_pty: &ZirType,
    stack: &mut Vec<NormFrame>,
    span: Span,
) {
    stack.push(NormFrame::PackTuple(es.to_vec()));
    for (i, et) in es.iter().enumerate().rev() {
        let ce = builder.emit_prim_ty(region, PrimOp::TupleGet(i as u32), &[cv], et.clone(), span);
        if type_contains_array(et) {
            let pet = pes.get(i).unwrap_or(et).clone();
            let pe =
                builder.emit_prim_ty(region, PrimOp::TupleGet(i as u32), &[pv], pet.clone(), span);
            stack.push(NormFrame::Visit(ce, et.clone(), pe, pet));
        } else {
            stack.push(NormFrame::Visit(ce, et.clone(), pv, cur_pty.clone()));
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "record sparse-array normalizer")]
fn push_norm_record(
    builder: &mut JvpBuilder,
    region: RegionId,
    cv: ValueId,
    fs: &[(SymId, ZirType)],
    pv: ValueId,
    pfs: &[(SymId, ZirType)],
    cur_pty: &ZirType,
    stack: &mut Vec<NormFrame>,
    span: Span,
) {
    stack.push(NormFrame::PackRecord(fs.to_vec()));
    for (k, ft) in fs.iter().rev() {
        let cf = builder.emit_prim_ty(region, PrimOp::RecordGet(*k), &[cv], ft.clone(), span);
        if type_contains_array(ft) {
            let pft = pfs
                .iter()
                .find(|(pk, _)| pk == k)
                .map(|(_, t)| t)
                .unwrap_or(ft)
                .clone();
            let pf = builder.emit_prim_ty(region, PrimOp::RecordGet(*k), &[pv], pft.clone(), span);
            stack.push(NormFrame::Visit(cf, ft.clone(), pf, pft));
        } else {
            stack.push(NormFrame::Visit(cf, ft.clone(), pv, cur_pty.clone()));
        }
    }
}

fn pack_norm_tuple(
    builder: &mut JvpBuilder,
    region: RegionId,
    es: Vec<ZirType>,
    vals: &mut Vec<ValueId>,
    span: Span,
) {
    let start = vals.len().saturating_sub(es.len());
    let elems = vals.split_off(start);
    vals.push(builder.emit_prim_ty(region, PrimOp::TupleMake, &elems, ZirType::Tuple(es), span));
}

fn pack_norm_record(
    builder: &mut JvpBuilder,
    region: RegionId,
    fs: Vec<(SymId, ZirType)>,
    vals: &mut Vec<ValueId>,
    span: Span,
) {
    let start = vals.len().saturating_sub(fs.len());
    let field_vals = vals.split_off(start);
    let mut args = Vec::with_capacity(fs.len() * 2);
    for ((k, _), fv) in fs.iter().zip(field_vals) {
        args.push(builder.emit_const_ty(region, ConstVal::Atom(*k), ZirType::Atom(Some(*k)), span));
        args.push(fv);
    }
    vals.push(builder.emit_prim_ty(region, PrimOp::RecordMake, &args, ZirType::Record(fs), span));
}

fn expand_empty_arr_cotan(
    builder: &mut JvpBuilder,
    region: RegionId,
    cv: ValueId,
    elem_ty: &ZirType,
    pv: ValueId,
    span: Span,
) -> ValueId {
    let arr_ty = ZirType::Array(Box::new(elem_ty.clone()));
    let len_p = builder.emit_prim_ty(region, PrimOp::ArrayLen, &[pv], ZirType::Int, span);
    let nonempty = emit_is_nonempty_arr(builder, region, cv, span);
    let specs = [
        ParamSpec::typed(None, arr_ty.clone()),
        ParamSpec::typed(None, ZirType::Int),
    ];
    let (br_zero, zp) = builder.create_region(RegionKind::GammaBranch, &specs);
    let z_arr = emit_zero_array_by_len(builder, br_zero, zp[1], elem_ty, span);
    builder.set_region_results(br_zero, &[z_arr]);
    let (br_live, lp) = builder.create_region(RegionKind::GammaBranch, &specs);
    builder.set_region_results(br_live, &[lp[0]]);
    builder.emit_gamma(
        region,
        nonempty,
        &[cv, len_p],
        &[br_zero, br_live],
        &[EdgeFact::typed(arr_ty)],
        span,
    )[0]
}

/// Packs `0`, `1`, or `>= 2` values into Zed's single-value layout:
/// `Unit` (0), `vals[0]` (1), or `TupleMake(vals)` (`>= 2`).
pub(crate) fn pack_tuple_values(
    builder: &mut JvpBuilder,
    region: RegionId,
    vals: &[ValueId],
    tys: &[ZirType],
    span: Span,
) -> (ValueId, ZirType) {
    match vals {
        [] => (
            builder.emit_const_ty(region, ConstVal::Unit, ZirType::Unit, span),
            ZirType::Unit,
        ),
        [single] => (*single, tys.first().cloned().unwrap_or(ZirType::Unit)),
        many => {
            let tup_ty = ZirType::Tuple(tys.to_vec());
            let tup = builder.emit_prim_ty(region, PrimOp::TupleMake, many, tup_ty.clone(), span);
            (tup, tup_ty)
        }
    }
}

/// Computes the packed [`ZirType`] matching [`pack_tuple_values`].
#[must_use]
pub(crate) fn packed_tuple_type(tys: &[ZirType]) -> ZirType {
    match tys {
        [] => ZirType::Unit,
        [single] => single.clone(),
        many => ZirType::Tuple(many.to_vec()),
    }
}

/// Unpacks a value previously packed by [`pack_tuple_values`] into `tys.len()` values.
pub(crate) fn unpack_tuple_values(
    builder: &mut JvpBuilder,
    region: RegionId,
    packed: ValueId,
    tys: &[ZirType],
    span: Span,
) -> Vec<ValueId> {
    match tys {
        [] => Vec::new(),
        [_single] => vec![packed],
        many => {
            let mut out = Vec::with_capacity(many.len());
            for (i, ty) in many.iter().enumerate() {
                let v = builder.emit_prim_ty(
                    region,
                    PrimOp::TupleGet(i as u32),
                    &[packed],
                    ty.clone(),
                    span,
                );
                out.push(v);
            }
            out
        }
    }
}

/// Checks whether a scalar carrier is exact or in `#reals` mode so zero cotangents can elide.
#[must_use]
pub(crate) fn can_elide_zero_cotan(st: &VjpState<'_>, carrier: ScalarCarrier) -> bool {
    !carrier.is_float() || st.config.mode == super::JvpMode::Reals
}
