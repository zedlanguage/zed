//! Live Cranelift 128-bit SIMD (`F64X2`, `F32X4`, `I64X2`) Horizontal SLP
//! Lowering (`Wave O4-A / P1-1`, `#![forbid(unsafe_code)]`).
//!
//! Lowers straight-line, dependency-free, profitable SLP trees directly inside
//! [`crate::ssa_lower::lower_region_outcome`] to strict-IEEE Cranelift 128-bit
//! SIMD instructions (`fadd`/`fsub`/`fmul`/`fdiv`/`sqrt`/`fneg`/`fabs` on
//! `F64X2`/`F32X4`; `iadd`/`isub`/`imul`/`ineg`/`band`/`bor`/`bxor` on `I64X2`)
//! with zero FMA contraction, zero reassociation, `@cryptosafe` float/div/sqrt
//! exclusion, and strict `elide_overflow` gating for `I64X2`.

#![forbid(unsafe_code)]

mod mem;
mod plan;
mod schedule;

use cranelift_codegen::ir::{
    ConstantData, ExternalName, GlobalValueData, InstBuilder, Type, Value, types,
};
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{ConstVal, NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr};
use crate::ssa_entry::intern_blob_in_func;
use crate::ssa_lower::FuncLowerCtx;

pub(crate) use plan::build_region_slp_plan;

/// Side-effect-free operation lowered by horizontal 128-bit SIMD SLP.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum SlpCgOp {
    Add,
    Sub,
    Mul,
    Div,
    Sqrt,
    Neg,
    Abs,
    BitAnd,
    BitOr,
    BitXor,
    VecLoad,
    VecStore,
}

impl SlpCgOp {
    #[inline]
    pub(super) const fn arity(self) -> usize {
        match self {
            Self::Sqrt | Self::Neg | Self::Abs => 1,
            Self::Add
            | Self::Sub
            | Self::Mul
            | Self::Div
            | Self::BitAnd
            | Self::BitOr
            | Self::BitXor
            | Self::VecLoad => 2,
            Self::VecStore => 3,
        }
    }

    #[inline]
    pub(super) const fn scalar_cost(self) -> u32 {
        match self {
            Self::Add | Self::Sub | Self::Mul => 4,
            Self::Div => 14,
            Self::Sqrt => 16,
            Self::Neg | Self::Abs | Self::BitAnd | Self::BitOr | Self::BitXor => 2,
            Self::VecLoad => 5,
            Self::VecStore => 6,
        }
    }

    #[inline]
    pub(super) const fn is_var_latency(self) -> bool {
        matches!(self, Self::Div | Self::Sqrt)
    }

    #[inline]
    pub(super) const fn needs_overflow_proof(self) -> bool {
        matches!(
            self,
            Self::Add | Self::Sub | Self::Mul | Self::Neg | Self::Abs
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum SlpCarrier {
    F64X2,
    F32X4,
    I64X2,
}

impl SlpCarrier {
    #[inline]
    pub(super) const fn lanes(self) -> usize {
        match self {
            Self::F64X2 | Self::I64X2 => 2,
            Self::F32X4 => 4,
        }
    }

    #[inline]
    pub(super) const fn is_float(self) -> bool {
        matches!(self, Self::F64X2 | Self::F32X4)
    }

    #[inline]
    pub(super) const fn vec_ty(self) -> Type {
        match self {
            Self::F64X2 => types::F64X2,
            Self::F32X4 => types::F32X4,
            Self::I64X2 => types::I64X2,
        }
    }

    #[inline]
    pub(super) const fn repr(self) -> ValRepr {
        match self {
            Self::F64X2 => ValRepr::UnboxedF64,
            Self::F32X4 => ValRepr::UnboxedF32,
            Self::I64X2 => ValRepr::UnboxedI64,
        }
    }
}

/// Module-wide SLP lowering configuration, `@cryptosafe` region cache, and pack counter.
#[derive(Clone, Debug, Default)]
pub(crate) struct ModuleSlpState {
    pub(crate) enabled: bool,
    pub(crate) crypto_regions: FastHashSet<RegionId>,
    pub(crate) packs_lowered: usize,
}

impl ModuleSlpState {
    /// Initializes module-wide SLP lowering state from `zir` and `backends`.
    pub(crate) fn new(
        zir: &ZirModule,
        proof_opts_enabled: bool,
        backends: Option<&crate::ssa_vec_backends::BackendKernelBundle>,
    ) -> Self {
        let disabled = backends.is_some_and(|b| b.disable_slp);
        let enabled = proof_opts_enabled && !disabled;
        let crypto_regions = if enabled {
            collect_cryptosafe_regions(zir)
        } else {
            FastHashSet::default()
        };
        Self {
            enabled,
            crypto_regions,
            packs_lowered: 0,
        }
    }
}

/// One scheduled 128-bit SIMD pack ready for Cranelift SSA emission.
#[derive(Clone, Debug)]
pub(super) struct ScheduledPack {
    pub(super) op: SlpCgOp,
    pub(super) carrier: SlpCarrier,
    pub(super) inputs: Vec<Vec<ValueId>>,
    pub(super) outputs: Vec<ValueId>,
    pub(super) extract_mask: u8,
    pub(super) elide_bounds: bool,
    pub(super) mem_nodes: Option<[NodeId; 2]>,
}

/// Per-region horizontal SLP schedule consumed by [`crate::ssa_lower::lower_region_outcome`].
#[derive(Clone, Debug, Default)]
pub(crate) struct RegionSlpPlan {
    pub(super) packs: Vec<ScheduledPack>,
    pub(super) by_pos: Vec<Vec<usize>>,
    pub(super) packed_nodes: FastHashSet<NodeId>,
    pub(super) val_to_pack: FastHashMap<ValueId, (usize, usize)>,
}

impl RegionSlpPlan {
    /// Returns `true` iff `nid` is lowered as part of a scheduled SIMD pack.
    #[inline]
    pub(crate) fn is_packed_node(&self, nid: NodeId) -> bool {
        self.packed_nodes.contains(&nid)
    }
}

/// Live vector register cache for one region's SLP lowering pass.
#[derive(Default)]
pub(crate) struct RegionSlpState {
    live_vecs: FastHashMap<usize, Value>,
}

pub(crate) use schedule::collect_cryptosafe_regions;

pub(super) fn same_pack_lanes(
    lanes: &[ValueId],
    val_to_pack: &FastHashMap<ValueId, (usize, usize)>,
) -> Option<usize> {
    let &(fp, fl) = val_to_pack.get(lanes.first()?)?;
    if fl != 0 {
        return None;
    }
    for (i, &v) in lanes.iter().enumerate() {
        let &(p, l) = val_to_pack.get(&v)?;
        if p != fp || l != i {
            return None;
        }
    }
    Some(fp)
}

/// Resolves `vid` to raw little-endian scalar constant bits for `carrier`, if pure `Const`.
pub(super) fn resolve_const_bits(
    zir: &ZirModule,
    vid: ValueId,
    carrier: SlpCarrier,
) -> Option<u64> {
    let cv = zir
        .values
        .get(vid)
        .and_then(|v| match v.origin {
            ValueOrigin::NodeOutput { node, .. } => zir.nodes.get(node),
            _ => None,
        })
        .and_then(|n| match n.kind {
            NodeKind::Const(cid) => zir.const_val(cid),
            _ => None,
        })?;
    match (carrier, cv) {
        (SlpCarrier::F64X2, ConstVal::F64(f)) => Some(f.get().to_bits()),
        (SlpCarrier::F32X4, ConstVal::F32(f)) => Some(u64::from(f.get().to_bits())),
        (SlpCarrier::I64X2, ConstVal::Int(i)) => i.to_i64().map(|v| v as u64),
        _ => None,
    }
}

fn emit_const_vec<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    carrier: SlpCarrier,
    lanes: &[ValueId],
) -> Option<Value> {
    let mut bytes = [0u8; 16];
    for (i, &vid) in lanes.iter().enumerate() {
        let bits = resolve_const_bits(fl.mctx.zir, vid, carrier)?;
        if carrier == SlpCarrier::F32X4 {
            bytes[i * 4..(i + 1) * 4].copy_from_slice(&(bits as u32).to_le_bytes());
        } else {
            bytes[i * 8..(i + 1) * 8].copy_from_slice(&bits.to_le_bytes());
        }
    }
    let handle = fl
        .builder
        .func
        .dfg
        .constants
        .insert(ConstantData::from(bytes.as_slice()));
    Some(fl.builder.ins().vconst(carrier.vec_ty(), handle))
}

pub(super) fn resolve_lane_ssa<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    carrier: SlpCarrier,
    vid: ValueId,
) -> Option<Value> {
    if let Some(bits) = resolve_const_bits(fl.mctx.zir, vid, carrier) {
        return Some(match carrier {
            SlpCarrier::F64X2 => fl.builder.ins().f64const(f64::from_bits(bits)),
            SlpCarrier::F32X4 => fl.builder.ins().f32const(f32::from_bits(bits as u32)),
            SlpCarrier::I64X2 => fl.builder.ins().iconst(types::I64, bits as i64),
        });
    }
    match fl.val(vid) {
        SsaVal::F64(v) | SsaVal::F32(v) | SsaVal::I64(v) => Some(v),
        _ => None,
    }
}

pub(super) fn assemble_operand_vec<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &RegionSlpPlan,
    state: &RegionSlpState,
    carrier: SlpCarrier,
    lanes: &[ValueId],
) -> Option<Value> {
    if let Some(prod_pid) = same_pack_lanes(lanes, &plan.val_to_pack)
        && let Some(&live_v) = state.live_vecs.get(&prod_pid)
    {
        return Some(live_v);
    }
    if let Some(cv) = emit_const_vec(fl, carrier, lanes) {
        return Some(cv);
    }
    let v_ty = carrier.vec_ty();
    let mut ssa_lanes = Vec::with_capacity(lanes.len());
    for &vid in lanes {
        ssa_lanes.push(resolve_lane_ssa(fl, carrier, vid)?);
    }
    let mut vec_val = fl.builder.ins().splat(v_ty, ssa_lanes[0]);
    if lanes.windows(2).all(|w| w[0] == w[1]) {
        return Some(vec_val);
    }
    for (i, &s) in ssa_lanes.iter().enumerate().skip(1) {
        vec_val = fl.builder.ins().insertlane(vec_val, s, i as u8);
    }
    Some(vec_val)
}

fn emit_pack_extracts<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    pack: &ScheduledPack,
    res_vec: Value,
) {
    for (li, &ovid) in pack.outputs.iter().enumerate() {
        if (pack.extract_mask & (1u8 << li)) != 0 {
            let lane = fl.builder.ins().extractlane(res_vec, li as u8);
            let ssa = match pack.carrier.repr() {
                ValRepr::UnboxedF64 => SsaVal::F64(lane),
                ValRepr::UnboxedF32 => SsaVal::F32(lane),
                _ => SsaVal::I64(lane),
            };
            fl.set_val(ovid, ssa);
        }
    }
}

/// Emits every 128-bit SIMD SLP pack scheduled at `pos` in `node_order`.
pub(crate) fn emit_scheduled_slp_packs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    plan: &RegionSlpPlan,
    state: &mut RegionSlpState,
    pos: usize,
) {
    let Some(pids) = plan.by_pos.get(pos) else {
        return;
    };
    for &pid in pids {
        let pack = &plan.packs[pid];
        if pack.op == SlpCgOp::VecStore {
            if mem::emit_vec_store_pack(fl, plan, state, pack).is_some() {
                fl.mctx.slp.packs_lowered += 1;
            }
            continue;
        }
        if pack.op == SlpCgOp::VecLoad {
            let Some(res_vec) = mem::emit_vec_load_pack(fl, pack) else {
                continue;
            };
            state.live_vecs.insert(pid, res_vec);
            emit_pack_extracts(fl, pack, res_vec);
            fl.mctx.slp.packs_lowered += 1;
            continue;
        }
        let mut op_vecs = Vec::with_capacity(pack.inputs.len());
        for (slot, lanes) in pack.inputs.iter().enumerate() {
            if slot > 0 && pack.inputs[slot - 1] == *lanes {
                op_vecs.push(op_vecs[slot - 1]);
                continue;
            }
            let Some(v) = assemble_operand_vec(fl, plan, state, pack.carrier, lanes) else {
                return;
            };
            op_vecs.push(v);
        }
        let res_vec = match (pack.op, pack.carrier.is_float(), op_vecs.as_slice()) {
            (SlpCgOp::Add, true, &[a, b]) => fl.builder.ins().fadd(a, b),
            (SlpCgOp::Sub, true, &[a, b]) => fl.builder.ins().fsub(a, b),
            (SlpCgOp::Mul, true, &[a, b]) => fl.builder.ins().fmul(a, b),
            (SlpCgOp::Div, true, &[a, b]) => fl.builder.ins().fdiv(a, b),
            (SlpCgOp::Sqrt, true, &[a]) => fl.builder.ins().sqrt(a),
            (SlpCgOp::Neg, true, &[a]) => fl.builder.ins().fneg(a),
            (SlpCgOp::Abs, true, &[a]) => fl.builder.ins().fabs(a),
            (SlpCgOp::Add, false, &[a, b]) => fl.builder.ins().iadd(a, b),
            (SlpCgOp::Sub, false, &[a, b]) => fl.builder.ins().isub(a, b),
            (SlpCgOp::Mul, false, &[a, b]) => fl.builder.ins().imul(a, b),
            (SlpCgOp::Neg, false, &[a]) => fl.builder.ins().ineg(a),
            (SlpCgOp::BitAnd, false, &[a, b]) => fl.builder.ins().band(a, b),
            (SlpCgOp::BitOr, false, &[a, b]) => fl.builder.ins().bor(a, b),
            (SlpCgOp::BitXor, false, &[a, b]) => fl.builder.ins().bxor(a, b),
            _ => continue,
        };
        state.live_vecs.insert(pid, res_vec);
        emit_pack_extracts(fl, pack, res_vec);
        fl.mctx.slp.packs_lowered += 1;
    }
}

/// Runs `node_order` in `rid` with live 128-bit SIMD horizontal SLP lowering.
pub(crate) fn lower_region_nodes<M: Module, F>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    node_order: &[NodeId],
    tail_nid: Option<NodeId>,
    mut lower_one: F,
) -> Result<bool, crate::CodegenError>
where
    F: FnMut(&mut FuncLowerCtx<'_, '_, M>, NodeId) -> Result<bool, crate::CodegenError>,
{
    let slp_plan = build_region_slp_plan(fl.mctx, rid, node_order, tail_nid);
    let mut slp_state = RegionSlpState::default();
    let mut pos = 0;
    while pos < node_order.len() {
        let nid = node_order[pos];
        emit_scheduled_slp_packs(fl, &slp_plan, &mut slp_state, pos);
        if slp_plan.is_packed_node(nid) {
            pos += 1;
            continue;
        }
        if pos + 1 < node_order.len() {
            let next_nid = node_order[pos + 1];
            if tail_nid != Some(nid)
                && tail_nid != Some(next_nid)
                && !slp_plan.is_packed_node(next_nid)
                && crate::ssa_gamma_fuse::try_emit_fused_same_cond_gammas(fl, rid, nid, next_nid)?
            {
                emit_scheduled_slp_packs(fl, &slp_plan, &mut slp_state, pos + 1);
                pos += 2;
                continue;
            }
        }
        if lower_one(fl, nid)? {
            return Ok(true);
        }
        pos += 1;
    }
    emit_scheduled_slp_packs(fl, &slp_plan, &mut slp_state, node_order.len());
    Ok(false)
}

impl<M: Module> FuncLowerCtx<'_, '_, M> {
    /// Looks up the SSA register(s) bound to `vid` (pre-verified in topological order).
    #[must_use]
    pub fn val(&self, vid: ValueId) -> SsaVal {
        self.val_map.get(vid).copied().unwrap_or(SsaVal::Unit)
    }
    /// Resolves a slice of [`ValueId`]s into their native SSA register values.
    #[must_use]
    pub fn vals(&self, vids: &[ValueId]) -> Vec<SsaVal> {
        vids.iter().map(|&v| self.val(v)).collect()
    }
    /// Binds `vid` to native SSA register(s) `val`.
    pub fn set_val(&mut self, vid: ValueId, val: SsaVal) {
        self.val_map.insert(vid, val);
    }
    /// Emits the `AtomTable` pointer (`symbol_value` in AOT, `iconst` in JIT).
    pub fn atoms_ptr_val(&mut self) -> Value {
        if let Some(did) = self.mctx.atoms_data {
            let func = &self.builder.func;
            let existing = func.global_values.iter().find_map(|(gv, data)| {
                if let GlobalValueData::Symbol {
                    name: ExternalName::User(uref),
                    offset,
                    ..
                } = data
                    && *offset == 0.into()
                    && func
                        .params
                        .user_named_funcs()
                        .get(*uref)
                        .is_some_and(|u| u.namespace == 1 && u.index == did.as_u32())
                {
                    Some(gv)
                } else {
                    None
                }
            });
            let gv = existing
                .unwrap_or_else(|| self.mctx.clif.declare_data_in_func(did, self.builder.func));
            self.builder.ins().symbol_value(types::I64, gv)
        } else {
            self.builder.ins().iconst(types::I64, self.mctx.atoms_ptr)
        }
    }
    /// Interns static read-only `bytes`, returning `(ptr: I64, len: I64)`.
    pub fn intern_blob_val(&mut self, bytes: &[u8]) -> Result<(Value, Value), CodegenError> {
        intern_blob_in_func(self, bytes)
    }
}

#[cfg(test)]
#[path = "ssa_slp_tests.rs"]
mod tests;
