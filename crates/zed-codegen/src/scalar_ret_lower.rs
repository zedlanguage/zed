#![forbid(unsafe_code)]
//! Cranelift SSA lowering helpers for [`crate::scalar_ret`] (`Wave O12`).
//!
//! Keeps the hooks in `ssa_entry`, `ssa_lower`, `ssa_lower_ext`, `ssa_ctrl`,
//! and `ssa_prim` minimal while centralizing all multi-value unboxed return
//! plumbing in one `O(1)`-per-site module.

use cranelift_codegen::ir::{Signature, Value};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_zir::{FuncId, NodeId, RcOp, Region, RegionId, ValueId, ZirModule};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, convert_repr};
use crate::proof_opts::{ModuleOptPlan, NodeOptInfo};
use crate::scalar_ret::{
    ModuleScalarRetPlan, ScalarPairKind, ScalarPairVal, ScalarRetSpec,
    analyze_scalar_returns_excluding, project_record_pair, project_tuple_pair, push_scalar_ret_sig,
};
use crate::ssa_coll::{emit_record_get, emit_tuple_get};
use crate::ssa_lower::{FuncLowerCtx, FuncMeta, LowerModuleCtx};
use crate::tail_call::tail_borrow::TailBorrowPlan;
use crate::tail_lower::tail_return_call::func_tail_sig;

/// Bundled module plan and per-function active virtual pairs for `LowerExtState`.
#[derive(Default)]
pub(crate) struct ScalarRetState {
    pub(crate) plan: ModuleScalarRetPlan,
    pub(crate) active_pairs: FastHashMap<ValueId, ScalarPairVal>,
}

impl ScalarRetState {
    pub(crate) fn clear(&mut self) {
        self.active_pairs.clear();
    }
}

/// Builds the module's [`ScalarRetState`], excluding fueled and restitute workers.
pub(crate) fn build_scalar_ret_plan<V>(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    tail_borrow: &TailBorrowPlan,
    fueled_workers: &zed_hash::FastHashMap<FuncId, V>,
    rest_funcs: &zed_hash::FastHashMap<FuncId, ClifFuncId>,
) -> ScalarRetState {
    let mut excl: FastHashSet<FuncId> = FastHashSet::default();
    excl.extend(fueled_workers.keys().copied());
    excl.extend(rest_funcs.keys().copied());
    ScalarRetState {
        plan: analyze_scalar_returns_excluding(zir, opt, tail_borrow, &excl),
        active_pairs: FastHashMap::default(),
    }
}

/// Replaces `sig.returns` with the 2 unboxed scalar returns when `fid` is scalarized.
pub(crate) fn apply_scalar_ret_sig(plan: &ModuleScalarRetPlan, fid: FuncId, sig: &mut Signature) {
    if let Some(spec) = plan.get(fid) {
        sig.returns.clear();
        push_scalar_ret_sig(spec, sig);
    }
}

/// Returns the expected [`ValRepr`] list for a direct call to `fid`.
pub(crate) fn call_result_reprs(
    spec: Option<ScalarRetSpec>,
    reg: &Region,
    opt: &ModuleOptPlan,
) -> Vec<ValRepr> {
    if let Some(s) = spec {
        vec![s.elem_reprs[0], s.elem_reprs[1]]
    } else {
        reg.results.iter().map(|&r| opt.repr(r)).collect()
    }
}

/// Binds a 2-value scalarized call result into `fl.mctx.ext.scalar.active_pairs`.
pub(crate) fn try_bind_scalar_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    spec: Option<ScalarRetSpec>,
    outputs: &[ValueId],
    raw_res: &[Value],
) -> Result<Option<SsaVal>, CodegenError> {
    let (Some(spec), Some(&out_vid)) = (spec, outputs.first()) else {
        return Ok(None);
    };
    let mut pos = 0;
    let e0 = SsaVal::from_slice(spec.elem_reprs[0], raw_res, &mut pos)?;
    let e1 = SsaVal::from_slice(spec.elem_reprs[1], raw_res, &mut pos)?;
    fl.mctx.ext.scalar.active_pairs.insert(
        out_vid,
        ScalarPairVal {
            kind: spec.kind,
            elems: [e0, e1],
        },
    );
    Ok(Some(SsaVal::Unit))
}

/// Captures a skipped `TupleMake`/`RecordMake` return producer into `active_scalar_pairs`.
pub(crate) fn try_capture_skipped_alloc<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Option<Vec<SsaVal>> {
    if !fl.mctx.ext.scalar.plan.is_skipped_alloc(nid) {
        return None;
    }
    let spec = fl
        .mctx
        .ext
        .active_func_id
        .and_then(|f| fl.mctx.ext.scalar.plan.get(f))?;
    let &ovid = outputs.first()?;
    let (e0, e1) = match spec.kind {
        ScalarPairKind::Tuple2 => (fl.val(inputs[0]), fl.val(inputs[1])),
        ScalarPairKind::Record2(..) => (fl.val(inputs[1]), fl.val(inputs[3])),
    };
    let c0 = convert_repr(&mut fl.builder, e0, spec.elem_reprs[0]);
    let c1 = convert_repr(&mut fl.builder, e1, spec.elem_reprs[1]);
    fl.mctx.ext.scalar.active_pairs.insert(
        ovid,
        ScalarPairVal {
            kind: spec.kind,
            elems: [c0, c1],
        },
    );
    Some(vec![SsaVal::Unit])
}

/// Pushes the 2 unboxed scalar values to `ret_raw` if the active function is scalarized.
pub(crate) fn try_push_scalar_return<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    ret_raw: &mut Vec<Value>,
) -> bool {
    let Some(spec) = fl
        .mctx
        .ext
        .active_func_id
        .and_then(|f| fl.mctx.ext.scalar.plan.get(f))
    else {
        return false;
    };
    let Some(&res_vid) = fl
        .mctx
        .zir
        .regions
        .get(body)
        .and_then(|r| r.results.first())
    else {
        return false;
    };
    let Some(&pair) = fl.mctx.ext.scalar.active_pairs.get(&res_vid) else {
        return false;
    };
    convert_repr(&mut fl.builder, pair.elems[0], spec.elem_reprs[0]).push_values(ret_raw);
    convert_repr(&mut fl.builder, pair.elems[1], spec.elem_reprs[1]).push_values(ret_raw);
    true
}

/// Returns `true` when `op` targets an unboxed virtual scalar pair (no heap RC op needed).
pub(crate) fn is_scalar_pair_rc_op<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, op: RcOp) -> bool {
    let vid = match op {
        RcOp::Dup(v) | RcOp::Drop(v) | RcOp::DropResidual { agg: v, .. } => v,
        RcOp::TryReuse { from, .. } => from,
        _ => return false,
    };
    fl.mctx.ext.scalar.active_pairs.contains_key(&vid)
}

/// Projects `TupleGet(idx)` directly from a virtual scalar pair if present.
pub(crate) fn try_project_tuple<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    idx: u32,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let &pair = inputs
        .first()
        .and_then(|v| fl.mctx.ext.scalar.active_pairs.get(v))?;
    project_tuple_pair(&mut fl.builder, pair, idx, out_repr)
}

/// Projects `RecordGet(sym)` directly from a virtual scalar pair if present.
pub(crate) fn try_project_record<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    sym: SymId,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let &pair = inputs
        .first()
        .and_then(|v| fl.mctx.ext.scalar.active_pairs.get(v))?;
    project_record_pair(&mut fl.builder, pair, sym, out_repr)
}

/// Maps direct-call return values into `SsaVal` outputs (scalarized or standard).
pub(crate) fn bind_direct_call_outputs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    spec: Option<ScalarRetSpec>,
    outputs: &[ValueId],
    r_reprs: &[ValRepr],
    raw_res: &[Value],
) -> Result<Vec<SsaVal>, CodegenError> {
    if let Some(v) = try_bind_scalar_call(fl, spec, outputs, raw_res)? {
        return Ok(vec![v]);
    }
    let (mut pos, mut out) = (0, Vec::with_capacity(outputs.len()));
    for (idx, &out_vid) in outputs.iter().enumerate() {
        let rr = r_reprs.get(idx).copied().unwrap_or(ValRepr::BoxedWord);
        let raw_val = SsaVal::from_slice(rr, raw_res, &mut pos)?;
        out.push(convert_repr(
            &mut fl.builder,
            raw_val,
            fl.mctx.opt.repr(out_vid),
        ));
    }
    Ok(out)
}

/// Commits `out_vals` into `fl` while leaving active virtual scalar pairs as `SsaVal::Unit`.
pub(crate) fn commit_node_outputs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    outputs: &[ValueId],
    out_vals: Vec<SsaVal>,
) {
    for (&ovid, val) in outputs.iter().zip(out_vals) {
        let v = if fl.mctx.ext.scalar.active_pairs.contains_key(&ovid) {
            SsaVal::Unit
        } else {
            convert_repr(&mut fl.builder, val, fl.mctx.opt.repr(ovid))
        };
        fl.set_val(ovid, v);
    }
}

/// Builds the default `tail` signature for `meta`, applying scalarized returns if planned.
pub(crate) fn top_func_tail_sig<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    meta: &FuncMeta,
) -> Signature {
    let mut s = func_tail_sig(
        mctx.zir,
        mctx.opt,
        mctx.clif,
        meta.zir_id,
        meta.body,
        &mctx.ext.tail_borrow,
    );
    apply_scalar_ret_sig(&mctx.ext.scalar.plan, meta.zir_id, &mut s);
    s
}

/// Projects `TupleGet` from an unboxed scalar pair or falls back to `emit_tuple_get`.
pub(crate) fn tuple_get_or_scalar<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    idx: u32,
    out_repr: ValRepr,
    dismantle_take: bool,
) -> SsaVal {
    try_project_tuple(fl, inputs, idx, out_repr)
        .unwrap_or_else(|| emit_tuple_get(fl, inputs, idx, out_repr, dismantle_take))
}

/// Projects `RecordGet` from an unboxed scalar pair or falls back to `emit_record_get`.
pub(crate) fn record_get_or_scalar<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    sym: SymId,
    out_repr: ValRepr,
    dismantle_take: bool,
) -> SsaVal {
    try_project_record(fl, inputs, sym, out_repr)
        .unwrap_or_else(|| emit_record_get(fl, inputs, sym.0, out_repr, dismantle_take))
}

/// Handles Wave O12 skipped pair allocations and CSE aliases before general node lowering.
pub(crate) fn try_lower_fast_node<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    inputs: &[ValueId],
    outputs: &[ValueId],
    opt: NodeOptInfo,
) -> Option<Vec<SsaVal>> {
    if let Some(v) = try_capture_skipped_alloc(fl, nid, inputs, outputs) {
        return Some(v);
    }
    let alias = opt.cse_alias?;
    let want = outputs
        .first()
        .map_or(ValRepr::BoxedWord, |&v| fl.mctx.opt.repr(v));
    let v = fl.val(alias);
    Some(vec![convert_repr(&mut fl.builder, v, want)])
}
