//! Multi-target `--cpu-tiers` top-of-function runtime feature dispatcher
//! emission (`R9-04b/target-intrinsics-rust`, `design/05-04 §5b.4`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, Value, types};
use cranelift_codegen::isa::{OwnedTargetIsa, TargetIsa};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_zir::{
    ApplyTarget, CpuTierSpec, FuncId, NodeKind, OwnershipMode, TargetArch, ValueId, ZirModule,
    required_feature_mask,
};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::intrinsics::tier_isa_override_for_idx;
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_entry::{FuncMeta, func_specialized_sig};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_lower::LowerModuleCtx;
use crate::ssa_lower_fuel::{define_fuel_trampoline_sig, fueled_worker_sig};
use zed_zir::IntrinsicId;

/// Pre-indexed `O(F + K + T)` multi-tier dispatch, intrinsic-tag, `@cryptosafe`,
/// and per-tier ISA lookup tables eliminating repeated linear scans during lowering.
#[derive(Default)]
pub(crate) struct TierVariantIndex {
    tier_of_func: Vec<usize>,
    intrinsic_of_func: Vec<Option<zed_zir::IntrinsicId>>,
    is_cryptosafe_func: Vec<bool>,
    variants_by_base: FastHashMap<FuncId, Vec<(u16, FuncId)>>,
    tier_isas: Vec<Option<OwnedTargetIsa>>,
}

fn set_func_slot<T>(slots: &mut [T], fid: FuncId, val: T) {
    if let Some(slot) = slots.get_mut(fid.index()) {
        *slot = val;
    }
}

impl TierVariantIndex {
    pub(crate) fn build(zir: &ZirModule, base_isa: &dyn TargetIsa) -> Result<Self, CodegenError> {
        let n = zir.funcs.len();
        let mut tier_of_func = vec![0usize; n];
        let mut intrinsic_of_func = vec![None; n];
        let mut is_cryptosafe_func = vec![false; n];
        for tag in &zir.intrinsics {
            set_func_slot(&mut intrinsic_of_func, tag.func, Some(tag.id));
        }
        for &fid in &zir.cryptosafe_funcs {
            set_func_slot(&mut is_cryptosafe_func, fid, true);
        }
        let mut variants_by_base: FastHashMap<FuncId, Vec<(u16, FuncId)>> = FastHashMap::default();
        for tv in &zir.tier_variants {
            set_func_slot(&mut tier_of_func, tv.variant_func, usize::from(tv.tier_idx));
            variants_by_base
                .entry(tv.base_func)
                .or_default()
                .push((tv.tier_idx, tv.variant_func));
        }
        for list in variants_by_base.values_mut() {
            list.sort_by_key(|a| std::cmp::Reverse(a.0));
        }
        let mut tier_isas = Vec::with_capacity(zir.cpu_tiers.len());
        for idx in 0..zir.cpu_tiers.len() {
            tier_isas.push(tier_isa_override_for_idx(base_isa, zir, idx)?);
        }
        Ok(Self {
            tier_of_func,
            intrinsic_of_func,
            is_cryptosafe_func,
            variants_by_base,
            tier_isas,
        })
    }

    #[inline]
    pub(crate) fn tier_of(&self, fid: FuncId) -> usize {
        self.tier_of_func.get(fid.index()).copied().unwrap_or(0)
    }

    #[inline]
    pub(crate) fn intrinsic_of(&self, fid: FuncId) -> Option<zed_zir::IntrinsicId> {
        self.intrinsic_of_func.get(fid.index()).copied().flatten()
    }

    #[inline]
    pub(crate) fn is_cryptosafe(&self, fid: FuncId) -> bool {
        self.is_cryptosafe_func
            .get(fid.index())
            .copied()
            .unwrap_or(false)
    }

    #[inline]
    pub(crate) fn variants_of(&self, base: FuncId) -> Option<&[(u16, FuncId)]> {
        self.variants_by_base.get(&base).map(Vec::as_slice)
    }

    #[inline]
    pub(crate) fn tier_isa_for_func(&self, fid: FuncId) -> Option<&dyn TargetIsa> {
        let tidx = self.tier_of(fid);
        self.tier_isas.get(tidx).and_then(|o| o.as_deref())
    }
}

/// Computes which top-level functions in `zir` remain reachable after omitting
/// provably native-only `@intrinsic` bindings and their exclusively-called
/// private fallback helpers under the actual `base_isa` + `opt` in `O(N + F + T)`.
pub(crate) fn compute_live_top_funcs(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    rest_funcs: &FastHashMap<FuncId, ClifFuncId>,
    base_isa: &dyn TargetIsa,
) -> Vec<bool> {
    let n = zir.funcs.len();
    if zir.intrinsics.is_empty() || zir.cpu_tiers.is_empty() {
        return vec![true; n];
    }
    let (mut tier_of, mut intr_of, mut is_cs) = (vec![0usize; n], vec![None; n], vec![false; n]);
    for tag in &zir.intrinsics {
        set_func_slot(&mut intr_of, tag.func, Some(tag.id));
    }
    for &fid in &zir.cryptosafe_funcs {
        set_func_slot(&mut is_cs, fid, true);
    }
    let mut variants_by_base: FastHashMap<FuncId, Vec<FuncId>> = FastHashMap::default();
    for tv in &zir.tier_variants {
        set_func_slot(&mut tier_of, tv.variant_func, usize::from(tv.tier_idx));
        variants_by_base
            .entry(tv.base_func)
            .or_default()
            .push(tv.variant_func);
    }
    let mut needs_fallback = vec![false; n];
    for (caller_fid, fdef) in zir.funcs.iter_enumerated() {
        if !rest_funcs.contains_key(&caller_fid) && variants_by_base.contains_key(&caller_fid) {
            continue;
        }
        let ci = caller_fid.index();
        super::mark_func_intrinsic_fallbacks(
            zir,
            opt,
            base_isa,
            &intr_of,
            caller_fid,
            tier_of[ci],
            is_cs[ci],
            fdef.body,
            &mut needs_fallback,
        );
    }
    let omitted: Vec<bool> = zir
        .funcs
        .iter_enumerated()
        .map(|(fid, fdef)| {
            intr_of[fid.index()]
                .and_then(super::scalar_intrinsic_unboxed_sig)
                .is_some()
                && zir.entry != Some(fid)
                && !fdef.exported
                && !needs_fallback[fid.index()]
        })
        .collect();
    if !omitted.iter().any(|&b| b) {
        return vec![true; n];
    }
    let mut live = vec![false; n];
    let mut work = Vec::new();
    let mark = |fid: FuncId, live: &mut [bool], work: &mut Vec<FuncId>| {
        let idx = fid.index();
        if idx < live.len() && !omitted[idx] && !live[idx] {
            live[idx] = true;
            work.push(fid);
        }
    };
    if let Some(entry) = zir.entry {
        mark(entry, &mut live, &mut work);
    }
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        if fdef.exported {
            mark(fid, &mut live, &mut work);
        }
    }
    if work.is_empty() {
        return vec![true; n];
    }
    let mut rstack = Vec::new();
    while let Some(fid) = work.pop() {
        if let Some(vs) = variants_by_base.get(&fid) {
            for &vf in vs {
                mark(vf, &mut live, &mut work);
            }
            if !rest_funcs.contains_key(&fid) {
                continue;
            }
        }
        if let Some(fdef) = zir.funcs.get(fid) {
            rstack.push(fdef.body);
        }
        while let Some(rid) = rstack.pop() {
            if let Some(reg) = zir.regions.get(rid) {
                for &nid in &reg.nodes {
                    if let Some(node) = zir.nodes.get(nid) {
                        if let NodeKind::Apply {
                            target: ApplyTarget::Direct(callee),
                        } = node.kind
                        {
                            mark(callee, &mut live, &mut work);
                        }
                        crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut rstack);
                        if let NodeKind::Lambda { body, .. } = node.kind {
                            rstack.push(body);
                        }
                    }
                }
            }
        }
    }
    live
}

/// If `meta.zir_id` is a multi-target `--cpu-tiers` base function, defines it
/// as a single top-of-function runtime feature dispatcher calling the matching
/// `fn__tierK` variant (zero feature checks inside hot loops) in `O(1)`.
pub(crate) fn try_define_tier_dispatcher<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<bool, CodegenError> {
    let Some(variants_slice) = mctx.ext.tier_index.variants_of(meta.zir_id) else {
        return Ok(false);
    };
    let variants: Vec<(u16, FuncId)> = variants_slice.to_vec();
    let target_cfg = mctx.clif.target_config();
    let fuel_worker = mctx.ext.fueled_workers.get(&meta.zir_id).copied();
    let base_sig = func_specialized_sig(mctx.zir, mctx.opt, mctx.clif, meta.body);
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = if fuel_worker.is_some() {
        fueled_worker_sig(
            mctx.zir,
            mctx.opt,
            mctx.clif,
            meta.zir_id,
            meta.body,
            &mctx.ext.tail_borrow,
        )
    } else {
        base_sig.clone()
    };
    build_tier_dispatcher_ir(
        mctx,
        meta,
        &variants,
        fuel_worker.is_some(),
        target_cfg,
        &mut ctx,
        fb_ctx,
    )?;
    if let Some(worker_id) = fuel_worker {
        let limit = mctx.ext.fuel_limits.limit_of(meta.zir_id).unwrap_or(0);
        mctx.clif.define_function(worker_id, &mut ctx)?;
        mctx.clif.clear_context(&mut ctx);
        define_fuel_trampoline_sig(
            mctx,
            meta,
            meta.clif_id,
            base_sig,
            worker_id,
            limit,
            false,
            fb_ctx,
        )?;
    } else {
        crate::code_inspect::define_and_capture_top(mctx, meta, 0, &mut ctx)?;
    }
    Ok(true)
}

fn build_tier_dispatcher_ir<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    variants: &[(u16, FuncId)],
    has_fuel_ptr: bool,
    target_cfg: cranelift_codegen::isa::TargetFrontendConfig,
    ctx: &mut cranelift_codegen::Context,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<(), CodegenError> {
    let base_reg = crate::need(mctx.zir.regions.get(meta.body), "missing base region")?;
    let base_params: Vec<(ValueId, ValRepr)> = base_reg
        .params
        .iter()
        .map(|&p| (p, mctx.opt.repr(p)))
        .collect();
    let base_ret_reprs: Vec<ValRepr> = base_reg.results.iter().map(|&r| mctx.opt.repr(r)).collect();
    let base_modes = mctx.rc.func_params(meta.zir_id).to_vec();
    let is_cs = mctx.zir.is_cryptosafe_func(meta.zir_id);

    let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let raw_params = builder.block_params(entry).to_vec();
    let ctx_val = raw_params[0];
    let mut incoming = Vec::with_capacity(base_params.len());
    let mut pos = 1usize;
    for &(_, repr) in &base_params {
        incoming.push(SsaVal::from_slice(repr, &raw_params, &mut pos)?);
    }
    let fuel_ptr = has_fuel_ptr.then(|| raw_params[pos]);
    let mask_fn = mctx
        .clif
        .declare_func_in_func(mctx.rt.cpu_features_mask, builder.func);
    let mask_call = builder.ins().call(mask_fn, &[]);
    let host_mask = builder.inst_results(mask_call)[0];

    let dispatch_args = DispatchBaseArgs {
        ctx_val,
        host_mask,
        fuel_ptr,
        is_cs,
        base_params: &base_params,
        base_modes: &base_modes,
        incoming: &incoming,
        base_ret_reprs: &base_ret_reprs,
    };
    emit_tier_dispatch_chain(mctx, &mut builder, variants, &dispatch_args)?;
    builder.finalize(target_cfg);
    Ok(())
}

struct DispatchBaseArgs<'a> {
    ctx_val: Value,
    host_mask: Value,
    fuel_ptr: Option<Value>,
    is_cs: bool,
    base_params: &'a [(ValueId, ValRepr)],
    base_modes: &'a [OwnershipMode],
    incoming: &'a [SsaVal],
    base_ret_reprs: &'a [ValRepr],
}

fn emit_tier_dispatch_chain<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    variants: &[(u16, FuncId)],
    args: &DispatchBaseArgs<'_>,
) -> Result<(), CodegenError> {
    let mut fallthrough_variant = variants.last().map(|&(_, f)| f);
    for &(tier_idx, var_fid) in variants {
        let Some(tier) = mctx.zir.cpu_tiers.get(usize::from(tier_idx)).cloned() else {
            continue;
        };
        if tier_idx == 0 {
            fallthrough_variant = Some(var_fid);
            continue;
        }
        if args.is_cs && !tier.ct_dit_active {
            continue;
        }
        let (hit_blk, next_blk) = (builder.create_block(), builder.create_block());
        emit_tier_mask_branch(
            builder,
            args.host_mask,
            &tier,
            args.is_cs,
            hit_blk,
            next_blk,
        );
        builder.switch_to_block(hit_blk);
        builder.seal_block(hit_blk);
        emit_tier_variant_call(mctx, builder, args, var_fid)?;
        builder.switch_to_block(next_blk);
        builder.seal_block(next_blk);
    }
    let fallback_fid = crate::need(fallthrough_variant, "missing baseline tier variant")?;
    emit_tier_variant_call(mctx, builder, args, fallback_fid)
}

fn emit_tier_mask_branch(
    builder: &mut FunctionBuilder<'_>,
    host_mask: Value,
    tier: &CpuTierSpec,
    is_cs: bool,
    hit_blk: Block,
    next_blk: Block,
) {
    let eff_mask = if is_cs {
        tier.req_mask | zed_zir::cpu_feat::DIT_DOIT
    } else {
        tier.req_mask
    };
    let req = builder.ins().iconst(types::I64, eff_mask as i64);
    let masked = builder.ins().band(host_mask, req);
    let ok = builder.ins().icmp(IntCC::Equal, masked, req);
    builder.ins().brif(ok, hit_blk, &[], next_blk, &[]);
}

fn emit_tier_variant_call<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    args: &DispatchBaseArgs<'_>,
    var_fid: FuncId,
) -> Result<(), CodegenError> {
    let vmeta = *crate::need(mctx.funcs.get(var_fid), "missing tier variant func meta")?;
    let vreg = crate::need(mctx.zir.regions.get(vmeta.body), "missing variant region")?;
    let vparam_reprs: Vec<ValRepr> = vreg.params.iter().map(|&p| mctx.opt.repr(p)).collect();
    let vret_reprs: Vec<ValRepr> = vreg.results.iter().map(|&r| mctx.opt.repr(r)).collect();
    let vmodes = mctx.rc.func_params(var_fid).to_vec();

    let mut post_drops: Vec<(ValueId, Value, Value)> = Vec::new();
    let mut call_args = vec![args.ctx_val];
    for (idx, (&val, &vpr)) in args.incoming.iter().zip(vparam_reprs.iter()).enumerate() {
        let bm = args
            .base_modes
            .get(idx)
            .copied()
            .unwrap_or(OwnershipMode::Borrowed);
        let vm = vmodes.get(idx).copied().unwrap_or(OwnershipMode::Borrowed);
        let pvid = args.base_params[idx].0;
        if bm == OwnershipMode::Borrowed && vm == OwnershipMode::Owned {
            let (wt, wp) = box_to_word(builder, val);
            let inc_sym = mctx.share.rc_inc_sym(mctx.zir, &mctx.rt, pvid);
            let inc = mctx.clif.declare_func_in_func(inc_sym, builder.func);
            builder.ins().call(inc, &[args.ctx_val, wt, wp]);
        } else if bm == OwnershipMode::Owned && vm == OwnershipMode::Borrowed {
            let (wt, wp) = box_to_word(builder, val);
            post_drops.push((pvid, wt, wp));
        }
        convert_repr(builder, val, vpr).push_values(&mut call_args);
    }
    let target_clif = if let Some(fp) = args.fuel_ptr {
        call_args.push(fp);
        mctx.ext
            .fueled_workers
            .get(&var_fid)
            .copied()
            .unwrap_or(vmeta.clif_id)
    } else {
        vmeta.clif_id
    };
    let callee = mctx.clif.declare_func_in_func(target_clif, builder.func);
    let call = builder.ins().call(callee, &call_args);
    let raw_res = builder.inst_results(call).to_vec();
    for (pvid, wt, wp) in post_drops {
        let dec_sym = mctx.share.rc_dec_sym(mctx.zir, &mctx.rt, pvid);
        let dec = mctx.clif.declare_func_in_func(dec_sym, builder.func);
        builder.ins().call(dec, &[args.ctx_val, wt, wp]);
    }
    let mut pos = 0;
    let mut ret_raw = Vec::new();
    for (idx, &br) in args.base_ret_reprs.iter().enumerate() {
        let vr = vret_reprs.get(idx).copied().unwrap_or(ValRepr::BoxedWord);
        let rv = SsaVal::from_slice(vr, &raw_res, &mut pos)?;
        convert_repr(builder, rv, br).push_values(&mut ret_raw);
    }
    builder.ins().return_(&ret_raw);
    Ok(())
}

/// Lowers `PrimOp::TargetHasIntrinsic(id)` dynamically via `zed_rt_cpu_features_mask()`
/// when a query survives un-staged (e.g. Pre-PE JIT or runtime fallback).
pub(crate) fn emit_target_has_intrinsic<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    id: IntrinsicId,
    out_repr: ValRepr,
) -> SsaVal {
    let req = required_feature_mask(TargetArch::host(), id);
    let raw = if req == 0 || req == u64::MAX {
        SsaVal::Bool(fl.builder.ins().iconst(types::I8, i64::from(req == 0)))
    } else {
        let callee = fl
            .mctx
            .clif
            .declare_func_in_func(fl.mctx.rt.cpu_features_mask, fl.builder.func);
        let call = fl.builder.ins().call(callee, &[]);
        let host_mask = fl.builder.inst_results(call)[0];
        let req_val = fl.builder.ins().iconst(types::I64, req as i64);
        let masked = fl.builder.ins().band(host_mask, req_val);
        let ok = fl.builder.ins().icmp(IntCC::Equal, masked, req_val);
        SsaVal::Bool(ok)
    };
    convert_repr(&mut fl.builder, raw, out_repr)
}
