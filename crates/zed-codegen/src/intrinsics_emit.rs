//! Cranelift SSA lowering for `@intrinsic("<id>")` native instructions,
//! dynamic `PrimOp::TargetHasIntrinsic`, and provably-unreachable fallback
//! omission (`R9-04b/target-intrinsics-rust`, `design/05-04 §5b.2–§5b.5`).

#![forbid(unsafe_code)]

mod dispatch;

pub(crate) use self::dispatch::{
    TierVariantIndex, compute_live_top_funcs, try_define_tier_dispatcher,
};

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_ds::Id;
use zed_rt::tag;
use zed_zir::{
    ApplyTarget, FuncId, IntrinsicId, NodeId, NodeKind, TargetArch, ValueId, ZirModule,
    required_feature_mask,
};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, canonicalize_f64_ssa, convert_repr};
use crate::intrinsics::{TargetIntrinsicLowering, effective_intrinsic_lowering};
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower::FuncLowerCtx;

#[derive(Clone, Copy)]
enum BitOp {
    Popcnt,
    Clz,
    Ctz,
    Bswap,
    Bitrev,
    Rotl,
    Rotr,
}

#[derive(Clone, Copy)]
enum MathOp {
    Sqrt,
    Abs,
    Floor,
    Ceil,
    Trunc,
    RoundEven,
    Copysign,
    MinIeee,
    MaxIeee,
    Fma,
}

#[derive(Clone, Copy)]
enum ScalarOp {
    Bit(BitOp),
    Math(MathOp),
}

impl ScalarOp {
    const fn from_id(id: IntrinsicId) -> Option<Self> {
        match id {
            IntrinsicId::BitPopcount => Some(Self::Bit(BitOp::Popcnt)),
            IntrinsicId::BitClz => Some(Self::Bit(BitOp::Clz)),
            IntrinsicId::BitCtz => Some(Self::Bit(BitOp::Ctz)),
            IntrinsicId::BitBswap => Some(Self::Bit(BitOp::Bswap)),
            IntrinsicId::BitBitreverse => Some(Self::Bit(BitOp::Bitrev)),
            IntrinsicId::BitRotl => Some(Self::Bit(BitOp::Rotl)),
            IntrinsicId::BitRotr => Some(Self::Bit(BitOp::Rotr)),
            IntrinsicId::MathSqrt => Some(Self::Math(MathOp::Sqrt)),
            IntrinsicId::MathAbs => Some(Self::Math(MathOp::Abs)),
            IntrinsicId::MathFloor => Some(Self::Math(MathOp::Floor)),
            IntrinsicId::MathCeil => Some(Self::Math(MathOp::Ceil)),
            IntrinsicId::MathTrunc => Some(Self::Math(MathOp::Trunc)),
            IntrinsicId::MathRoundEven => Some(Self::Math(MathOp::RoundEven)),
            IntrinsicId::MathCopysign => Some(Self::Math(MathOp::Copysign)),
            IntrinsicId::MathMinIeee => Some(Self::Math(MathOp::MinIeee)),
            IntrinsicId::MathMaxIeee => Some(Self::Math(MathOp::MaxIeee)),
            IntrinsicId::MathFma => Some(Self::Math(MathOp::Fma)),
            _ => None,
        }
    }

    const fn is_math(self) -> bool {
        matches!(self, Self::Math(_))
    }

    const fn arity(self) -> usize {
        match self {
            Self::Bit(BitOp::Rotl | BitOp::Rotr)
            | Self::Math(MathOp::Copysign | MathOp::MinIeee | MathOp::MaxIeee) => 2,
            Self::Math(MathOp::Fma) => 3,
            _ => 1,
        }
    }

    const fn unboxed_repr(self) -> ValRepr {
        match self {
            Self::Bit(_) => ValRepr::UnboxedI64,
            Self::Math(_) => ValRepr::UnboxedF64,
        }
    }

    const fn word_tag(self) -> u64 {
        match self {
            Self::Bit(_) => tag::INT,
            Self::Math(_) => tag::F64,
        }
    }
}

#[derive(Clone, Copy)]
enum ScalarArg {
    Unboxed(Value),
    BoxedWord(Value, Value),
}

fn isa_supports_req_mask(isa: &dyn cranelift_codegen::isa::TargetIsa, req_mask: u64) -> bool {
    let has_flag = |flag_name: &str| {
        isa.isa_flags()
            .into_iter()
            .any(|v| v.name == flag_name && v.as_bool() == Some(true))
    };
    use zed_zir::cpu_feat;
    let check = |bit: u64, flag: &str| (req_mask & bit) == 0 || has_flag(flag);
    check(cpu_feat::SSSE3, "has_ssse3")
        && check(cpu_feat::SSE41, "has_sse41")
        && check(cpu_feat::SSE42, "has_sse42")
        && check(cpu_feat::POPCNT, "has_popcnt")
        && check(cpu_feat::LZCNT, "has_lzcnt")
        && check(cpu_feat::BMI1, "has_bmi1")
        && check(cpu_feat::BMI2, "has_bmi2")
        && check(cpu_feat::AVX, "has_avx")
        && check(cpu_feat::AVX2, "has_avx2")
        && check(cpu_feat::FMA, "has_fma")
        && check(cpu_feat::AVX512F, "has_avx512f")
}

fn effective_isa_supports_req_mask_idx(
    zir: &ZirModule,
    base_isa: &dyn cranelift_codegen::isa::TargetIsa,
    tier_idx: usize,
    req_mask: u64,
) -> bool {
    if req_mask == 0 {
        return true;
    }
    if tier_idx > 0
        && cfg!(target_arch = "x86_64")
        && let Some(tier) = zir.cpu_tiers.get(tier_idx)
    {
        return (tier.req_mask & req_mask) == req_mask;
    }
    isa_supports_req_mask(base_isa, req_mask)
}

pub(crate) fn caller_can_lower_natively_idx(
    zir: &ZirModule,
    base_isa: &dyn cranelift_codegen::isa::TargetIsa,
    tier_idx: usize,
    in_cs: bool,
    id: IntrinsicId,
) -> bool {
    let tier = zir
        .cpu_tiers
        .get(tier_idx)
        .or_else(|| zir.cpu_tiers.first())
        .cloned()
        .unwrap_or_else(crate::intrinsics::host_active_tier);
    match effective_intrinsic_lowering(tier.arch, &tier, id, in_cs) {
        TargetIntrinsicLowering::NativeInst { req_mask, .. } => {
            effective_isa_supports_req_mask_idx(zir, base_isa, tier_idx, req_mask)
        }
        TargetIntrinsicLowering::FallbackToZedBody => false,
    }
}

pub(crate) fn scalar_intrinsic_unboxed_sig(id: IntrinsicId) -> Option<(usize, ValRepr)> {
    ScalarOp::from_id(id).map(|op| (op.arity(), op.unboxed_repr()))
}

/// Returns `true` iff direct call node `nid` to `callee_fid` lowers strictly
/// inline into a single native hardware instruction with zero fallback call,
/// preserving `@cryptosafe`, tier-0, and boxed-`Word` fallback soundness.
pub(crate) fn is_pure_native_scalar_intrinsic_apply(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    base_isa: &dyn cranelift_codegen::isa::TargetIsa,
    tier_index: &TierVariantIndex,
    caller_fid: Option<FuncId>,
    nid: NodeId,
    callee_fid: FuncId,
) -> bool {
    if caller_fid.is_none() && !zir.cryptosafe_funcs.is_empty() {
        return false;
    }
    let Some(id) = tier_index.intrinsic_of(callee_fid) else {
        return false;
    };
    let Some((arity, want_repr)) = scalar_intrinsic_unboxed_sig(id) else {
        return false;
    };
    let tier_idx = caller_fid.map_or(0, |f| tier_index.tier_of(f));
    let in_cs = caller_fid.is_some_and(|f| tier_index.is_cryptosafe(f));
    if !caller_can_lower_natively_idx(zir, base_isa, tier_idx, in_cs, id) {
        return false;
    }
    let ins = zir.node_inputs(nid).unwrap_or(&[]);
    ins.len() == arity && ins.iter().all(|&v| opt.repr(v) == want_repr)
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-pass fallback detector threads pre-indexed intrinsic, cryptosafe, and tier tables"
)]
pub(super) fn mark_func_intrinsic_fallbacks(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    base_isa: &dyn cranelift_codegen::isa::TargetIsa,
    intr_of: &[Option<IntrinsicId>],
    caller_fid: FuncId,
    caller_tier_idx: usize,
    caller_is_cs: bool,
    root: zed_zir::RegionId,
    needs_fallback: &mut [bool],
) {
    let mut stack = vec![(root, false)];
    let mut tmp = Vec::new();
    while let Some((rid, in_lambda)) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            if let NodeKind::Apply {
                target: ApplyTarget::Direct(callee),
            } = node.kind
                && callee != caller_fid
                && let Some(id) = intr_of.get(callee.index()).copied().flatten()
                && let Some(slot) = needs_fallback.get_mut(callee.index())
                && !*slot
            {
                let ins = zir.node_inputs(nid).unwrap_or(&[]);
                let native_ok = !in_lambda
                    && scalar_intrinsic_unboxed_sig(id).is_some_and(|(arity, want)| {
                        ins.len() == arity
                            && !ins.is_empty()
                            && ins.iter().all(|&v| opt.repr(v) == want)
                    })
                    && caller_can_lower_natively_idx(
                        zir,
                        base_isa,
                        caller_tier_idx,
                        caller_is_cs,
                        id,
                    );
                if !native_ok {
                    *slot = true;
                }
            }
            tmp.clear();
            crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut tmp);
            for &ch in &tmp {
                stack.push((ch, in_lambda));
            }
            if let NodeKind::Lambda { body, .. } = node.kind {
                stack.push((body, true));
            }
        }
    }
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

fn parse_scalar_args(op: ScalarOp, vals: &[SsaVal]) -> Option<([ScalarArg; 3], bool)> {
    if vals.len() != op.arity() {
        return None;
    }
    let mut args = [ScalarArg::Unboxed(Value::from_u32(0)); 3];
    let mut has_word = false;
    let is_math = op.is_math();
    for (slot, &v) in args.iter_mut().zip(vals.iter()) {
        *slot = match (is_math, v) {
            (false, SsaVal::I64(x)) | (true, SsaVal::F64(x)) => ScalarArg::Unboxed(x),
            (_, SsaVal::Word(wt, wp)) => {
                has_word = true;
                ScalarArg::BoxedWord(wt, wp)
            }
            _ => return None,
        };
    }
    Some((args, has_word))
}

/// Attempts to lower `ApplyTarget::Direct(callee_fid)` directly into a native
/// hardware instruction when `callee_fid` is tagged `@intrinsic("<id>")` and
/// permitted by the active CPU tier, per-tier Cranelift ISA, and `@cryptosafe`
/// policy. Statically unboxed arguments lower straight-line; boxed `Word`
/// arguments guard `wt == tag::INT` (resp. `tag::F64`) and branch to the real
/// pure-Zed fallback on mismatch (`BigInt`, failure atoms, `Owned` RC).
pub(crate) fn try_emit_intrinsic_apply<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    callee_fid: FuncId,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Option<Vec<SsaVal>>, CodegenError> {
    let Some(id) = fl.mctx.ext.tier_index.intrinsic_of(callee_fid) else {
        return Ok(None);
    };
    let Some(op) = ScalarOp::from_id(id) else {
        return Ok(None);
    };
    let caller_fid = fl.mctx.ext.active_func_id;
    let tier_idx = caller_fid.map_or(0, |f| fl.mctx.ext.tier_index.tier_of(f));
    let in_cs = caller_fid.is_some_and(|f| fl.mctx.ext.tier_index.is_cryptosafe(f));
    if !caller_can_lower_natively_idx(fl.mctx.zir, fl.mctx.clif.isa(), tier_idx, in_cs, id) {
        return Ok(None);
    }
    let vals = fl.vals(inputs);
    let Some((args, has_word)) = parse_scalar_args(op, &vals) else {
        return Ok(None);
    };
    let slice = &args[..op.arity()];
    let out_repr = outputs
        .first()
        .map_or(ValRepr::BoxedWord, |&v| fl.mctx.opt.repr(v));

    if !has_word {
        return Ok(Some(vec![emit_scalar_native(fl, op, slice, out_repr)]));
    }
    if fl.mctx.funcs.get(callee_fid).is_some() {
        let merged =
            emit_guarded_word_intrinsic(fl, nid, callee_fid, op, slice, inputs, outputs, out_repr)?;
        return Ok(Some(vec![merged]));
    }
    Ok(None)
}

#[expect(
    clippy::too_many_arguments,
    reason = "guarded Word fast/fallback intrinsic emission threads SSA builder, call metadata, and boxed args"
)]
fn emit_guarded_word_intrinsic<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    callee_fid: FuncId,
    op: ScalarOp,
    args: &[ScalarArg],
    inputs: &[ValueId],
    outputs: &[ValueId],
    out_repr: ValRepr,
) -> Result<SsaVal, CodegenError> {
    let tag_c = fl.builder.ins().iconst(types::I64, op.word_tag() as i64);
    let mut cond: Option<Value> = None;
    for &arg in args {
        if let ScalarArg::BoxedWord(wt, _) = arg {
            let eq = fl.builder.ins().icmp(IntCC::Equal, wt, tag_c);
            cond = Some(match cond {
                Some(prev) => fl.builder.ins().band(prev, eq),
                None => eq,
            });
        }
    }
    let all_ok = crate::need(cond, "missing boxed word intrinsic operand")?;
    let (fast_blk, slow_blk, merge_blk) = (
        fl.builder.create_block(),
        fl.builder.create_block(),
        fl.builder.create_block(),
    );
    let mut merge_tys = Vec::new();
    out_repr.push_block_types(&mut merge_tys);
    for ty in merge_tys {
        fl.builder.append_block_param(merge_blk, ty);
    }
    fl.builder.ins().brif(all_ok, fast_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let fast_res = emit_scalar_native(fl, op, args, out_repr);
    let mut fast_raw = Vec::new();
    fast_res.push_values(&mut fast_raw);
    let fast_args: Vec<BlockArg> = fast_raw.into_iter().map(BlockArg::Value).collect();
    fl.builder.ins().jump(merge_blk, &fast_args);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let slow_vals = crate::ssa_ctrl::emit_direct_apply_call(fl, nid, callee_fid, inputs, outputs)?;
    let slow_res = convert_repr(
        &mut fl.builder,
        slow_vals.first().copied().unwrap_or(SsaVal::Unit),
        out_repr,
    );
    let mut slow_raw = Vec::new();
    slow_res.push_values(&mut slow_raw);
    let slow_args: Vec<BlockArg> = slow_raw.into_iter().map(BlockArg::Value).collect();
    fl.builder.ins().jump(merge_blk, &slow_args);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let params = fl.builder.block_params(merge_blk).to_vec();
    SsaVal::from_slice(out_repr, &params, &mut 0)
}

const fn bit_val(arg: ScalarArg) -> Value {
    match arg {
        ScalarArg::Unboxed(v) | ScalarArg::BoxedWord(_, v) => v,
    }
}

fn math_val<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, arg: ScalarArg) -> Value {
    match arg {
        ScalarArg::Unboxed(v) => v,
        ScalarArg::BoxedWord(_, wp) => {
            fl.builder
                .ins()
                .bitcast(types::F64, MachMemFlags::new(), wp)
        }
    }
}

fn emit_scalar_native<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: ScalarOp,
    args: &[ScalarArg],
    out_repr: ValRepr,
) -> SsaVal {
    match op {
        ScalarOp::Bit(bop) => {
            let a = bit_val(args[0]);
            let raw = match bop {
                BitOp::Popcnt => fl.builder.ins().popcnt(a),
                BitOp::Clz => fl.builder.ins().clz(a),
                BitOp::Ctz => fl.builder.ins().ctz(a),
                BitOp::Bswap => fl.builder.ins().bswap(a),
                BitOp::Bitrev => fl.builder.ins().bitrev(a),
                BitOp::Rotl => fl.builder.ins().rotl(a, bit_val(args[1])),
                BitOp::Rotr => fl.builder.ins().rotr(a, bit_val(args[1])),
            };
            convert_repr(&mut fl.builder, SsaVal::I64(raw), out_repr)
        }
        ScalarOp::Math(mop) => {
            let x = math_val(fl, args[0]);
            let raw = match mop {
                MathOp::Sqrt => fl.builder.ins().sqrt(x),
                MathOp::Abs => fl.builder.ins().fabs(x),
                MathOp::Floor => fl.builder.ins().floor(x),
                MathOp::Ceil => fl.builder.ins().ceil(x),
                MathOp::Trunc => fl.builder.ins().trunc(x),
                MathOp::RoundEven => fl.builder.ins().nearest(x),
                MathOp::Copysign => {
                    // Canonicalize sign-source operand so NaN always has positive sign bit 0.
                    let y_raw = math_val(fl, args[1]);
                    let y = canonicalize_f64_ssa(&mut fl.builder, y_raw);
                    fl.builder.ins().fcopysign(x, y)
                }
                MathOp::MinIeee => {
                    let y = math_val(fl, args[1]);
                    fl.builder.ins().fmin(x, y)
                }
                MathOp::MaxIeee => {
                    let y = math_val(fl, args[1]);
                    fl.builder.ins().fmax(x, y)
                }
                MathOp::Fma => {
                    let (y, z) = (math_val(fl, args[1]), math_val(fl, args[2]));
                    fl.builder.ins().fma(x, y, z)
                }
            };
            convert_repr(&mut fl.builder, SsaVal::F64(raw), out_repr)
        }
    }
}
