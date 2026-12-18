//! Inline hardware float-to-int SSA lowering (`fcvt_to_sint_sat`) for [`zed_zir::PrimOp::CastToInt`],
//! with proven-range elision, round-trip elision, `trunc` fusion, and cold out-of-range fallback.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_num::Int;
use zed_rt::tag;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, IntrinsicId, NodeKind, PrimOp, ValueId, ValueOrigin,
};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::ssa_coll::unbox_owned_word;
use crate::ssa_lower::FuncLowerCtx;

/// Exact IEEE-754 `f64` representation of `-2^63` (`i64::MIN`, inclusive lower bound).
pub(crate) const I64_MIN_F64: f64 = -9_223_372_036_854_775_808.0;

/// Exact IEEE-754 `f64` representation of `+2^63` (`i64::MAX + 1`, exclusive upper bound).
pub(crate) const I64_BOUND_F64: f64 = 9_223_372_036_854_775_808.0;

/// Largest `i64` whose IEEE-754 `f64` representation is strictly `< +2^63` (`2^63 - 1024`).
pub(crate) const MAX_EXACT_I64_IN_F64: i64 = 9_223_372_036_854_774_784;

/// Maximum magnitude `2^53` where `i64 -> f64 -> i64` is guaranteed lossless.
const MAX_LOSSLESS_I64_IN_F64: i64 = 9_007_199_254_740_992;

/// Maximum magnitude `2^24` where `i64 -> f32 -> i64` is guaranteed lossless.
const MAX_LOSSLESS_I64_IN_F32: i64 = 16_777_216;

const _: () = {
    assert!(I64_MIN_F64.to_bits() == 0xc3e0_0000_0000_0000);
    assert!(I64_BOUND_F64.to_bits() == 0x43e0_0000_0000_0000);
    assert!((MAX_EXACT_I64_IN_F64 as f64) < I64_BOUND_F64);
    assert!(((MAX_EXACT_I64_IN_F64 + 1023) as f64) == I64_BOUND_F64);
};

fn domain_within_bounds(dom: &DomainSummary, lo_bound: i64, hi_bound: i64) -> bool {
    let iv_ok = dom.interval.as_ref().is_some_and(|iv| {
        iv.lo
            .as_ref()
            .and_then(Int::to_i64)
            .is_some_and(|v| v >= lo_bound)
            && iv
                .hi
                .as_ref()
                .and_then(Int::to_i64)
                .is_some_and(|v| v <= hi_bound)
    });
    iv_ok
        || dom.finite_set.as_ref().is_some_and(|set| {
            !set.is_empty()
                && set
                    .iter()
                    .all(|x| x.to_i64().is_some_and(|v| v >= lo_bound && v <= hi_bound))
        })
}

fn edge_within_bounds<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
    lo_bound: i64,
    hi_bound: i64,
) -> bool {
    fl.mctx
        .zir
        .edge_fact(vid)
        .and_then(|f| f.domain.as_ref())
        .is_some_and(|d| domain_within_bounds(d, lo_bound, hi_bound))
}

fn producer_node_kind<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
) -> Option<(NodeKind, Option<ValueId>)> {
    let ValueOrigin::NodeOutput { node, .. } = fl.mctx.zir.values.get(vid)?.origin else {
        return None;
    };
    let kind = fl.mctx.zir.nodes.get(node)?.kind;
    let first_in = fl
        .mctx
        .zir
        .node_inputs(node)
        .and_then(|ins| ins.first())
        .copied();
    Some((kind, first_in))
}

fn is_proven_i64_range_f64<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, vid: ValueId) -> bool {
    if edge_within_bounds(fl, vid, i64::MIN, MAX_EXACT_I64_IN_F64) {
        return true;
    }
    let Some((kind, first_in)) = producer_node_kind(fl, vid) else {
        return false;
    };
    match (kind, first_in) {
        (NodeKind::Const(cid), _) => match fl.mctx.zir.consts.get(cid) {
            Some(ConstVal::F64(c)) => {
                let x = c.get();
                x.is_finite() && (I64_MIN_F64..I64_BOUND_F64).contains(&x)
            }
            Some(ConstVal::F32(c)) => {
                let x = f64::from(c.get());
                x.is_finite() && (I64_MIN_F64..I64_BOUND_F64).contains(&x)
            }
            _ => false,
        },
        (NodeKind::Prim(PrimOp::CastToF64 | PrimOp::CastToF32), Some(src_vid)) => {
            edge_within_bounds(fl, src_vid, i64::MIN, MAX_EXACT_I64_IN_F64)
        }
        (NodeKind::Prim(PrimOp::Neg | PrimOp::Abs), Some(src_vid)) => {
            edge_within_bounds(fl, src_vid, i64::MIN + 1, MAX_EXACT_I64_IN_F64)
        }
        (
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            },
            Some(src_vid),
        ) => match fl.mctx.zir.intrinsic_of(fid) {
            Some(
                IntrinsicId::MathFloor
                | IntrinsicId::MathCeil
                | IntrinsicId::MathTrunc
                | IntrinsicId::MathRoundEven,
            ) => edge_within_bounds(fl, src_vid, i64::MIN + 1, MAX_EXACT_I64_IN_F64 - 1),
            _ => false,
        },
        _ => false,
    }
}

fn try_elide_cast_to_float_roundtrip<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let (kind, Some(src_vid)) = producer_node_kind(fl, vid)? else {
        return None;
    };
    let max_lossless = match kind {
        NodeKind::Prim(PrimOp::CastToF64) => MAX_LOSSLESS_I64_IN_F64,
        NodeKind::Prim(PrimOp::CastToF32) => MAX_LOSSLESS_I64_IN_F32,
        _ => return None,
    };
    if !edge_within_bounds(fl, src_vid, -max_lossless, max_lossless) {
        return None;
    }
    let SsaVal::I64(n) = fl.val(src_vid) else {
        return None;
    };
    Some(convert_repr(&mut fl.builder, SsaVal::I64(n), out_repr))
}

fn unwrap_math_trunc_input<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
) -> Option<ValueId> {
    let (
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        },
        Some(src_vid),
    ) = producer_node_kind(fl, vid)?
    else {
        return None;
    };
    if fl.mctx.zir.intrinsic_of(fid) != Some(IntrinsicId::MathTrunc) {
        return None;
    }
    matches!(fl.val(src_vid), SsaVal::F64(_) | SsaVal::F32(_)).then_some(src_vid)
}

fn create_conv_merge<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    out_repr: ValRepr,
) -> (Block, Block) {
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    fl.builder.append_block_param(merge_blk, types::I64);
    if !matches!(out_repr, ValRepr::UnboxedI64) {
        fl.builder.append_block_param(merge_blk, types::I64);
    }
    (slow_blk, merge_blk)
}

fn jump_conv_val<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, dst: Block, val: SsaVal) {
    match val {
        SsaVal::I64(v) => {
            fl.builder.ins().jump(dst, &[BlockArg::Value(v)]);
        }
        other => {
            let (t, p) = box_to_word(&mut fl.builder, other);
            fl.builder
                .ins()
                .jump(dst, &[BlockArg::Value(t), BlockArg::Value(p)]);
        }
    }
}

fn finish_conv_merge<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    merge_blk: Block,
    out_repr: ValRepr,
) -> SsaVal {
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    if matches!(out_repr, ValRepr::UnboxedI64) {
        SsaVal::I64(ps[0])
    } else {
        SsaVal::Word(ps[0], ps[1])
    }
}

fn call_cast_to_int_slow<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    wt: Value,
    wp: Value,
    out_repr: ValRepr,
) -> SsaVal {
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, wt, wp]);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    unbox_owned_word(fl, out_repr, rt, rp)
}

fn emit_f64_range_checked_fcvt<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    f: Value,
    slow_blk: Block,
    merge_blk: Block,
    out_repr: ValRepr,
) {
    let lo = fl.builder.ins().f64const(I64_MIN_F64);
    let hi = fl.builder.ins().f64const(I64_BOUND_F64);
    let ge_lo = fl.builder.ins().fcmp(FloatCC::GreaterThanOrEqual, f, lo);
    let lt_hi = fl.builder.ins().fcmp(FloatCC::LessThan, f, hi);
    let in_range = fl.builder.ins().band(ge_lo, lt_hi);
    let fast_blk = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(in_range, fast_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let iv = fl.builder.ins().fcvt_to_sint_sat(types::I64, f);
    let fast_val = convert_repr(&mut fl.builder, SsaVal::I64(iv), out_repr);
    jump_conv_val(fl, merge_blk, fast_val);
}

fn emit_f64_to_int_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    f: Value,
    proven_in_range: bool,
    sym: ClifFuncId,
    out_repr: ValRepr,
) -> SsaVal {
    if proven_in_range {
        let iv = fl.builder.ins().fcvt_to_sint_sat(types::I64, f);
        return convert_repr(&mut fl.builder, SsaVal::I64(iv), out_repr);
    }
    let (slow_blk, merge_blk) = create_conv_merge(fl, out_repr);
    emit_f64_range_checked_fcvt(fl, f, slow_blk, merge_blk, out_repr);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (wt, wp) = box_to_word(&mut fl.builder, SsaVal::F64(f));
    let slow_val = call_cast_to_int_slow(fl, sym, wt, wp, out_repr);
    jump_conv_val(fl, merge_blk, slow_val);
    finish_conv_merge(fl, merge_blk, out_repr)
}

fn emit_word_to_int_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wt: Value,
    wp: Value,
    proven_in_range: bool,
    sym: ClifFuncId,
    out_repr: ValRepr,
) -> SsaVal {
    let (slow_blk, merge_blk) = create_conv_merge(fl, out_repr);
    let int_blk = fl.builder.create_block();
    let check_f64_blk = fl.builder.create_block();
    let f64_blk = fl.builder.create_block();

    let is_int = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::INT as i64);
    fl.builder
        .ins()
        .brif(is_int, int_blk, &[], check_f64_blk, &[]);

    fl.builder.switch_to_block(int_blk);
    fl.builder.seal_block(int_blk);
    let int_val = convert_repr(&mut fl.builder, SsaVal::I64(wp), out_repr);
    jump_conv_val(fl, merge_blk, int_val);

    fl.builder.switch_to_block(check_f64_blk);
    fl.builder.seal_block(check_f64_blk);
    let is_f64 = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, wt, tag::F64 as i64);
    fl.builder.ins().brif(is_f64, f64_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(f64_blk);
    fl.builder.seal_block(f64_blk);
    let f = fl
        .builder
        .ins()
        .bitcast(types::F64, MachMemFlags::new(), wp);
    if proven_in_range {
        let iv = fl.builder.ins().fcvt_to_sint_sat(types::I64, f);
        let fast_val = convert_repr(&mut fl.builder, SsaVal::I64(iv), out_repr);
        jump_conv_val(fl, merge_blk, fast_val);
    } else {
        emit_f64_range_checked_fcvt(fl, f, slow_blk, merge_blk, out_repr);
    }

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let slow_val = call_cast_to_int_slow(fl, sym, wt, wp, out_repr);
    jump_conv_val(fl, merge_blk, slow_val);
    finish_conv_merge(fl, merge_blk, out_repr)
}

/// Lowers `PrimOp::CastToInt` using branchless or range-checked hardware
/// `fcvt_to_sint_sat` for `UnboxedF64`, `UnboxedF32`, and boxed `Word`
/// (`tag::INT` / `tag::F64`), with `math.trunc` fusion and cold
/// `zed_jit_cast_to_int_owned` fallback for `NaN`/`±Inf`/BigInt/string/rat.
pub(crate) fn emit_cast_to_int_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    if let Some(&orig_vid) = inputs.first() {
        if let Some(elided) = try_elide_cast_to_float_roundtrip(fl, orig_vid, out_repr) {
            return elided;
        }
        let proven_in_range = is_proven_i64_range_f64(fl, orig_vid);
        let eff_vid = unwrap_math_trunc_input(fl, orig_vid).unwrap_or(orig_vid);
        let in_range = proven_in_range || is_proven_i64_range_f64(fl, eff_vid);
        match fl.val(eff_vid) {
            SsaVal::I64(n) => return convert_repr(&mut fl.builder, SsaVal::I64(n), out_repr),
            SsaVal::F64(f) => return emit_f64_to_int_fast(fl, f, in_range, sym, out_repr),
            SsaVal::F32(f) => {
                let f64_v = fl.builder.ins().fpromote(types::F64, f);
                return emit_f64_to_int_fast(fl, f64_v, in_range, sym, out_repr);
            }
            SsaVal::Word(wt, wp) => {
                return emit_word_to_int_fast(fl, wt, wp, in_range, sym, out_repr);
            }
            _ => {}
        }
    }
    let v = inputs.first().map_or(SsaVal::Unit, |&vid| fl.val(vid));
    let (wt, wp) = box_to_word(&mut fl.builder, v);
    call_cast_to_int_slow(fl, sym, wt, wp, out_repr)
}

#[cfg(test)]
mod tests {
    use super::domain_within_bounds;
    use crate::{AtomTable, JitConfig, JitModule, OptLevel};
    use zed_intern::Interner;
    use zed_num::{CanonF32, CanonF64, Int};
    use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
    use zed_span::Span;
    use zed_zir::{
        ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, IntrinsicId, ModuleBuilder,
        ParamSpec, PrimOp, ZirType, plan_module_rc,
    };

    #[test]
    fn cast_to_int_fast_covers_i64_f32_const_neg_boxed_and_non_float() {
        let fs = DomainSummary {
            finite_set: Some(vec![Int::from(-5)]),
            ..Default::default()
        };
        assert!(domain_within_bounds(&fs, -10, 10) && !domain_within_bounds(&fs, 0, 10));
        let (mut it, sp, mut b) = (Interner::new(), Span::synthetic(), ModuleBuilder::new());
        let iv = DomainSummary::from_interval(IntInterval::closed(Int::from(-100), Int::from(100)));
        let (ti, tf, tf3) = (
            EdgeFact::typed(ZirType::Int),
            EdgeFact::typed(ZirType::F64),
            EdgeFact::typed(ZirType::F32),
        );
        let bx = EdgeFact::typed(ZirType::Union(vec![ZirType::F64, ZirType::Int]))
            .with_domain(iv.clone());
        let ps = [
            ParamSpec::new(ti.clone().with_domain(iv)),
            ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
            ParamSpec::new(bx),
            ParamSpec::new(tf.clone()),
        ];
        let (_, r, p) = b.begin_function(it.intern("f"), &ps, true, sp).expect("f");
        let fp = [ParamSpec::new(tf.clone())];
        let (sq_id, sr, sps) = b
            .begin_function(it.intern("ms"), &fp, false, sp)
            .expect("sr");
        b.set_region_results(sr, &[sps[0]]).expect("sr");
        b.record_intrinsic(sq_id, IntrinsicId::MathSqrt);
        let (tr_id, tr, tps) = b
            .begin_function(it.intern("mt"), &fp, false, sp)
            .expect("tr");
        b.set_region_results(tr, &[tps[0]]).expect("tr");
        b.record_intrinsic(tr_id, IntrinsicId::MathTrunc);
        let mut ep = |op, ins: &[_], ef| b.emit_prim(r, op, ins, ef, sp).expect("p").1;
        let (ci, cw, cu) = (
            ep(PrimOp::CastToInt, &[p[0]], ti.clone()),
            ep(PrimOp::CastToInt, &[p[2]], ti.clone()),
            ep(PrimOp::CastToInt, &[p[3]], ti.clone()),
        );
        let tf32 = ep(PrimOp::CastToF32, &[p[0]], tf3.clone());
        let neg = ep(PrimOp::Neg, &[p[0]], tf.clone());
        let s0 = ep(PrimOp::Add, &[ci, cw], ti.clone());
        let sum = ep(PrimOp::Add, &[s0, cu], ti.clone());
        let f4 = b
            .emit_const(r, ConstVal::F64(CanonF64::new(4.0)), tf.clone(), sp)
            .expect("4")
            .1;
        let f3 = b
            .emit_const(r, ConstVal::F32(CanonF32::new(3.0)), tf3, sp)
            .expect("3")
            .1;
        let sq = b
            .emit_apply(
                r,
                ApplyTarget::Direct(sq_id),
                &[f4],
                std::slice::from_ref(&tf),
                sp,
            )
            .expect("s")
            .1[0];
        let trv = b
            .emit_apply(
                r,
                ApplyTarget::Direct(tr_id),
                &[p[3]],
                std::slice::from_ref(&tf),
                sp,
            )
            .expect("t")
            .1[0];
        let trb = b
            .emit_apply(r, ApplyTarget::Direct(tr_id), &[p[0]], &[tf], sp)
            .expect("t")
            .1[0];
        for (i, &v) in [p[1], sq, f4, f3, tf32, neg, trv, trb].iter().enumerate() {
            let ef = if i < 2 {
                EdgeFact::default()
            } else {
                ti.clone()
            };
            let _ = b.emit_prim(r, PrimOp::CastToInt, &[v], ef, sp).expect("c");
        }
        b.set_region_results(r, &[sum]).expect("res");
        let zir = b.finish();
        let rc = plan_module_rc(&zir).expect("rc");
        let cfg = JitConfig {
            atoms: AtomTable::default(),
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        };
        let jit = JitModule::compile(&zir, &rc, cfg).expect("jit");
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let a = [
            OwnedWord::int(7),
            OwnedWord::bool(true),
            OwnedWord::f64(3.9),
            OwnedWord::f64(2.5),
        ];
        let out = jit
            .call_by_name_owned(it.intern("f"), &mut ctx, &[&a[0], &a[1], &a[2], &a[3]])
            .expect("ok");
        assert_eq!(out.as_int(), Some(12));
        ctx.heap.release(out).expect("rel");
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}
