//! Inline hardware float-to-int SSA lowering (`fcvt_to_sint_sat` -> `cvttsd2si` / `fcvtzs`)
//! for [`zed_zir::PrimOp::CastToInt`] (`Wave O18`).
//!
//! Fast path handles any `f64` (or promoted `f32` or boxed `Word::f64`) strictly inside
//! `[-2^63, +2^63)` (`[-9223372036854775808.0, 9223372036854775808.0)`), where IEEE-754
//! truncation toward zero is guaranteed to produce an exact `i64` in `[i64::MIN, i64::MAX]`.
//! `NaN`, `±Inf`, and out-of-`i64`-range magnitudes (`>= 2^63` or `< -2^63`) branch to a cold
//! C-ABI fallback (`zed_jit_cast_to_int_owned`) so Zed's exact `#notFinite` and arbitrary-precision
//! `BigInt` semantics are 100% preserved.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_rt::tag;
use zed_zir::ValueId;

use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::ssa_coll::unbox_owned_word;
use crate::ssa_lower::FuncLowerCtx;

/// Exact IEEE-754 `f64` representation of `-2^63` (`i64::MIN`, inclusive lower bound).
pub(crate) const I64_MIN_F64: f64 = -9_223_372_036_854_775_808.0;

/// Exact IEEE-754 `f64` representation of `+2^63` (`i64::MAX + 1`, exclusive upper bound).
pub(crate) const I64_BOUND_F64: f64 = 9_223_372_036_854_775_808.0;

const _: () = {
    assert!(I64_MIN_F64.to_bits() == 0xc3e0_0000_0000_0000);
    assert!(I64_BOUND_F64.to_bits() == 0x43e0_0000_0000_0000);
};

fn create_conv_merge<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    out_repr: ValRepr,
) -> (Block, Block) {
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    let mut tys = Vec::with_capacity(2);
    out_repr.push_block_types(&mut tys);
    for ty in tys {
        fl.builder.append_block_param(merge_blk, ty);
    }
    (slow_blk, merge_blk)
}

fn jump_conv_val<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, dst: Block, val: SsaVal) {
    let mut raw = Vec::with_capacity(2);
    val.push_values(&mut raw);
    let args: Vec<BlockArg> = raw.into_iter().map(BlockArg::Value).collect();
    fl.builder.ins().jump(dst, &args);
}

fn finish_conv_merge<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    merge_blk: Block,
    out_repr: ValRepr,
) -> SsaVal {
    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk).to_vec();
    SsaVal::from_slice(out_repr, &ps, &mut 0).unwrap_or(SsaVal::Unit)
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
    sym: ClifFuncId,
    out_repr: ValRepr,
) -> SsaVal {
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
    emit_f64_range_checked_fcvt(fl, f, slow_blk, merge_blk, out_repr);

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let slow_val = call_cast_to_int_slow(fl, sym, wt, wp, out_repr);
    jump_conv_val(fl, merge_blk, slow_val);
    finish_conv_merge(fl, merge_blk, out_repr)
}

/// Lowers `PrimOp::CastToInt` using inline range-checked hardware `fcvt_to_sint_sat`
/// for `UnboxedF64`, `UnboxedF32`, and boxed `Word` (`tag::INT` / `tag::F64`), with
/// a cold `zed_jit_cast_to_int_owned` fallback for `NaN`/`±Inf`/BigInt/string/rat values.
pub(crate) fn emit_cast_to_int_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    if let Some(&vid) = inputs.first() {
        match fl.val(vid) {
            SsaVal::I64(n) => return convert_repr(&mut fl.builder, SsaVal::I64(n), out_repr),
            SsaVal::F64(f) => return emit_f64_to_int_fast(fl, f, sym, out_repr),
            SsaVal::F32(f) => {
                let f64_v = fl.builder.ins().fpromote(types::F64, f);
                return emit_f64_to_int_fast(fl, f64_v, sym, out_repr);
            }
            SsaVal::Word(wt, wp) => return emit_word_to_int_fast(fl, wt, wp, sym, out_repr),
            _ => {}
        }
    }
    let v = inputs.first().map_or(SsaVal::Unit, |&vid| fl.val(vid));
    let (wt, wp) = box_to_word(&mut fl.builder, v);
    call_cast_to_int_slow(fl, sym, wt, wp, out_repr)
}

#[cfg(test)]
mod tests {
    use crate::{AtomTable, JitConfig, JitModule, OptLevel};
    use zed_intern::Interner;
    use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
    use zed_span::Span;
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType, plan_module_rc};

    #[test]
    fn cast_to_int_fast_covers_i64_and_non_float_fallback() {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let mut mb = ModuleBuilder::new();
        let (_, r, params) = mb
            .begin_function(
                interner.intern("f"),
                &[
                    ParamSpec {
                        name: Some(interner.intern("x")),
                        fact: EdgeFact::typed(ZirType::Int),
                    },
                    ParamSpec {
                        name: Some(interner.intern("b")),
                        fact: EdgeFact::typed(ZirType::Bool),
                    },
                ],
                true,
                sp,
            )
            .expect("begin_fn");
        let (_, cast_i) = mb
            .emit_prim(
                r,
                PrimOp::CastToInt,
                &[params[0]],
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .expect("cast_i");
        let (_, cast_b) = mb
            .emit_prim(r, PrimOp::CastToInt, &[params[1]], EdgeFact::default(), sp)
            .expect("cast_b");
        let (_, c1) = mb
            .emit_const(
                r,
                ConstVal::Int(1.into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .expect("c1");
        let (_, sum) = mb
            .emit_prim(
                r,
                PrimOp::Add,
                &[cast_i, c1],
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .expect("sum");
        let _ = cast_b;
        mb.set_region_results(r, &[sum]).expect("res");
        let zir = mb.finish();
        let rc = plan_module_rc(&zir).expect("rc");
        let jit = JitModule::compile(
            &zir,
            &rc,
            JitConfig {
                atoms: AtomTable::default(),
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
            },
        )
        .expect("jit");
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let a0 = OwnedWord::int(7);
        let a1 = OwnedWord::bool(true);
        let out = jit
            .call_by_name_owned(interner.intern("f"), &mut ctx, &[&a0, &a1])
            .expect("call");
        assert_eq!(out.as_int(), Some(8));
        ctx.heap.release(out).expect("release");
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}
