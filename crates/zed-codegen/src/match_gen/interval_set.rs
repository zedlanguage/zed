//! Unified 5-tier adaptive Cranelift SSA codegen for canonical static integer
//! interval-set membership predicates (`design/05-04 §5c.2`, `§6.1`).
//!
//! Lowers [`TestIntervalSetSpec`] (from `x is int[r1, r2, ...]`, multi-range
//! `match` arms, and PE-folded `x in s`) via:
//! 1. **Tier 1 (Trivial):** empty / universal -> constant boolean.
//! 2. **Tier 2 (64-bit Bitmask):** total span `<= 64` -> branchless single-word bitmask.
//! 3. **Tier 3 (Small Linear):** `K <= 4` -> inline branchless unsigned range checks.
//! 4. **Tier 4 (`.rodata` Compact Bitset / Dense-Prefix Split):** bounded span `<= 4096`
//!    or dense low prefix + sparse high tail -> zero-relocation `.rodata` bitset load.
//! 5. **Tier 5 (Sparse Balanced Binary Search):** `K > 4` -> iterative `O(log K)` tree.
//!
//! Under `@cryptosafe` or `#secret` scrutinees, `.rodata` bitset loads, `br_table`,
//! and secret-dependent branches are strictly forbidden; every check lowers
//! branchlessly using constant-time arithmetic/bitwise ops.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::{DataDescription, Module};
use zed_rt::tag;
use zed_zir::{
    IntervalLoweringPlan, NodeId, TestIntervalSetSpec, ValueId, ZirInterval, ZirModule, ZirType,
};

use crate::CodegenError;
use crate::abi_map::{INTERNAL_INTERVAL_SET_TAG, SsaVal, ValRepr, convert_repr};
use crate::closure_gen::pack_words_to_slot;
use crate::match_plan::is_cryptosafe_switch_scope;
use crate::ssa_lower::FuncLowerCtx;

/// Returns `true` when a `ZirType::Unit`-typed `ConstVal::Bytes` carries an
/// inline interval-set spec or constructor marker requiring zero heap
/// allocation, regardless of whether proof-based unboxing is enabled.
#[inline]
pub(crate) fn is_interval_set_unit_const(
    zir: &ZirModule,
    bytes: &[u8],
    out_vid: Option<ValueId>,
) -> bool {
    out_vid.is_some_and(|v| zir.edge_fact(v).is_some_and(|f| f.ty == ZirType::Unit))
        && (zed_zir::is_interval_set_spec_bytes(bytes)
            || zed_zir::is_interval_set_make_marker(bytes)
            || zed_zir::is_type_test_spec_bytes(bytes))
}

/// Packs runtime `IntervalSet` constructor items prefixed with
/// [`INTERNAL_INTERVAL_SET_TAG`] and calls `pset_make` returning a boxed `Word`.
pub(crate) fn emit_interval_set_pack<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: cranelift_module::FuncId,
    items: &[ValueId],
) -> SsaVal {
    let mut vals = Vec::with_capacity(items.len() + 1);
    let tag_v = fl
        .builder
        .ins()
        .iconst(types::I64, i64::from(INTERNAL_INTERVAL_SET_TAG));
    vals.push(SsaVal::Atom(tag_v));
    vals.extend(fl.vals(items));
    let (ptr, len) = pack_words_to_slot(&mut fl.builder, &vals);
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, ptr, len]);
    let r = fl.builder.inst_results(call);
    SsaVal::Word(r[0], r[1])
}

/// Lowers a canonical static [`TestIntervalSetSpec`] membership check on
/// `scrut_vid` into `out_repr` without allocating or mutating RC counts.
pub(crate) fn emit_test_interval_set_ssa<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    spec: &TestIntervalSetSpec,
    scrut_vid: ValueId,
    out_repr: ValRepr,
) -> Result<SsaVal, CodegenError> {
    let force_ct = spec.constant_time
        || fl
            .mctx
            .zir
            .nodes
            .get(nid)
            .is_some_and(|n| is_cryptosafe_switch_scope(fl.mctx.zir, n.region));

    let (x_i64, is_int_opt) = match fl.val(scrut_vid) {
        SsaVal::I64(x) => (x, None),
        SsaVal::Word(tag_v, pay_v) => {
            let is_int = fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, tag_v, tag::INT as i64);
            (pay_v, Some(is_int))
        }
        SsaVal::Unit
        | SsaVal::Bool(_)
        | SsaVal::F32(_)
        | SsaVal::F64(_)
        | SsaVal::Atom(_)
        | SsaVal::NichedPtr(_, _) => {
            let b = fl.builder.ins().iconst(types::I8, i64::from(spec.negated));
            return Ok(convert_repr(&mut fl.builder, SsaVal::Bool(b), out_repr));
        }
    };

    let raw_hit = if force_ct {
        emit_constant_time_raw(fl, x_i64, &spec.intervals)
    } else {
        let plan = spec.clone().with_negated(false).classify_strategy();
        emit_plan_raw(fl, x_i64, &plan)?
    };

    let masked = match is_int_opt {
        Some(is_int) => fl.builder.ins().band(is_int, raw_hit),
        None => raw_hit,
    };
    let final_b = if spec.negated {
        let one = fl.builder.ins().iconst(types::I8, 1);
        fl.builder.ins().bxor(masked, one)
    } else {
        masked
    };
    Ok(convert_repr(
        &mut fl.builder,
        SsaVal::Bool(final_b),
        out_repr,
    ))
}

/// Strictly branchless, cache-oblivious lowering for `@cryptosafe` / `#secret`
/// values: ZERO `.rodata` bitset loads, ZERO `br_table`, ZERO secret branches,
/// and ZERO variable-count secret shifts (`ushr`/`ishl`).
fn emit_constant_time_raw<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    x_i64: Value,
    ivs: &[ZirInterval],
) -> Value {
    if ivs.is_empty() {
        return fl.builder.ins().iconst(types::I8, 0);
    }
    if ivs.len() == 1 && ivs[0].is_universal() {
        return fl.builder.ins().iconst(types::I8, 1);
    }
    emit_linear_raw(fl, x_i64, ivs)
}

fn emit_plan_raw<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    x_i64: Value,
    plan: &IntervalLoweringPlan,
) -> Result<Value, CodegenError> {
    match plan {
        IntervalLoweringPlan::DensePrefixSplit {
            prefix,
            split_hi,
            tail,
            ..
        } => {
            let pivot = fl.builder.ins().iconst(types::I64, *split_hi);
            let in_prefix = fl
                .builder
                .ins()
                .icmp(IntCC::SignedLessThanOrEqual, x_i64, pivot);
            let prefix_blk = fl.builder.create_block();
            let tail_blk = fl.builder.create_block();
            let merge_blk = fl.builder.create_block();
            fl.builder.append_block_param(merge_blk, types::I8);
            fl.builder
                .ins()
                .brif(in_prefix, prefix_blk, &[], tail_blk, &[]);

            fl.builder.switch_to_block(prefix_blk);
            fl.builder.seal_block(prefix_blk);
            let p_hit = emit_leaf_plan_raw(fl, x_i64, prefix)?;
            fl.builder.ins().jump(merge_blk, &[BlockArg::Value(p_hit)]);

            fl.builder.switch_to_block(tail_blk);
            fl.builder.seal_block(tail_blk);
            let t_hit = emit_leaf_plan_raw(fl, x_i64, tail)?;
            fl.builder.ins().jump(merge_blk, &[BlockArg::Value(t_hit)]);

            fl.builder.switch_to_block(merge_blk);
            fl.builder.seal_block(merge_blk);
            Ok(fl.builder.block_params(merge_blk)[0])
        }
        other => emit_leaf_plan_raw(fl, x_i64, other),
    }
}

fn emit_leaf_plan_raw<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    x_i64: Value,
    plan: &IntervalLoweringPlan,
) -> Result<Value, CodegenError> {
    match plan {
        IntervalLoweringPlan::Trivial(b) => Ok(fl.builder.ins().iconst(types::I8, i64::from(*b))),
        IntervalLoweringPlan::Bitmask64 { base, mask, .. } => {
            Ok(emit_bitmask64_raw(fl, x_i64, *base, *mask))
        }
        IntervalLoweringPlan::Linear { intervals, .. } => Ok(emit_linear_raw(fl, x_i64, intervals)),
        IntervalLoweringPlan::RodataBitset {
            base, span, bytes, ..
        } => emit_rodata_bitset_raw(fl, x_i64, *base, *span, bytes),
        IntervalLoweringPlan::BinarySearch { intervals, .. } => {
            Ok(emit_binary_search_raw(fl, x_i64, intervals))
        }
        IntervalLoweringPlan::DensePrefixSplit { .. } => Ok(fl.builder.ins().iconst(types::I8, 0)),
    }
}

fn emit_bitmask64_raw<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    x_i64: Value,
    base: i64,
    mask: u64,
) -> Value {
    let u = if base == 0 {
        x_i64
    } else {
        let bv = fl.builder.ins().iconst(types::I64, base);
        fl.builder.ins().isub(x_i64, bv)
    };
    let in_rng = fl.builder.ins().icmp_imm_u(IntCC::UnsignedLessThan, u, 64);
    let sh = fl.builder.ins().band_imm_u(u, 63);
    let mv = fl.builder.ins().iconst(types::I64, mask.cast_signed());
    let shifted = fl.builder.ins().ushr(mv, sh);
    let bit = fl.builder.ins().band_imm_u(shifted, 1);
    let bit8 = fl.builder.ins().ireduce(types::I8, bit);
    fl.builder.ins().band(in_rng, bit8)
}

fn emit_linear_raw<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    x_i64: Value,
    ivs: &[ZirInterval],
) -> Value {
    let mut acc: Option<Value> = None;
    for &iv in ivs {
        let hit = if iv.lo == iv.hi {
            let v = fl.builder.ins().iconst(types::I64, iv.lo);
            fl.builder.ins().icmp(IntCC::Equal, x_i64, v)
        } else {
            let d = if iv.lo == 0 {
                x_i64
            } else {
                let lo_v = fl.builder.ins().iconst(types::I64, iv.lo);
                fl.builder.ins().isub(x_i64, lo_v)
            };
            let w_v = fl
                .builder
                .ins()
                .iconst(types::I64, iv.hi.abs_diff(iv.lo).cast_signed());
            fl.builder
                .ins()
                .icmp(IntCC::UnsignedLessThanOrEqual, d, w_v)
        };
        acc = Some(match acc {
            Some(prev) => fl.builder.ins().bor(prev, hit),
            None => hit,
        });
    }
    match acc {
        Some(v) => v,
        None => fl.builder.ins().iconst(types::I8, 0),
    }
}

fn define_rodata_bitset<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    bytes: &[u8],
) -> Result<Value, CodegenError> {
    let did = fl.mctx.clif.declare_anonymous_data(false, false)?;
    let mut desc = DataDescription::new();
    desc.set_align(1);
    desc.define(bytes.to_vec().into_boxed_slice());
    fl.mctx.clif.define_data(did, &desc)?;
    let gv = fl.mctx.clif.declare_data_in_func(did, fl.builder.func);
    Ok(fl.builder.ins().symbol_value(types::I64, gv))
}

fn emit_rodata_bitset_raw<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    x_i64: Value,
    base: i64,
    span: usize,
    bytes: &[u8],
) -> Result<Value, CodegenError> {
    let u = if base == 0 {
        x_i64
    } else {
        let bv = fl.builder.ins().iconst(types::I64, base);
        fl.builder.ins().isub(x_i64, bv)
    };
    let span_v = fl.builder.ins().iconst(types::I64, span as i64);
    let in_rng = fl.builder.ins().icmp(IntCC::UnsignedLessThan, u, span_v);
    let load_blk = fl.builder.create_block();
    let miss_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.append_block_param(merge_blk, types::I8);
    fl.builder.ins().brif(in_rng, load_blk, &[], miss_blk, &[]);

    fl.builder.switch_to_block(load_blk);
    fl.builder.seal_block(load_blk);
    let lut_ptr = define_rodata_bitset(fl, bytes)?;
    let byte_idx = fl.builder.ins().ushr_imm_u(u, 3);
    let addr = fl.builder.ins().iadd(lut_ptr, byte_idx);
    let flags = MachMemFlags::trusted().with_readonly();
    let byte_u8 = fl.builder.ins().load(types::I8, flags, addr, 0);
    let byte_u64 = fl.builder.ins().uextend(types::I64, byte_u8);
    let bit_pos = fl.builder.ins().band_imm_u(u, 7);
    let shifted = fl.builder.ins().ushr(byte_u64, bit_pos);
    let bit = fl.builder.ins().band_imm_u(shifted, 1);
    let hit = fl.builder.ins().ireduce(types::I8, bit);
    fl.builder.ins().jump(merge_blk, &[BlockArg::Value(hit)]);

    fl.builder.switch_to_block(miss_blk);
    fl.builder.seal_block(miss_blk);
    let zero = fl.builder.ins().iconst(types::I8, 0);
    fl.builder.ins().jump(merge_blk, &[BlockArg::Value(zero)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    Ok(fl.builder.block_params(merge_blk)[0])
}

/// Strictly iterative `O(log K)` balanced binary search over sorted disjoint
/// intervals (`K > 4`).
fn emit_binary_search_raw<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    x_i64: Value,
    ivs: &[ZirInterval],
) -> Value {
    let merge_blk = fl.builder.create_block();
    fl.builder.append_block_param(merge_blk, types::I8);
    let hit_blk = fl.builder.create_block();
    let miss_blk = fl.builder.create_block();

    let mut work: Vec<(Option<Block>, usize, usize)> = vec![(None, 0, ivs.len())];
    while let Some((blk_opt, start, end)) = work.pop() {
        if let Some(blk) = blk_opt {
            fl.builder.switch_to_block(blk);
            fl.builder.seal_block(blk);
        }
        let len = end.saturating_sub(start);
        if len <= 2 {
            let hit = emit_linear_raw(fl, x_i64, &ivs[start..end]);
            fl.builder.ins().jump(merge_blk, &[BlockArg::Value(hit)]);
        } else {
            let mid = start + len / 2;
            let pivot = ivs[mid];
            let lo_v = fl.builder.ins().iconst(types::I64, pivot.lo);
            let is_lt = fl.builder.ins().icmp(IntCC::SignedLessThan, x_i64, lo_v);
            let left_blk = fl.builder.create_block();
            let ge_blk = fl.builder.create_block();
            fl.builder.ins().brif(is_lt, left_blk, &[], ge_blk, &[]);

            fl.builder.switch_to_block(ge_blk);
            fl.builder.seal_block(ge_blk);
            let hi_v = fl.builder.ins().iconst(types::I64, pivot.hi);
            let is_le = fl
                .builder
                .ins()
                .icmp(IntCC::SignedLessThanOrEqual, x_i64, hi_v);
            let right_blk = fl.builder.create_block();
            fl.builder.ins().brif(is_le, hit_blk, &[], right_blk, &[]);

            work.push((Some(right_blk), mid + 1, end));
            work.push((Some(left_blk), start, mid));
        }
    }

    fl.builder.switch_to_block(hit_blk);
    fl.builder.seal_block(hit_blk);
    let one = fl.builder.ins().iconst(types::I8, 1);
    fl.builder.ins().jump(merge_blk, &[BlockArg::Value(one)]);

    fl.builder.switch_to_block(miss_blk);
    fl.builder.seal_block(miss_blk);
    let zero = fl.builder.ins().iconst(types::I8, 0);
    fl.builder.ins().jump(merge_blk, &[BlockArg::Value(zero)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    fl.builder.block_params(merge_blk)[0]
}
