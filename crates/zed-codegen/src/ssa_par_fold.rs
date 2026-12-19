//! Native Cranelift SSA lowering and C-ABI symbol registration for
//! `R3-04/par-fold` (`PrimOp::ParFold`).
//!
//! Includes a zero-allocation register-only inline fast path for small literal
//! arrays of unboxed `Bool`/`Int` scalars (overflow-free associative ops) and
//! sub-quantum / `@cryptosafe` routing directly to `zed_rt_fold_seq_serial`
//! with zero heartbeat-scheduler overhead.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, Type, Value, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::{
    PAR_FOLD_FLAG_EMPTY_ATOM, abi, builtin_atom, par_fold_carrier, par_fold_op, par_fold_policy,
    tag,
};
use zed_zir::par_fold_flags::{self, ParFoldFlags};
use zed_zir::{ConstVal, NodeKind, PrimOp, ValueId, ValueOrigin};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr, make_sig, unbox_from_word};
use crate::rt_par_fold;
use crate::ssa_lower::FuncLowerCtx;

const PAR_FOLD_SUB_QUANTUM_ELEMS: usize = 16_384;
const PAR_FOLD_INLINE_MAX_ELEMS: usize = 8;

const _: () = {
    assert!(par_fold_flags::op::ADD == par_fold_op::ADD);
    assert!(par_fold_flags::op::MUL == par_fold_op::MUL);
    assert!(par_fold_flags::op::MIN == par_fold_op::MIN);
    assert!(par_fold_flags::op::MAX == par_fold_op::MAX);
    assert!(par_fold_flags::op::AND == par_fold_op::AND);
    assert!(par_fold_flags::op::OR == par_fold_op::OR);
    assert!(par_fold_flags::op::BIT_AND == par_fold_op::BIT_AND);
    assert!(par_fold_flags::op::BIT_OR == par_fold_op::BIT_OR);
    assert!(par_fold_flags::op::BIT_XOR == par_fold_op::BIT_XOR);
    assert!(par_fold_flags::policy::CANONICAL_TREE == par_fold_policy::CANONICAL_TREE);
    assert!(par_fold_flags::policy::COMPENSATED_F64 == par_fold_policy::COMPENSATED_F64);
    assert!(par_fold_flags::policy::EXACT_F64 == par_fold_policy::EXACT_F64);
    assert!(par_fold_flags::carrier::AUTO == par_fold_carrier::AUTO);
    assert!(par_fold_flags::carrier::INT == par_fold_carrier::INT);
    assert!(par_fold_flags::carrier::F64 == par_fold_carrier::F64);
    assert!(par_fold_flags::carrier::BOOL == par_fold_carrier::BOOL);
    assert!(par_fold_flags::FLAG_EMPTY_ATOM == PAR_FOLD_FLAG_EMPTY_ATOM);
};

/// Declared Cranelift `FuncId` handles for `R3-04/par-fold` C-ABI entrypoints.
#[derive(Clone, Copy, Debug)]
pub struct ParFoldRtSymbols {
    /// `zed_rt_par_fold_seq_canonical(ctx, ct, cp, op, flags, empty, terr) -> Word`
    pub seq_canonical: ClifFuncId,
    /// `zed_rt_par_fold_seq_f64_canonical(ctx, ct, cp, op, flags, empty, terr) -> Word`
    pub seq_f64_canonical: ClifFuncId,
    /// `zed_rt_par_fold_seq_f64_compensated(ctx, ct, cp, flags, empty, terr) -> Word`
    pub seq_f64_compensated: ClifFuncId,
    /// `zed_rt_par_fold_seq_f64_exact(ctx, ct, cp, flags, empty, terr) -> Word`
    pub seq_f64_exact: ClifFuncId,
    /// `zed_jit_par_fold_bigint_fallback(ctx, atoms, ct, cp, op, empty_atom) -> Word`
    pub bigint_fallback: ClifFuncId,
    /// `zed_rt_fold_seq_serial(ctx, ct, cp, op, flags, empty, terr) -> Word` (`SerialCooperative`)
    pub seq_serial: ClifFuncId,
    /// `zed_jit_fold_bigint_fallback_serial(ctx, atoms, ct, cp, op, empty_atom) -> Word`
    pub bigint_fallback_serial: ClifFuncId,
}

const I64: Type = types::I64;
const I32: Type = types::I32;
const I8: Type = types::I8;
const WORD: &[Type] = &[I64, I64];

const PAR_FOLD_DECL_SPECS: &[(&str, &[Type], &[Type])] = &[
    (
        "zed_rt_par_fold_seq_canonical",
        &[I64, I64, I64, I8, I32, I32, I32],
        WORD,
    ),
    (
        "zed_rt_par_fold_seq_f64_canonical",
        &[I64, I64, I64, I8, I32, I32, I32],
        WORD,
    ),
    (
        "zed_rt_par_fold_seq_f64_compensated",
        &[I64, I64, I64, I32, I32, I32],
        WORD,
    ),
    (
        "zed_rt_par_fold_seq_f64_exact",
        &[I64, I64, I64, I32, I32, I32],
        WORD,
    ),
    (
        "zed_jit_par_fold_bigint_fallback",
        &[I64, I64, I64, I64, I8, I8],
        WORD,
    ),
    (
        "zed_rt_fold_seq_serial",
        &[I64, I64, I64, I8, I32, I32, I32],
        WORD,
    ),
    (
        "zed_jit_fold_bigint_fallback_serial",
        &[I64, I64, I64, I64, I8, I8],
        WORD,
    ),
];

/// Registers all `zed_rt_par_fold_*` and `zed_jit_par_fold_*` C-ABI symbols with Cranelift JIT.
pub(crate) fn register_par_fold_rt_symbols(builder: &mut JITBuilder) {
    let entries: &[(&str, *const u8)] = &[
        (
            "zed_rt_par_fold_set_workers",
            abi::zed_rt_par_fold_set_workers as *const u8,
        ),
        (
            "zed_rt_par_fold_f64_canonical",
            abi::zed_rt_par_fold_f64_canonical as *const u8,
        ),
        (
            "zed_rt_par_fold_f64_compensated",
            abi::zed_rt_par_fold_f64_compensated as *const u8,
        ),
        (
            "zed_rt_par_fold_f64_exact",
            abi::zed_rt_par_fold_f64_exact as *const u8,
        ),
        (
            "zed_rt_par_fold_canonical_tree",
            abi::zed_rt_par_fold_canonical_tree as *const u8,
        ),
        (
            "zed_rt_par_fold_seq_canonical",
            abi::zed_rt_par_fold_seq_canonical as *const u8,
        ),
        (
            "zed_rt_par_fold_seq_f64_canonical",
            abi::zed_rt_par_fold_seq_f64_canonical as *const u8,
        ),
        (
            "zed_rt_par_fold_seq_f64_compensated",
            abi::zed_rt_par_fold_seq_f64_compensated as *const u8,
        ),
        (
            "zed_rt_par_fold_seq_f64_exact",
            abi::zed_rt_par_fold_seq_f64_exact as *const u8,
        ),
        (
            "zed_rt_par_fold_pam_cached",
            abi::zed_rt_par_fold_pam_cached as *const u8,
        ),
        (
            "zed_jit_par_fold_bigint_fallback",
            rt_par_fold::zed_jit_par_fold_bigint_fallback as *const u8,
        ),
        (
            "zed_rt_fold_seq_serial",
            abi::zed_rt_fold_seq_serial as *const u8,
        ),
        (
            "zed_jit_fold_bigint_fallback_serial",
            rt_par_fold::zed_jit_fold_bigint_fallback_serial as *const u8,
        ),
    ];
    for &(name, ptr) in entries {
        builder.symbol(name, ptr);
    }
}

/// Declares all `R3-04/par-fold` C-ABI symbols in `module`.
pub(crate) fn declare_par_fold_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<ParFoldRtSymbols, CodegenError> {
    let mut ids = Vec::with_capacity(PAR_FOLD_DECL_SPECS.len());
    for &(name, params, rets) in PAR_FOLD_DECL_SPECS {
        let sig = make_sig(module, params, rets);
        ids.push(module.declare_function(name, Linkage::Import, &sig)?);
    }
    Ok(ParFoldRtSymbols {
        seq_canonical: ids[0],
        seq_f64_canonical: ids[1],
        seq_f64_compensated: ids[2],
        seq_f64_exact: ids[3],
        bigint_fallback: ids[4],
        seq_serial: ids[5],
        bigint_fallback_serial: ids[6],
    })
}

/// Lowers [`PrimOp::ParFold`] into register-only inline reductions for small
/// literal arrays of unboxed scalars, `zed_rt_fold_seq_serial` for serial,
/// `@cryptosafe`, or statically sub-quantum collections, or direct C-ABI calls
/// to `zed_rt_par_fold_seq_*` with `BigInt` overflow fallback.
pub(crate) fn try_emit_par_fold<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    if op != PrimOp::ParFold {
        return None;
    }
    let coll_vid = inputs.first().copied();
    let flags_raw = inputs.get(1).and_then(|&v| const_i64(fl, v)).unwrap_or(0);
    let flags = ParFoldFlags::decode(flags_raw).unwrap_or(ParFoldFlags {
        op: par_fold_flags::op::ADD,
        policy: par_fold_flags::policy::CANONICAL_TREE,
        carrier: par_fold_flags::carrier::AUTO,
        empty_returns_atom: true,
    });
    if let Some(vid) = coll_vid
        && let Some(inline_val) = try_emit_inline_array_fold(fl, vid, flags, out_repr)
    {
        return Some(inline_val);
    }
    let coll_ssa = coll_vid.map_or(SsaVal::Unit, |v| fl.val(v));
    let (ct, cp) = box_to_word(&mut fl.builder, coll_ssa);
    let empty_atom = fl.builder.ins().iconst(I32, i64::from(fl.mctx.atoms.empty));
    let type_err = fl
        .builder
        .ins()
        .iconst(I32, i64::from(fl.mctx.atoms.type_mismatch));
    let flags_v = fl.builder.ins().iconst(I32, flags.encode());
    let in_cs = fl
        .mctx
        .ext
        .active_func_id
        .is_some_and(|fid| fl.mctx.zir.is_cryptosafe_func(fid));
    let sub_quantum = coll_vid.is_some_and(|v| is_sub_quantum_coll(fl, v));
    if fl.mctx.par_bool.policy.is_serial() || in_cs || sub_quantum {
        let (st, sp) = emit_serial_fold(fl, ct, cp, flags, flags_v, empty_atom, type_err);
        return Some(unbox_from_word(&mut fl.builder, out_repr, st, sp));
    }
    let (rt_tag, rt_pay) = match (flags.carrier, flags.policy) {
        (par_fold_flags::carrier::F64, par_fold_flags::policy::COMPENSATED_F64) => {
            emit_f64_fold_call(
                fl,
                fl.mctx.rt.par_fold.seq_f64_compensated,
                &[fl.ctx_val, ct, cp, flags_v, empty_atom, type_err],
            )
        }
        (par_fold_flags::carrier::F64, par_fold_flags::policy::EXACT_F64) => emit_f64_fold_call(
            fl,
            fl.mctx.rt.par_fold.seq_f64_exact,
            &[fl.ctx_val, ct, cp, flags_v, empty_atom, type_err],
        ),
        (par_fold_flags::carrier::F64, par_fold_flags::policy::CANONICAL_TREE) => {
            let op_v = fl.builder.ins().iconst(I8, i64::from(flags.op));
            emit_f64_fold_call(
                fl,
                fl.mctx.rt.par_fold.seq_f64_canonical,
                &[fl.ctx_val, ct, cp, op_v, flags_v, empty_atom, type_err],
            )
        }
        _ => {
            let syms = (
                fl.mctx.rt.par_fold.seq_canonical,
                fl.mctx.rt.par_fold.bigint_fallback,
            );
            emit_generic_seq_canonical_with_bigint_fallback(
                fl, syms, ct, cp, flags, flags_v, empty_atom, type_err,
            )
        }
    };
    Some(unbox_from_word(&mut fl.builder, out_repr, rt_tag, rt_pay))
}

fn try_emit_inline_array_fold<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    coll_vid: ValueId,
    flags: ParFoldFlags,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    use par_fold_flags::{carrier as ca, op as po, policy as pp};
    if flags.policy != pp::CANONICAL_TREE {
        return None;
    }
    let ValueOrigin::NodeOutput { node, .. } = fl.mctx.zir.values.get(coll_vid)?.origin else {
        return None;
    };
    if fl.mctx.zir.nodes.get(node)?.kind != NodeKind::Prim(PrimOp::ArrayMake) {
        return None;
    }
    let vids = fl.mctx.zir.node_inputs(node)?;
    if vids.is_empty() || vids.len() > PAR_FOLD_INLINE_MAX_ELEMS {
        return None;
    }
    let elems: Vec<SsaVal> = vids
        .iter()
        .map(|&v| fl.val_map.get(v).copied())
        .collect::<Option<_>>()?;
    let (c, op) = (flags.carrier, flags.op);
    if matches!(c, ca::AUTO | ca::BOOL)
        && matches!(op, po::AND | po::OR)
        && elems.iter().all(|v| matches!(v, SsaVal::Bool(_)))
    {
        let SsaVal::Bool(mut acc) = elems[0] else {
            return None;
        };
        for &v in &elems[1..] {
            if let SsaVal::Bool(b) = v {
                acc = if op == po::AND {
                    fl.builder.ins().band(acc, b)
                } else {
                    fl.builder.ins().bor(acc, b)
                };
            }
        }
        return Some(convert_repr(&mut fl.builder, SsaVal::Bool(acc), out_repr));
    }
    if matches!(c, ca::AUTO | ca::INT)
        && matches!(
            op,
            po::BIT_AND | po::BIT_OR | po::BIT_XOR | po::MIN | po::MAX
        )
        && elems.iter().all(|v| matches!(v, SsaVal::I64(_)))
    {
        let SsaVal::I64(mut acc) = elems[0] else {
            return None;
        };
        for &v in &elems[1..] {
            if let SsaVal::I64(x) = v {
                acc = match op {
                    po::BIT_AND => fl.builder.ins().band(acc, x),
                    po::BIT_OR => fl.builder.ins().bor(acc, x),
                    po::BIT_XOR => fl.builder.ins().bxor(acc, x),
                    po::MIN => fl.builder.ins().smin(acc, x),
                    _ => fl.builder.ins().smax(acc, x),
                };
            }
        }
        return Some(convert_repr(&mut fl.builder, SsaVal::I64(acc), out_repr));
    }
    None
}

fn is_sub_quantum_coll<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, vid: ValueId) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) = fl.mctx.zir.values.get(vid).map(|v| v.origin)
    else {
        return false;
    };
    let Some(n) = fl.mctx.zir.nodes.get(node) else {
        return false;
    };
    match n.kind {
        NodeKind::Prim(PrimOp::ArrayMake) => fl
            .mctx
            .zir
            .node_inputs(node)
            .is_some_and(|ins| ins.len() < PAR_FOLD_SUB_QUANTUM_ELEMS),
        NodeKind::Prim(PrimOp::RangeMake { inclusive }) => {
            let Some([lo_v, hi_v, ..]) = fl.mctx.zir.node_inputs(node) else {
                return false;
            };
            let (Some(lo), Some(hi)) = (const_i64(fl, *lo_v), const_i64(fl, *hi_v)) else {
                return false;
            };
            i128::from(hi) - i128::from(lo) + i128::from(inclusive)
                < PAR_FOLD_SUB_QUANTUM_ELEMS as i128
        }
        _ => false,
    }
}

/// Lowers `PrimOp::ParFold` for `SchedulerModel::SerialCooperative` targets into
/// `zed_rt_fold_seq_serial` (plus the serial `BigInt` fallback for integer
/// carriers): identical `(op, flags)` encoding and bit-identical results, with
/// zero references to the heartbeat scheduler or thread pool.
fn emit_f64_fold_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    args: &[Value],
) -> (Value, Value) {
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let call = fl.builder.ins().call(callee, args);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

fn emit_serial_fold<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ct: Value,
    cp: Value,
    flags: ParFoldFlags,
    flags_v: Value,
    empty_atom: Value,
    type_err: Value,
) -> (Value, Value) {
    let syms = (
        fl.mctx.rt.par_fold.seq_serial,
        fl.mctx.rt.par_fold.bigint_fallback_serial,
    );
    if flags.carrier != par_fold_flags::carrier::F64 {
        return emit_generic_seq_canonical_with_bigint_fallback(
            fl, syms, ct, cp, flags, flags_v, empty_atom, type_err,
        );
    }
    let op = if flags.policy == par_fold_flags::policy::CANONICAL_TREE {
        flags.op
    } else {
        par_fold_flags::op::ADD
    };
    let op_v = fl.builder.ins().iconst(I8, i64::from(op));
    let callee = fl.mctx.clif.declare_func_in_func(syms.0, fl.builder.func);
    let call = fl.builder.ins().call(
        callee,
        &[fl.ctx_val, ct, cp, op_v, flags_v, empty_atom, type_err],
    );
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

#[expect(
    clippy::too_many_arguments,
    reason = "ParFold lowering threads the builder, symbol pair, collection word, flags, and atoms"
)]
fn emit_generic_seq_canonical_with_bigint_fallback<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    (main_sym, fallback_sym): (ClifFuncId, ClifFuncId),
    ct: Value,
    cp: Value,
    flags: ParFoldFlags,
    flags_v: Value,
    empty_atom: Value,
    type_err: Value,
) -> (Value, Value) {
    let op_v = fl.builder.ins().iconst(I8, i64::from(flags.op));
    let callee = fl.mctx.clif.declare_func_in_func(main_sym, fl.builder.func);
    let call = fl.builder.ins().call(
        callee,
        &[fl.ctx_val, ct, cp, op_v, flags_v, empty_atom, type_err],
    );
    let r = fl.builder.inst_results(call);
    let (res_t, res_p) = (r[0], r[1]);
    if flags.carrier == par_fold_flags::carrier::BOOL {
        return (res_t, res_p);
    }
    let empty_b = fl
        .builder
        .ins()
        .iconst(I8, i64::from(flags.empty_returns_atom));
    let is_atom = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, res_t, tag::ATOM as i64);
    let is_ovf =
        fl.builder
            .ins()
            .icmp_imm_s(IntCC::Equal, res_p, i64::from(builtin_atom::INT_OVERFLOW));
    let need_big = fl.builder.ins().band(is_atom, is_ovf);
    let big_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.append_block_param(merge_blk, I64);
    fl.builder.append_block_param(merge_blk, I64);
    fl.builder.ins().brif(
        need_big,
        big_blk,
        &[],
        merge_blk,
        &[BlockArg::Value(res_t), BlockArg::Value(res_p)],
    );

    fl.builder.switch_to_block(big_blk);
    fl.builder.seal_block(big_blk);
    let atoms_ptr = fl.atoms_ptr_val();
    let big_callee = fl
        .mctx
        .clif
        .declare_func_in_func(fallback_sym, fl.builder.func);
    let big_call = fl
        .builder
        .ins()
        .call(big_callee, &[fl.ctx_val, atoms_ptr, ct, cp, op_v, empty_b]);
    let br = fl.builder.inst_results(big_call);
    let (bt, bp) = (br[0], br[1]);
    fl.builder
        .ins()
        .jump(merge_blk, &[BlockArg::Value(bt), BlockArg::Value(bp)]);

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let mp = fl.builder.block_params(merge_blk);
    (mp[0], mp[1])
}

fn const_i64<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, vid: ValueId) -> Option<i64> {
    let ValueOrigin::NodeOutput { node, .. } = fl.mctx.zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = fl.mctx.zir.nodes.get(node)?.kind else {
        return None;
    };
    match fl.mctx.zir.const_val(cid)? {
        ConstVal::Int(n) => n.to_i64(),
        _ => None,
    }
}
