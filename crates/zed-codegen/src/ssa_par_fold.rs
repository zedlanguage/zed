//! Native Cranelift SSA lowering and C-ABI symbol registration for
//! `R3-04/par-fold` (`PrimOp::ParFold`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::{
    PAR_FOLD_FLAG_EMPTY_ATOM, abi, builtin_atom, par_fold_carrier, par_fold_op, par_fold_policy,
    tag,
};
use zed_zir::par_fold_flags::{self, ParFoldFlags};
use zed_zir::{ConstVal, NodeKind, PrimOp, ValueId, ValueOrigin};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::rt_par_fold;
use crate::ssa_lower::FuncLowerCtx;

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

/// Lowers [`PrimOp::ParFold`] into direct C-ABI calls to `zed_rt_par_fold_seq_*`
/// (with zero-overhead slow-path fallback to `zed_jit_par_fold_bigint_fallback`
/// when `i64`/`i128` overflows or a `BigInt` element is encountered).
pub(crate) fn try_emit_par_fold<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    if op != PrimOp::ParFold {
        return None;
    }
    let coll_ssa = fl.val(inputs[0]);
    let (ct, cp) = box_to_word(&mut fl.builder, coll_ssa);
    let flags_raw = const_flags_i64(fl, inputs[1]).unwrap_or(0);
    let flags = ParFoldFlags::decode(flags_raw).unwrap_or(ParFoldFlags {
        op: par_fold_flags::op::ADD,
        policy: par_fold_flags::policy::CANONICAL_TREE,
        carrier: par_fold_flags::carrier::AUTO,
        empty_returns_atom: true,
    });
    let empty_atom = fl
        .builder
        .ins()
        .iconst(types::I32, i64::from(fl.mctx.atoms.empty));
    let type_err = fl
        .builder
        .ins()
        .iconst(types::I32, i64::from(fl.mctx.atoms.type_mismatch));
    let flags_v = fl.builder.ins().iconst(types::I32, flags.encode());
    if fl.mctx.par_bool.policy.is_serial() {
        let (st, sp) = emit_serial_fold(fl, ct, cp, flags, flags_v, empty_atom, type_err);
        return Some(unbox_from_word(&mut fl.builder, out_repr, st, sp));
    }
    let (rt_tag, rt_pay) = match (flags.carrier, flags.policy) {
        (par_fold_flags::carrier::F64, par_fold_flags::policy::COMPENSATED_F64) => {
            let callee = fl
                .mctx
                .clif
                .declare_func_in_func(fl.mctx.rt.par_fold.seq_f64_compensated, fl.builder.func);
            let call = fl
                .builder
                .ins()
                .call(callee, &[fl.ctx_val, ct, cp, flags_v, empty_atom, type_err]);
            let r = fl.builder.inst_results(call);
            (r[0], r[1])
        }
        (par_fold_flags::carrier::F64, par_fold_flags::policy::EXACT_F64) => {
            let callee = fl
                .mctx
                .clif
                .declare_func_in_func(fl.mctx.rt.par_fold.seq_f64_exact, fl.builder.func);
            let call = fl
                .builder
                .ins()
                .call(callee, &[fl.ctx_val, ct, cp, flags_v, empty_atom, type_err]);
            let r = fl.builder.inst_results(call);
            (r[0], r[1])
        }
        (par_fold_flags::carrier::F64, par_fold_flags::policy::CANONICAL_TREE) => {
            let op_v = fl.builder.ins().iconst(types::I8, i64::from(flags.op));
            let callee = fl
                .mctx
                .clif
                .declare_func_in_func(fl.mctx.rt.par_fold.seq_f64_canonical, fl.builder.func);
            let call = fl.builder.ins().call(
                callee,
                &[fl.ctx_val, ct, cp, op_v, flags_v, empty_atom, type_err],
            );
            let r = fl.builder.inst_results(call);
            (r[0], r[1])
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

/// Lowers `PrimOp::ParFold` for `SchedulerModel::SerialCooperative` targets into
/// `zed_rt_fold_seq_serial` (plus the serial `BigInt` fallback for integer
/// carriers): identical `(op, flags)` encoding and bit-identical results, with
/// zero references to the heartbeat scheduler or thread pool.
fn emit_serial_fold<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ct: cranelift_codegen::ir::Value,
    cp: cranelift_codegen::ir::Value,
    flags: ParFoldFlags,
    flags_v: cranelift_codegen::ir::Value,
    empty_atom: cranelift_codegen::ir::Value,
    type_err: cranelift_codegen::ir::Value,
) -> (cranelift_codegen::ir::Value, cranelift_codegen::ir::Value) {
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
    let op_v = fl.builder.ins().iconst(types::I8, i64::from(op));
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
    ct: cranelift_codegen::ir::Value,
    cp: cranelift_codegen::ir::Value,
    flags: ParFoldFlags,
    flags_v: cranelift_codegen::ir::Value,
    empty_atom: cranelift_codegen::ir::Value,
    type_err: cranelift_codegen::ir::Value,
) -> (cranelift_codegen::ir::Value, cranelift_codegen::ir::Value) {
    let op_v = fl.builder.ins().iconst(types::I8, i64::from(flags.op));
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
        .iconst(types::I8, i64::from(flags.empty_returns_atom));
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
    fl.builder.append_block_param(merge_blk, types::I64);
    fl.builder.append_block_param(merge_blk, types::I64);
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

fn const_flags_i64<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, vid: ValueId) -> Option<i64> {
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
