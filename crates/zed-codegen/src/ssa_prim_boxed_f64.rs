//! Inline `BoxedWord` `tag::F64` arithmetic and comparison fast paths
//! (`Wave O15` + `§6.1` `Union([F64, Atom])` AD unboxing and cold-tag sinking).
//!
//! When one or both operands of a floating-point `PrimOp` have `ValRepr::BoxedWord`
//! (e.g. `f64` values crossing dynamic boundaries, `f64 | #notDifferentiable` AD
//! unions, or polymorphic containers), emits a branch-predicted inline `tag::F64`
//! fast path with a cold `zed_jit_prim_binary` fallback on non-`tag::F64` tags.

#![forbid(unsafe_code)]

use crate::abi_map::{SsaVal, ValRepr, canonicalize_f64_ssa};
use crate::ssa_coll::unbox_owned_word;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_prim_f64::zir_type_is_f64_only;
use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::{ApplyTarget, IntrinsicId, NodeKind, PrimOp, Region, ValueId, ZirModule};

#[derive(Clone, Copy)]
enum BoxedF64Args {
    LeftWord(Value, Value, Value),
    RightWord(Value, Value, Value),
    BothWords(Value, Value, Value, Value),
}

impl BoxedF64Args {
    fn from_ssa<M: Module>(
        fl: &FuncLowerCtx<'_, '_, M>,
        inputs: &[ValueId],
        lhs: SsaVal,
        rhs: SsaVal,
        out_repr: ValRepr,
    ) -> Option<Self> {
        match (lhs, rhs) {
            (SsaVal::Word(ta, pa), SsaVal::F64(fb)) => Some(Self::LeftWord(ta, pa, fb)),
            (SsaVal::F64(fa), SsaVal::Word(tb, pb)) => Some(Self::RightWord(fa, tb, pb)),
            (SsaVal::Word(ta, pa), SsaVal::Word(tb, pb)) => {
                let hinted_f64 = out_repr == ValRepr::UnboxedF64
                    || inputs.iter().any(|&v| {
                        fl.mctx
                            .zir
                            .edge_fact(v)
                            .is_some_and(|f| zir_type_is_f64_only(&f.ty))
                    });
                hinted_f64.then_some(Self::BothWords(ta, pa, tb, pb))
            }
            _ => None,
        }
    }

    fn emit_tag_ok<M: Module>(self, fl: &mut FuncLowerCtx<'_, '_, M>) -> Value {
        match self {
            Self::BothWords(ta, _, tb, _) => {
                let da = fl.builder.ins().bxor_imm_s(ta, tag::F64 as i64);
                let db = fl.builder.ins().bxor_imm_s(tb, tag::F64 as i64);
                let both = fl.builder.ins().bor(da, db);
                fl.builder.ins().icmp_imm_s(IntCC::Equal, both, 0)
            }
            Self::LeftWord(t, _, _) | Self::RightWord(_, t, _) => {
                fl.builder
                    .ins()
                    .icmp_imm_s(IntCC::Equal, t, tag::F64 as i64)
            }
        }
    }

    fn unbox_fast<M: Module>(self, fl: &mut FuncLowerCtx<'_, '_, M>) -> (Value, Value) {
        let mf = MachMemFlags::new();
        match self {
            Self::LeftWord(_, pa, fb) => (fl.builder.ins().bitcast(types::F64, mf, pa), fb),
            Self::RightWord(fa, _, pb) => (fa, fl.builder.ins().bitcast(types::F64, mf, pb)),
            Self::BothWords(_, pa, _, pb) => (
                fl.builder.ins().bitcast(types::F64, mf, pa),
                fl.builder.ins().bitcast(types::F64, mf, pb),
            ),
        }
    }

    fn raw_words_for_slow<M: Module>(
        self,
        fl: &mut FuncLowerCtx<'_, '_, M>,
    ) -> (Value, Value, Value, Value) {
        let mf = MachMemFlags::new();
        match self {
            Self::LeftWord(ta, pa, fb) => {
                let f64_tag = fl.builder.ins().iconst(types::I64, tag::F64 as i64);
                let canon = canonicalize_f64_ssa(&mut fl.builder, fb);
                let pb = fl.builder.ins().bitcast(types::I64, mf, canon);
                (ta, pa, f64_tag, pb)
            }
            Self::RightWord(fa, tb, pb) => {
                let f64_tag = fl.builder.ins().iconst(types::I64, tag::F64 as i64);
                let canon = canonicalize_f64_ssa(&mut fl.builder, fa);
                let pa = fl.builder.ins().bitcast(types::I64, mf, canon);
                (f64_tag, pa, tb, pb)
            }
            Self::BothWords(ta, pa, tb, pb) => (ta, pa, tb, pb),
        }
    }
}

/// Emits an inline `tag::F64` fast path for `Add`, `Sub`, `Mul`, `Div`, `Eq`,
/// `Ne`, `Lt`, `Le`, `Gt`, and `Ge` when at least one operand is a `BoxedWord`,
/// falling back coldly to `zed_jit_prim_binary` on non-`tag::F64` tags.
pub(crate) fn try_emit_boxed_f64_fast<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    lhs: SsaVal,
    rhs: SsaVal,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let args = BoxedF64Args::from_ssa(fl, inputs, lhs, rhs, out_repr)?;
    let callee =
        crate::rt_symbols_slim::select_binary_prim_callee(&fl.mctx.rt, fl.mctx.zir, op, inputs);
    if matches!(op, PrimOp::Add | PrimOp::Sub | PrimOp::Mul | PrimOp::Div) {
        let needs_canon = f64_prim_needs_canonical_nan(fl.mctx.zir, op, inputs);
        return emit_boxed_f64_arith(fl, op, callee, args, out_repr, needs_canon);
    }
    let cc = f64_cmp_cc(op)?;
    emit_boxed_f64_cmp(fl, op, callee, cc, args, out_repr)
}

fn f64_cmp_cc(op: PrimOp) -> Option<FloatCC> {
    Some(match op {
        PrimOp::Eq => FloatCC::Equal,
        PrimOp::Ne => FloatCC::NotEqual,
        PrimOp::Lt => FloatCC::LessThan,
        PrimOp::Le => FloatCC::LessThanOrEqual,
        PrimOp::Gt => FloatCC::GreaterThan,
        PrimOp::Ge => FloatCC::GreaterThanOrEqual,
        _ => return None,
    })
}

fn call_prim_binary_slow<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    callee_id: cranelift_module::FuncId,
    opcode: u32,
    args: BoxedF64Args,
) -> (Value, Value) {
    let (at, pa, bt, pb) = args.raw_words_for_slow(fl);
    let op_v = fl.builder.ins().iconst(types::I32, i64::from(opcode));
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(callee_id, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, op_v, atoms_ptr, at, pa, bt, pb]);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

fn emit_boxed_f64_arith<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    callee: cranelift_module::FuncId,
    args: BoxedF64Args,
    out_repr: ValRepr,
    needs_canon: bool,
) -> Option<SsaVal> {
    let opcode = crate::ssa_prim::prim_opcode(op).ok()?;
    let tag_ok = args.emit_tag_ok(fl);
    let fast_blk = fl.builder.create_block();
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    let want_f64 = out_repr == ValRepr::UnboxedF64;
    if want_f64 {
        fl.builder.append_block_param(merge_blk, types::F64);
    } else {
        fl.builder.append_block_param(merge_blk, types::I64);
        fl.builder.append_block_param(merge_blk, types::I64);
    }
    fl.builder.ins().brif(tag_ok, fast_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let (fa, fb) = args.unbox_fast(fl);
    let res = match op {
        PrimOp::Add => fl.builder.ins().fadd(fa, fb),
        PrimOp::Sub => fl.builder.ins().fsub(fa, fb),
        PrimOp::Mul => fl.builder.ins().fmul(fa, fb),
        _ => fl.builder.ins().fdiv(fa, fb),
    };
    if want_f64 {
        fl.builder.ins().jump(merge_blk, &[BlockArg::Value(res)]);
    } else {
        let f64_tag = fl.builder.ins().iconst(types::I64, tag::F64 as i64);
        let out_f = if needs_canon {
            canonicalize_f64_ssa(&mut fl.builder, res)
        } else {
            res
        };
        let bits = fl
            .builder
            .ins()
            .bitcast(types::I64, MachMemFlags::new(), out_f);
        fl.builder.ins().jump(
            merge_blk,
            &[BlockArg::Value(f64_tag), BlockArg::Value(bits)],
        );
    }

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (rt, rp) = call_prim_binary_slow(fl, callee, opcode, args);
    if want_f64 {
        let SsaVal::F64(fval) = unbox_owned_word(fl, ValRepr::UnboxedF64, rt, rp) else {
            unreachable!("unbox_owned_word(UnboxedF64) always yields SsaVal::F64");
        };
        fl.builder.ins().jump(merge_blk, &[BlockArg::Value(fval)]);
    } else {
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);
    }

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    Some(if want_f64 {
        SsaVal::F64(ps[0])
    } else {
        SsaVal::Word(ps[0], ps[1])
    })
}

fn emit_boxed_f64_cmp<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    callee: cranelift_module::FuncId,
    cc: FloatCC,
    args: BoxedF64Args,
    out_repr: ValRepr,
) -> Option<SsaVal> {
    let opcode = crate::ssa_prim::prim_opcode(op).ok()?;
    let tag_ok = args.emit_tag_ok(fl);
    let fast_blk = fl.builder.create_block();
    let slow_blk = fl.builder.create_block();
    let merge_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);
    let want_bool = out_repr == ValRepr::UnboxedBool;
    if want_bool {
        fl.builder.append_block_param(merge_blk, types::I8);
    } else {
        fl.builder.append_block_param(merge_blk, types::I64);
        fl.builder.append_block_param(merge_blk, types::I64);
    }
    fl.builder.ins().brif(tag_ok, fast_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let (fa, fb) = args.unbox_fast(fl);
    let cmp = fl.builder.ins().fcmp(cc, fa, fb);
    if want_bool {
        fl.builder.ins().jump(merge_blk, &[BlockArg::Value(cmp)]);
    } else {
        let bt = fl.builder.ins().iconst(types::I64, tag::BOOL as i64);
        let bp = fl.builder.ins().uextend(types::I64, cmp);
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(bt), BlockArg::Value(bp)]);
    }

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (rt, rp) = call_prim_binary_slow(fl, callee, opcode, args);
    if want_bool {
        let SsaVal::Bool(bval) = unbox_owned_word(fl, ValRepr::UnboxedBool, rt, rp) else {
            unreachable!("unbox_owned_word(UnboxedBool) always yields SsaVal::Bool");
        };
        fl.builder.ins().jump(merge_blk, &[BlockArg::Value(bval)]);
    } else {
        fl.builder
            .ins()
            .jump(merge_blk, &[BlockArg::Value(rt), BlockArg::Value(rp)]);
    }

    fl.builder.switch_to_block(merge_blk);
    fl.builder.seal_block(merge_blk);
    let ps = fl.builder.block_params(merge_blk);
    Some(if want_bool {
        SsaVal::Bool(ps[0])
    } else {
        SsaVal::Word(ps[0], ps[1])
    })
}

/// Dispatches `[Word, Word]` and mixed `[Word, F64]`/`[F64, Word]` binary ops.
pub(crate) fn try_emit_word_or_f64_binop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    vals: &[SsaVal],
    out_repr: ValRepr,
) -> Option<SsaVal> {
    match vals {
        [SsaVal::Word(ta, pa), SsaVal::Word(tb, pb)] => {
            crate::ssa_prim_euclid::try_emit_small_word_eq(fl, op, *ta, *pa, *tb, *pb)
                .or_else(|| try_emit_boxed_f64_fast(fl, op, inputs, vals[0], vals[1], out_repr))
                .or_else(|| {
                    crate::ssa_prim_boxed::try_emit_boxed_int_fast(
                        fl, op, inputs, vals[0], vals[1], out_repr,
                    )
                })
        }
        [SsaVal::Word(_, _), SsaVal::F64(_)] | [SsaVal::F64(_), SsaVal::Word(_, _)] => {
            try_emit_boxed_f64_fast(fl, op, inputs, vals[0], vals[1], out_repr)
        }
        _ => None,
    }
}

pub(crate) fn try_fast_bool_binop<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    a: Value,
    b: Value,
) -> Option<SsaVal> {
    if let Some(v) = crate::ssa_range_opt::try_emit_range_check_fusion(fl, op, inputs) {
        return Some(v);
    }
    let bdr = &mut fl.builder;
    let cc = match op {
        PrimOp::And => return Some(SsaVal::Bool(bdr.ins().band(a, b))),
        PrimOp::Or => return Some(SsaVal::Bool(bdr.ins().bor(a, b))),
        PrimOp::Xor => return Some(SsaVal::Bool(bdr.ins().bxor(a, b))),
        PrimOp::Eq => IntCC::Equal,
        PrimOp::Ne => IntCC::NotEqual,
        PrimOp::Lt => IntCC::UnsignedLessThan,
        PrimOp::Le => IntCC::UnsignedLessThanOrEqual,
        PrimOp::Gt => IntCC::UnsignedGreaterThan,
        PrimOp::Ge => IntCC::UnsignedGreaterThanOrEqual,
        _ => return None,
    };
    Some(SsaVal::Bool(bdr.ins().icmp(cc, a, b)))
}

/// Returns `true` when the `BoxedWord` `tag::F64` output of `Prim(op, inputs)`
/// may reach a NaN-payload-observing boundary (region exit, return, call, container
/// store, `toBits`, `copysign`, or unknown consumer) and therefore requires
/// [`canonicalize_f64_ssa`]. Returns `false` when every consumer is strictly
/// IEEE-754 NaN-payload-invariant (`Add`/`Sub`/`Mul`/`Div`/`Neg`/`Abs`/comparisons
/// and pure IEEE-754 math intrinsics).
pub(crate) fn f64_prim_needs_canonical_nan(
    zir: &ZirModule,
    op: PrimOp,
    inputs: &[ValueId],
) -> bool {
    let Some(rid) = inputs
        .first()
        .and_then(|&v| zir.values.get(v))
        .map(|d| d.region)
    else {
        return true;
    };
    let Some(region) = zir.regions.get(rid) else {
        return true;
    };
    let mut matched = false;
    for &nid in &region.nodes {
        let Some(node) = zir.nodes.get(nid) else {
            continue;
        };
        if node.kind != NodeKind::Prim(op) || zir.node_inputs(nid) != Some(inputs) {
            continue;
        }
        matched = true;
        let Some(&out_vid) = zir.node_outputs(nid).and_then(|o| o.first()) else {
            return true;
        };
        if f64_val_needs_canonical_nan(zir, region, out_vid, 0) {
            return true;
        }
    }
    !matched
}

fn is_nan_payload_invariant_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Div
            | PrimOp::Neg
            | PrimOp::Abs
            | PrimOp::Eq
            | PrimOp::Ne
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
    )
}

fn is_nan_payload_invariant_intrinsic(id: IntrinsicId) -> bool {
    matches!(
        id,
        IntrinsicId::MathSqrt
            | IntrinsicId::MathFma
            | IntrinsicId::MathAbs
            | IntrinsicId::MathFloor
            | IntrinsicId::MathCeil
            | IntrinsicId::MathTrunc
            | IntrinsicId::MathRoundEven
            | IntrinsicId::MathMinIeee
            | IntrinsicId::MathMaxIeee
    )
}

fn f64_val_needs_canonical_nan(zir: &ZirModule, region: &Region, vid: ValueId, depth: u8) -> bool {
    if depth >= 4 || region.results.contains(&vid) {
        return true;
    }
    for &nid in &region.nodes {
        let Some(n_in) = zir.node_inputs(nid) else {
            continue;
        };
        if !n_in.contains(&vid) {
            continue;
        }
        let Some(node) = zir.nodes.get(nid) else {
            return true;
        };
        match node.kind {
            NodeKind::Prim(cop) if is_nan_payload_invariant_prim(cop) => {}
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } if zir
                .intrinsic_of(fid)
                .is_some_and(is_nan_payload_invariant_intrinsic) => {}
            NodeKind::Gamma { branches } => {
                let Some(brs) = zir.gamma_branches(branches) else {
                    return true;
                };
                for (pos, &in_v) in n_in.iter().enumerate() {
                    if in_v != vid {
                        continue;
                    }
                    if pos == 0 {
                        return true;
                    }
                    for &br_id in brs {
                        let Some(br) = zir.regions.get(br_id) else {
                            return true;
                        };
                        let Some(&p_vid) = br.params.get(pos - 1) else {
                            return true;
                        };
                        if f64_val_needs_canonical_nan(zir, br, p_vid, depth + 1) {
                            return true;
                        }
                    }
                }
            }
            NodeKind::Theta { body } => {
                let Some(br) = zir.regions.get(body) else {
                    return true;
                };
                for (pos, &in_v) in n_in.iter().enumerate() {
                    if in_v != vid {
                        continue;
                    }
                    let Some(&p_vid) = br.params.get(pos) else {
                        return true;
                    };
                    if f64_val_needs_canonical_nan(zir, br, p_vid, depth + 1) {
                        return true;
                    }
                }
            }
            _ => return true,
        }
    }
    false
}
