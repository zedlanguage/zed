//! Direct unboxed Cranelift SSA lowering for scalar `f64` math prelude calls:
//! hardware `sqrt` (`vsqrtsd`/`fsqrt`) and bit-identical C-ABI transcendentals
//! (`exp`, `sin`, `cos`, `ln` via `zed_rt_math_{exp,sin,cos,ln}_f64`), preserving
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF`).

#![forbid(unsafe_code)]

#[path = "math_fast_match.rs"]
mod match_fn;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::{abi, tag};
use zed_zir::{FuncId, NodeId, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, convert_repr, make_sig};
use crate::ssa_lower::FuncLowerCtx;
#[cfg(test)]
use match_fn::scan_func_shape;
pub(crate) use match_fn::{classify_prelude_math_func, classify_prelude_trig_cw_call};

/// Declared Cranelift `FuncId` handles for `zed_rt_math_*_f64` C-ABI helpers.
#[derive(Clone, Copy, Debug)]
pub struct MathFastRtSymbols {
    /// `zed_rt_math_exp_f64(x: f64) -> f64`
    pub exp_f64: ClifFuncId,
    /// `zed_rt_math_sin_f64(x: f64) -> f64`
    pub sin_f64: ClifFuncId,
    /// `zed_rt_math_cos_f64(x: f64) -> f64`
    pub cos_f64: ClifFuncId,
    /// `zed_rt_math_ln_f64(x: f64) -> f64`
    pub ln_f64: ClifFuncId,
}

/// Registers `zed_rt_math_{exp,sin,cos,ln}_f64` symbols into a Cranelift JIT builder.
pub(crate) fn register_math_fast_rt_symbols(builder: &mut JITBuilder) {
    builder.symbol("zed_rt_math_exp_f64", abi::zed_rt_math_exp_f64 as *const u8);
    builder.symbol("zed_rt_math_sin_f64", abi::zed_rt_math_sin_f64 as *const u8);
    builder.symbol("zed_rt_math_cos_f64", abi::zed_rt_math_cos_f64 as *const u8);
    builder.symbol("zed_rt_math_ln_f64", abi::zed_rt_math_ln_f64 as *const u8);
}

/// Declares `zed_rt_math_{exp,sin,cos,ln}_f64` imports in `module`.
pub(crate) fn declare_math_fast_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<MathFastRtSymbols, CodegenError> {
    let sig = make_sig(module, &[types::F64], &[types::F64]);
    let names = [
        "zed_rt_math_exp_f64",
        "zed_rt_math_sin_f64",
        "zed_rt_math_cos_f64",
        "zed_rt_math_ln_f64",
    ];
    let mut ids = [ClifFuncId::from_u32(0); 4];
    for (slot, name) in ids.iter_mut().zip(names) {
        *slot = match module.declare_function(name, Linkage::Import, &sig) {
            Ok(id) => id,
            Err(e) => return Err(CodegenError::Backend(e.to_string())),
        };
    }
    Ok(MathFastRtSymbols {
        exp_f64: ids[0],
        sin_f64: ids[1],
        cos_f64: ids[2],
        ln_f64: ids[3],
    })
}

/// Scalar `f64 -> f64` prelude fast-math lowering kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FastMathOp {
    Exp,
    Sin,
    Cos,
    Ln,
    Sqrt,
}

impl FastMathOp {
    const fn rt_sym(self, syms: MathFastRtSymbols) -> Option<ClifFuncId> {
        match self {
            Self::Exp => Some(syms.exp_f64),
            Self::Sin => Some(syms.sin_f64),
            Self::Cos => Some(syms.cos_f64),
            Self::Ln => Some(syms.ln_f64),
            Self::Sqrt => None,
        }
    }
}

fn emit_fast_math_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: FastMathOp,
    x_f64: Value,
    out_repr: ValRepr,
) -> SsaVal {
    let res = match op.rt_sym(fl.mctx.rt.math_fast) {
        Some(sym) => {
            let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
            let call = fl.builder.ins().call(callee, &[x_f64]);
            fl.builder.inst_results(call)[0]
        }
        None => fl.builder.ins().sqrt(x_f64),
    };
    convert_repr(&mut fl.builder, SsaVal::F64(res), out_repr)
}

/// Attempts to lower a direct call to prelude `exp`/`sin`/`cos`/`log`/`sqrt` (or an
/// inlined `alg_trig_cw(x, 0.0|1.0)` / `alg_ln_r(x, 0.0)`) into a direct unboxed
/// `f64 -> f64` C-ABI fast call (`zed_rt_math_*_f64`) or hardware `sqrt`.
pub(crate) fn try_emit_fast_math_apply<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    callee_fid: FuncId,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Option<Vec<SsaVal>>, CodegenError> {
    if inputs.len() != 1 && inputs.len() != 2 {
        return Ok(None);
    }
    let caller_fid = fl.mctx.ext.active_func_id;
    let in_cs = caller_fid.map_or(!fl.mctx.zir.cryptosafe_funcs.is_empty(), |f| {
        fl.mctx.ext.tier_index.is_cryptosafe(f)
    });
    if caller_fid == Some(callee_fid) || in_cs {
        return Ok(None);
    }
    let op = if inputs.len() == 1 {
        classify_prelude_math_func(fl.mctx.zir, callee_fid)
    } else {
        classify_prelude_trig_cw_call(fl.mctx.zir, callee_fid, inputs[1])
    };
    let Some(op) = op else {
        return Ok(None);
    };
    let out_repr = outputs
        .first()
        .map_or(ValRepr::BoxedWord, |&v| fl.mctx.opt.repr(v));
    match fl.val(inputs[0]) {
        SsaVal::F64(x) => Ok(Some(vec![emit_fast_math_call(fl, op, x, out_repr)])),
        SsaVal::F32(x) => {
            let x64 = fl.builder.ins().fpromote(types::F64, x);
            Ok(Some(vec![emit_fast_math_call(fl, op, x64, out_repr)]))
        }
        SsaVal::Word(wt, wp) if fl.mctx.funcs.get(callee_fid).is_some() => {
            let merged = emit_guarded_word_fast_math(
                fl, nid, callee_fid, op, wt, wp, inputs, outputs, out_repr,
            )?;
            Ok(Some(vec![merged]))
        }
        _ => Ok(None),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "guarded Word fast-math emission threads SSA builder, call metadata, and boxed operand"
)]
fn emit_guarded_word_fast_math<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    callee_fid: FuncId,
    op: FastMathOp,
    wt: Value,
    wp: Value,
    inputs: &[ValueId],
    outputs: &[ValueId],
    out_repr: ValRepr,
) -> Result<SsaVal, CodegenError> {
    let tag_c = fl.builder.ins().iconst(types::I64, tag::F64 as i64);
    let ok = fl.builder.ins().icmp(IntCC::Equal, wt, tag_c);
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
    fl.builder.ins().brif(ok, fast_blk, &[], slow_blk, &[]);

    fl.builder.switch_to_block(fast_blk);
    fl.builder.seal_block(fast_blk);
    let x = fl
        .builder
        .ins()
        .bitcast(types::F64, MachMemFlags::new(), wp);
    let fast_res = emit_fast_math_call(fl, op, x, out_repr);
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

#[cfg(test)]
#[path = "math_fast_tests.rs"]
mod tests;
