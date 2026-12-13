//! Direct unboxed Cranelift SSA lowering for scalar `f64` transcendentals
//! (`exp`, `sin`, `cos`, `ln`) via bit-identical C-ABI fast calls
//! (`zed_rt_math_{exp,sin,cos,ln}_f64`), preserving 4-way differential parity
//! (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF`) with zero `libm` drift.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::{abi, tag};
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, IntrinsicId, NodeId, NodeKind, ValueId, ZirModule, ZirType,
};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, convert_repr, make_sig};
use crate::ssa_lower::FuncLowerCtx;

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
    let mut decl = |name: &str| match module.declare_function(name, Linkage::Import, &sig) {
        Ok(id) => Ok(id),
        Err(e) => Err(CodegenError::Backend(e.to_string())),
    };
    Ok(MathFastRtSymbols {
        exp_f64: decl("zed_rt_math_exp_f64")?,
        sin_f64: decl("zed_rt_math_sin_f64")?,
        cos_f64: decl("zed_rt_math_cos_f64")?,
        ln_f64: decl("zed_rt_math_ln_f64")?,
    })
}

/// Scalar `f64 -> f64` transcendental fast-call kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FastMathOp {
    Exp,
    Sin,
    Cos,
    Ln,
}

impl FastMathOp {
    const fn rt_sym(self, syms: MathFastRtSymbols) -> ClifFuncId {
        match self {
            Self::Exp => syms.exp_f64,
            Self::Sin => syms.sin_f64,
            Self::Cos => syms.cos_f64,
            Self::Ln => syms.ln_f64,
        }
    }
}

struct FuncScan {
    consts: Vec<u64>,
    callees: Vec<FuncId>,
}

fn scan_func_shape(zir: &ZirModule, fid: FuncId) -> Option<FuncScan> {
    let fdef = zir.funcs.get(fid)?;
    let mut stack = vec![fdef.body];
    let mut tmp = Vec::new();
    let mut consts = Vec::new();
    let mut callees = Vec::new();
    while let Some(rid) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Const(cid) => {
                    if let Some(ConstVal::F64(f)) = zir.const_val(cid) {
                        consts.push(f.get().to_bits());
                    }
                }
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } => callees.push(callee),
                _ => {}
            }
            tmp.clear();
            crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut tmp);
            stack.extend(tmp.iter().copied());
        }
    }
    Some(FuncScan { consts, callees })
}

fn has_f64(scan: &FuncScan, v: f64) -> bool {
    scan.consts.contains(&v.to_bits())
}

fn any_callee_has_all(zir: &ZirModule, callees: &[FuncId], self_fid: FuncId, vals: &[f64]) -> bool {
    callees.iter().any(|&c| {
        c != self_fid
            && scan_func_shape(zir, c).is_some_and(|s| vals.iter().all(|&v| has_f64(&s, v)))
    })
}

/// Structurally recognizes prelude `exp`, `sin`, `cos`, and `log` (`ln`) in `zir`
/// without relying on symbol names, preventing accidental hijacking of user-shadowed
/// functions while working identically in JIT and AOT.
pub(crate) fn classify_prelude_math_func(zir: &ZirModule, fid: FuncId) -> Option<FastMathOp> {
    let fdef = zir.funcs.get(fid)?;
    let reg = zir.regions.get(fdef.body)?;
    if reg.params.len() != 1 || reg.results.len() != 1 {
        return None;
    }
    let is_float = |v: ValueId| {
        zir.edge_fact(v)
            .is_some_and(|f| matches!(f.ty, ZirType::F64 | ZirType::F32))
    };
    if !is_float(reg.params[0]) || !is_float(reg.results[0]) {
        return None;
    }
    let scan = scan_func_shape(zir, fid)?;
    if has_f64(&scan, 709.782_712_893_384)
        && has_f64(&scan, -745.133_219_101_941_2)
        && any_callee_has_all(
            zir,
            &scan.callees,
            fid,
            &[11.090_354_888_959_125, 0.346_573_590_279_972_64],
        )
    {
        return Some(FastMathOp::Exp);
    }
    let is_trig = has_f64(&scan, core::f64::consts::FRAC_PI_2)
        && has_f64(&scan, core::f64::consts::PI)
        && has_f64(&scan, core::f64::consts::FRAC_PI_4)
        && scan.callees.contains(&fid)
        && any_callee_has_all(zir, &scan.callees, fid, &[core::f64::consts::TAU]);
    if is_trig {
        let calls_fabs = scan
            .callees
            .iter()
            .any(|&c| zir.intrinsic_of(c) == Some(IntrinsicId::MathAbs));
        return Some(if calls_fabs {
            FastMathOp::Cos
        } else {
            FastMathOp::Sin
        });
    }
    if any_callee_has_all(
        zir,
        &scan.callees,
        fid,
        &[
            16_777_216.0,
            core::f64::consts::SQRT_2,
            core::f64::consts::FRAC_1_SQRT_2,
            core::f64::consts::LN_2,
        ],
    ) {
        return Some(FastMathOp::Ln);
    }
    None
}

fn emit_fast_math_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: FastMathOp,
    x_f64: Value,
    out_repr: ValRepr,
) -> SsaVal {
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(op.rt_sym(fl.mctx.rt.math_fast), fl.builder.func);
    let call = fl.builder.ins().call(callee, &[x_f64]);
    let res = fl.builder.inst_results(call)[0];
    convert_repr(&mut fl.builder, SsaVal::F64(res), out_repr)
}

/// Attempts to lower a direct call to prelude `exp`/`sin`/`cos`/`log` into a
/// direct unboxed `f64 -> f64` C-ABI fast call (`zed_rt_math_*_f64`).
pub(crate) fn try_emit_fast_math_apply<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    nid: NodeId,
    callee_fid: FuncId,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Option<Vec<SsaVal>>, CodegenError> {
    if inputs.len() != 1 {
        return Ok(None);
    }
    let caller_fid = fl.mctx.ext.active_func_id;
    if caller_fid == Some(callee_fid)
        || caller_fid.is_some_and(|f| fl.mctx.ext.tier_index.is_cryptosafe(f))
    {
        return Ok(None);
    }
    let Some(op) = classify_prelude_math_func(fl.mctx.zir, callee_fid) else {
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
mod tests {
    use zed_intern::Interner;
    use zed_num::{CanonF32, CanonF64};
    use zed_span::Span;
    use zed_zir::{
        ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, ParamSpec, RegionId,
        ZirType, plan_module_rc,
    };

    use super::*;
    use crate::{AtomTable, EmitKind, InspectConfig, OptLevel, inspect_module_codegen};

    struct SynExpMod {
        zir: ZirModule,
        h_fid: FuncId,
        e_fid: FuncId,
        u_fid: FuncId,
        c_fid: FuncId,
        h_reg: RegionId,
    }

    fn build_syn_exp_module() -> Result<SynExpMod, Box<dyn std::error::Error>> {
        let mut intern = Interner::new();
        let sp = Span::synthetic();
        let (f64_f, f32_f, u_f) = (
            EdgeFact::typed(ZirType::F64),
            EdgeFact::typed(ZirType::F32),
            EdgeFact::typed(ZirType::Unit),
        );
        let mut b = ModuleBuilder::new();
        let (h_fid, h_reg, h_p) = b.begin_function(
            intern.intern("exp_helper"),
            &[ParamSpec::new(f64_f.clone())],
            true,
            sp,
        )?;
        let _ = b.emit_const(
            h_reg,
            ConstVal::F64(CanonF64::new(11.090_354_888_959_125)),
            f64_f.clone(),
            sp,
        )?;
        let _ = b.emit_const(
            h_reg,
            ConstVal::F64(CanonF64::new(0.346_573_590_279_972_64)),
            f64_f.clone(),
            sp,
        )?;
        b.set_region_results(h_reg, &[h_p[0]])?;

        let (e_fid, e_reg, _e_p) = b.begin_function(
            intern.intern("syn_exp"),
            &[ParamSpec::new(f32_f.clone())],
            true,
            sp,
        )?;
        let (_, c0) = b.emit_const(
            e_reg,
            ConstVal::F64(CanonF64::new(709.782_712_893_384)),
            f64_f.clone(),
            sp,
        )?;
        let _ = b.emit_const(
            e_reg,
            ConstVal::F64(CanonF64::new(-745.133_219_101_941_2)),
            f64_f.clone(),
            sp,
        )?;
        let (_, call_h) = b.emit_apply(
            e_reg,
            ApplyTarget::Direct(h_fid),
            &[c0],
            std::slice::from_ref(&f64_f),
            sp,
        )?;
        b.set_region_results(e_reg, &[call_h[0]])?;

        let (u_fid, u_reg, u_p) = b.begin_function(
            intern.intern("non_float"),
            &[ParamSpec::new(u_f.clone())],
            true,
            sp,
        )?;
        b.set_region_results(u_reg, &[u_p[0]])?;

        let (c_fid, c_reg, c_p) = b.begin_function(
            intern.intern("caller"),
            &[ParamSpec::new(f32_f.clone()), ParamSpec::new(u_f)],
            true,
            sp,
        )?;
        let (_, f32_c) = b.emit_const(c_reg, ConstVal::F32(CanonF32::new(1.5)), f32_f, sp)?;
        let (_, r_f32) = b.emit_apply(
            c_reg,
            ApplyTarget::Direct(e_fid),
            &[f32_c],
            std::slice::from_ref(&f64_f),
            sp,
        )?;
        let _ = b.emit_apply(
            c_reg,
            ApplyTarget::Direct(e_fid),
            &[c_p[1]],
            std::slice::from_ref(&f64_f),
            sp,
        )?;
        b.set_region_results(c_reg, &[r_f32[0]])?;
        Ok(SynExpMod {
            zir: b.finish(),
            h_fid,
            e_fid,
            u_fid,
            c_fid,
            h_reg,
        })
    }

    #[test]
    fn math_fast_covers_f32_promote_nonfloat_fallback_and_malformed_ir()
    -> Result<(), Box<dyn std::error::Error>> {
        let mut s = build_syn_exp_module()?;
        let (h_fid, e_fid, u_fid, c_fid, h_reg) = (s.h_fid, s.e_fid, s.u_fid, s.c_fid, s.h_reg);
        let zir = &mut s.zir;
        assert_eq!(
            classify_prelude_math_func(zir, e_fid),
            Some(FastMathOp::Exp)
        );
        assert_eq!(classify_prelude_math_func(zir, c_fid), None);
        assert_eq!(classify_prelude_math_func(zir, u_fid), None);
        assert_eq!(classify_prelude_math_func(zir, FuncId(999)), None);
        assert!(scan_func_shape(zir, FuncId(999)).is_none());

        let rc = plan_module_rc(zir)?;
        let clifs = inspect_module_codegen(
            zir,
            &rc,
            AtomTable::default(),
            None,
            InspectConfig {
                opt_level: OptLevel::Speed,
                emit: EmitKind::Clif,
                enable_proof_opts: true,
            },
        )?;
        assert!(clifs.iter().any(|c| c.clif.contains("fpromote")));

        if let Some(reg) = zir.regions.get_mut(h_reg) {
            reg.nodes.push(NodeId(999_999));
        }
        assert!(scan_func_shape(zir, h_fid).is_some());
        if let Some(fd) = zir.funcs.get_mut(h_fid) {
            fd.body = RegionId(999_999);
        }
        assert!(scan_func_shape(zir, h_fid).is_some());
        assert_eq!(classify_prelude_math_func(zir, h_fid), None);
        Ok(())
    }
}
