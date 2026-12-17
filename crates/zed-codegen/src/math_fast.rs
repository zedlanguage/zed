//! Direct unboxed Cranelift SSA lowering for scalar `f64` math prelude calls:
//! hardware `sqrt` (`vsqrtsd`/`fsqrt`) and bit-identical C-ABI transcendentals
//! (`exp`, `sin`, `cos`, `ln` via `zed_rt_math_{exp,sin,cos,ln}_f64`), preserving
//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{BlockArg, InstBuilder, MachMemFlags, Value, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_hash::FastHashSet;
use zed_rt::{abi, tag};
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, RegionId, ValueId, ZirModule, ZirType,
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

struct FuncScan {
    consts: FastHashSet<u64>,
    unique_callees: Vec<FuncId>,
    total_callees: usize,
    self_calls: usize,
}

#[cfg(test)]
fn scan_func_shape(zir: &ZirModule, body: RegionId) -> FuncScan {
    scan_func_shape_with_self(zir, body, None)
}

fn scan_func_shape_with_self(
    zir: &ZirModule,
    body: RegionId,
    self_fid: Option<FuncId>,
) -> FuncScan {
    let mut stack = vec![body];
    let mut visited = FastHashSet::default();
    let mut tmp = Vec::new();
    let mut consts = FastHashSet::default();
    let mut seen_callees = FastHashSet::default();
    let mut unique_callees = Vec::new();
    let (mut total_callees, mut self_calls) = (0usize, 0usize);
    while let Some(rid) = stack.pop() {
        if !visited.insert(rid) {
            continue;
        }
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
                        consts.insert(f.get().to_bits());
                    }
                }
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } => {
                    total_callees += 1;
                    if self_fid == Some(callee) {
                        self_calls += 1;
                    } else if seen_callees.insert(callee) {
                        unique_callees.push(callee);
                    }
                }
                _ => {}
            }
            tmp.clear();
            crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut tmp);
            stack.extend(tmp.iter().copied());
        }
    }
    FuncScan {
        consts,
        unique_callees,
        total_callees,
        self_calls,
    }
}

fn has_f64(scan: &FuncScan, v: f64) -> bool {
    scan.consts.contains(&v.to_bits())
}

fn any_callee_has_all(zir: &ZirModule, callees: &[FuncId], vals: &[f64]) -> bool {
    callees.iter().any(|&c| {
        zir.funcs.get(c).is_some_and(|fd| {
            let s = scan_func_shape_with_self(zir, fd.body, None);
            vals.iter().all(|&v| has_f64(&s, v))
        })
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
    let scan = scan_func_shape_with_self(zir, fdef.body, Some(fid));
    if has_f64(&scan, 709.782_712_893_384)
        && has_f64(&scan, -745.133_219_101_941_2)
        && any_callee_has_all(
            zir,
            &scan.unique_callees,
            &[11.090_354_888_959_125, 0.346_573_590_279_972_64],
        )
    {
        return Some(FastMathOp::Exp);
    }
    if scan.total_callees == 1
        && scan.self_calls == 0
        && any_callee_has_all(
            zir,
            &scan.unique_callees,
            &[
                1.570_796_310_901_641_8,
                1.589_325_471_229_585_7e-8,
                6.123_233_932_053_594e-17,
            ],
        )
    {
        if has_f64(&scan, 0.0) && !has_f64(&scan, 1.0) {
            return Some(FastMathOp::Sin);
        }
        if has_f64(&scan, 1.0) && !has_f64(&scan, 0.0) {
            return Some(FastMathOp::Cos);
        }
    }
    let is_trig = has_f64(&scan, core::f64::consts::FRAC_PI_2)
        && has_f64(&scan, core::f64::consts::PI)
        && has_f64(&scan, core::f64::consts::FRAC_PI_4)
        && scan.self_calls > 0
        && any_callee_has_all(zir, &scan.unique_callees, &[core::f64::consts::TAU]);
    if is_trig {
        return match scan.self_calls {
            1 => Some(FastMathOp::Cos),
            2 => Some(FastMathOp::Sin),
            _ => None,
        };
    }
    if scan.total_callees == 1
        && scan.self_calls == 0
        && has_f64(&scan, 0.0)
        && !has_f64(&scan, core::f64::consts::LN_2)
        && any_callee_has_all(
            zir,
            &scan.unique_callees,
            &[
                16_777_216.0,
                core::f64::consts::SQRT_2,
                core::f64::consts::FRAC_1_SQRT_2,
                core::f64::consts::LN_2,
            ],
        )
    {
        return Some(FastMathOp::Ln);
    }
    is_prelude_sqrt(zir, &scan).then_some(FastMathOp::Sqrt)
}

fn is_prelude_sqrt(zir: &ZirModule, scan: &FuncScan) -> bool {
    const SQRT_SCALE_CONSTS: [f64; 4] =
        [16_777_216.0, 1.0 / 16_777_216.0, 4096.0, 0.000_244_140_625];
    if scan.self_calls != 0 || !has_f64(scan, 0.0) || !has_f64(scan, 1.0) {
        return false;
    }
    (scan.total_callees == 1 && any_callee_has_all(zir, &scan.unique_callees, &SQRT_SCALE_CONSTS))
        || SQRT_SCALE_CONSTS.iter().all(|&v| has_f64(scan, v))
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

fn resolve_const_f64(zir: &ZirModule, vid: ValueId) -> Option<f64> {
    let zed_zir::ValueOrigin::NodeOutput { node, .. } = zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = zir.nodes.get(node)?.kind else {
        return None;
    };
    match zir.const_val(cid)? {
        ConstVal::F64(f) => Some(f.get()),
        _ => None,
    }
}

/// Recognizes an inlined 2-argument prelude Cody-Waite trig call
/// `alg_trig_cw(x, 0.0)` (`Sin`) or `alg_trig_cw(x, 1.0)` (`Cos`).
pub(crate) fn classify_prelude_trig_cw_call(
    zir: &ZirModule,
    fid: FuncId,
    selector_vid: ValueId,
) -> Option<FastMathOp> {
    let fdef = zir.funcs.get(fid)?;
    let reg = zir.regions.get(fdef.body)?;
    if reg.params.len() != 2 || reg.results.len() != 1 {
        return None;
    }
    let is_f64 = |v: ValueId| zir.edge_fact(v).is_some_and(|f| f.ty == ZirType::F64);
    if !is_f64(reg.params[0]) || !is_f64(reg.params[1]) || !is_f64(reg.results[0]) {
        return None;
    }
    let sel = resolve_const_f64(zir, selector_vid)?;
    let op = if sel.to_bits() == 0.0f64.to_bits() {
        FastMathOp::Sin
    } else if sel.to_bits() == 1.0f64.to_bits() {
        FastMathOp::Cos
    } else {
        return None;
    };
    let scan = scan_func_shape_with_self(zir, fdef.body, None);
    let cw_ok = [
        1.570_796_310_901_641_8,
        1.589_325_471_229_585_7e-8,
        6.123_233_932_053_594e-17,
    ]
    .iter()
    .all(|&v| has_f64(&scan, v));
    cw_ok.then_some(op)
}

/// Attempts to lower a direct call to prelude `exp`/`sin`/`cos`/`log` (or an
/// inlined `alg_trig_cw(x, 0.0|1.0)`) into a direct unboxed `f64 -> f64` C-ABI
/// fast call (`zed_rt_math_*_f64`).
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
