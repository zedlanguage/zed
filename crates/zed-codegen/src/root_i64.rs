//! Pure `i64` [`ZirGraph`] Cranelift IR lowering (`eval_i64_jit` / `emit_object`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{AbiParam, InstBuilder, MachMemFlags, TrapCode, Value, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Linkage, Module};
use zed_zir::{ZirGraph, ZirOp};

use crate::CodegenError;

fn checked_i64_binop(
    builder: &mut FunctionBuilder<'_>,
    op: ZirOp,
    a: Value,
    b: Value,
) -> (Value, Value) {
    let aw = builder.ins().sextend(types::I128, a);
    let bw = builder.ins().sextend(types::I128, b);
    let wide = match op {
        ZirOp::AddI64 => builder.ins().iadd(aw, bw),
        ZirOp::SubI64 => builder.ins().isub(aw, bw),
        _ => builder.ins().imul(aw, bw),
    };
    let narrow = builder.ins().ireduce(types::I64, wide);
    let back = builder.ins().sextend(types::I128, narrow);
    let ovf = builder.ins().icmp(IntCC::NotEqual, wide, back);
    (narrow, ovf)
}

fn build_root_i64_body(
    func: &mut cranelift_codegen::ir::Function,
    target_cfg: cranelift_codegen::isa::TargetFrontendConfig,
    root: &zed_zir::ZirRegion,
    result_id: zed_zir::NodeId,
    ovf_out_param: bool,
) -> Result<(), CodegenError> {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = builder.create_block();
    if ovf_out_param {
        builder.append_block_params_for_function_params(entry);
    }
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let ovf_ptr = ovf_out_param.then(|| builder.block_params(entry)[0]);

    let mut any_ovf = builder.ins().iconst(types::I8, 0);
    let mut values = Vec::with_capacity(root.nodes.len());
    for node in &root.nodes {
        let val = match (node.op, node.inputs.as_slice()) {
            (ZirOp::ConstI64(v), []) => builder.ins().iconst(types::I64, v),
            (ZirOp::ConstBool(b), []) => builder.ins().iconst(types::I64, i64::from(b)),
            (op @ (ZirOp::AddI64 | ZirOp::SubI64 | ZirOp::MulI64), [a, b]) => {
                let av = values
                    .get(a.0 as usize)
                    .copied()
                    .ok_or(CodegenError::MissingResult)?;
                let bv = values
                    .get(b.0 as usize)
                    .copied()
                    .ok_or(CodegenError::MissingResult)?;
                let (v, ovf) = checked_i64_binop(&mut builder, op, av, bv);
                any_ovf = builder.ins().bor(any_ovf, ovf);
                v
            }
            (op, _) => return Err(CodegenError::UnsupportedOp(op)),
        };
        values.push(val);
    }

    if let Some(ptr) = ovf_ptr {
        builder
            .ins()
            .store(MachMemFlags::trusted(), any_ovf, ptr, 0);
    } else {
        builder.ins().trapnz(any_ovf, TrapCode::INTEGER_OVERFLOW);
    }
    let ret_val = values
        .get(result_id.0 as usize)
        .copied()
        .ok_or(CodegenError::MissingResult)?;
    builder.ins().return_(&[ret_val]);
    builder.finalize(target_cfg);
    Ok(())
}

fn init_root_i64_sig(sig: &mut cranelift_codegen::ir::Signature, ovf_out_param: bool) {
    if ovf_out_param {
        sig.params.push(AbiParam::new(types::I64));
    }
    sig.returns.push(AbiParam::new(types::I64));
}

pub(crate) fn lower_root_i64<M: Module>(
    module: &mut M,
    graph: &ZirGraph,
    ovf_out_param: bool,
) -> Result<cranelift_module::FuncId, CodegenError> {
    let root = graph.regions.first().ok_or(CodegenError::MissingResult)?;
    graph.validate()?;
    let result_id = root.result.ok_or(CodegenError::MissingResult)?;

    let mut sig = module.make_signature();
    init_root_i64_sig(&mut sig, ovf_out_param);
    let func_id = module.declare_function("zed_root", Linkage::Export, &sig)?;

    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    build_root_i64_body(
        &mut ctx.func,
        module.target_config(),
        root,
        result_id,
        ovf_out_param,
    )?;
    module.define_function(func_id, &mut ctx)?;
    module.clear_context(&mut ctx);
    Ok(func_id)
}

#[cfg(test)]
mod c3_cov_final {
    use zed_ds::Id as _;
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, IntrinsicId, ModuleBuilder,
        ModuleRcPlan, ParamSpec, PrimOp, RegionKind, ZirType, plan_module_rc,
    };

    #[test]
    fn c3_close_intrinsics_scalar_ret_loop_exec_proof_fold_extract_tail() {
        let sp = Span::synthetic();
        let mut intr = Interner::new();
        let int_f = EdgeFact::typed(ZirType::Int);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let f64_f = EdgeFact::typed(ZirType::F64);
        let any_f = EdgeFact::unknown();

        // 1. intrinsics_emit: is_pure_native_scalar_intrinsic_apply with Some(caller_fid)
        {
            let mut b = ModuleBuilder::new();
            let (fi, ri, ips) = b
                .begin_function(
                    intr.intern("sq"),
                    &[ParamSpec::new(f64_f.clone())],
                    true,
                    sp,
                )
                .unwrap();
            b.set_region_results(ri, &[ips[0]]).unwrap();
            b.record_intrinsic(fi, IntrinsicId::MathSqrt);
            let (fm, rm, mps) = b
                .begin_function(intr.intern("m"), &[ParamSpec::new(f64_f.clone())], true, sp)
                .unwrap();
            let (anid, aout) = b
                .emit_apply(
                    rm,
                    ApplyTarget::Direct(fi),
                    &[mps[0]],
                    std::slice::from_ref(&f64_f),
                    sp,
                )
                .unwrap();
            b.set_region_results(rm, &[aout[0]]).unwrap();
            b.set_entry(fm);
            let z = b.finish();
            let rc = plan_module_rc(&z).unwrap();
            let opt = crate::analyze_module_opts(&z, &rc, true);
            let isa = crate::host_isa(crate::OptLevel::Speed).unwrap();
            let ti = crate::intrinsics_emit::TierVariantIndex::build(&z, isa.as_ref()).unwrap();
            let _ = crate::intrinsics_emit::is_pure_native_scalar_intrinsic_apply(
                &z,
                &opt,
                isa.as_ref(),
                &ti,
                Some(fm),
                anid,
                fi,
            );
        }

        // 2. scalar_ret: dup Record2 keys + non-projection Record2 use
        {
            let ka = intr.intern("a");
            let kb = intr.intern("b");
            let mut b = ModuleBuilder::new();
            let (f_dup, r_dup, dps) = b
                .begin_function(
                    intr.intern("dup_r"),
                    &[ParamSpec::new(f64_f.clone()), ParamSpec::new(f64_f.clone())],
                    true,
                    sp,
                )
                .unwrap();
            let (_, ka1) = b
                .emit_const(r_dup, ConstVal::Atom(ka), any_f.clone(), sp)
                .unwrap();
            let (_, r1) = b
                .emit_prim(
                    r_dup,
                    PrimOp::RecordMake,
                    &[ka1, dps[0], ka1, dps[1]],
                    any_f.clone(),
                    sp,
                )
                .unwrap();
            b.set_region_results(r_dup, &[r1]).unwrap();
            let (f_esc, r_esc, eps) = b
                .begin_function(
                    intr.intern("esc_r"),
                    &[ParamSpec::new(f64_f.clone()), ParamSpec::new(f64_f.clone())],
                    true,
                    sp,
                )
                .unwrap();
            let (_, ka2) = b
                .emit_const(r_esc, ConstVal::Atom(ka), any_f.clone(), sp)
                .unwrap();
            let (_, kb2) = b
                .emit_const(r_esc, ConstVal::Atom(kb), any_f.clone(), sp)
                .unwrap();
            let (_, r2) = b
                .emit_prim(
                    r_esc,
                    PrimOp::RecordMake,
                    &[ka2, eps[0], kb2, eps[1]],
                    any_f.clone(),
                    sp,
                )
                .unwrap();
            b.set_region_results(r_esc, &[r2]).unwrap();
            let (_fu, ru, ups) = b
                .begin_function(
                    intr.intern("uncalled_t"),
                    &[ParamSpec::new(f64_f.clone()), ParamSpec::new(f64_f.clone())],
                    false,
                    sp,
                )
                .unwrap();
            let (_, tu) = b
                .emit_prim(ru, PrimOp::TupleMake, &[ups[0], ups[1]], any_f.clone(), sp)
                .unwrap();
            b.set_region_results(ru, &[tu]).unwrap();
            let (fm, rm, mps) = b
                .begin_function(
                    intr.intern("use_r"),
                    &[ParamSpec::new(f64_f.clone()), ParamSpec::new(f64_f.clone())],
                    true,
                    sp,
                )
                .unwrap();
            let (_, c1) = b
                .emit_apply(
                    rm,
                    ApplyTarget::Direct(f_dup),
                    &[mps[0], mps[1]],
                    std::slice::from_ref(&any_f),
                    sp,
                )
                .unwrap();
            let (_, c2) = b
                .emit_apply(
                    rm,
                    ApplyTarget::Direct(f_esc),
                    &[mps[0], mps[1]],
                    std::slice::from_ref(&any_f),
                    sp,
                )
                .unwrap();
            let (_, bad_use) = b
                .emit_prim(rm, PrimOp::TupleGet(0), &[c2[0]], any_f.clone(), sp)
                .unwrap();
            let _ = (c1, bad_use);
            b.set_region_results(rm, &[mps[0]]).unwrap();
            b.set_entry(fm);
            let z = b.finish();
            let rc = plan_module_rc(&z).unwrap();
            let opt = crate::analyze_module_opts(&z, &rc, true);
            let _ = crate::scalar_ret::analyze_scalar_returns(&z, &opt);
        }

        // 3. loop_gen_exec: check_scalar_un_op & check_scalar_bin_op remaining error branches
        {
            use crate::loop_gen_body_ssa::BodyValType;
            use crate::loop_gen_exec::{check_scalar_bin_op, check_scalar_un_op};
            use crate::proof_opts::NodeOptInfo;
            use crate::{BodyBinOp, BodyUnOp};
            let no = NodeOptInfo::default();
            let _ = check_scalar_un_op(
                BodyUnOp::Neg,
                BodyValType::Int,
                Some((i64::MIN as i128, 0)),
                true,
            );
            let _ = check_scalar_un_op(
                BodyUnOp::Neg,
                BodyValType::Int,
                Some((i64::MIN as i128, 0)),
                false,
            );
            let _ = check_scalar_bin_op(
                &[],
                BodyBinOp::Shl,
                0,
                BodyValType::Int,
                BodyValType::Int,
                Some((-4, -1)),
                Some((1, 2)),
                no,
                true,
            );
            let _ = check_scalar_bin_op(
                &[],
                BodyBinOp::Shl,
                0,
                BodyValType::Int,
                BodyValType::Int,
                Some((1, 4)),
                Some((1, 2)),
                no,
                true,
            );
            let _ = check_scalar_un_op(BodyUnOp::Abs, BodyValType::Int, Some((-5, 5)), false);
            let _ = check_scalar_un_op(
                BodyUnOp::Abs,
                BodyValType::Int,
                Some((i64::MIN as i128, 0)),
                true,
            );
            let _ = check_scalar_un_op(
                BodyUnOp::Abs,
                BodyValType::Int,
                Some((i64::MIN as i128, 0)),
                false,
            );
            let _ = check_scalar_bin_op(
                &[],
                BodyBinOp::Shr,
                0,
                BodyValType::Int,
                BodyValType::Int,
                Some((-4, 4)),
                Some((1, 2)),
                no,
                true,
            );
            for uop in [BodyUnOp::BitNot, BodyUnOp::Neg] {
                let _ = check_scalar_un_op(uop, BodyValType::Int, None, false);
                let _ = check_scalar_un_op(uop, BodyValType::Int, None, true);
            }
            for bop in [
                BodyBinOp::Add,
                BodyBinOp::Sub,
                BodyBinOp::Mul,
                BodyBinOp::Div,
                BodyBinOp::Mod,
                BodyBinOp::BitAnd,
                BodyBinOp::BitOr,
                BodyBinOp::BitXor,
                BodyBinOp::Lt,
                BodyBinOp::Eq,
            ] {
                let _ = check_scalar_bin_op(
                    &[],
                    bop,
                    0,
                    BodyValType::Bool,
                    BodyValType::Int,
                    None,
                    None,
                    no,
                    true,
                );
                let _ = check_scalar_bin_op(
                    &[],
                    bop,
                    0,
                    BodyValType::Int,
                    BodyValType::Int,
                    None,
                    None,
                    no,
                    false,
                );
            }
        }

        // 4. proof_fold: value_i128_bounds_shallow (Pure Int, alias, Const Bool, Add/Sub/Mul, bad arity)
        {
            use crate::proof_fold::value_i128_bounds_shallow;
            use zed_zir::Purity;
            let pure_i = EdgeFact::typed(ZirType::Int)
                .with_purity(Purity::Pure)
                .with_domain(DomainSummary::bottom());
            let bnd_f = EdgeFact::typed(ZirType::Int)
                .with_purity(Purity::Pure)
                .with_domain(DomainSummary::from_interval(IntInterval {
                    lo: Some(Int::from(1)),
                    hi: Some(Int::from(5)),
                }));
            let mut b = ModuleBuilder::new();
            let (_, r0, ps) = b
                .begin_function(
                    intr.intern("pf2"),
                    &[ParamSpec::new(bnd_f), ParamSpec::new(pure_i.clone())],
                    true,
                    sp,
                )
                .unwrap();
            let (_, c3) = b
                .emit_const(r0, ConstVal::Int(Int::from(3)), pure_i.clone(), sp)
                .unwrap();
            let (_, cb) = b
                .emit_const(r0, ConstVal::Bool(true), pure_i.clone(), sp)
                .unwrap();
            let (_, add_v) = b
                .emit_prim(r0, PrimOp::Add, &[ps[1], c3], pure_i.clone(), sp)
                .unwrap();
            let (_, sub_v) = b
                .emit_prim(r0, PrimOp::Sub, &[add_v, c3], pure_i.clone(), sp)
                .unwrap();
            let (_, mul_v) = b
                .emit_prim(r0, PrimOp::Mul, &[sub_v, c3], pure_i.clone(), sp)
                .unwrap();
            let (_, bad_a) = b.emit_prim(r0, PrimOp::Add, &[c3], pure_i, sp).unwrap();
            b.set_region_results(r0, &[mul_v]).unwrap();
            let z = b.finish();
            let mut forced = vec![false; z.values.len()];
            let mut aliases = vec![None; z.values.len()];
            aliases[ps[1].index()] = Some(ps[0]);
            assert!(value_i128_bounds_shallow(&z, &forced, &aliases, sub_v, 0).is_some());
            assert!(value_i128_bounds_shallow(&z, &forced, &aliases, cb, 0).is_none());
            assert!(value_i128_bounds_shallow(&z, &forced, &aliases, mul_v, 0).is_none());
            assert!(value_i128_bounds_shallow(&z, &forced, &aliases, bad_a, 0).is_none());
            forced[ps[0].index()] = true;
            assert!(value_i128_bounds_shallow(&z, &forced, &aliases, ps[0], 0).is_none());
        }

        // 5. loop_gen_body_extract: fail-atom Gamma with allow_fail_atoms=false
        {
            use crate::loop_gen_body_extract::BodyExtractor;
            let mut b = ModuleBuilder::new();
            let (_, r0, rps) = b
                .begin_function(
                    intr.intern("ex2"),
                    &[ParamSpec::new(int_f.clone())],
                    true,
                    sp,
                )
                .unwrap();
            let (tb, tps) = b
                .create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])
                .unwrap();
            let (_, cb) = b
                .emit_const(tb, ConstVal::Bool(true), bool_f.clone(), sp)
                .unwrap();
            let (ga, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
            let (_, fa) = b
                .emit_const(ga, ConstVal::Atom(intr.intern("fail")), any_f.clone(), sp)
                .unwrap();
            b.set_region_results(ga, &[fa]).unwrap();
            let (gb, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
            b.set_region_results(gb, &[tps[0]]).unwrap();
            let (_, gv) = b
                .emit_gamma(tb, cb, &[], &[ga, gb], std::slice::from_ref(&int_f), sp)
                .unwrap();
            b.set_region_results(tb, &[gv[0]]).unwrap();
            b.set_region_results(r0, &[rps[0]]).unwrap();
            let z = b.finish();
            let rc = ModuleRcPlan::default();
            let opt = crate::analyze_module_opts(&z, &rc, true);
            let mut ex = BodyExtractor::new(&z, &opt, &rc, false, false, 0, 2);
            assert!(ex.lower_single_region(tb, false).is_err());
            let mut ex2 = BodyExtractor::new(&z, &opt, &rc, true, false, 0, 2);
            let _ = ex2.lower_single_region(tb, true);
            let mut rc_dirty = ModuleRcPlan::default();
            rc_dirty.regions.insert(
                tb,
                zed_zir::RegionRcPlan {
                    region: tb,
                    param_modes: Vec::new(),
                    node_order: Vec::new(),
                    entry_ops: vec![zed_zir::RcOp::Drop(tps[0])],
                    exit_ops: Vec::new(),
                },
            );
            let mut ex3 = BodyExtractor::new(&z, &opt, &rc_dirty, false, false, 0, 2);
            assert!(ex3.lower_single_region(tb, false).is_err());
        }
    }
}
