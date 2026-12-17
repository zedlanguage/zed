//! JIT differential tests for speculative boxed-`int` `select` (`ssa_select_boxed.rs`).

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType, plan_module_rc,
};

use crate::{JitConfig, JitModule};

type TestRes = Result<(), Box<dyn Error>>;
type BuildRes<T> = Result<T, Box<dyn Error>>;

const K_SHIFT: u32 = 40;

fn sp() -> Span {
    Span::synthetic()
}
fn mixed_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn const_f(v: i64) -> EdgeFact {
    let iv = IntInterval::closed(Int::from(v), Int::from(v));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}

/// `if op(a, b) then on_true else on_false` with pass-through (or computed) arms.
fn pick(
    b: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    (a, bb): (ValueId, ValueId),
    on_false: ValueId,
    on_true: ValueId,
    inc_true: bool,
) -> BuildRes<ValueId> {
    let (_, pred) = b.emit_prim(r, op, &[a, bb], bool_f(), sp())?;
    let (br_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_f, &[on_false])?;
    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let res_t = if inc_true {
        let (_, one) = b.emit_const(br_t, ConstVal::Int(Int::from(1)), const_f(1), sp())?;
        b.emit_prim(br_t, PrimOp::Add, &[on_true, one], mixed_f(), sp())?
            .1
    } else {
        on_true
    };
    b.set_region_results(br_t, &[res_t])?;
    let (_, outs) = b.emit_gamma(r, pred, &[], &[br_f, br_t], &[mixed_f()], sp())?;
    Ok(outs[0])
}

/// `sel(a, b) = min(a, b) + (min(a*K, b*K) - b*K) + (a > b ? a + 1 : b) + min(a, 7) + min(7, 9)`.
fn build_select_module(it: &mut Interner) -> BuildRes<ZirModule> {
    let mut b = ModuleBuilder::new();
    let fparams = [ParamSpec::new(mixed_f()), ParamSpec::new(mixed_f())];
    let (fid, r, fp) = b.begin_function(it.intern("sel"), &fparams, true, sp())?;
    b.set_entry(fid);
    let (a, bv) = (fp[0], fp[1]);
    let m1 = pick(&mut b, r, PrimOp::Lt, (a, bv), bv, a, false)?;
    let k_val = ConstVal::Int(Int::from(1i64 << K_SHIFT));
    let (_, k) = b.emit_const(r, k_val, const_f(1i64 << K_SHIFT), sp())?;
    let (_, ka) = b.emit_prim(r, PrimOp::Mul, &[a, k], mixed_f(), sp())?;
    let (_, kb) = b.emit_prim(r, PrimOp::Mul, &[bv, k], mixed_f(), sp())?;
    let m2 = pick(&mut b, r, PrimOp::Lt, (ka, kb), kb, ka, false)?;
    let (_, d) = b.emit_prim(r, PrimOp::Sub, &[m2, kb], mixed_f(), sp())?;
    let g = pick(&mut b, r, PrimOp::Gt, (a, bv), bv, a, true)?;
    let (_, seven) = b.emit_const(r, ConstVal::Int(Int::from(7)), const_f(7), sp())?;
    let (_, nine) = b.emit_const(r, ConstVal::Int(Int::from(9)), const_f(9), sp())?;
    let m4 = pick(&mut b, r, PrimOp::Lt, (a, seven), seven, a, false)?;
    // Dynamic predicate with two inline-I64 arms -> `emit_both_inline_int` returns `None`.
    let m5 = pick(&mut b, r, PrimOp::Lt, (a, bv), nine, seven, false)?;
    let mut acc = m1;
    for v in [d, g, m4, m5] {
        acc = b.emit_prim(r, PrimOp::Add, &[acc, v], mixed_f(), sp())?.1;
    }
    b.set_region_results(r, &[acc])?;
    Ok(b.finish())
}

fn expected(a: i64, bv: i64) -> i128 {
    let (a, bv, k) = (i128::from(a), i128::from(bv), 1i128 << K_SHIFT);
    let g = if a > bv { a + 1 } else { bv };
    let m5 = if a < bv { 7 } else { 9 };
    a.min(bv) + ((a * k).min(bv * k) - bv * k) + g + a.min(7) + m5
}

#[test]
fn boxed_int_select_matches_reference_for_inline_and_bigint_operands() -> TestRes {
    let mut it = Interner::new();
    let m = build_select_module(&mut it)?;
    let rc = plan_module_rc(&m)?;
    let big = 1i64 << 24;
    let cases: [(i64, i64); 9] = [
        (3, 9),
        (9, 3),
        (5, 5),
        (-4, 2),
        (big, big + 3),
        (big + 3, big),
        (-big, -big + 2),
        (1 << 30, 1 << 30),
        (12, -7),
    ];
    for enable_proof_opts in [true, false] {
        let cfg = JitConfig {
            enable_proof_opts,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&m, &rc, cfg)?;
        for (a, bv) in cases {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let (aw, bw) = (OwnedWord::int(a), OwnedWord::int(bv));
            let out = jit.call_by_name_owned(it.intern("sel"), &mut ctx, &[&aw, &bw])?;
            let want = i64::try_from(expected(a, bv))?;
            assert_eq!(
                out.as_int(),
                Some(want),
                "a={a} b={bv} opts={enable_proof_opts}"
            );
            for w in [out, aw, bw] {
                let _ = ctx.heap.release(w);
            }
            assert_eq!(ctx.heap.live_objects(), 0, "a={a} b={bv}");
        }
    }
    assert!(
        ctx_check_parts(),
        "int_word_parts covers Word, I64, and non-int rejection"
    );
    Ok(())
}

fn ctx_check_parts() -> bool {
    use cranelift_codegen::ir::Value;
    let v0 = Value::from_u32(1);
    let v1 = Value::from_u32(2);
    super::int_word_parts(crate::abi_map::SsaVal::Word(v0, v1)) == Some((Some(v0), v1))
        && super::int_word_parts(crate::abi_map::SsaVal::I64(v0)) == Some((None, v0))
        && super::int_word_parts(crate::abi_map::SsaVal::Bool(v0)).is_none()
        && super::int_word_parts(crate::abi_map::SsaVal::Unit).is_none()
}

#[test]
fn boxed_int_select_handles_load_param_and_rejects_multi_output_or_non_int_arms() -> TestRes {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let fparams = [ParamSpec::new(mixed_f()), ParamSpec::new(mixed_f())];
    let (fid, r, fp) = b.begin_function(it.intern("sel_lp"), &fparams, true, sp())?;
    b.set_entry(fid);
    let (a, bv) = (fp[0], fp[1]);
    let (_, pred) = b.emit_prim(r, PrimOp::Lt, &[a, bv], bool_f(), sp())?;
    // Forwarded-param Gamma using distinct LoadParam(0) / LoadParam(1) across arms.
    let fwd_specs = [ParamSpec::new(mixed_f()), ParamSpec::new(mixed_f())];
    let (bf, _) = b.create_region(RegionKind::GammaBranch, &fwd_specs)?;
    let (_, lf) = b.emit_load_param(bf, 0, mixed_f(), sp())?;
    b.set_region_results(bf, &[lf])?;
    let (bt, _) = b.create_region(RegionKind::GammaBranch, &fwd_specs)?;
    let (_, lt) = b.emit_load_param(bt, 1, mixed_f(), sp())?;
    b.set_region_results(bt, &[lt])?;
    let (_, lp_out) = b.emit_gamma(r, pred, &[a, bv], &[bf, bt], &[mixed_f()], sp())?;
    // Two-result Gamma (exercises passthrough_arm rejecting != 1 results) + 0-result Gamma.
    let (empty_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (empty_r2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let _ = b.emit_gamma(r, pred, &[], &[empty_r, empty_r2], &[], sp())?;
    let (mbf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(mbf, &[a, bv])?;
    let (mbt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(mbt, &[bv, a])?;
    let (_, mo) = b.emit_gamma(r, pred, &[], &[mbf, mbt], &[mixed_f(), mixed_f()], sp())?;
    // Non-int Gamma (exercises is_int == false rejection).
    let (bbf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(bbf, &[pred])?;
    let (bbt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(bbt, &[pred])?;
    let (_, _bo) = b.emit_gamma(r, pred, &[], &[bbf, bbt], &[bool_f()], sp())?;
    // Arm with extra Drop(third_val) not in [res_f, res_t] -> exercises ops_ok == false.
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (_, extra_arr) = b.emit_prim(r, PrimOp::ArrayMake, &[a, bv], arr_f.clone(), sp())?;
    let (_, z0) = b.emit_const(r, ConstVal::Int(Int::from(0)), const_f(0), sp())?;
    let (dbf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, mutated) = b.emit_prim(dbf, PrimOp::ArraySet, &[extra_arr, z0, a], arr_f, sp())?;
    let (_, len_arr) = b.emit_prim(dbf, PrimOp::ArrayLen, &[mutated], mixed_f(), sp())?;
    b.set_region_results(dbf, &[len_arr])?;
    let (dbt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(dbt, &[a])?;
    let (_, d_out) = b.emit_gamma(r, pred, &[], &[dbf, dbt], &[mixed_f()], sp())?;
    let (_, sum0) = b.emit_prim(r, PrimOp::Add, &[lp_out[0], mo[0]], mixed_f(), sp())?;
    let (_, sum) = b.emit_prim(r, PrimOp::Add, &[sum0, d_out[0]], mixed_f(), sp())?;
    b.set_region_results(r, &[sum])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let opt = crate::proof_opts::analyze_module_opts(&m, &rc, true);
    let share = crate::ssa_share::ShareLowerIndex::build(&m, None, false)?;
    let actx = super::AnalysisCtx {
        zir: &m,
        rc: &rc,
        opt: &opt,
        share: &share,
    };
    assert!(super::passthrough_arm(actx, mbf, [a, bv]).is_none());
    assert!(super::passthrough_arm(actx, dbt, [len_arr, a]).is_none());
    assert!(super::passthrough_arm(actx, RegionId(99_999), [a, bv]).is_none());
    assert!(super::boxed_int_select_arms(actx, RegionId(99_999), bf).is_none());
    assert!(super::boxed_int_select_arms(actx, bf, RegionId(99_999)).is_none());
    assert!(super::boxed_int_select_arms(actx, mbf, bt).is_none());
    assert!(super::boxed_int_select_arms(actx, bf, mbt).is_none());
    assert!(super::boxed_int_select_arms(actx, empty_r, bt).is_none());
    assert!(super::boxed_int_select_arms(actx, bf, empty_r).is_none());
    let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (aw, bw) = (OwnedWord::int(4), OwnedWord::int(9));
    let out = jit.call_by_name_owned(it.intern("sel_lp"), &mut ctx, &[&aw, &bw])?;
    assert_eq!(out.as_int(), Some(22));
    for w in [out, aw, bw] {
        let _ = ctx.heap.release(w);
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn cov_ssa_type_test_and_ssa_entry_restitute_guard_and_empty_blob()
-> Result<(), Box<dyn std::error::Error>> {
    use cranelift_codegen::ir::{InstBuilder, types};
    use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
    use cranelift_module::{Module, default_libcall_names};
    use cranelift_object::{ObjectBuilder, ObjectModule};
    use zed_zir::{
        EdgeFact, ModuleBuilder, OwnershipMode, ParamSpec, TypeTestCarrier, TypeTestNode,
        TypeTestSpec, plan_module_rc,
    };

    use crate::abi_map::{SsaVal, ValRepr, declare_rt_symbols, make_sig};
    use crate::proof_opts::analyze_module_opts;
    use crate::ssa_entry::{PrologueGuardMask, emit_stack_guard_prologue, intern_blob_in_func};
    use crate::ssa_lower::{FuncLowerCtx, FuncValMap, LowerModuleCtx};
    use zed_zir::{ConstVal, PrimOp};
    fn mk_cov_mctx<'a, M: Module>(
        zir: &'a zed_zir::ZirModule,
        rc: &'a zed_zir::ModuleRcPlan,
        opt: &'a crate::proof_opts::ModuleOptPlan,
        clif: &'a mut M,
    ) -> Result<LowerModuleCtx<'a, M>, crate::CodegenError> {
        let rt = declare_rt_symbols(clif)?;
        let share = crate::ssa_share::ShareLowerIndex::build(zir, None, false)?;
        Ok(LowerModuleCtx {
            wavefront_2d_families: Default::default(),
            ct_rc_scopes: crate::ssa_flat_mut::CtRcScopeIndex::default(),
            zir,
            rc,
            opt,
            share,
            clif,
            rt,
            atoms: Default::default(),
            atoms_ptr: 0,
            atoms_data: None,
            funcs: Default::default(),
            rest_funcs: Default::default(),
            lambdas: Default::default(),
            blobs: Default::default(),
            names: None,
            record_debug: false,
            span_table: Vec::new(),
            debug_funcs: Vec::new(),
            val_uses: vec![0; zir.values.len()],
            clif_dump: None,
            inspect_capture: None,
            tail_calls_lowered: 0,
            loop_gen_thetas_lowered: 0,
            linalg_kernels_lowered: 0,
            val_map_scratch: FuncValMap::with_len(zir.values.len()),
            ext: Default::default(),
            par_bool: Default::default(),
            slp: Default::default(),
        })
    }

    let sp = zed_span::Span::synthetic();
    let mut it = zed_intern::Interner::new();
    let mut b = ModuleBuilder::new();
    let (_, body, ps) = b.begin_function(
        it.intern("entry_tt_cov"),
        &[ParamSpec::new(EdgeFact::unknown())],
        true,
        sp,
    )?;
    let mk_tt = |nodes, root, negated| {
        TypeTestSpec {
            nodes,
            root,
            negated,
        }
        .encode()
    };
    let uf = EdgeFact::typed(zed_zir::ZirType::Unit);
    let (_, tt_int) = b.emit_const(
        body,
        ConstVal::Bytes(mk_tt(
            vec![TypeTestNode::Carrier(TypeTestCarrier::Int)],
            0,
            false,
        )),
        uf.clone(),
        sp,
    )?;
    let (_, tt_bad) = b.emit_const(
        body,
        ConstVal::Bytes(mk_tt(vec![], 5, false)),
        uf.clone(),
        sp,
    )?;
    let (_, tt_neg) = b.emit_const(
        body,
        ConstVal::Bytes(mk_tt(
            vec![TypeTestNode::Carrier(TypeTestCarrier::Any)],
            0,
            true,
        )),
        uf.clone(),
        sp,
    )?;
    let (_, tt_nev) = b.emit_const(
        body,
        ConstVal::Bytes(mk_tt(
            vec![TypeTestNode::Carrier(TypeTestCarrier::Never)],
            0,
            false,
        )),
        uf,
        sp,
    )?;
    let (nid_tt, _) = b.emit_prim(
        body,
        PrimOp::RangeContains,
        &[tt_int, ps[0]],
        EdgeFact::typed(zed_zir::ZirType::Bool),
        sp,
    )?;
    b.set_region_results(body, &[ps[0]])?;
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    assert_eq!(
        rc.region(body).and_then(|r| r.param_modes.first().copied()),
        Some(OwnershipMode::Owned)
    );
    let opt = analyze_module_opts(&zir, &rc, true);
    let isa = crate::host_isa(crate::OptLevel::Fast)?;
    let mut clif = ObjectModule::new(ObjectBuilder::new(isa, "tt_ent", default_libcall_names())?);
    let mut fctx = clif.make_context();
    fctx.func.signature = make_sig(&clif, &[types::I64], &[types::I64, types::I64]);
    let mut mctx = mk_cov_mctx(&zir, &rc, &opt, &mut clif)?;
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut fctx.func, &mut fb_ctx);
    let blk = builder.create_block();
    builder.append_block_params_for_function_params(blk);
    builder.switch_to_block(blk);
    builder.seal_block(blk);
    let ctx_val = builder.block_params(blk)[0];
    let mut val_map = FuncValMap::with_len(zir.values.len());
    let vi = builder.ins().iconst(types::I64, 0);
    let mask_v = builder.ins().iconst(types::I64, 1);
    val_map.insert(ps[0], SsaVal::NichedPtr(vi, 0));

    emit_stack_guard_prologue(
        &mut mctx,
        &mut builder,
        ctx_val,
        body,
        &[ps[0]],
        &val_map,
        PrologueGuardMask::Restitute(mask_v, 1u64),
    );

    let mut fl = FuncLowerCtx {
        mctx: &mut mctx,
        builder,
        ctx_val,
        val_map,
        tail_loop: None,
        restitute_mask: None,
        rc_ledger: Default::default(),
    };
    let _ = intern_blob_in_func(&mut fl, &[])?;
    let _ = intern_blob_in_func(&mut fl, b"jit_blob")?;
    let aot_did = fl.mctx.clif.declare_anonymous_data(false, false)?;
    fl.mctx.atoms_data = Some(aot_did);
    let _ = intern_blob_in_func(&mut fl, b"aot_blob")?;
    fl.mctx.atoms_data = None;
    let _ = fl.mctx.alloc_srcloc(Span::synthetic());
    let _ = fl.mctx.alloc_srcloc(Span::new(
        zed_span::FileId(0),
        zed_span::BytePos(1),
        zed_span::BytePos(2),
    ));
    let dummy_meta = crate::ssa_entry::FuncMeta {
        zir_id: zed_zir::FuncId(0),
        name: it.intern("entry_tt_cov"),
        body,
        span: sp,
        clif_id: fl.mctx.rt.str_ops.type_test,
        wrapper_id: fl.mctx.rt.str_ops.type_test,
    };
    assert_eq!(fl.mctx.func_debug_name(dummy_meta), "zed_fn_0");
    fl.mctx.names = Some(&it);
    assert_eq!(fl.mctx.func_debug_name(dummy_meta), "entry_tt_cov");
    fl.mctx.names = None;

    fn emit_tt<M: Module>(
        fl: &mut FuncLowerCtx<'_, '_, M>,
        nid: zed_zir::NodeId,
        tt: zed_zir::ValueId,
        p: zed_zir::ValueId,
    ) -> Result<(), crate::CodegenError> {
        let _ = crate::coll_ops::try_emit_r3_coll_prim(
            fl,
            nid,
            PrimOp::RangeContains,
            &[tt, p],
            ValRepr::UnboxedBool,
            None,
            false,
        )?;
        Ok(())
    }
    for tt in [tt_int, tt_bad] {
        emit_tt(&mut fl, nid_tt, tt, ps[0])?;
    }
    let av = fl.builder.ins().iconst(types::I32, 0);
    fl.val_map.insert(ps[0], SsaVal::Atom(av));
    emit_tt(&mut fl, nid_tt, tt_int, ps[0])?;
    let wv = fl.builder.ins().iconst(types::I64, 0);
    fl.val_map.insert(ps[0], SsaVal::Word(wv, wv));
    for tt in [tt_neg, tt_nev, tt_int] {
        emit_tt(&mut fl, nid_tt, tt, ps[0])?;
    }
    let z = fl.builder.ins().iconst(types::I64, 0);
    fl.builder.ins().return_(&[z, z]);
    fl.builder.finalize(fl.mctx.clif.target_config());

    let jisa = crate::host_isa(crate::OptLevel::Fast)?;
    let mut jb = cranelift_jit::JITBuilder::with_isa(jisa, default_libcall_names());
    crate::rt_symbols::register_rt_symbols(&mut jb);
    let mut jclif = cranelift_jit::JITModule::new(jb);
    let mut jfctx = jclif.make_context();
    jfctx.func.signature = make_sig(&jclif, &[types::I64], &[types::I64, types::I64]);
    let mut jmctx = mk_cov_mctx(&zir, &rc, &opt, &mut jclif)?;
    let mut jfb_ctx = FunctionBuilderContext::new();
    let mut jbuilder = FunctionBuilder::new(&mut jfctx.func, &mut jfb_ctx);
    let jblk = jbuilder.create_block();
    jbuilder.append_block_params_for_function_params(jblk);
    jbuilder.switch_to_block(jblk);
    jbuilder.seal_block(jblk);
    let jctx = jbuilder.block_params(jblk)[0];
    let mut jvm = FuncValMap::with_len(zir.values.len());
    let jvi = jbuilder.ins().iconst(types::I64, 0);
    let jav = jbuilder.ins().iconst(types::I32, 0);
    jvm.insert(ps[0], SsaVal::NichedPtr(jvi, 0));
    let mut jfl = FuncLowerCtx {
        mctx: &mut jmctx,
        builder: jbuilder,
        ctx_val: jctx,
        val_map: jvm,
        tail_loop: None,
        restitute_mask: None,
        rc_ledger: Default::default(),
    };
    emit_tt(&mut jfl, nid_tt, tt_int, ps[0])?;
    jfl.val_map.insert(ps[0], SsaVal::Atom(jav));
    emit_tt(&mut jfl, nid_tt, tt_int, ps[0])?;
    let jz = jfl.builder.ins().iconst(types::I64, 0);
    jfl.builder.ins().return_(&[jz, jz]);
    jfl.builder.finalize(jfl.mctx.clif.target_config());
    Ok(())
}
