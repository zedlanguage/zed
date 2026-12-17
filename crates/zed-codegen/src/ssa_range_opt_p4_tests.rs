//! Targeted unit tests for `ssa_range_opt` Pass 4 guards and edge branches.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_num::Int;
use zed_zir::{
    Congruence, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ModuleRcPlan,
    NodeId, ParamSpec, PrimOp, RcOp, RegionId, RegionKind, ShareRoots, ShellRefill, ValueId,
    ZirModule, ZirType, plan_module_rc,
};

use crate::abi_map::{SsaVal, ValRepr, declare_rt_symbols, make_sig};
use crate::proof_opts::{NodeOptInfo, analyze_module_opts};
use crate::ssa_lower::{FuncLowerCtx, FuncValMap, LowerModuleCtx};
use crate::ssa_range_opt::{
    fuse_range_bounds, is_congruent_zero_bitmask, region_const_bool, shl_const_fits_i64,
    try_emit_gamma_range_check as gamma_opt, try_emit_i64_superopt as i64_opt,
    try_emit_nested_select_gamma as select_opt, try_emit_range_check_fusion as range_opt,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn i64_f(lo: i64, hi: i64) -> EdgeFact {
    let iv = IntInterval::closed(Int::from(lo), Int::from(hi));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}

fn with_fl_ctx(
    zir: &ZirModule,
    roots: Option<&ShareRoots>,
    mutate: impl FnOnce(&mut ModuleRcPlan) -> TestRes,
    run: impl FnOnce(&mut FuncLowerCtx<'_, '_, ObjectModule>),
) -> TestRes {
    let mut rc = plan_module_rc(zir)?;
    let opt = analyze_module_opts(zir, &rc, true);
    mutate(&mut rc)?;
    let isa = crate::host_isa(crate::OptLevel::Fast)?;
    let mut clif = ObjectModule::new(ObjectBuilder::new(isa, "p4", default_libcall_names())?);
    let rt = declare_rt_symbols(&mut clif)?;
    let share = crate::ssa_share::ShareLowerIndex::build(zir, roots, false)?;
    let mut fctx = clif.make_context();
    fctx.func.signature = make_sig(&clif, &[types::I64], &[types::I64]);
    let mut mctx = LowerModuleCtx {
        wavefront_2d_families: Default::default(),
        ct_rc_scopes: crate::ssa_flat_mut::CtRcScopeIndex::default(),
        zir,
        rc: &rc,
        opt: &opt,
        share,
        clif: &mut clif,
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
    };
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut fctx.func, &mut fb_ctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let ctx_val = builder.block_params(entry)[0];
    let mut fl = FuncLowerCtx {
        mctx: &mut mctx,
        builder,
        ctx_val,
        val_map: FuncValMap::with_len(zir.values.len()),
        tail_loop: None,
        restitute_mask: None,
        rc_ledger: Default::default(),
    };
    run(&mut fl);
    fl.builder.ins().return_(&[ctx_val]);
    fl.builder.finalize(fl.mctx.clif.target_config());
    Ok(())
}

#[test]
fn gamma_purity_and_region_guards() -> TestRes {
    let sp = zed_span::Span::synthetic();
    let (mut it, mut b) = (zed_intern::Interner::new(), ModuleBuilder::new());
    let (fb, gb) = (EdgeFact::typed(ZirType::Bool), RegionKind::GammaBranch);
    let at_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let ps_f = [i64_f(-100, 100), at_f.clone(), fb.clone()];
    let (_, root, ps) = b.begin_function(it.intern("g"), &ps_f.map(ParamSpec::new), true, sp)?;
    let (x, arr, bp) = (ps[0], ps[1], ps[2]);
    let (_, c10) = b.emit_const(root, ConstVal::Int(Int::from(10)), i64_f(10, 10), sp)?;
    let (_, ge10) = b.emit_prim(root, PrimOp::Ge, &[x, c10], fb.clone(), sp)?;
    let (mut r, mut ns) = (Vec::with_capacity(9), Vec::with_capacity(3));
    for _ in 0..3 {
        let (rid, _) = b.create_region(gb, &[])?;
        let (n, v) = b.emit_const(rid, ConstVal::Bool(false), fb.clone(), sp)?;
        b.set_region_results(rid, &[v])?;
        r.push(rid);
        ns.push(n);
    }
    for _ in 0..6 {
        let (rid, _) = b.create_region(gb, &[])?;
        b.set_region_results(rid, &[bp])?;
        r.push(rid);
    }
    b.emit_gamma(root, x, &[], &r, std::slice::from_ref(&fb), sp)?;
    let (r_np, _) = b.create_region(gb, &[])?;
    let (n_pr, vlen) = b.emit_prim(r_np, PrimOp::ArrayLen, &[arr], i64_f(0, 1000), sp)?;
    b.set_region_results(r_np, &[vlen])?;
    b.emit_gamma(root, bp, &[], &[r_np], &[i64_f(0, 1000)], sp)?;
    let (r_two, _) = b.create_region(gb, &[])?;
    b.set_region_results(r_two, &[bp, bp])?;
    b.emit_gamma(root, bp, &[], &[r_two], &[fb.clone(), fb], sp)?;
    let (r_ep, _) = b.create_region(gb, &[])?;
    b.set_region_results(r_ep, &[arr])?;
    let (_, g_ep) = b.emit_gamma(root, bp, &[], &[r_ep], &[at_f], sp)?;
    b.set_region_results(root, &[g_ep[0]])?;
    let zir = b.finish();
    let roots = ShareRoots::new()
        .with_parallel_region(r_ep)
        .with_parallel_node(n_pr);
    let mutate = |m: &mut ModuleRcPlan| -> TestRes {
        let (rs, nm, bad_n) = (&mut m.regions, &mut m.node_ops, NodeId(u32::MAX));
        rs.get_mut(r[4]).ok_or("r")?.entry_ops.push(RcOp::Drop(arr));
        rs.get_mut(r[5]).ok_or("r")?.exit_ops.push(RcOp::Dup(arr));
        rs.remove(r[7]);
        rs.get_mut(r[8]).ok_or("r")?.node_order.push(bad_n);
        rs.get_mut(r_ep).ok_or("r")?.exit_ops.clear();
        nm.get_mut(ns[1]).ok_or("n")?.pre.push(RcOp::Dup(arr));
        nm.get_mut(ns[2]).ok_or("n")?.post.push(RcOp::Drop(arr));
        nm.remove(n_pr);
        let rf = ShellRefill {
            agg: arr,
            value: arr,
            field_name: None,
            field_index: 0,
            slot_mask: 1,
        };
        m.refill_sites.insert(r[6], vec![rf]);
        Ok(())
    };
    with_fl_ctx(&zir, Some(&roots), mutate, |fl| {
        let sh = &fl.mctx.share;
        assert!(sh.has_region_exit_promotions(r_ep) && sh.has_node_promotions(n_pr));
        let ub = &[ValRepr::UnboxedBool];
        assert!(gamma_opt(fl, ge10, &[r[0]], &[], ub).is_none());
        assert!(gamma_opt(fl, ge10, &[r[0], r[0]], &[], &[ValRepr::UnboxedI64]).is_none());
        for bad in [RegionId(u32::MAX), r[7], r_two, r[4], r[5], r[6], r_ep] {
            assert!(gamma_opt(fl, ge10, &[bad, r[0]], &[], ub).is_none());
        }
        for bad in [r[1], r[2], r_np, r[8], r[3]] {
            assert!(gamma_opt(fl, ge10, &[r[0], bad], &[], ub).is_none());
        }
        assert!(gamma_opt(fl, bp, &[r[0], r[0]], &[], ub).is_none());
        assert!(gamma_opt(fl, ge10, &[r[3], r[3]], &[], ub).is_none());
        assert_eq!(region_const_bool(fl, RegionId(u32::MAX)), None);
        assert_eq!(region_const_bool(fl, r_two), None);
        let cond = fl.builder.ins().iconst(types::I8, 1);
        assert!(matches!(
            select_opt(
                fl,
                cond,
                RegionId(u32::MAX),
                r[0],
                &[],
                ValRepr::UnboxedBool
            ),
            Ok(None)
        ));
        assert!(matches!(
            select_opt(fl, cond, r[8], r[0], &[], ValRepr::UnboxedBool),
            Ok(None)
        ));
    })
}

#[test]
fn congruence_and_superopt_guards() -> TestRes {
    assert!(fuse_range_bounds(true, PrimOp::Gt, i64::MAX, PrimOp::Lt, i64::MAX).is_none());
    assert!(is_congruent_zero_bitmask(7, 0, 8));
    assert!(!is_congruent_zero_bitmask(7, 1, 8));
    assert!(!is_congruent_zero_bitmask(7, 0, 1));
    assert!(!is_congruent_zero_bitmask(7, 0, (1i128 << 63) + 1));
    assert!(!is_congruent_zero_bitmask(7, 0, 6));
    assert!(!is_congruent_zero_bitmask(8, 0, 8));
    let sp = zed_span::Span::synthetic();
    let (mut it, mut b) = (zed_intern::Interner::new(), ModuleBuilder::new());
    let (fi, fb) = (i64_f(-100, 100), EdgeFact::typed(ZirType::Bool));
    let bi = EdgeFact::typed(ZirType::Int);
    let cong = |rem, modulus| {
        bi.clone().with_domain(DomainSummary {
            congruence: Some(Congruence { rem, modulus }),
            ..Default::default()
        })
    };
    let ps_f = [
        fi.clone(),
        bi.clone(),
        bi.clone().with_domain(DomainSummary::bottom()),
        cong(Int::pow2(130), Int::from(0)),
        cong(Int::from(0), Int::pow2(130)),
        i64_f(0, i64::MAX),
        i64_f(i64::MIN, 0),
        cong(Int::from(0), Int::from(8)),
    ];
    let (_, root, ps) = b.begin_function(it.intern("s"), &ps_f.map(ParamSpec::new), true, sp)?;
    let mut cs = Vec::with_capacity(5);
    for k in [-1, 2, 7, 10, 64] {
        let (_, cv) = b.emit_const(root, ConstVal::Int(Int::from(k)), i64_f(k, k), sp)?;
        cs.push(cv);
    }
    let (_, ge10) = b.emit_prim(root, PrimOp::Ge, &[ps[0], cs[3]], fb.clone(), sp)?;
    let (_, not_b) = b.emit_prim(root, PrimOp::Not, &[ge10], fb.clone(), sp)?;
    let (_, bx_lt) = b.emit_prim(root, PrimOp::Lt, &[ps[1], cs[3]], fb.clone(), sp)?;
    let (_, c_lt_bx) = b.emit_prim(root, PrimOp::Lt, &[cs[3], ps[1]], fb, sp)?;
    let (_, mul2) = b.emit_prim(root, PrimOp::Mul, &[ps[0], cs[1]], fi, sp)?;
    b.set_region_results(root, &[cs[1]])?;
    let zir = b.finish();
    let run = |fl: &mut FuncLowerCtx<'_, '_, ObjectModule>| {
        let va = fl.builder.ins().iconst(types::I64, 5);
        let no_e = NodeOptInfo::default();
        let elide = NodeOptInfo {
            elide_overflow: true,
            ..no_e
        };
        assert!(range_opt(fl, PrimOp::And, &[ge10, ge10]).is_none());
        assert!(i64_opt(fl, PrimOp::Add, &[mul2, ps[5]], va, va, elide).is_none());
        fl.set_val(ps[0], SsaVal::I64(va));
        assert!(range_opt(fl, PrimOp::And, &[ge10]).is_none());
        for bad in [ValueId(u32::MAX), not_b, bx_lt, c_lt_bx] {
            assert!(range_opt(fl, PrimOp::And, &[bad, ge10]).is_none());
        }
        assert!(i64_opt(fl, PrimOp::BitAnd, &[ps[0]], va, va, no_e).is_none());
        for bad in [ps[1], ps[2], ps[3], ps[4], ValueId(u32::MAX)] {
            assert!(i64_opt(fl, PrimOp::BitAnd, &[bad, cs[2]], va, va, no_e).is_none());
        }
        assert!(i64_opt(fl, PrimOp::BitAnd, &[ps[7], cs[2]], va, va, no_e).is_some());
        assert!(i64_opt(fl, PrimOp::BitOr, &[cs[0], ps[0]], va, va, no_e).is_some());
        assert!(i64_opt(fl, PrimOp::Add, &[ps[0], ps[0]], va, va, no_e).is_none());
        assert!(i64_opt(fl, PrimOp::Shr, &[ps[5], cs[4]], va, va, no_e).is_none());
        assert_eq!(shl_const_fits_i64(fl, ps[5], cs[1], false), None);
        assert_eq!(shl_const_fits_i64(fl, ps[6], cs[1], false), None);
        assert_eq!(shl_const_fits_i64(fl, ps[5], cs[4], true), None);
    };
    with_fl_ctx(&zir, None, |_| Ok(()), run)
}

#[test]
fn select_opt_covers_shift_scalar_reprs_and_rejection_guards() -> TestRes {
    let sp = zed_span::Span::synthetic();
    let mut it = zed_intern::Interner::new();
    let mut b = ModuleBuilder::new();
    let (fi, fb, ff32, ff64) = (
        i64_f(0, 100),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::typed(ZirType::F32),
        EdgeFact::typed(ZirType::F64),
    );
    let fa = EdgeFact::typed(ZirType::Atom(Some(it.intern("ok"))));
    let pspecs = [
        ParamSpec::new(fi.clone()),
        ParamSpec::new(fb.clone()),
        ParamSpec::new(ff32.clone()),
        ParamSpec::new(ff64.clone()),
        ParamSpec::new(fa.clone()),
    ];
    let (_, root, ps) = b.begin_function(it.intern("sel_cov"), &pspecs, true, sp)?;
    let (_, c2) = b.emit_const(root, ConstVal::Int(Int::from(2)), i64_f(2, 2), sp)?;
    let (r_shl, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v_shl) = b.emit_prim(r_shl, PrimOp::Shl, &[ps[0], c2], fi.clone(), sp)?;
    b.set_region_results(r_shl, &[v_shl])?;
    let (r_shr, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v_shr) = b.emit_prim(r_shr, PrimOp::Shr, &[ps[0], c2], fi.clone(), sp)?;
    b.set_region_results(r_shr, &[v_shr])?;
    let (r_bad, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v_div) = b.emit_prim(r_bad, PrimOp::Div, &[ps[0], c2], fi, sp)?;
    b.set_region_results(r_bad, &[v_div])?;
    let (r_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r_b, &[ps[1]])?;
    let (r_f32, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, f32_add) = b.emit_prim(r_f32, PrimOp::Add, &[ps[2], ps[2]], ff32, sp)?;
    b.set_region_results(r_f32, &[f32_add])?;
    let (r_f64, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r_f64, &[ps[3]])?;
    let (r_a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r_a, &[ps[4]])?;
    let (r_a2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r_a2, &[ps[4]])?;
    let _ = b.emit_gamma(root, ps[1], &[], &[r_shl, r_shr], &[i64_f(0, 100)], sp)?;
    let _ = b.emit_gamma(root, ps[1], &[], &[r_bad, r_b], &[EdgeFact::unknown()], sp)?;
    let _ = b.emit_gamma(
        root,
        ps[1],
        &[],
        &[r_f32, r_f64],
        &[EdgeFact::unknown()],
        sp,
    )?;
    let _ = b.emit_gamma(root, ps[1], &[], &[r_a, r_a2], &[fa], sp)?;
    // Also exercise `try_emit_rotl32` (both operand orders + masked-left/right + rejection).
    let fu32 = i64_f(0, 0xFFFF_FFFF);
    let (_, cmask) = b.emit_const(
        root,
        ConstVal::Int(Int::from(0xFFFF_FFFF_i64)),
        fu32.clone(),
        sp,
    )?;
    let (_, ck7) = b.emit_const(root, ConstVal::Int(Int::from(7)), i64_f(7, 7), sp)?;
    let (_, ck25) = b.emit_const(root, ConstVal::Int(Int::from(25)), i64_f(25, 25), sp)?;
    let (_, shl7) = b.emit_prim(root, PrimOp::Shl, &[ps[0], ck7], fu32.clone(), sp)?;
    let (_, shr25) = b.emit_prim(root, PrimOp::Shr, &[ps[0], ck25], fu32.clone(), sp)?;
    let (_, m_r) = b.emit_prim(root, PrimOp::BitAnd, &[shl7, cmask], fu32.clone(), sp)?;
    let (_, m_l) = b.emit_prim(root, PrimOp::BitAnd, &[cmask, shl7], fu32.clone(), sp)?;
    let (_, m_bad) = b.emit_prim(root, PrimOp::BitAnd, &[shl7, ck7], fu32.clone(), sp)?;
    let (_, shr7) = b.emit_prim(root, PrimOp::Shr, &[ps[0], ck7], fu32, sp)?;
    b.set_region_results(root, &[ps[0]])?;
    let zir = b.finish();
    let run = |fl: &mut FuncLowerCtx<'_, '_, ObjectModule>| {
        let cond = fl.builder.ins().iconst(types::I8, 1);
        let vi = fl.builder.ins().iconst(types::I64, 4);
        let vc2 = fl.builder.ins().iconst(types::I64, 2);
        let vf32 = fl.builder.ins().f32const(1.0);
        let vf64 = fl.builder.ins().f64const(1.0);
        fl.set_val(ps[0], SsaVal::I64(vi));
        fl.set_val(c2, SsaVal::I64(vc2));
        fl.set_val(ps[1], SsaVal::Bool(cond));
        fl.set_val(ps[2], SsaVal::F32(vf32));
        fl.set_val(ps[3], SsaVal::F64(vf64));
        fl.set_val(ps[4], SsaVal::Atom(vi));
        let no_e = NodeOptInfo::default();
        assert!(i64_opt(fl, PrimOp::BitOr, &[m_r, shr25], vi, vi, no_e).is_some());
        assert!(i64_opt(fl, PrimOp::BitOr, &[shr25, m_l], vi, vi, no_e).is_some());
        assert!(i64_opt(fl, PrimOp::BitOr, &[m_bad, shr25], vi, vi, no_e).is_none());
        assert!(i64_opt(fl, PrimOp::BitOr, &[m_r, shr7], vi, vi, no_e).is_none());
        assert!(i64_opt(fl, PrimOp::BitOr, &[m_r, shl7], vi, vi, no_e).is_none());
        assert!(matches!(
            select_opt(fl, cond, r_shl, r_shr, &[], ValRepr::UnboxedI64),
            Ok(Some(SsaVal::I64(_)))
        ));
        assert!(matches!(
            select_opt(fl, cond, r_bad, r_shr, &[], ValRepr::UnboxedI64),
            Ok(None)
        ));
        assert!(matches!(
            select_opt(fl, cond, r_b, r_b, &[], ValRepr::UnboxedBool),
            Ok(Some(SsaVal::Bool(_)))
        ));
        assert!(matches!(
            select_opt(fl, cond, r_f32, r_f32, &[], ValRepr::UnboxedF32),
            Ok(Some(SsaVal::F32(_)))
        ));
        assert!(matches!(
            select_opt(fl, cond, r_f64, r_f64, &[], ValRepr::UnboxedF64),
            Ok(Some(SsaVal::F64(_)))
        ));
        assert!(matches!(
            select_opt(fl, cond, r_a, r_a, &[], ValRepr::UnboxedAtom),
            Ok(Some(SsaVal::Atom(_)))
        ));
    };
    with_fl_ctx(&zir, None, |_| Ok(()), run)
}

#[test]
fn range_bounds_bit_idioms_rotl32_overflow_and_bool_select() -> TestRes {
    use crate::ssa_range_opt::{BitIdiom, classify_bit_idiom};
    let (sp, mut it) = (zed_span::Span::synthetic(), zed_intern::Interner::new());
    let mut b = ModuleBuilder::new();
    let (fi, fb, fu) = (
        i64_f(0, 100),
        EdgeFact::typed(ZirType::Bool),
        i64_f(0, 0xFFFF_FFFF),
    );
    let ps_s = [
        ParamSpec::new(fi.clone()),
        ParamSpec::new(fi.clone()),
        ParamSpec::new(fb.clone()),
    ];
    let (_, r, ps) = b.begin_function(it.intern("rng_cov2"), &ps_s, true, sp)?;
    let mut ci = |v: i64, f: EdgeFact| {
        b.emit_const(r, ConstVal::Int(Int::from(v)), f, sp)
            .map(|x| x.1)
    };
    let (c1, c5, c20) = (
        ci(1, i64_f(1, 1))?,
        ci(5, i64_f(5, 5))?,
        ci(20, i64_f(20, 20))?,
    );
    let (cm, ck7, cmax) = (
        ci(0xFFFF_FFFF, fu.clone())?,
        ci(7, i64_f(7, 7))?,
        ci(i64::MAX, EdgeFact::typed(ZirType::Int))?,
    );
    let (_, ge5) = b.emit_prim(r, PrimOp::Le, &[c5, ps[0]], fb.clone(), sp)?;
    let (_, lt20) = b.emit_prim(r, PrimOp::Gt, &[c20, ps[0]], fb.clone(), sp)?;
    let (_, lt5) = b.emit_prim(r, PrimOp::Lt, &[ps[0], c5], fb.clone(), sp)?;
    let (_, gt20) = b.emit_prim(r, PrimOp::Gt, &[ps[0], c20], fb.clone(), sp)?;
    let (_, ge20) = b.emit_prim(r, PrimOp::Ge, &[ps[0], c20], fb.clone(), sp)?;
    let (_, lt5_y) = b.emit_prim(r, PrimOp::Lt, &[ps[1], c5], fb.clone(), sp)?;
    let (_, xm1) = b.emit_prim(r, PrimOp::Sub, &[ps[0], c1], fi.clone(), sp)?;
    let (_, negx) = b.emit_prim(r, PrimOp::Neg, &[ps[0]], EdgeFact::typed(ZirType::Int), sp)?;
    let (_, shl7) = b.emit_prim(r, PrimOp::Shl, &[ps[0], ck7], fu.clone(), sp)?;
    let (_, m_r) = b.emit_prim(r, PrimOp::BitAnd, &[shl7, cm], fu.clone(), sp)?;
    let (_, shr_max) = b.emit_prim(r, PrimOp::Shr, &[ps[0], cmax], fu, sp)?;
    let rf = b.create_region(RegionKind::GammaBranch, &[])?.0;
    let rt = b.create_region(RegionKind::GammaBranch, &[])?.0;
    let cf = b.emit_const(rf, ConstVal::Bool(false), fb.clone(), sp)?.1;
    let ct = b.emit_const(rt, ConstVal::Bool(true), fb.clone(), sp)?.1;
    b.set_region_results(rf, &[cf])?;
    b.set_region_results(rt, &[ct])?;
    let (rv, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(rv, &[ps[2]])?;
    let (rn, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let gi = b
        .emit_gamma(rn, ps[2], &[], &[rf, rt], std::slice::from_ref(&fb), sp)?
        .1[0];
    b.set_region_results(rn, &[gi])?;
    let (rm, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let mut cur = ps[0];
    for _ in 0..5 {
        cur = b.emit_prim(rm, PrimOp::Add, &[cur, c1], fi.clone(), sp)?.1;
    }
    b.set_region_results(rm, &[cur])?;
    let _ = b.emit_gamma(r, ps[2], &[], &[rv, rn], std::slice::from_ref(&fb), sp)?;
    let rm2 = b.create_region(RegionKind::GammaBranch, &[])?.0;
    b.set_region_results(rm2, &[ps[0]])?;
    let _ = b.emit_gamma(r, ps[2], &[], &[rm, rm2], std::slice::from_ref(&fi), sp)?;
    b.set_region_results(r, &[ps[0]])?;
    let zir = b.finish();
    with_fl_ctx(
        &zir,
        None,
        |_| Ok(()),
        |fl| {
            let (vi, v1, vb) = (
                fl.builder.ins().iconst(types::I64, 10),
                fl.builder.ins().iconst(types::I64, 1),
                fl.builder.ins().iconst(types::I8, 1),
            );
            for (k, v) in [
                (ps[0], SsaVal::I64(vi)),
                (ps[1], SsaVal::I64(vi)),
                (ps[2], SsaVal::Bool(vb)),
                (c1, SsaVal::I64(v1)),
            ] {
                fl.set_val(k, v);
            }
            assert!(range_opt(fl, PrimOp::And, &[lt20, ge5]).is_some());
            assert!(range_opt(fl, PrimOp::Or, &[lt5, gt20]).is_some());
            assert!(range_opt(fl, PrimOp::Or, &[lt5, ge20]).is_some());
            assert!(range_opt(fl, PrimOp::Or, &[lt5, lt5_y]).is_none());
            assert_eq!(
                classify_bit_idiom(fl, ps[0], xm1),
                Some(BitIdiom::Blsr(ps[0]))
            );
            assert_eq!(
                classify_bit_idiom(fl, negx, ps[0]),
                Some(BitIdiom::Blsi(ps[0]))
            );
            let rot_ovf = i64_opt(
                fl,
                PrimOp::BitOr,
                &[m_r, shr_max],
                vi,
                vi,
                NodeOptInfo::default(),
            );
            assert!(rot_ovf.is_none());
            for (a, b) in [(rf, rv), (rv, rt), (rn, rv)] {
                assert!(matches!(
                    select_opt(fl, vb, a, b, &[], ValRepr::UnboxedBool),
                    Ok(Some(_))
                ));
            }
            assert!(matches!(
                select_opt(fl, vb, rm, rm, &[], ValRepr::UnboxedI64),
                Ok(None)
            ));
        },
    )
}
