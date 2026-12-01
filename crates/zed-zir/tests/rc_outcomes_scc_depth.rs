//! Deep call-graph SCC condensation, monotone worklist convergence, and hardware
//! PMU scaling benchmarks for §2.4.1 outcome-conditioned argument restitution.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirError, ZirModule, ZirType, plan_module_rc, verify_rc_balance,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn map_type() -> ZirType {
    ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int))
}

fn arr_type() -> ZirType {
    ZirType::Array(Box::new(ZirType::Int))
}

fn atom_branch(
    b: &mut ModuleBuilder,
    tag: SymId,
    atom_f: &EdgeFact,
    sp: Span,
) -> Result<RegionId, ZirError> {
    let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c) = b.emit_const(br, ConstVal::Atom(tag), atom_f.clone(), sp)?;
    b.set_region_results(br, &[c])?;
    Ok(br)
}

fn call_branch(
    b: &mut ModuleBuilder,
    callee: FuncId,
    args: &[ValueId],
    ret_f: &EdgeFact,
    sp: Span,
) -> Result<RegionId, ZirError> {
    let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, out) = b.emit_apply(
        br,
        ApplyTarget::Direct(callee),
        args,
        std::slice::from_ref(ret_f),
        sp,
    )?;
    b.set_region_results(br, &[out[0]])?;
    Ok(br)
}

fn map_set_branch(
    b: &mut ModuleBuilder,
    maps: &[ValueId],
    key: ValueId,
    map_f: &EdgeFact,
    sp: Span,
) -> Result<RegionId, ZirError> {
    let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let mut first = maps[0];
    for (idx, &m) in maps.iter().enumerate() {
        let (_, res) = b.emit_prim(br, PrimOp::MapSet, &[m, key, key], map_f.clone(), sp)?;
        if idx == 0 {
            first = res;
        }
    }
    b.set_region_results(br, &[first])?;
    Ok(br)
}

fn assert_preferred(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: n={}..{} metric={:?} work={:.2}x ({}->{}) bytes={:.2}x ({}->{}) (preferred <= {:.1}x)",
        rep.name,
        rep.small_n,
        rep.large_n,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio.unwrap_or(0.0),
        rep.bytes_small,
        rep.bytes_large,
        PREFERRED_RATIO
    );
    assert!(
        !rep.above_preferred,
        "{} exceeded {:.1}x preferred ceiling: work={:.2}x bytes={:?}",
        rep.name, PREFERRED_RATIO, rep.work_ratio, rep.bytes_ratio
    );
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    assert!(rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO));
}

/// Builds an `n`-function acyclic wrapper chain `w_0 -> w_1 -> ... -> w_{n-1}`
/// plus an unrelated `h()` (`ArraySet` -> `#outOfBounds`) and an `ElseHandle`
/// caller wrapping the chain head.
fn build_deep_acyclic_chain(
    depth: usize,
    reverse_def_order: bool,
) -> Result<(ZirModule, Vec<FuncId>, FuncId, SymId, SymId), ZirError> {
    let mut interner = Interner::new();
    let nf = interner.intern("notFound");
    let oob = interner.intern("outOfBounds");
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let map_t = map_type();
    let map_f = EdgeFact::typed(map_t.clone());
    let nf_f = EdgeFact::typed(ZirType::Atom(Some(nf)));
    let ret_f = EdgeFact::typed(ZirType::Union(vec![map_t, ZirType::Atom(Some(nf))]));
    let arr_t = arr_type();
    let arr_f = EdgeFact::typed(arr_t.clone());
    let arr_ret_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));

    let mut b = ModuleBuilder::new();
    let (mut fids, mut regs, mut ps_all) = (
        Vec::with_capacity(depth),
        Vec::with_capacity(depth),
        Vec::with_capacity(depth),
    );
    let fn_specs = [
        ParamSpec::new(map_f.clone()),
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(bool_f.clone()),
    ];
    for i in 0..depth {
        let (fid, rid, ps) =
            b.begin_function(interner.intern(&format!("wrap_{i}")), &fn_specs, i == 0, sp)?;
        fids.push(fid);
        regs.push(rid);
        ps_all.push(ps);
    }

    let order: Vec<usize> = if reverse_def_order {
        (0..depth).rev().collect()
    } else {
        (0..depth).collect()
    };

    let leaf_i = order[depth - 1];
    let br_err = atom_branch(&mut b, nf, &nf_f, sp)?;
    let br_ok = map_set_branch(&mut b, &[ps_all[leaf_i][0]], ps_all[leaf_i][1], &map_f, sp)?;
    let ret_slice = std::slice::from_ref(&ret_f);
    let (_, g) = b.emit_gamma(
        regs[leaf_i],
        ps_all[leaf_i][2],
        &[],
        &[br_err, br_ok],
        ret_slice,
        sp,
    )?;
    b.set_region_results(regs[leaf_i], &[g[0]])?;

    for pos in 0..(depth - 1) {
        let (cur_i, next_i) = (order[pos], order[pos + 1]);
        let (_, call_o) = b.emit_apply(
            regs[cur_i],
            ApplyTarget::Direct(fids[next_i]),
            &ps_all[cur_i],
            ret_slice,
            sp,
        )?;
        b.set_region_results(regs[cur_i], &[call_o[0]])?;
    }

    let (h_fid, h_rid, h_ps) = b.begin_function(
        interner.intern("unrelated_h"),
        &[
            ParamSpec::new(arr_f),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f),
        ],
        false,
        sp,
    )?;
    let (_, as_out) = b.emit_prim(h_rid, PrimOp::ArraySet, &h_ps, arr_ret_f, sp)?;
    b.set_region_results(h_rid, &[as_out])?;

    let head_fid = fids[order[0]];
    let (c_fid, c_rid, c_ps) =
        b.begin_function(interner.intern("chain_caller"), &fn_specs, true, sp)?;
    b.set_entry(c_fid);
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, call_h) = b.emit_apply(eb, ApplyTarget::Direct(head_fid), &c_ps, ret_slice, sp)?;
    b.set_region_results(eb, &[call_h[0]])?;
    let (ha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f)])?;
    b.set_region_results(ha, &[c_ps[0]])?;
    let (_, eh) = b.emit_else_handle(
        c_rid,
        eb,
        &[ElseArm {
            atom: nf,
            handler: ha,
        }],
        None,
        &[],
        std::slice::from_ref(&map_f),
        sp,
    )?;
    b.set_region_results(c_rid, &[eh[0]])?;

    let ordered_fids: Vec<FuncId> = order.into_iter().map(|i| fids[i]).collect();
    Ok((b.finish(), ordered_fids, h_fid, nf, oob))
}

#[test]
fn deep_64_acyclic_wrapper_chain_and_unrelated_fn_keep_precise_outcomes() -> TestRes {
    for reverse in [false, true] {
        let (module, chain_fids, h_fid, nf, oob) = build_deep_acyclic_chain(64, reverse)?;
        let plan = plan_module_rc(&module)?;
        verify_rc_balance(&module, &plan)?;
        assert!(plan.restitute_count() >= 1);

        for &fid in &chain_fids {
            let s = plan.outcomes().func_summary(fid).ok_or("missing summary")?;
            assert!(!s.may_return_unknown_atom);
            assert_eq!(s.possible_atoms.len(), 1);
            assert!(s.possible_atoms.contains(&nf));
            assert!(s.is_param_untouched(0, nf));
        }

        let hs = plan
            .outcomes()
            .func_summary(h_fid)
            .ok_or("missing h summary")?;
        assert!(!hs.may_return_unknown_atom);
        assert_eq!(hs.possible_atoms.len(), 1);
        assert!(hs.possible_atoms.contains(&oob));
        assert!(hs.is_param_untouched(0, oob));
    }
    Ok(())
}

#[test]
fn mutual_recursion_16_ring_converges_precisely_per_param_and_atom() -> TestRes {
    let mut interner = Interner::new();
    let err_a = interner.intern("err");
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let map_t = map_type();
    let map_f = EdgeFact::typed(map_t.clone());
    let err_f = EdgeFact::typed(ZirType::Atom(Some(err_a)));
    let ret_f = EdgeFact::typed(ZirType::Union(vec![map_t, ZirType::Atom(Some(err_a))]));

    // 16-function cyclic SCC with two owned map params (`m0`, `m1`). Only `ring_15`
    // emits `#err` and spends `m0` on `#err` while leaving `m1` untouched; both atom
    // propagation and untouched shrinking take 16 hops and converge without any cap.
    let n = 16usize;
    let ring_specs = [
        ParamSpec::new(map_f.clone()),
        ParamSpec::new(map_f.clone()),
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(bool_f.clone()),
    ];
    let mut b = ModuleBuilder::new();
    let mut fids = Vec::with_capacity(n);
    let mut regs = Vec::with_capacity(n);
    let mut ps_all = Vec::with_capacity(n);
    for i in 0..n {
        let (fid, rid, ps) = b.begin_function(
            interner.intern(&format!("ring_{i}")),
            &ring_specs,
            i == 0,
            sp,
        )?;
        fids.push(fid);
        regs.push(rid);
        ps_all.push(ps);
    }

    for i in 0..n {
        let ps = &ps_all[i];
        let b_rec = call_branch(&mut b, fids[(i + 1) % n], ps, &ret_f, sp)?;
        let b_ok = map_set_branch(&mut b, &[ps[0], ps[1]], ps[2], &map_f, sp)?;
        let mut branches = vec![b_rec, b_ok];
        if i == n - 1 {
            let (b_err, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, _) = b.emit_prim(
                b_err,
                PrimOp::MapSet,
                &[ps[0], ps[2], ps[2]],
                map_f.clone(),
                sp,
            )?;
            let (_, c_err) = b.emit_const(b_err, ConstVal::Atom(err_a), err_f.clone(), sp)?;
            b.set_region_results(b_err, &[c_err])?;
            branches.push(b_err);
        }
        let (_, g) = b.emit_gamma(
            regs[i],
            ps[2],
            &[],
            &branches,
            std::slice::from_ref(&ret_f),
            sp,
        )?;
        b.set_region_results(regs[i], &[g[0]])?;
    }

    // External caller invoking `ring_0` + zero-owned-param self-recursive function.
    let (ext_fid, ext_rid, ext_ps) =
        b.begin_function(interner.intern("ring_entry"), &ring_specs, true, sp)?;
    let (_, ext_call) = b.emit_apply(
        ext_rid,
        ApplyTarget::Direct(fids[0]),
        &ext_ps,
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(ext_rid, &[ext_call[0]])?;

    let int_err_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(err_a)),
    ]));
    let (prim_fid, prim_rid, prim_ps) = b.begin_function(
        interner.intern("self_rec_scalar"),
        &[ParamSpec::new(int_f), ParamSpec::new(bool_f)],
        false,
        sp,
    )?;
    let pb0 = atom_branch(&mut b, err_a, &err_f, sp)?;
    let pb1 = call_branch(&mut b, prim_fid, &prim_ps, &int_err_f, sp)?;
    let (_, pg) = b.emit_gamma(
        prim_rid,
        prim_ps[1],
        &[],
        &[pb0, pb1],
        std::slice::from_ref(&int_err_f),
        sp,
    )?;
    b.set_region_results(prim_rid, &[pg[0]])?;

    let module = b.finish();
    let plan = plan_module_rc(&module)?;
    verify_rc_balance(&module, &plan)?;

    for &fid in &fids {
        let s = plan.outcomes().func_summary(fid).ok_or("missing summary")?;
        assert!(!s.may_return_unknown_atom);
        assert_eq!(s.possible_atoms.len(), 1);
        assert!(s.possible_atoms.contains(&err_a));
        assert!(!s.is_param_untouched(0, err_a));
        assert!(s.is_param_untouched(1, err_a));
    }
    let ext_s = plan
        .outcomes()
        .func_summary(ext_fid)
        .ok_or("missing ext summary")?;
    assert!(!ext_s.may_return_unknown_atom);
    assert!(!ext_s.is_param_untouched(0, err_a));
    assert!(ext_s.is_param_untouched(1, err_a));
    let prim_s = plan
        .outcomes()
        .func_summary(prim_fid)
        .ok_or("missing scalar summary")?;
    assert!(prim_s.possible_atoms.contains(&err_a));
    assert!(prim_s.untouched_by_tag.is_empty());
    Ok(())
}

#[test]
fn self_recursive_else_default_and_lambda_regions_converge_soundly() -> TestRes {
    let mut interner = Interner::new();
    let tag_a = interner.intern("a");
    let tag_b = interner.intern("b");
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let map_t = map_type();
    let map_f = EdgeFact::typed(map_t.clone());
    let a_f = EdgeFact::typed(ZirType::Atom(Some(tag_a)));
    let b_f = EdgeFact::typed(ZirType::Atom(Some(tag_b)));
    let ret_f = EdgeFact::typed(ZirType::Union(vec![
        map_t.clone(),
        ZirType::Atom(Some(tag_a)),
        ZirType::Atom(Some(tag_b)),
    ]));
    let specs = [
        ParamSpec::new(map_f.clone()),
        ParamSpec::new(int_f),
        ParamSpec::new(bool_f),
    ];

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(interner.intern("self_else_def"), &specs, true, sp)?;
    let br_a = atom_branch(&mut b, tag_a, &a_f, sp)?;

    let (br_eh, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, rec_o) = b.emit_apply(
        eb,
        ApplyTarget::Direct(fid),
        &ps,
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(eb, &[rec_o[0]])?;
    let (ha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(a_f)])?;
    let (_, cb) = b.emit_const(ha, ConstVal::Atom(tag_b), b_f.clone(), sp)?;
    b.set_region_results(ha, &[cb])?;
    let (def_h, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(b_f)])?;
    let (_, empty_m) = b.emit_prim(def_h, PrimOp::MapMake, &[], map_f.clone(), sp)?;
    b.set_region_results(def_h, &[empty_m])?;
    let (_, eh) = b.emit_else_handle(
        br_eh,
        eb,
        &[ElseArm {
            atom: tag_a,
            handler: ha,
        }],
        Some(def_h),
        &[],
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(br_eh, &[eh[0]])?;
    let br_ok = map_set_branch(&mut b, &[ps[0]], ps[1], &map_f, sp)?;
    let (_, g) = b.emit_gamma(
        rid,
        ps[1],
        &[],
        &[br_a, br_eh, br_ok],
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(rid, &[g[0]])?;

    // Function containing a nested `Lambda` calling `fid` (exercises non-function regions).
    let (_, lam_fn_rid, _) = b.begin_function(interner.intern("with_lambda"), &specs, false, sp)?;
    let (l_body, l_ps) = b.create_region(RegionKind::Lambda, &specs)?;
    let (_, l_call) = b.emit_apply(
        l_body,
        ApplyTarget::Direct(fid),
        &l_ps,
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(l_body, &[l_call[0]])?;
    let fn_ty = ZirType::Function {
        params: vec![map_t, ZirType::Int, ZirType::Bool],
        results: vec![ret_f.ty],
    };
    let (_, lam_v) = b.emit_lambda(lam_fn_rid, l_body, 3, 1, &[], EdgeFact::typed(fn_ty), sp)?;
    b.set_region_results(lam_fn_rid, &[lam_v])?;

    let module = b.finish();
    let plan = plan_module_rc(&module)?;
    verify_rc_balance(&module, &plan)?;
    let s = plan.outcomes().func_summary(fid).ok_or("missing summary")?;
    assert!(!s.may_return_unknown_atom);
    assert!(s.possible_atoms.contains(&tag_a));
    assert!(s.possible_atoms.contains(&tag_b));
    assert!(s.is_param_untouched(0, tag_a));
    Ok(())
}

#[test]
fn zir_outcomes_deep_chain_scaling_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "zir_rc_outcomes_deep_acyclic_chain",
        128,
        3,
        |n| {
            let (m, chain_fids, h_fid, nf, oob) =
                build_deep_acyclic_chain(n, false).expect("build deep chain");
            (m, chain_fids[0], h_fid, nf, oob)
        },
        |(m, head_fid, h_fid, nf, oob)| {
            let plan = plan_module_rc(m).expect("plan_module_rc");
            verify_rc_balance(m, &plan).expect("verify_rc_balance");
            let head = plan
                .outcomes()
                .func_summary(*head_fid)
                .expect("head summary");
            assert!(!head.may_return_unknown_atom);
            assert!(head.is_param_untouched(0, *nf));
            let h = plan.outcomes().func_summary(*h_fid).expect("h summary");
            assert!(!h.may_return_unknown_atom);
            assert!(h.is_param_untouched(0, *oob));
            black_box(plan.restitute_count());
        },
    )?;
    assert_preferred(&rep);
    Ok(())
}
