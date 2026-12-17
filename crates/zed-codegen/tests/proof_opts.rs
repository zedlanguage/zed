//! Proof-driven optimization verification (`proof-opts`) and Perceus
//! `TryReuse` in-place heap reuse tests (`R1-08a`).

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_int(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn compile_both(
    module: &zed_zir::ZirModule,
    atoms: AtomTable,
) -> Result<(JitModule, JitModule), Box<dyn Error>> {
    let rc = plan_module_rc(module)?;
    let on = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let off = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            atoms,
        },
    )?;
    Ok((on, off))
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn proof_opts_fire_for_unboxing_traps_folding_dce_lvn_and_branch_elim() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();

        let p_specs = [
            ParamSpec::new(bounded_int(10, 100)),
            ParamSpec::new(bounded_int(2, 5)),
            ParamSpec::new(bounded_int(0, 1)),
            ParamSpec::new(EdgeFact::typed(ZirType::F64)),
            ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
        ];
        let fname = interner.intern("opt_demo");
        let (fid, rid, params) = b.begin_function(fname, &p_specs, true, sp)?;
        b.set_entry(fid);
        let [x, d, idx, f, flag] = [params[0], params[1], params[2], params[3], params[4]];

        // 1. Pure DCE: unused pure constant & op
        let (_, dead_c) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(999)),
            bounded_int(999, 999),
            sp,
        )?;
        let _ = b.emit_prim(rid, PrimOp::Neg, &[dead_c], bounded_int(-999, -999), sp)?;

        // 2. Constant folding: (3 + 4) * 2 = 14, !false = true
        let (_, c3) = b.emit_const(rid, ConstVal::Int(Int::from(3)), bounded_int(3, 3), sp)?;
        let (_, c4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), bounded_int(4, 4), sp)?;
        let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), bounded_int(2, 2), sp)?;
        let (_, c7) = b.emit_prim(rid, PrimOp::Add, &[c3, c4], bounded_int(7, 7), sp)?;
        let (_, c14) = b.emit_prim(rid, PrimOp::Mul, &[c7, c2], bounded_int(14, 14), sp)?;
        let (_, cf) = b.emit_const(
            rid,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, ctrue) =
            b.emit_prim(rid, PrimOp::Not, &[cf], EdgeFact::typed(ZirType::Bool), sp)?;

        // 3. LVN/CSE: compute x + d twice in the same region
        let (_, sum1) = b.emit_prim(rid, PrimOp::Add, &[x, d], bounded_int(12, 105), sp)?;
        let (_, sum2) = b.emit_prim(rid, PrimOp::Add, &[x, d], bounded_int(12, 105), sp)?;
        let (_, doubled) =
            b.emit_prim(rid, PrimOp::Add, &[sum1, sum2], bounded_int(24, 210), sp)?;

        // 4. Div/Mod trap elision: d in [2..=5] proves non-zero & positive
        let (_, q) = b.emit_prim(rid, PrimOp::Div, &[doubled, d], bounded_int(0, 210), sp)?;
        let (_, r) = b.emit_prim(rid, PrimOp::Mod, &[x, d], bounded_int(0, 4), sp)?;
        let (_, neg_r) = b.emit_prim(rid, PrimOp::Neg, &[r], bounded_int(-4, 0), sp)?;
        let (_, abs_r) = b.emit_prim(rid, PrimOp::Abs, &[neg_r], bounded_int(0, 4), sp)?;

        // 5. Bounds check elision: 2-element array indexed by idx in [0..=1]
        let (_, arr) = b.emit_prim(
            rid,
            PrimOp::ArrayMake,
            &[c14, q],
            EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
            sp,
        )?;
        let (_, picked) =
            b.emit_prim(rid, PrimOp::ArrayGet, &[arr, idx], bounded_int(0, 210), sp)?;

        // 6. Dead-branch elimination on Gamma with constant predicate `ctrue`
        let (br_dead, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, bad) = b.emit_const(
            br_dead,
            ConstVal::Int(Int::from(-1)),
            bounded_int(-1, -1),
            sp,
        )?;
        b.set_region_results(br_dead, &[bad])?;

        let (br_live, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, live_sum) = b.emit_prim(
            br_live,
            PrimOp::Add,
            &[picked, abs_r],
            bounded_int(0, 220),
            sp,
        )?;
        b.set_region_results(br_live, &[live_sum])?;

        let (_, gamma_out) = b.emit_gamma(
            rid,
            ctrue,
            &[],
            &[br_dead, br_live],
            &[bounded_int(-1, 220)],
            sp,
        )?;

        // Also exercise unboxed f64 & bool fast paths
        let (_, f2) = b.emit_prim(rid, PrimOp::Add, &[f, f], EdgeFact::typed(ZirType::F64), sp)?;
        let (_, fneg) = b.emit_prim(rid, PrimOp::Neg, &[f2], EdgeFact::typed(ZirType::F64), sp)?;
        let (_, fabs) =
            b.emit_prim(rid, PrimOp::Abs, &[fneg], EdgeFact::typed(ZirType::F64), sp)?;
        let (_, fcmp) = b.emit_prim(
            rid,
            PrimOp::Gt,
            &[fabs, f],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, band) = b.emit_prim(
            rid,
            PrimOp::And,
            &[flag, fcmp],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_int) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[gamma_out[0], band],
            EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Bool])),
            sp,
        )?;
        b.set_region_results(rid, &[b_int])?;

        let module = b.finish();
        let (jit_on, jit_off) = compile_both(&module, atoms)?;
        let stats = jit_on.opt_stats();
        assert!(
            stats.unboxed_scalars >= 10,
            "expected unboxed scalars: {stats:?}"
        );
        assert!(
            stats.elided_div_zero_checks >= 2,
            "expected div/mod elision: {stats:?}"
        );
        assert!(
            stats.elided_overflow_checks >= 5,
            "expected overflow elision: {stats:?}"
        );
        assert!(
            stats.elided_bounds_checks >= 1,
            "expected bounds elision: {stats:?}"
        );
        assert!(stats.const_folded >= 3, "expected const folding: {stats:?}");
        assert!(
            stats.eliminated_branches >= 1,
            "expected branch elim: {stats:?}"
        );
        assert!(stats.dce_eliminated >= 2, "expected DCE: {stats:?}");
        assert!(stats.lvn_eliminated >= 1, "expected LVN/CSE: {stats:?}");
        assert_eq!(jit_off.opt_stats(), Default::default());

        let args = [
            Word::int(25),
            Word::int(4),
            Word::int(1),
            Word::f64(3.5),
            Word::bool(true),
        ];
        let mut rt_on = RtContext::default();
        let mut rt_off = RtContext::default();
        let r_on = jit_on.call_func(fid, &mut rt_on, &args)?;
        let r_off = jit_off.call_func(fid, &mut rt_off, &args)?;
        assert_eq!(rt_on.heap.tuple_get(r_on, 0)?, Word::int(15));
        assert_eq!(rt_on.heap.tuple_get(r_on, 1)?, Word::bool(true));
        assert_eq!(rt_off.heap.tuple_get(r_off, 0)?, Word::int(15));
        assert_eq!(rt_off.heap.tuple_get(r_off, 1)?, Word::bool(true));
        rt_on.heap.dec_rc(r_on)?;
        rt_off.heap.dec_rc(r_off)?;
        assert_eq!(rt_on.heap.live_objects(), 0);
        assert_eq!(rt_off.heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn perceus_try_reuse_reuses_tuple_array_and_atom_payload_in_place() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let tag_sym = interner.intern("box");
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();

        let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
        let (fid_tup, rid_tup, p_tup) = b.begin_function(
            interner.intern("reuse_tup"),
            &[ParamSpec::new(EdgeFact::typed(tup_ty.clone()))],
            true,
            sp,
        )?;
        let (_, a) = b.emit_prim(
            rid_tup,
            PrimOp::TupleGet(0),
            &[p_tup[0]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, one) = b.emit_const(rid_tup, ConstVal::Int(Int::from(1)), bounded_int(1, 1), sp)?;
        let (_, a1) = b.emit_prim(
            rid_tup,
            PrimOp::Add,
            &[a, one],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, new_tup) = b.emit_prim(
            rid_tup,
            PrimOp::TupleMake,
            &[a1, one],
            EdgeFact::typed(tup_ty),
            sp,
        )?;
        b.set_region_results(rid_tup, &[new_tup])?;

        let arr_ty = ZirType::Array(Box::new(ZirType::Int));
        let (fid_arr, rid_arr, _) =
            b.begin_function(interner.intern("reuse_arr"), &[], true, sp)?;
        let (_, v10) = b.emit_const(
            rid_arr,
            ConstVal::Int(Int::from(10)),
            bounded_int(10, 10),
            sp,
        )?;
        let (_, v20) = b.emit_const(
            rid_arr,
            ConstVal::Int(Int::from(20)),
            bounded_int(20, 20),
            sp,
        )?;
        let (_, arr1) = b.emit_prim(
            rid_arr,
            PrimOp::ArrayMake,
            &[v10, v20],
            EdgeFact::typed(arr_ty.clone()),
            sp,
        )?;
        let (_, zero) =
            b.emit_const(rid_arr, ConstVal::Int(Int::from(0)), bounded_int(0, 0), sp)?;
        let (_, e0) = b.emit_prim(
            rid_arr,
            PrimOp::ArrayGet,
            &[arr1, zero],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, arr2) = b.emit_prim(
            rid_arr,
            PrimOp::ArrayMake,
            &[e0, v10],
            EdgeFact::typed(arr_ty),
            sp,
        )?;
        b.set_region_results(rid_arr, &[arr2])?;

        let atom_ty = ZirType::Atom(None);
        let (fid_atom, rid_atom, _) =
            b.begin_function(interner.intern("reuse_atom"), &[], true, sp)?;
        let (_, c5) = b.emit_const(rid_atom, ConstVal::Int(Int::from(5)), bounded_int(5, 5), sp)?;
        let (_, c1) = b.emit_const(rid_atom, ConstVal::Int(Int::from(1)), bounded_int(1, 1), sp)?;
        let (_, w1) = b.emit_prim(
            rid_atom,
            PrimOp::AtomWrap(tag_sym),
            &[c5],
            EdgeFact::typed(atom_ty.clone()),
            sp,
        )?;
        let (_, p1) = b.emit_prim(
            rid_atom,
            PrimOp::AtomPayload,
            &[w1],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, p2) = b.emit_prim(
            rid_atom,
            PrimOp::Add,
            &[p1, c1],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, w2) = b.emit_prim(
            rid_atom,
            PrimOp::AtomWrap(tag_sym),
            &[p2],
            EdgeFact::typed(atom_ty),
            sp,
        )?;
        b.set_region_results(rid_atom, &[w2])?;

        let module = b.finish();
        let (jit_on, jit_off) = compile_both(&module, atoms)?;
        assert!(
            jit_on.opt_stats().reuse_sites >= 2,
            "expected TryReuse sites: {:?}",
            jit_on.opt_stats()
        );

        let mut rt = RtContext::default();
        let t_in = rt.heap.alloc_tuple(&[Word::int(41), Word::int(0)])?;
        let t_out = jit_on.call_func(fid_tup, &mut rt, &[t_in])?;
        assert_eq!(rt.heap.tuple_get(t_out, 0)?, Word::int(42));
        rt.heap.dec_rc(t_in)?;
        rt.heap.dec_rc(t_out)?;

        let allocs_before = rt.heap.stats().total_allocs;
        let a_out = jit_on.call_func(fid_arr, &mut rt, &[])?;
        assert_eq!(rt.heap.pvec_get(a_out, 0)?, Word::int(10));
        assert_eq!(rt.heap.pvec_get(a_out, 1)?, Word::int(10));
        rt.heap.dec_rc(a_out)?;
        let atom_out = jit_on.call_func(fid_atom, &mut rt, &[])?;
        assert_eq!(
            rt.heap.atom_payload_parts(atom_out)?,
            (tag_sym.0, Word::int(6))
        );
        rt.heap.dec_rc(atom_out)?;
        let allocs_on = rt.heap.stats().total_allocs - allocs_before;
        assert!(rt.heap.stats().total_reuses >= 1, "{:?}", rt.heap.stats());
        assert_eq!(rt.heap.live_objects(), 0);

        let mut rt_off = RtContext::default();
        let a_off = jit_off.call_func(fid_arr, &mut rt_off, &[])?;
        let atom_off = jit_off.call_func(fid_atom, &mut rt_off, &[])?;
        assert_eq!(rt_off.heap.pvec_get(a_off, 0)?, Word::int(10));
        assert_eq!(
            rt_off.heap.atom_payload_parts(atom_off)?,
            (tag_sym.0, Word::int(6))
        );
        rt_off.heap.dec_rc(a_off)?;
        rt_off.heap.dec_rc(atom_off)?;
        assert_eq!(rt_off.heap.live_objects(), 0);
        assert!(allocs_on + 2 <= rt_off.heap.stats().total_allocs);
        Ok(())
    }
}

#[test]
fn proof_taint_covers_else_default_arm_native_intrinsic_and_record_make() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let err_sym = interner.intern("fail_tag");
    let field_sym = interner.intern("f");
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = bounded_int(0, 100);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let rec_f = EdgeFact::typed(ZirType::Record(vec![(field_sym, ZirType::Unknown)]));

    let (fid_intr, rid_intr, p_intr) = b.begin_function(
        interner.intern("intr_pop"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_region_results(rid_intr, &[p_intr[0]])?;

    let (_, rid_main, p_main) = b.begin_function(
        interner.intern("taint_edges"),
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, atom_c) = b.emit_const(rid_main, ConstVal::Atom(err_sym), unk_f.clone(), sp)?;
    let (_, wrapped) = b.emit_prim(
        rid_main,
        PrimOp::AtomWrap(err_sym),
        &[p_main[0]],
        unk_f.clone(),
        sp,
    )?;
    let (_, key_c) = b.emit_const(rid_main, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, _rec_odd) = b.emit_prim(
        rid_main,
        PrimOp::RecordMake,
        &[key_c, wrapped],
        rec_f.clone(),
        sp,
    )?;
    let (_, _rec_even) = b.emit_prim(rid_main, PrimOp::RecordMake, &[atom_c, key_c], rec_f, sp)?;
    let (ebody, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(unk_f.clone())])?;
    b.set_region_results(ebody, &[ep[0]])?;
    let (edef, edp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(unk_f.clone())],
    )?;
    b.set_region_results(edef, &[edp[1]])?;
    let (_, eh_out) = b.emit_else_handle(
        rid_main,
        ebody,
        &[],
        Some(edef),
        &[atom_c],
        std::slice::from_ref(&unk_f),
        sp,
    )?;
    let (gb0, gp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk_f.clone())])?;
    b.set_region_results(gb0, &[gp0[0]])?;
    let (gb1, gp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(unk_f.clone())])?;
    b.set_region_results(gb1, &[gp1[0]])?;
    let (_, g_out) = b.emit_gamma(
        rid_main,
        eh_out[0],
        &[eh_out[0]],
        &[gb0, gb1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, _eq_t) = b.emit_prim(
        rid_main,
        PrimOp::Eq,
        &[eh_out[0], eh_out[0]],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, add_t) = b.emit_prim(rid_main, PrimOp::Add, &[g_out[0], key_c], int_f.clone(), sp)?;
    let (_, call_out) = b.emit_apply(
        rid_main,
        zed_zir::ApplyTarget::Direct(fid_intr),
        &[add_t],
        &[int_f],
        sp,
    )?;
    b.set_region_results(rid_main, &[call_out[0]])?;

    let mut module = b.finish();
    module
        .cpu_tiers
        .push(zed_zir::CpuTierSpec::baseline(zed_zir::TargetArch::host()));
    module.intrinsics.push(zed_zir::IntrinsicTag {
        func: fid_intr,
        id: zed_zir::IntrinsicId::BitBswap,
    });
    let _ = compile_both(&module, atoms)?;
    Ok(())
}
