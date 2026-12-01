//! Round-3 JIT + AOT end-to-end soundness regression tests for Round-2 findings:
//! - #1: `TryReuse` must never hijack a restitutable callee parameter (`rc == 1`
//!   1-tuple `(7,) -> #errA(99)` AND `post_ops` 2-tuple `(11, 22) -> #errA`).
//! - #2: `emit_extra_callee_tag_drops` must drop args when a callee returns a
//!   heap-allocated payload atom (`#errB(42)`, `ObjTag::Atom`, `tag::HEAP_PTR`).

use std::error::Error;

use zed_codegen::OptLevel;
use zed_codegen::abi_map::AtomTable;
use zed_codegen::jit::{JitConfig, JitModule};
use zed_codegen::obj_emit::{AotConfig, emit_module_object};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ZirType, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn jit_and_aot_round3_reuse_exclusion_and_payload_atom_extra_tag_drops() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let err_a = interner.intern("errA");
        let err_b = interner.intern("errB");
        let sp = Span::synthetic();

        let int_f = bounded(0, 1000);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let err_a_f = EdgeFact::typed(ZirType::Atom(Some(err_a)));
        let pay_atom_f = EdgeFact::typed(ZirType::Atom(None));
        let tup1_t = ZirType::Tuple(vec![ZirType::Int]);
        let tup1_f = EdgeFact::typed(tup1_t.clone());
        let tup1_a_f = EdgeFact::typed(ZirType::Union(vec![tup1_t, ZirType::Atom(None)]));
        let tup2_t = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
        let tup2_f = EdgeFact::typed(tup2_t.clone());
        let tup2_a_f = EdgeFact::typed(ZirType::Union(vec![tup2_t, ZirType::Atom(Some(err_a))]));
        let arr_t = ZirType::Array(Box::new(ZirType::Int));
        let arr_f = EdgeFact::typed(arr_t.clone());
        let arr_ab_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(None)]));

        let mut b = ModuleBuilder::new();

        // --- #1a (`entry_ops` Drop): 1-tuple `(7,)` (`WordSeq(1)`) vs `AtomWrap(#errA, [99])` (`WordSeq(1)`)! ---
        let (fid_t1, r_t1, p_t1) = b.begin_function(
            interner.intern("f_tup1_no_reuse"),
            &[
                ParamSpec::new(tup1_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            false,
            sp,
        )?;
        let (bt1_0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, k99) = b.emit_const(bt1_0, ConstVal::Int(Int::from(99)), bounded(99, 99), sp)?;
        let (_, w_err99) = b.emit_prim(
            bt1_0,
            PrimOp::AtomWrap(err_a),
            &[k99],
            pay_atom_f.clone(),
            sp,
        )?;
        b.set_region_results(bt1_0, &[w_err99])?;
        let (bt1_1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(bt1_1, &[p_t1[0]])?;
        let (_, gt1) = b.emit_gamma(
            r_t1,
            p_t1[1],
            &[],
            &[bt1_0, bt1_1],
            std::slice::from_ref(&tup1_a_f),
            sp,
        )?;
        b.set_region_results(r_t1, &[gt1[0]])?;

        // Caller allocates `(val,)` locally so it enters `f_tup1_no_reuse` at TRUE `rc == 1`!
        let (fid_c1, r_c1, p_c1) = b.begin_function(
            interner.intern("caller_tup1_rc1"),
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            true,
            sp,
        )?;
        b.set_entry(fid_c1);
        let (_, t1_rc1) = b.emit_prim(r_c1, PrimOp::TupleMake, &[p_c1[0]], tup1_f.clone(), sp)?;
        let (eb_c1, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, call1) = b.emit_apply(
            eb_c1,
            ApplyTarget::Direct(fid_t1),
            &[t1_rc1, p_c1[1]],
            std::slice::from_ref(&tup1_a_f),
            sp,
        )?;
        b.set_region_results(eb_c1, &[call1[0]])?;
        let (ha_c1, _) =
            b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_a_f.clone())])?;
        b.set_region_results(ha_c1, &[t1_rc1])?;
        let (_, eh_c1) = b.emit_else_handle(
            r_c1,
            eb_c1,
            &[ElseArm {
                atom: err_a,
                handler: ha_c1,
            }],
            None,
            &[],
            std::slice::from_ref(&tup1_f),
            sp,
        )?;
        b.set_region_results(r_c1, &[eh_c1[0]])?;

        // --- #1b (`post_ops` Drop): 2-tuple `(11, 22)` at TRUE `rc == 1` vs `TupleMake(99, 100)` + `#errA`! ---
        let (fid_t2, r_t2, p_t2) = b.begin_function(
            interner.intern("f_tup2_post_no_reuse"),
            &[
                ParamSpec::new(tup2_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            false,
            sp,
        )?;
        let (bt2_0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, _g0) = b.emit_prim(bt2_0, PrimOp::TupleGet(0), &[p_t2[0]], int_f.clone(), sp)?;
        let (_, k99_2) = b.emit_const(bt2_0, ConstVal::Int(Int::from(99)), bounded(99, 99), sp)?;
        let (_, k100_2) =
            b.emit_const(bt2_0, ConstVal::Int(Int::from(100)), bounded(100, 100), sp)?;
        let (_, _tm2) = b.emit_prim(
            bt2_0,
            PrimOp::TupleMake,
            &[k99_2, k100_2],
            tup2_f.clone(),
            sp,
        )?;
        let (_, ca2) = b.emit_const(bt2_0, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
        b.set_region_results(bt2_0, &[ca2])?;
        let (bt2_1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(bt2_1, &[p_t2[0]])?;
        let (_, gt2) = b.emit_gamma(
            r_t2,
            p_t2[1],
            &[],
            &[bt2_0, bt2_1],
            std::slice::from_ref(&tup2_a_f),
            sp,
        )?;
        b.set_region_results(r_t2, &[gt2[0]])?;

        let (fid_c2, r_c2, p_c2) = b.begin_function(
            interner.intern("caller_tup2_rc1"),
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            false,
            sp,
        )?;
        let (_, t2_rc1) = b.emit_prim(
            r_c2,
            PrimOp::TupleMake,
            &[p_c2[0], p_c2[1]],
            tup2_f.clone(),
            sp,
        )?;
        let (eb_c2, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, call2) = b.emit_apply(
            eb_c2,
            ApplyTarget::Direct(fid_t2),
            &[t2_rc1, p_c2[2]],
            std::slice::from_ref(&tup2_a_f),
            sp,
        )?;
        b.set_region_results(eb_c2, &[call2[0]])?;
        let (ha_c2, _) =
            b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_a_f.clone())])?;
        b.set_region_results(ha_c2, &[t2_rc1])?;
        let (_, eh_c2) = b.emit_else_handle(
            r_c2,
            eb_c2,
            &[ElseArm {
                atom: err_a,
                handler: ha_c2,
            }],
            None,
            &[],
            std::slice::from_ref(&tup2_f),
            sp,
        )?;
        b.set_region_results(r_c2, &[eh_c2[0]])?;

        // --- #2: `emit_extra_callee_tag_drops` on heap payload atom `#errB(42)` (`ObjTag::Atom`)! ---
        let (fid_gp, r_gp, p_gp) = b.begin_function(
            interner.intern("g_payload_two_err"),
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
            false,
            sp,
        )?;
        let (bgp0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c_gpa) = b.emit_const(bgp0, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
        b.set_region_results(bgp0, &[c_gpa])?;
        let (bgp1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, k42_gp) = b.emit_const(bgp1, ConstVal::Int(Int::from(42)), bounded(42, 42), sp)?;
        let (_, w_gpb) = b.emit_prim(
            bgp1,
            PrimOp::AtomWrap(err_b),
            &[k42_gp],
            pay_atom_f.clone(),
            sp,
        )?;
        b.set_region_results(bgp1, &[w_gpb])?;
        let (bgp2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, p_gp2) = b.emit_prim(
            bgp2,
            PrimOp::ArrayPush,
            &[p_gp[0], p_gp[1]],
            arr_f.clone(),
            sp,
        )?;
        b.set_region_results(bgp2, &[p_gp2])?;
        let (_, ggp) = b.emit_gamma(
            r_gp,
            p_gp[1],
            &[],
            &[bgp0, bgp1, bgp2],
            std::slice::from_ref(&arr_ab_f),
            sp,
        )?;
        b.set_region_results(r_gp, &[ggp[0]])?;

        let (fid_fp, r_fp, p_fp) = b.begin_function(
            interner.intern("f_payload_partial"),
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            false,
            sp,
        )?;
        let (bfp0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, _sp_fp) = b.emit_prim(
            bfp0,
            PrimOp::ArrayPush,
            &[p_fp[0], p_fp[1]],
            arr_f.clone(),
            sp,
        )?;
        let (_, k9_fp) = b.emit_const(bfp0, ConstVal::Int(Int::from(9)), bounded(9, 9), sp)?;
        let (_, w_fpb) = b.emit_prim(bfp0, PrimOp::AtomWrap(err_b), &[k9_fp], pay_atom_f, sp)?;
        b.set_region_results(bfp0, &[w_fpb])?;
        let (bfp1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, call_gp) = b.emit_apply(
            bfp1,
            ApplyTarget::Direct(fid_gp),
            &[p_fp[0], p_fp[1]],
            std::slice::from_ref(&arr_ab_f),
            sp,
        )?;
        b.set_region_results(bfp1, &[call_gp[0]])?;
        let (_, gfp) = b.emit_gamma(
            r_fp,
            p_fp[2],
            &[],
            &[bfp0, bfp1],
            std::slice::from_ref(&arr_ab_f),
            sp,
        )?;
        b.set_region_results(r_fp, &[gfp[0]])?;

        let (fid_c_pay, r_cpay, p_cpay) = b.begin_function(
            interner.intern("caller_payload_extra_drop"),
            &[
                ParamSpec::new(arr_f),
                ParamSpec::new(int_f),
                ParamSpec::new(bool_f),
            ],
            false,
            sp,
        )?;
        let (eb_pay, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, call_pay) = b.emit_apply(
            eb_pay,
            ApplyTarget::Direct(fid_fp),
            &[p_cpay[0], p_cpay[1], p_cpay[2]],
            std::slice::from_ref(&arr_ab_f),
            sp,
        )?;
        b.set_region_results(eb_pay, &[call_pay[0]])?;
        let (ha_pay, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_a_f)])?;
        b.set_region_results(ha_pay, &[p_cpay[0]])?;
        let (_, eh_pay) = b.emit_else_handle(
            r_cpay,
            eb_pay,
            &[ElseArm {
                atom: err_a,
                handler: ha_pay,
            }],
            None,
            &[],
            std::slice::from_ref(&arr_ab_f),
            sp,
        )?;
        b.set_region_results(r_cpay, &[eh_pay[0]])?;

        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        verify_rc_balance(&m, &rc)?;
        assert!(
            rc.outcomes()
                .func_summary(fid_t1)
                .is_some_and(|s| s.is_param_untouched(0, err_a))
        );
        assert!(
            rc.outcomes()
                .func_summary(fid_t2)
                .is_some_and(|s| s.is_param_untouched(0, err_a))
        );
        assert!(
            !rc.callee_restitute().extra_callee_tag_drops.is_empty(),
            "f_payload_partial must schedule extra_callee_tag_drops for payload #errB"
        );

        let obj = emit_module_object(
            &m,
            &rc,
            None,
            Some(&interner),
            &AotConfig {
                opt_level: OptLevel::Speed,
                atoms,
                enable_proof_opts: true,
                ..AotConfig::default()
            },
        )?;
        assert!(!obj.bytes.is_empty());

        let jit = JitModule::compile(
            &m,
            &rc,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms,
                enable_proof_opts: true,
            },
        )?;
        let mut rt = RtContext::default();

        // Execute #1a: locally-allocated `(7,)` at TRUE `rc == 1` restituted intact (NOT overwritten into `#errA(99)`!)
        let o1_err = jit.call_func(fid_c1, &mut rt, &[Word::int(7), Word::bool(false)])?;
        assert_eq!(rt.heap.tuple_items(o1_err)?, &[Word::int(7)]);
        rt.heap.dec_rc(o1_err)?;
        let o1_ok = jit.call_func(fid_c1, &mut rt, &[Word::int(7), Word::bool(true)])?;
        assert_eq!(rt.heap.tuple_items(o1_ok)?, &[Word::int(7)]);
        rt.heap.dec_rc(o1_ok)?;
        assert_eq!(rt.heap.live_objects(), 0);

        // Execute #1b: locally-allocated `(11, 22)` at TRUE `rc == 1` (`post_ops` drop) restituted intact!
        let o2_err = jit.call_func(
            fid_c2,
            &mut rt,
            &[Word::int(11), Word::int(22), Word::bool(false)],
        )?;
        assert_eq!(
            rt.heap.tuple_items(o2_err)?,
            &[Word::int(11), Word::int(22)]
        );
        rt.heap.dec_rc(o2_err)?;
        let o2_ok = jit.call_func(
            fid_c2,
            &mut rt,
            &[Word::int(11), Word::int(22), Word::bool(true)],
        )?;
        assert_eq!(rt.heap.tuple_items(o2_ok)?, &[Word::int(11), Word::int(22)]);
        rt.heap.dec_rc(o2_ok)?;
        assert_eq!(rt.heap.live_objects(), 0);

        // Execute #2: heap payload atom `#errB(42)` from `zed_fn_g_payload_two_err_rest`
        // MUST hit `user_atom_id` in `emit_extra_callee_tag_drops` -> ZERO LEAK!
        let a_pay = rt.heap.alloc_pvec(&[Word::int(31), Word::int(32)])?;
        let r_b = jit.call_func(fid_c_pay, &mut rt, &[a_pay, Word::int(1), Word::bool(true)])?;
        assert_eq!(rt.heap.atom_payload_parts(r_b)?, (err_b.0, Word::int(42)));
        rt.heap.dec_rc(r_b)?;
        let r_a = jit.call_func(fid_c_pay, &mut rt, &[a_pay, Word::int(0), Word::bool(true)])?;
        assert_eq!(rt.heap.pvec_len(r_a)?, 2);
        assert_eq!(rt.heap.pvec_get(r_a, 1)?, Word::int(32));
        rt.heap.dec_rc(r_a)?;
        let r_ok = jit.call_func(fid_c_pay, &mut rt, &[a_pay, Word::int(2), Word::bool(true)])?;
        assert_eq!(rt.heap.pvec_len(r_ok)?, 3);
        rt.heap.dec_rc(r_ok)?;
        rt.heap.dec_rc(a_pay)?;
        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    }
}
