//! Round-2 JIT + AOT end-to-end memory-safety & value-correctness regression tests
//! for all blocking soundness findings (#1, #2, #3a, #3b, #4):
//! asserts exact values AND `rt.heap.live_objects() == 0` on every path.

use std::error::Error;

use zed_codegen::OptLevel;
use zed_codegen::abi_map::AtomTable;
use zed_codegen::jit::{JitConfig, JitModule};
use zed_codegen::obj_emit::{AotConfig, emit_module_object};
use zed_intern::{Interner, SymId};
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
fn jit_and_aot_round2_soundness_regressions_zero_uaf_zero_corruption_zero_leaks() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let err_a = interner.intern("errA");
        let err_b = interner.intern("errB");
        let err_other = interner.intern("other");
        let ovf_sym = SymId(atoms.stack_overflow);
        let f_xs = interner.intern("xs");
        let f_ys = interner.intern("ys");
        let sp = Span::synthetic();

        let int_f = bounded(0, 1000);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let arr_t = ZirType::Array(Box::new(ZirType::Int));
        let arr_f = EdgeFact::typed(arr_t.clone());
        let rec_t = ZirType::Record(vec![(f_xs, arr_t.clone()), (f_ys, arr_t.clone())]);
        let rec_f = EdgeFact::typed(rec_t.clone());
        let err_a_f = EdgeFact::typed(ZirType::Atom(Some(err_a)));
        let err_b_f = EdgeFact::typed(ZirType::Atom(Some(err_b)));
        let ovf_f = EdgeFact::typed(ZirType::Atom(Some(ovf_sym)));
        let arr_a_f = EdgeFact::typed(ZirType::Union(vec![
            arr_t.clone(),
            ZirType::Atom(Some(err_a)),
        ]));
        let arr_b_f = EdgeFact::typed(ZirType::Union(vec![
            arr_t.clone(),
            ZirType::Atom(Some(err_b)),
        ]));
        let arr_ab_f = EdgeFact::typed(ZirType::Union(vec![
            arr_t.clone(),
            ZirType::Atom(Some(err_a)),
            ZirType::Atom(Some(err_b)),
        ]));
        let int_a_f = EdgeFact::typed(ZirType::Union(vec![
            ZirType::Int,
            ZirType::Atom(Some(err_a)),
        ]));
        let rec_a_f = EdgeFact::typed(ZirType::Union(vec![rec_t, ZirType::Atom(Some(err_a))]));
        let arr_ovf_f = EdgeFact::typed(ZirType::Union(vec![
            arr_t.clone(),
            ZirType::Atom(Some(ovf_sym)),
        ]));

        let mut b = ModuleBuilder::new();

        // --- #1: `spend_returning_errA(xs) else #errA -> #errB`, called in `caller_1(xs) else #errB -> xs` ---
        let (fid_spend, r_sp, p_sp) = b.begin_function(
            interner.intern("spend_a"),
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
            false,
            sp,
        )?;
        let (_, _p1) = b.emit_prim(
            r_sp,
            PrimOp::ArrayPush,
            &[p_sp[0], p_sp[1]],
            arr_f.clone(),
            sp,
        )?;
        let (_, ca1) = b.emit_const(r_sp, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
        b.set_region_results(r_sp, &[ca1])?;

        let (fid_retag, r_rt, p_rt) = b.begin_function(
            interner.intern("retag_spent"),
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
            false,
            sp,
        )?;
        let (eb_rt, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, c_rt) = b.emit_apply(
            eb_rt,
            ApplyTarget::Direct(fid_spend),
            &[p_rt[0], p_rt[1]],
            std::slice::from_ref(&arr_a_f),
            sp,
        )?;
        b.set_region_results(eb_rt, &[c_rt[0]])?;
        let (ha_rt, _) =
            b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_a_f.clone())])?;
        let (_, cb_rt) = b.emit_const(ha_rt, ConstVal::Atom(err_b), err_b_f.clone(), sp)?;
        b.set_region_results(ha_rt, &[cb_rt])?;
        let (_, eh_rt) = b.emit_else_handle(
            r_rt,
            eb_rt,
            &[ElseArm {
                atom: err_a,
                handler: ha_rt,
            }],
            None,
            &[],
            std::slice::from_ref(&arr_b_f),
            sp,
        )?;
        b.set_region_results(r_rt, &[eh_rt[0]])?;

        let (fid_c1, r_c1, p_c1) = b.begin_function(
            interner.intern("caller_reg1"),
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid_c1);
        let (eb_c1, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, c_c1) = b.emit_apply(
            eb_c1,
            ApplyTarget::Direct(fid_retag),
            &[p_c1[0], p_c1[1]],
            std::slice::from_ref(&arr_b_f),
            sp,
        )?;
        b.set_region_results(eb_c1, &[c_c1[0]])?;
        let (ha_c1, _) =
            b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_b_f.clone())])?;
        b.set_region_results(ha_c1, &[p_c1[0]])?;
        let (_, eh_c1) = b.emit_else_handle(
            r_c1,
            eb_c1,
            &[ElseArm {
                atom: err_b,
                handler: ha_c1,
            }],
            None,
            &[],
            std::slice::from_ref(&arr_f),
            sp,
        )?;
        b.set_region_results(r_c1, &[eh_c1[0]])?;

        // --- #2: restitutable record callee must NOT dismantle `state` in `#errA` branch ---
        let (fid_rec2, r_r2, p_r2) = b.begin_function(
            interner.intern("rec_rest_callee"),
            &[
                ParamSpec::new(rec_f.clone()),
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            false,
            sp,
        )?;
        let (br2_0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, gx2) = b.emit_prim(
            br2_0,
            PrimOp::RecordGet(f_xs),
            &[p_r2[0]],
            arr_f.clone(),
            sp,
        )?;
        let (_, _ap2) =
            b.emit_prim(br2_0, PrimOp::ArrayPush, &[gx2, p_r2[2]], arr_f.clone(), sp)?;
        let (_, c2a) = b.emit_const(br2_0, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
        b.set_region_results(br2_0, &[c2a])?;
        let (br2_1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, rw2) = b.emit_prim(
            br2_1,
            PrimOp::RecordWith(f_xs),
            &[p_r2[0], p_r2[1]],
            rec_f.clone(),
            sp,
        )?;
        b.set_region_results(br2_1, &[rw2])?;
        let (_, g2) = b.emit_gamma(
            r_r2,
            p_r2[3],
            &[],
            &[br2_0, br2_1],
            std::slice::from_ref(&rec_a_f),
            sp,
        )?;
        b.set_region_results(r_r2, &[g2[0]])?;

        let (fid_c2, r_c2, p_c2) = b.begin_function(
            interner.intern("caller_reg2"),
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            false,
            sp,
        )?;
        let (_, k_xs) = b.emit_const(
            r_c2,
            ConstVal::Atom(f_xs),
            EdgeFact::typed(ZirType::Atom(Some(f_xs))),
            sp,
        )?;
        let (_, k_ys) = b.emit_const(
            r_c2,
            ConstVal::Atom(f_ys),
            EdgeFact::typed(ZirType::Atom(Some(f_ys))),
            sp,
        )?;
        let (_, st2) = b.emit_prim(
            r_c2,
            PrimOp::RecordMake,
            &[k_xs, p_c2[0], k_ys, p_c2[1]],
            rec_f.clone(),
            sp,
        )?;
        let (eb_c2, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, call2) = b.emit_apply(
            eb_c2,
            ApplyTarget::Direct(fid_rec2),
            &[st2, p_c2[1], p_c2[2], p_c2[3]],
            std::slice::from_ref(&rec_a_f),
            sp,
        )?;
        b.set_region_results(eb_c2, &[call2[0]])?;
        let (ha_c2, _) =
            b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_a_f.clone())])?;
        b.set_region_results(ha_c2, &[st2])?;
        let (_, eh_c2) = b.emit_else_handle(
            r_c2,
            eb_c2,
            &[ElseArm {
                atom: err_a,
                handler: ha_c2,
            }],
            None,
            &[],
            std::slice::from_ref(&rec_f),
            sp,
        )?;
        let (_, xs_out2) = b.emit_prim(
            r_c2,
            PrimOp::RecordGet(f_xs),
            &[eh_c2[0]],
            arr_f.clone(),
            sp,
        )?;
        b.set_region_results(r_c2, &[xs_out2])?;

        // --- #3a: `f3a(xs, flag)` unused `xs` on success path of ElseHandle (`default_arm: None`) ---
        let (fid_3a, r_3a, p_3a) = b.begin_function(
            interner.intern("callee_reg3a"),
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            false,
            sp,
        )?;
        // Force `p_3a[0]` Owned via a Gamma with one branch pushing, other branch doing ElseHandle!
        let (b3a_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, z0) = b.emit_const(b3a_ok, ConstVal::Int(Int::from(42)), bounded(42, 42), sp)?;
        let (_, _p3a) =
            b.emit_prim(b3a_ok, PrimOp::ArrayPush, &[p_3a[0], z0], arr_f.clone(), sp)?;
        b.set_region_results(b3a_ok, &[z0])?;
        let (b3a_eh, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (eb3a, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (eb3a_0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c3a_ea) = b.emit_const(eb3a_0, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
        b.set_region_results(eb3a_0, &[c3a_ea])?;
        let (eb3a_1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c3a_42) =
            b.emit_const(eb3a_1, ConstVal::Int(Int::from(42)), bounded(42, 42), sp)?;
        b.set_region_results(eb3a_1, &[c3a_42])?;
        let (_, g3a_in) = b.emit_gamma(
            eb3a,
            p_3a[1],
            &[],
            &[eb3a_0, eb3a_1],
            std::slice::from_ref(&int_a_f),
            sp,
        )?;
        b.set_region_results(eb3a, &[g3a_in[0]])?;
        let (ha3a, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(
                err_other,
            ))))],
        )?;
        let (_, c3a_0) = b.emit_const(ha3a, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
        b.set_region_results(ha3a, &[c3a_0])?;
        let (_, eh3a) = b.emit_else_handle(
            b3a_eh,
            eb3a,
            &[ElseArm {
                atom: err_other,
                handler: ha3a,
            }],
            None,
            &[],
            std::slice::from_ref(&int_a_f),
            sp,
        )?;
        b.set_region_results(b3a_eh, &[eh3a[0]])?;
        let (_, fls_always) = b.emit_const(r_3a, ConstVal::Bool(false), bool_f.clone(), sp)?;
        let (_, g3a) = b.emit_gamma(
            r_3a,
            fls_always,
            &[],
            &[b3a_eh, b3a_ok],
            std::slice::from_ref(&int_a_f),
            sp,
        )?;
        b.set_region_results(r_3a, &[g3a[0]])?;

        let (fid_c3a, r_c3a, p_c3a) = b.begin_function(
            interner.intern("caller_reg3a"),
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            false,
            sp,
        )?;
        let (eb_c3a, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, call3a) = b.emit_apply(
            eb_c3a,
            ApplyTarget::Direct(fid_3a),
            &[p_c3a[0], p_c3a[1]],
            std::slice::from_ref(&int_a_f),
            sp,
        )?;
        b.set_region_results(eb_c3a, &[call3a[0]])?;
        let (ha_c3a, _) =
            b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_a_f.clone())])?;
        let (_, ln3a) = b.emit_prim(ha_c3a, PrimOp::ArrayLen, &[p_c3a[0]], int_f.clone(), sp)?;
        b.set_region_results(ha_c3a, &[ln3a])?;
        let (_, eh_c3a) = b.emit_else_handle(
            r_c3a,
            eb_c3a,
            &[ElseArm {
                atom: err_a,
                handler: ha_c3a,
            }],
            None,
            &[],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(r_c3a, &[eh_c3a[0]])?;

        // --- #3b: `g3b(xs, sel)` untouched on `{#errA, #errB}`; `f3b(xs, flag, sel)` untouched ONLY on `{#errA}` ---
        let (fid_g3b, r_g3b, p_g3b) = b.begin_function(
            interner.intern("g_reg3b"),
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
            false,
            sp,
        )?;
        let (bgb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c_ga) = b.emit_const(bgb0, ConstVal::Atom(err_a), err_a_f.clone(), sp)?;
        b.set_region_results(bgb0, &[c_ga])?;
        let (bgb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c_gb) = b.emit_const(bgb1, ConstVal::Atom(err_b), err_b_f.clone(), sp)?;
        b.set_region_results(bgb1, &[c_gb])?;
        let (bgb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, p_gb) = b.emit_prim(
            bgb2,
            PrimOp::ArrayPush,
            &[p_g3b[0], p_g3b[1]],
            arr_f.clone(),
            sp,
        )?;
        b.set_region_results(bgb2, &[p_gb])?;
        let (_, gg3b) = b.emit_gamma(
            r_g3b,
            p_g3b[1],
            &[],
            &[bgb0, bgb1, bgb2],
            std::slice::from_ref(&arr_ab_f),
            sp,
        )?;
        b.set_region_results(r_g3b, &[gg3b[0]])?;

        let (fid_f3b, r_f3b, p_f3b) = b.begin_function(
            interner.intern("f_reg3b"),
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            false,
            sp,
        )?;
        let (bf3b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, _sp3b) = b.emit_prim(
            bf3b0,
            PrimOp::ArrayPush,
            &[p_f3b[0], p_f3b[1]],
            arr_f.clone(),
            sp,
        )?;
        let (_, cfb) = b.emit_const(bf3b0, ConstVal::Atom(err_b), err_b_f.clone(), sp)?;
        b.set_region_results(bf3b0, &[cfb])?;
        let (bf3b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, call_g3b) = b.emit_apply(
            bf3b1,
            ApplyTarget::Direct(fid_g3b),
            &[p_f3b[0], p_f3b[1]],
            std::slice::from_ref(&arr_ab_f),
            sp,
        )?;
        b.set_region_results(bf3b1, &[call_g3b[0]])?;
        let (_, gf3b) = b.emit_gamma(
            r_f3b,
            p_f3b[2],
            &[],
            &[bf3b0, bf3b1],
            std::slice::from_ref(&arr_ab_f),
            sp,
        )?;
        b.set_region_results(r_f3b, &[gf3b[0]])?;

        let (fid_c3b, r_c3b, p_c3b) = b.begin_function(
            interner.intern("caller_reg3b"),
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(bool_f.clone()),
            ],
            false,
            sp,
        )?;
        let (eb_c3b, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, call_f3b) = b.emit_apply(
            eb_c3b,
            ApplyTarget::Direct(fid_f3b),
            &[p_c3b[0], p_c3b[1], p_c3b[2]],
            std::slice::from_ref(&arr_ab_f),
            sp,
        )?;
        b.set_region_results(eb_c3b, &[call_f3b[0]])?;
        let (ha_c3b, _) =
            b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_a_f.clone())])?;
        b.set_region_results(ha_c3b, &[p_c3b[0]])?;
        let (_, eh_c3b) = b.emit_else_handle(
            r_c3b,
            eb_c3b,
            &[ElseArm {
                atom: err_a,
                handler: ha_c3b,
            }],
            None,
            &[],
            std::slice::from_ref(&arr_ab_f),
            sp,
        )?;
        b.set_region_results(r_c3b, &[eh_c3b[0]])?;

        // --- #3a-ii: live `guarded_unhandled_drops`: `f3a2(xs, sel) = (g_reg3b(xs, sel)) else #errB -> 0` ---
        let (fid_f3a2, r_f3a2, p_f3a2) = b.begin_function(
            interner.intern("f_reg3a2"),
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
            false,
            sp,
        )?;
        let (eb_3a2, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, call_g3a2) = b.emit_apply(
            eb_3a2,
            ApplyTarget::Direct(fid_g3b),
            &[p_f3a2[0], p_f3a2[1]],
            std::slice::from_ref(&arr_ab_f),
            sp,
        )?;
        b.set_region_results(eb_3a2, &[call_g3a2[0]])?;
        let (hb_3a2, _) =
            b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_b_f.clone())])?;
        let (_, zero_3a2) = b.emit_const(hb_3a2, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
        b.set_region_results(hb_3a2, &[zero_3a2])?;
        let arr_int_a_f = EdgeFact::typed(ZirType::Union(vec![
            arr_t.clone(),
            ZirType::Int,
            ZirType::Atom(Some(err_a)),
        ]));
        let (_, eh_f3a2) = b.emit_else_handle(
            r_f3a2,
            eb_3a2,
            &[ElseArm {
                atom: err_b,
                handler: hb_3a2,
            }],
            None,
            &[],
            std::slice::from_ref(&arr_int_a_f),
            sp,
        )?;
        b.set_region_results(r_f3a2, &[eh_f3a2[0]])?;

        let (fid_c3a2, r_c3a2, p_c3a2) = b.begin_function(
            interner.intern("caller_reg3a2"),
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
            false,
            sp,
        )?;
        let (eb_c3a2, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, call_f3a2) = b.emit_apply(
            eb_c3a2,
            ApplyTarget::Direct(fid_f3a2),
            &[p_c3a2[0], p_c3a2[1]],
            std::slice::from_ref(&arr_int_a_f),
            sp,
        )?;
        b.set_region_results(eb_c3a2, &[call_f3a2[0]])?;
        let (ha_c3a2, _) =
            b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_a_f.clone())])?;
        let (_, ln3a2) = b.emit_prim(ha_c3a2, PrimOp::ArrayLen, &[p_c3a2[0]], int_f.clone(), sp)?;
        b.set_region_results(ha_c3a2, &[ln3a2])?;
        let arr_int_f = EdgeFact::typed(ZirType::Union(vec![arr_t.clone(), ZirType::Int]));
        let (_, eh_c3a2) = b.emit_else_handle(
            r_c3a2,
            eb_c3a2,
            &[ElseArm {
                atom: err_a,
                handler: ha_c3a2,
            }],
            None,
            &[],
            std::slice::from_ref(&arr_int_f),
            sp,
        )?;
        b.set_region_results(r_c3a2, &[eh_c3a2[0]])?;

        // --- #4: mutual recursion `rec_ovf_a`/`rec_ovf_b` (stack-guarded, NOT self-tail-eliminated!) ---
        // `rec_ovf_a(xs, n)`: `n == 0` -> `ArrayPush(xs, 1)` (forces Owned); else -> `rec_ovf_b(xs, n - 1)`.
        // `rec_ovf_b(xs, n)`: `n == 0` -> `#stackOverflow` (untouched!); else -> `rec_ovf_a(xs, n - 1)`.
        let (fid_rec4a, r_r4a, p_r4a) = b.begin_function(
            interner.intern("rec_ovf_a"),
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
            false,
            sp,
        )?;
        let (fid_rec4b, r_r4b, p_r4b) = b.begin_function(
            interner.intern("rec_ovf_b"),
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
            false,
            sp,
        )?;

        let (_, c0a) = b.emit_const(r_r4a, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
        let (_, c1a) = b.emit_const(r_r4a, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
        let (_, z4a) = b.emit_prim(r_r4a, PrimOp::Eq, &[p_r4a[1], c0a], bool_f.clone(), sp)?;
        let (b4a_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, nm1a) = b.emit_prim(b4a_rec, PrimOp::Sub, &[p_r4a[1], c1a], int_f.clone(), sp)?;
        let (_, call4b) = b.emit_apply(
            b4a_rec,
            ApplyTarget::Direct(fid_rec4b),
            &[p_r4a[0], nm1a],
            std::slice::from_ref(&arr_ovf_f),
            sp,
        )?;
        b.set_region_results(b4a_rec, &[call4b[0]])?;
        let (b4a_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, push4a) = b.emit_prim(
            b4a_base,
            PrimOp::ArrayPush,
            &[p_r4a[0], c1a],
            arr_f.clone(),
            sp,
        )?;
        b.set_region_results(b4a_base, &[push4a])?;
        let (_, g4a) = b.emit_gamma(
            r_r4a,
            z4a,
            &[],
            &[b4a_rec, b4a_base],
            std::slice::from_ref(&arr_ovf_f),
            sp,
        )?;
        b.set_region_results(r_r4a, &[g4a[0]])?;

        let (_, c0b) = b.emit_const(r_r4b, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
        let (_, c1b) = b.emit_const(r_r4b, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
        let (_, z4b) = b.emit_prim(r_r4b, PrimOp::Eq, &[p_r4b[1], c0b], bool_f.clone(), sp)?;
        let (b4b_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, nm1b) = b.emit_prim(b4b_rec, PrimOp::Sub, &[p_r4b[1], c1b], int_f.clone(), sp)?;
        let (_, call4a) = b.emit_apply(
            b4b_rec,
            ApplyTarget::Direct(fid_rec4a),
            &[p_r4b[0], nm1b],
            std::slice::from_ref(&arr_ovf_f),
            sp,
        )?;
        b.set_region_results(b4b_rec, &[call4a[0]])?;
        let (b4b_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, covf_b) = b.emit_const(b4b_base, ConstVal::Atom(ovf_sym), ovf_f.clone(), sp)?;
        b.set_region_results(b4b_base, &[covf_b])?;
        let (_, g4b) = b.emit_gamma(
            r_r4b,
            z4b,
            &[],
            &[b4b_rec, b4b_base],
            std::slice::from_ref(&arr_ovf_f),
            sp,
        )?;
        b.set_region_results(r_r4b, &[g4b[0]])?;

        let (fid_c4, r_c4, p_c4) = b.begin_function(
            interner.intern("caller_reg4"),
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
            false,
            sp,
        )?;
        let (eb_c4, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, call4) = b.emit_apply(
            eb_c4,
            ApplyTarget::Direct(fid_rec4a),
            &[p_c4[0], p_c4[1]],
            std::slice::from_ref(&arr_ovf_f),
            sp,
        )?;
        b.set_region_results(eb_c4, &[call4[0]])?;
        let (ha_c4, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(ovf_f)])?;
        b.set_region_results(ha_c4, &[p_c4[0]])?;
        let (_, eh_c4) = b.emit_else_handle(
            r_c4,
            eb_c4,
            &[ElseArm {
                atom: ovf_sym,
                handler: ha_c4,
            }],
            None,
            &[],
            std::slice::from_ref(&arr_f),
            sp,
        )?;
        b.set_region_results(r_c4, &[eh_c4[0]])?;

        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        verify_rc_balance(&m, &rc)?;
        // Explicitly prove both #3a-ii (`guarded_unhandled_drops`) and #4 (`#stackOverflow` untouched) are LIVE!
        assert!(
            !rc.callee_restitute().guarded_unhandled_drops.is_empty(),
            "f_reg3a2 must populate guarded_unhandled_drops for uncaught #errA"
        );
        assert!(
            rc.outcomes()
                .func_summary(fid_rec4a)
                .is_some_and(|s| s.is_param_untouched(0, ovf_sym)),
            "mutual recursion rec_ovf_a must be proven untouched on #stackOverflow"
        );
        assert!(
            rc.outcomes()
                .func_summary(fid_rec4b)
                .is_some_and(|s| s.is_param_untouched(0, ovf_sym)),
            "mutual recursion rec_ovf_b must be proven untouched on #stackOverflow"
        );

        // Also compile via AOT ObjectModule to verify zero codegen errors & full ObjectModule coverage!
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

        // Execute #1: `caller_reg1` -> returns intact `xs`, zero UAF, live_objects == 0!
        let a1 = rt.heap.alloc_pvec(&[Word::int(42), Word::int(99)])?;
        let out1 = jit.call_func(fid_c1, &mut rt, &[a1, Word::int(7)])?;
        assert_eq!(rt.heap.pvec_len(out1)?, 2);
        assert_eq!(rt.heap.pvec_get(out1, 0)?, Word::int(42));
        rt.heap.dec_rc(out1)?;
        rt.heap.dec_rc(a1)?;
        assert_eq!(rt.heap.live_objects(), 0);

        // Execute #2: `caller_reg2(xs, ys, 5, false)` -> `state.xs` intact (NOT Word::unit()!) + `true` path!
        let x2 = rt.heap.alloc_pvec(&[Word::int(77), Word::int(88)])?;
        let y2 = rt.heap.alloc_pvec(&[Word::int(11)])?;
        let out2_f = jit.call_func(fid_c2, &mut rt, &[x2, y2, Word::int(5), Word::bool(false)])?;
        assert_eq!(rt.heap.pvec_len(out2_f)?, 2);
        assert_eq!(rt.heap.pvec_get(out2_f, 0)?, Word::int(77));
        rt.heap.dec_rc(out2_f)?;
        let out2_t = jit.call_func(fid_c2, &mut rt, &[x2, y2, Word::int(5), Word::bool(true)])?;
        assert_eq!(rt.heap.pvec_len(out2_t)?, 1);
        assert_eq!(rt.heap.pvec_get(out2_t, 0)?, Word::int(11));
        rt.heap.dec_rc(out2_t)?;
        rt.heap.dec_rc(x2)?;
        rt.heap.dec_rc(y2)?;
        assert_eq!(rt.heap.live_objects(), 0);

        // Execute #3a: success path (flag = true -> 42, drops unused xs) AND failure path (flag = false -> len 3)!
        let a3a = rt
            .heap
            .alloc_pvec(&[Word::int(1), Word::int(2), Word::int(3)])?;
        let o3a_ok = jit.call_func(fid_c3a, &mut rt, &[a3a, Word::bool(true)])?;
        assert_eq!(o3a_ok, Word::int(42));
        let o3a_err = jit.call_func(fid_c3a, &mut rt, &[a3a, Word::bool(false)])?;
        assert_eq!(o3a_err, Word::int(3));
        rt.heap.dec_rc(a3a)?;
        assert_eq!(rt.heap.live_objects(), 0);

        // Execute #3b: ALL THREE paths (0 = #errA restituted, 1 = #errB extra_callee_tag_drop, 2 = ok push)!
        let a3b = rt.heap.alloc_pvec(&[Word::int(10), Word::int(20)])?;
        let o3b_a = jit.call_func(fid_c3b, &mut rt, &[a3b, Word::int(0), Word::bool(true)])?;
        assert_eq!(rt.heap.pvec_len(o3b_a)?, 2);
        assert_eq!(rt.heap.pvec_get(o3b_a, 1)?, Word::int(20));
        rt.heap.dec_rc(o3b_a)?;
        let o3b_b = jit.call_func(fid_c3b, &mut rt, &[a3b, Word::int(1), Word::bool(true)])?;
        assert_eq!(o3b_b, Word::atom(err_b.0));
        let o3b_ok = jit.call_func(fid_c3b, &mut rt, &[a3b, Word::int(2), Word::bool(true)])?;
        assert_eq!(rt.heap.pvec_len(o3b_ok)?, 3);
        rt.heap.dec_rc(o3b_ok)?;
        rt.heap.dec_rc(a3b)?;
        assert_eq!(rt.heap.live_objects(), 0);

        // Execute #3a-ii: live `guarded_unhandled_drops` via `caller_reg3a2` (restituted) AND direct `fid_f3a2` (dropped)!
        let a3a2 = rt
            .heap
            .alloc_pvec(&[Word::int(5), Word::int(6), Word::int(7), Word::int(8)])?;
        let o3a2_a = jit.call_func(fid_c3a2, &mut rt, &[a3a2, Word::int(0)])?;
        assert_eq!(o3a2_a, Word::int(4));
        let o3a2_b = jit.call_func(fid_c3a2, &mut rt, &[a3a2, Word::int(1)])?;
        assert_eq!(o3a2_b, Word::int(0));
        let o3a2_ok = jit.call_func(fid_c3a2, &mut rt, &[a3a2, Word::int(2)])?;
        assert_eq!(rt.heap.pvec_len(o3a2_ok)?, 5);
        rt.heap.dec_rc(o3a2_ok)?;
        let o3a2_direct_a = jit.call_func(fid_f3a2, &mut rt, &[a3a2, Word::int(0)])?;
        assert_eq!(o3a2_direct_a, Word::atom(err_a.0));
        rt.heap.dec_rc(a3a2)?;
        assert_eq!(rt.heap.live_objects(), 0);

        // Execute #4: REAL runtime `#stackOverflow` inside `zed_fn_rec_ovf_a_rest(mask=1)` (mutual recursion!)
        // AND normal `zed_fn_rec_ovf_a` AND non-overflowing `n=2` path!
        let mut rt_ovf = RtContext::with_limits(4, 1024 * 1024);
        let a4 = rt_ovf.heap.alloc_pvec(&[Word::int(99), Word::int(101)])?;
        let o4_rest = jit.call_func(fid_c4, &mut rt_ovf, &[a4, Word::int(100)])?;
        assert_eq!(rt_ovf.heap.pvec_len(o4_rest)?, 2);
        assert_eq!(rt_ovf.heap.pvec_get(o4_rest, 0)?, Word::int(99));
        rt_ovf.heap.dec_rc(o4_rest)?;
        let o4_ok = jit.call_func(fid_c4, &mut rt_ovf, &[a4, Word::int(2)])?;
        assert_eq!(rt_ovf.heap.pvec_len(o4_ok)?, 3);
        rt_ovf.heap.dec_rc(o4_ok)?;
        let o4_direct = jit.call_func(fid_rec4a, &mut rt_ovf, &[a4, Word::int(100)])?;
        assert_eq!(o4_direct, Word::atom(ovf_sym.0));
        rt_ovf.heap.dec_rc(a4)?;
        assert_eq!(rt_ovf.heap.live_objects(), 0);
        Ok(())
    }
}
