//! Exhaustive coverage tests for proof-folding rules, closure `TryReuse`,
//! `ConstBlobPool`, and AOT `emit_object(Speed)` (`R1-08a`).

use std::error::Error;

use zed_codegen::abi_map::ConstBlobPool;
use zed_codegen::{AtomTable, CodegenError, JitConfig, JitModule, OptLevel, emit_object};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirGraph, ZirNode, ZirOp, ZirRegion, ZirType, plan_module_rc,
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
fn proof_fold_all_const_ops_bottom_domain_and_closure_reuse() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();

        let (fid, rid, params) = b.begin_function(
            interner.intern("fold_all"),
            &[
                ParamSpec::new(bounded(-100, 100)),
                ParamSpec::new(bounded(-5, -2)),
                ParamSpec::new(EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::bottom())),
                ParamSpec::new(EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
                    finite_set: Some(vec![Int::from(i128::MAX).mul(&Int::from(10))]),
                    ..DomainSummary::default()
                })),
            ],
            true,
            sp,
        )?;

        let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), bounded(10, 10), sp)?;
        let (_, c3) = b.emit_const(rid, ConstVal::Int(Int::from(3)), bounded(3, 3), sp)?;
        let (_, cm4) = b.emit_const(rid, ConstVal::Int(Int::from(-4)), bounded(-4, -4), sp)?;
        let (_, c_abs) = b.emit_prim(rid, PrimOp::Abs, &[cm4], bounded(4, 4), sp)?;
        let (_, c_bnot) = b.emit_prim(rid, PrimOp::BitNot, &[c3], bounded(-4, -4), sp)?;
        let (_, c_sub) = b.emit_prim(rid, PrimOp::Sub, &[c10, c3], bounded(7, 7), sp)?;
        let (_, c_div) = b.emit_prim(rid, PrimOp::Div, &[c10, c3], bounded(3, 3), sp)?;
        let (_, c_mod) = b.emit_prim(rid, PrimOp::Mod, &[c10, c3], bounded(1, 1), sp)?;
        let (_, c_eq) = b.emit_prim(
            rid,
            PrimOp::Eq,
            &[c10, c3],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, c_ne) = b.emit_prim(
            rid,
            PrimOp::Ne,
            &[c10, c3],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, c_lt) = b.emit_prim(
            rid,
            PrimOp::Lt,
            &[c10, c3],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, c_le) = b.emit_prim(
            rid,
            PrimOp::Le,
            &[c10, c3],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, c_gt) = b.emit_prim(
            rid,
            PrimOp::Gt,
            &[c10, c3],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, c_ge) = b.emit_prim(
            rid,
            PrimOp::Ge,
            &[c10, c3],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, c_ba) = b.emit_prim(rid, PrimOp::BitAnd, &[c10, c3], bounded(2, 2), sp)?;
        let (_, c_bo) = b.emit_prim(rid, PrimOp::BitOr, &[c10, c3], bounded(11, 11), sp)?;
        let (_, c_bx) = b.emit_prim(rid, PrimOp::BitXor, &[c10, c3], bounded(9, 9), sp)?;
        let (_, bt) = b.emit_const(
            rid,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, bf) = b.emit_const(
            rid,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_and) = b.emit_prim(
            rid,
            PrimOp::And,
            &[bt, bf],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_or) = b.emit_prim(
            rid,
            PrimOp::Or,
            &[bf, bt],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_xor) = b.emit_prim(
            rid,
            PrimOp::Xor,
            &[bt, bf],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_eq) = b.emit_prim(
            rid,
            PrimOp::Eq,
            &[bt, bf],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_ne) = b.emit_prim(
            rid,
            PrimOp::Ne,
            &[bt, bf],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;

        let (_, neg_q) = b.emit_prim(
            rid,
            PrimOp::Div,
            &[params[0], params[1]],
            bounded(-50, 50),
            sp,
        )?;

        let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(gb0, &[c10])?;
        let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(gb1, &[c_sub])?;
        let (_, g_int) = b.emit_gamma(rid, c_mod, &[], &[gb0, gb1], &[bounded(7, 10)], sp)?;

        let (l1, lp1) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(bounded(0, 100)),
                ParamSpec::new(bounded(0, 100)),
            ],
        )?;
        let (_, l1_sum) = b.emit_prim(l1, PrimOp::Add, &[lp1[0], lp1[1]], bounded(0, 200), sp)?;
        b.set_region_results(l1, &[l1_sum])?;

        let (l2, lp2) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(bounded(0, 100)),
                ParamSpec::new(bounded(0, 100)),
            ],
        )?;
        let (_, l2_sum) = b.emit_prim(l2, PrimOp::Add, &[lp2[0], lp2[1]], bounded(0, 200), sp)?;
        b.set_region_results(l2, &[l2_sum])?;

        let fn_ty = EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        });
        let (_, clo1) = b.emit_lambda(rid, l1, 1, 1, &[c3], fn_ty.clone(), sp)?;
        let _ = clo1;
        let (_, clo2) = b.emit_lambda(rid, l2, 1, 1, &[c_abs], fn_ty, sp)?;
        let (_, clo_res) = b.emit_apply(
            rid,
            zed_zir::ApplyTarget::Indirect,
            &[clo2, c_div],
            &[bounded(0, 200)],
            sp,
        )?;

        let (_, f64_c) = b.emit_const(
            rid,
            ConstVal::F64(CanonF64::new(1.25)),
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        let (_, out_t) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[
                c_bnot, c_eq, c_ne, c_lt, c_le, c_gt, c_ge, c_ba, c_bo, c_bx, b_and, b_or, b_xor,
                b_eq, b_ne, neg_q, g_int[0], clo_res[0], f64_c, params[2], params[3],
            ],
            EdgeFact::unknown(),
            sp,
        )?;
        b.set_region_results(rid, &[out_t])?;

        let module = b.finish();
        let rc = plan_module_rc(&module)?;
        let jit = JitModule::compile(
            &module,
            &rc,
            JitConfig {
                opt_level: OptLevel::Fast,
                enable_proof_opts: true,
                atoms,
            },
        )?;
        assert!(jit.opt_stats().const_folded >= 15);
        assert!(jit.opt_stats().reuse_sites >= 1);

        let mut rt = RtContext::default();
        let w = jit.call_func(
            fid,
            &mut rt,
            &[Word::int(20), Word::int(-4), Word::int(0), Word::int(1)],
        )?;
        assert_eq!(rt.heap.tuple_get(w, 15)?, Word::int(-5));
        assert_eq!(rt.heap.tuple_get(w, 16)?, Word::int(7));
        assert_eq!(rt.heap.tuple_get(w, 17)?, Word::int(7));
        rt.heap.dec_rc(w)?;
        assert_eq!(rt.heap.live_objects(), 0);

        let mut pool = ConstBlobPool::default();
        assert!(pool.is_empty());
        assert_eq!(pool.intern_bytes(&[]), (0, 0));
        assert_eq!(pool.len(), 0);
        let _ = pool.intern_bytes(b"abc");
        assert_eq!(pool.len(), 1);

        let g = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![ZirNode {
                    op: ZirOp::ConstI64(7),
                    inputs: vec![],
                }],
                result: Some(zed_zir::NodeId(0)),
            }],
        };
        assert!(!emit_object(&g, OptLevel::Speed)?.is_empty());
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn indirect_apply_and_stack_overflow_cleanup_release_owned_args() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();

        let (fid_bad, rid_bad, _) =
            b.begin_function(interner.intern("bad_callee"), &[], true, sp)?;
        let (_, not_clo) = b.emit_const(
            rid_bad,
            ConstVal::Int(Int::from(7)),
            EdgeFact::unknown(),
            sp,
        )?;
        let (_, owned_s) = b.emit_const(
            rid_bad,
            ConstVal::Str("drop-me".to_owned()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )?;
        let (_, r_bad) = b.emit_apply(
            rid_bad,
            ApplyTarget::Indirect,
            &[not_clo, owned_s],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(rid_bad, &[r_bad[0]])?;

        let (fid_arity, rid_arity, _) =
            b.begin_function(interner.intern("bad_arity"), &[], true, sp)?;
        let (lam_rid, lam_p) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Str))],
        )?;
        b.set_region_results(lam_rid, &[lam_p[0]])?;
        let unk = EdgeFact::unknown();
        let str_f = EdgeFact::typed(ZirType::Str);
        let (_, clo) = b.emit_lambda(rid_arity, lam_rid, 1, 1, &[], unk.clone(), sp)?;
        let (_, s1) = b.emit_const(rid_arity, ConstVal::Str("a".to_owned()), str_f.clone(), sp)?;
        let (_, s2) = b.emit_const(rid_arity, ConstVal::Str("b".to_owned()), str_f.clone(), sp)?;
        let (_, tup) = b.emit_prim(rid_arity, PrimOp::TupleMake, &[clo], unk.clone(), sp)?;
        let (_, clo_dyn) = b.emit_prim(rid_arity, PrimOp::TupleGet(0), &[tup], unk.clone(), sp)?;
        let (_, r_ar) = b.emit_apply(
            rid_arity,
            ApplyTarget::Indirect,
            &[clo_dyn, s1, s2],
            std::slice::from_ref(&unk),
            sp,
        )?;
        b.set_region_results(rid_arity, &[r_ar[0]])?;

        let (fid_rec, rid_rec, _) = b.begin_function(
            interner.intern("rec_str"),
            &[ParamSpec::new(str_f.clone())],
            true,
            sp,
        )?;
        let (_, rec_s) = b.emit_load_param(rid_rec, 0, str_f, sp)?;
        let (_, rec_z) = b.emit_const(rid_rec, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
        let (_, rec_out) = b.emit_apply(
            rid_rec,
            ApplyTarget::Direct(fid_rec),
            &[rec_s],
            std::slice::from_ref(&unk),
            sp,
        )?;
        let (_, rec_add) = b.emit_prim(rid_rec, PrimOp::Add, &[rec_z, rec_out[0]], unk, sp)?;
        b.set_region_results(rid_rec, &[rec_add])?;

        let (fid_usel, rid_usel, p_usel) = b.begin_function(
            interner.intern("unit_sel"),
            &[ParamSpec::new(EdgeFact::typed(ZirType::Unit))],
            true,
            sp,
        )?;
        let (u0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, k1) = b.emit_const(u0, ConstVal::Int(Int::from(11)), bounded(11, 11), sp)?;
        b.set_region_results(u0, &[k1])?;
        let (u1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, k2) = b.emit_const(u1, ConstVal::Int(Int::from(22)), bounded(22, 22), sp)?;
        b.set_region_results(u1, &[k2])?;
        let (_, ug) = b.emit_gamma(rid_usel, p_usel[0], &[], &[u0, u1], &[bounded(11, 22)], sp)?;
        b.set_region_results(rid_usel, &[ug[0]])?;

        // 5. Overflowing Neg/Add/Div(i64::MIN / -1), huge ConstVal::Int(>i128::MAX), and Unit Gamma const
        let (fid_ovf, rid_ovf, p_ovf) = b.begin_function(
            interner.intern("ovf_bounds"),
            &[
                ParamSpec::new(bounded(i64::MIN, 0)),
                ParamSpec::new(bounded(i64::MAX, i64::MAX)),
                ParamSpec::new(bounded(2, 5)),
                ParamSpec::new(bounded(-5, -2)),
                ParamSpec::new(bounded(-1, -1)),
            ],
            true,
            sp,
        )?;
        let (_, c_huge) = b.emit_const(
            rid_ovf,
            ConstVal::Int(Int::from(i128::MAX).mul(&Int::from(4))),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, c_min) = b.emit_const(
            rid_ovf,
            ConstVal::Int(Int::from(i64::MIN)),
            bounded(i64::MIN, i64::MIN),
            sp,
        )?;
        let (_, c_m1) = b.emit_const(rid_ovf, ConstVal::Int(Int::from(-1)), bounded(-1, -1), sp)?;
        let (_, c_one) = b.emit_const(rid_ovf, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
        let (_, n_ovf) = b.emit_prim(
            rid_ovf,
            PrimOp::Neg,
            &[p_ovf[0]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, a_ovf) = b.emit_prim(
            rid_ovf,
            PrimOp::Add,
            &[p_ovf[1], c_one],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, d_pos) = b.emit_prim(
            rid_ovf,
            PrimOp::Div,
            &[p_ovf[0], p_ovf[2]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, d_neg) = b.emit_prim(
            rid_ovf,
            PrimOp::Div,
            &[p_ovf[0], p_ovf[3]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, d_m1) = b.emit_prim(
            rid_ovf,
            PrimOp::Div,
            &[p_ovf[0], p_ovf[4]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, d_min_m1) = b.emit_prim(
            rid_ovf,
            PrimOp::Div,
            &[c_min, c_m1],
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, c_u) = b.emit_const(rid_ovf, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
        let (ug0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(ug0, &[c_one])?;
        let (ug1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(ug1, &[c_m1])?;
        let (_, ug_c) = b.emit_gamma(rid_ovf, c_u, &[], &[ug0, ug1], &[bounded(-1, 1)], sp)?;
        let (_, ovf_t) = b.emit_prim(
            rid_ovf,
            PrimOp::TupleMake,
            &[c_huge, n_ovf, a_ovf, d_pos, d_neg, d_m1, d_min_m1, ug_c[0]],
            EdgeFact::unknown(),
            sp,
        )?;
        b.set_region_results(rid_ovf, &[ovf_t])?;

        let module = b.finish();
        let rc = plan_module_rc(&module)?;
        let jit = JitModule::compile(
            &module,
            &rc,
            JitConfig {
                opt_level: OptLevel::Fast,
                enable_proof_opts: true,
                atoms,
            },
        )?;

        let mut rt = RtContext::new(4);
        let ow = jit.call_func(
            fid_ovf,
            &mut rt,
            &[
                Word::int(-10),
                Word::int(i64::MAX),
                Word::int(2),
                Word::int(-2),
                Word::int(-1),
            ],
        )?;
        rt.heap.dec_rc(ow)?;
        assert_eq!(
            jit.call_func(fid_bad, &mut rt, &[])?,
            Word::atom(atoms.type_mismatch)
        );
        assert_eq!(
            jit.call_func(fid_arity, &mut rt, &[])?,
            Word::atom(atoms.arity_mismatch)
        );
        let owned_arg = rt.heap.alloc_rope_str("owned-stack-arg")?;
        assert_eq!(
            jit.call_func(fid_rec, &mut rt, &[owned_arg])?,
            Word::atom(atoms.stack_overflow)
        );
        rt.heap.dec_rc(owned_arg)?;
        assert_eq!(
            jit.call_func(fid_usel, &mut rt, &[Word::unit()])?,
            Word::atom(atoms.type_mismatch)
        );
        assert_eq!(rt.heap.live_objects(), 0);
        assert_eq!(jit.call_entry(&mut rt), Err(CodegenError::MissingEntry));
        Ok(())
    }
}
