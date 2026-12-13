//! Exhaustive coverage tests for unboxed SSA fast paths, void entrypoints,
//! and `JitModule` runtime error paths (`R1-08a`).

use std::error::Error;

use zed_codegen::{AtomTable, CodegenError, JitConfig, JitModule};
use zed_intern::Interner;
use zed_num::{CanonF32, Int};
use zed_rt::{RtContext, Word, tag};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ModuleRcPlan, NodeKind,
    ParamSpec, PrimOp, RegionKind, ZirType, plan_module_rc,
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
fn unboxed_scalar_fast_paths_cover_all_i64_f64_bool_and_atom_is_ops() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let ok_tag = interner.intern("ok");
        let err_tag = interner.intern("err");
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();

        let (fid, rid, p) = b.begin_function(
            interner.intern("all_fast"),
            &[
                ParamSpec::new(bounded(-50, 50)),
                ParamSpec::new(bounded(1, 20)),
                ParamSpec::new(EdgeFact::typed(ZirType::F64)),
                ParamSpec::new(EdgeFact::typed(ZirType::F64)),
                ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
                ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
                ParamSpec::new(EdgeFact::typed(ZirType::Unit)),
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(ok_tag)))),
            ],
            true,
            sp,
        )?;
        let [x, y, fx, fy, ba, bb, u, a_ok] = [p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7]];

        let (_, i_sub) = b.emit_prim(rid, PrimOp::Sub, &[x, y], bounded(-100, 100), sp)?;
        let (_, i_mul) = b.emit_prim(rid, PrimOp::Mul, &[i_sub, y], bounded(-2000, 2000), sp)?;
        let (_, i_bnot) = b.emit_prim(rid, PrimOp::BitNot, &[x], bounded(-60, 60), sp)?;
        let (_, i_band) = b.emit_prim(rid, PrimOp::BitAnd, &[i_bnot, y], bounded(0, 60), sp)?;
        let (_, i_bor) = b.emit_prim(rid, PrimOp::BitOr, &[i_band, y], bounded(0, 60), sp)?;
        let (_, i_bxor) = b.emit_prim(rid, PrimOp::BitXor, &[i_bor, x], bounded(-100, 100), sp)?;
        let (_, i_eq) =
            b.emit_prim(rid, PrimOp::Eq, &[x, y], EdgeFact::typed(ZirType::Bool), sp)?;
        let (_, i_ne) =
            b.emit_prim(rid, PrimOp::Ne, &[x, y], EdgeFact::typed(ZirType::Bool), sp)?;
        let (_, i_lt) =
            b.emit_prim(rid, PrimOp::Lt, &[x, y], EdgeFact::typed(ZirType::Bool), sp)?;
        let (_, i_le) =
            b.emit_prim(rid, PrimOp::Le, &[x, y], EdgeFact::typed(ZirType::Bool), sp)?;
        let (_, i_gt) =
            b.emit_prim(rid, PrimOp::Gt, &[x, y], EdgeFact::typed(ZirType::Bool), sp)?;
        let (_, i_ge) =
            b.emit_prim(rid, PrimOp::Ge, &[x, y], EdgeFact::typed(ZirType::Bool), sp)?;

        let (_, f_sub) = b.emit_prim(
            rid,
            PrimOp::Sub,
            &[fx, fy],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        let (_, f_mul) = b.emit_prim(
            rid,
            PrimOp::Mul,
            &[f_sub, fy],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        let (_, f_div) = b.emit_prim(
            rid,
            PrimOp::Div,
            &[f_mul, fy],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        let (_, f_eq) = b.emit_prim(
            rid,
            PrimOp::Eq,
            &[fx, fy],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, f_ne) = b.emit_prim(
            rid,
            PrimOp::Ne,
            &[fx, fy],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, f_lt) = b.emit_prim(
            rid,
            PrimOp::Lt,
            &[fx, fy],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, f_le) = b.emit_prim(
            rid,
            PrimOp::Le,
            &[fx, fy],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, f_ge) = b.emit_prim(
            rid,
            PrimOp::Ge,
            &[fx, fy],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;

        let (_, b_not) =
            b.emit_prim(rid, PrimOp::Not, &[ba], EdgeFact::typed(ZirType::Bool), sp)?;
        let (_, b_or) = b.emit_prim(
            rid,
            PrimOp::Or,
            &[b_not, bb],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_xor) = b.emit_prim(
            rid,
            PrimOp::Xor,
            &[b_or, i_eq],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_eq) = b.emit_prim(
            rid,
            PrimOp::Eq,
            &[b_xor, i_ne],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_ne) = b.emit_prim(
            rid,
            PrimOp::Ne,
            &[b_eq, i_lt],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_lt) = b.emit_prim(
            rid,
            PrimOp::Lt,
            &[b_ne, i_le],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_le) = b.emit_prim(
            rid,
            PrimOp::Le,
            &[b_lt, i_gt],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_gt) = b.emit_prim(
            rid,
            PrimOp::Gt,
            &[b_le, i_ge],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_ge) = b.emit_prim(
            rid,
            PrimOp::Ge,
            &[b_gt, f_eq],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_mix) = b.emit_prim(
            rid,
            PrimOp::Or,
            &[b_ge, f_ne],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_mix2) = b.emit_prim(
            rid,
            PrimOp::Xor,
            &[b_mix, f_lt],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_mix3) = b.emit_prim(
            rid,
            PrimOp::And,
            &[b_mix2, f_le],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, b_mix4) = b.emit_prim(
            rid,
            PrimOp::Or,
            &[b_mix3, f_ge],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;

        let (_, is_ok) = b.emit_prim(
            rid,
            PrimOp::AtomIs(ok_tag),
            &[a_ok],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, is_err) = b.emit_prim(
            rid,
            PrimOp::AtomIs(err_tag),
            &[a_ok],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (_, c_unit) = b.emit_const(rid, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
        let (_, c_f32_nan) = b.emit_const(
            rid,
            ConstVal::F32(CanonF32::new(f32::NAN)),
            EdgeFact::typed(ZirType::F32),
            sp,
        )?;
        let (_, c_neg_big) = b.emit_const(
            rid,
            ConstVal::Int(Int::from(-i128::from(i64::MAX) * 3)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;

        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(g0, &[c_unit, f_div, a_ok])?;
        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(g1, &[u, c_f32_nan, a_ok])?;
        let (_, g_outs) = b.emit_gamma(
            rid,
            ba,
            &[],
            &[g0, g1],
            &[
                EdgeFact::typed(ZirType::Unit),
                EdgeFact::typed(ZirType::F64),
                EdgeFact::typed(ZirType::Atom(Some(ok_tag))),
            ],
            sp,
        )?;

        let (_, res) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[
                i_mul, i_bxor, b_mix4, is_ok, is_err, g_outs[0], g_outs[1], g_outs[2], c_neg_big,
            ],
            EdgeFact::unknown(),
            sp,
        )?;
        b.set_region_results(rid, &[res])?;

        let (fid_entry, rid_entry, _) =
            b.begin_function(interner.intern("entry_fn"), &[], true, sp)?;
        b.set_entry(fid_entry);
        let (_, c42) =
            b.emit_const(rid_entry, ConstVal::Int(Int::from(42)), bounded(42, 42), sp)?;
        b.set_region_results(rid_entry, &[c42])?;

        let (fid_void, _rid_void, _) =
            b.begin_function(interner.intern("void_fn"), &[], true, sp)?;

        let module = b.finish();
        let rc = plan_module_rc(&module)?;
        let jit = JitModule::compile(
            &module,
            &rc,
            JitConfig {
                atoms,
                ..JitConfig::default()
            },
        )?;

        let mut rt = RtContext::default();
        assert_eq!(jit.call_entry(&mut rt)?, Word::int(42));
        assert_eq!(jit.call_func(fid_void, &mut rt, &[])?, Word::unit());

        let args = [
            Word::int(10),
            Word::int(4),
            Word::f64(6.0),
            Word::f64(2.0),
            Word::bool(false),
            Word::bool(true),
            Word::unit(),
            Word::atom(ok_tag.0),
        ];
        let out = jit.call_func(fid, &mut rt, &args)?;
        assert_eq!(rt.heap.tuple_get(out, 0)?, Word::int(24));
        assert_eq!(rt.heap.tuple_get(out, 3)?, Word::bool(true));
        assert_eq!(rt.heap.tuple_get(out, 4)?, Word::bool(false));
        assert_eq!(rt.heap.tuple_get(out, 5)?, Word::unit());
        assert_eq!(rt.heap.tuple_get(out, 6)?, Word::f64(4.0));
        assert_eq!(rt.heap.tuple_get(out, 7)?, Word::atom(ok_tag.0));
        rt.heap.dec_rc(out)?;
        assert_eq!(rt.heap.live_objects(), 0);

        let mut b2 = ModuleBuilder::new();
        let (f, r, ps) = b2.begin_function(
            interner.intern("own_str"),
            &[ParamSpec::new(EdgeFact::typed(ZirType::Str))],
            true,
            sp,
        )?;
        b2.set_region_results(r, &[ps[0]])?;
        let m2 = b2.finish();
        let rc2 = plan_module_rc(&m2)?;
        let j2 = JitModule::compile(&m2, &rc2, JitConfig::default())?;
        let bad_word = Word::from_raw_parts(tag::HEAP_PTR, 0);
        assert!(matches!(
            j2.call_func(f, &mut rt, &[bad_word]),
            Err(CodegenError::Runtime(_))
        ));
        let empty_rc = ModuleRcPlan::default();
        assert!(matches!(
            JitModule::compile(&m2, &empty_rc, JitConfig::default()),
            Err(CodegenError::InvalidRcPlan(_))
        ));

        let mut b3 = ModuleBuilder::new();
        let (f_g, r_g, ps_g) = b3.begin_function(
            interner.intern("zero_gamma"),
            &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
            true,
            sp,
        )?;
        let (_, c_true) = b3.emit_const(
            r_g,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (br0, _) = b3.create_region(RegionKind::GammaBranch, &[])?;
        b3.set_region_results(br0, &[])?;
        let (br1, _) = b3.create_region(RegionKind::GammaBranch, &[])?;
        b3.set_region_results(br1, &[])?;
        let _ = b3.emit_gamma(r_g, c_true, &[], &[br0, br1], &[], sp)?;
        let (_, lp) = b3.emit_node(
            r_g,
            NodeKind::LoadParam { index: 0 },
            &[],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )?;
        let _ = b3.emit_node(r_g, NodeKind::Return, &[lp[0]], &[], sp)?;
        let _ = ps_g;
        b3.set_region_results(r_g, &[lp[0]])?;
        let m3 = b3.finish();
        let rc3 = plan_module_rc(&m3)?;
        let j3 = JitModule::compile(
            &m3,
            &rc3,
            JitConfig {
                enable_proof_opts: false,
                ..JitConfig::default()
            },
        )?;
        assert_eq!(j3.call_func(f_g, &mut rt, &[Word::int(42)])?, Word::int(42));
        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
fn ssa_prim_const_and_unary_fast_paths_cov() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let bounded_i = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(1), Int::from(100)),
    ));
    let (fid, rid, ps) = b.begin_function(
        interner.intern("prim_cov"),
        &[
            ParamSpec::new(bounded_i.clone()),
            ParamSpec::new(bounded_i.clone()),
            ParamSpec::new(EdgeFact::typed(ZirType::F32)),
            ParamSpec::new(EdgeFact::typed(ZirType::F64)),
            ParamSpec::new(EdgeFact::unknown()),
        ],
        true,
        sp,
    )?;
    let (xi, yi, xf32, xf64, xunk) = (ps[0], ps[1], ps[2], ps[3], ps[4]);
    let (_, i_neg) = b.emit_prim(rid, PrimOp::Neg, &[xi], bounded_i.clone(), sp)?;
    let (_, i_abs) = b.emit_prim(rid, PrimOp::Abs, &[i_neg], bounded_i.clone(), sp)?;
    let (_, i_mod) = b.emit_prim(rid, PrimOp::Mod, &[i_abs, yi], bounded_i, sp)?;
    let (_, f32_abs) = b.emit_prim(rid, PrimOp::Abs, &[xf32], EdgeFact::typed(ZirType::F32), sp)?;
    let (_, f32_neg) = b.emit_prim(
        rid,
        PrimOp::Neg,
        &[f32_abs],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, f32_add) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[f32_neg, xf32],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, f32_sub) = b.emit_prim(
        rid,
        PrimOp::Sub,
        &[f32_add, xf32],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, f32_mul) = b.emit_prim(
        rid,
        PrimOp::Mul,
        &[f32_sub, xf32],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, f32_div) = b.emit_prim(
        rid,
        PrimOp::Div,
        &[f32_mul, xf32],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, f32_lt) = b.emit_prim(
        rid,
        PrimOp::Lt,
        &[f32_div, xf32],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, f32_pow) = b.emit_prim(
        rid,
        PrimOp::Pow,
        &[f32_div, xf32],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, f64_pow) = b.emit_prim(
        rid,
        PrimOp::Pow,
        &[xf64, xf64],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, f32_box_add) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[f32_div, xunk],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, f64_abs) = b.emit_prim(rid, PrimOp::Abs, &[xf64], EdgeFact::typed(ZirType::F64), sp)?;
    let (_, c_f32_a) = b.emit_const(
        rid,
        ConstVal::F32(CanonF32::new(1.5)),
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, c_f32_b) = b.emit_const(
        rid,
        ConstVal::F32(CanonF32::new(2.5)),
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, c_f32_fold) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[c_f32_a, c_f32_b],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    let (_, c_f64_a) = b.emit_const(
        rid,
        ConstVal::F64(zed_num::CanonF64::new(1.25)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, c_f64_b) = b.emit_const(
        rid,
        ConstVal::F64(zed_num::CanonF64::new(2.75)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, c_f64_fold) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[c_f64_a, c_f64_b],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    let (_, c_str) = b.emit_const(
        rid,
        ConstVal::Str("hi".into()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (_, c_bytes) = b.emit_const(
        rid,
        ConstVal::Bytes(vec![1, 2, 3]),
        EdgeFact::typed(ZirType::Bytes),
        sp,
    )?;
    let (_, c_rat) = b.emit_const(
        rid,
        ConstVal::Rat(zed_num::Rat::from_f64(0.75)?),
        EdgeFact::typed(ZirType::Rat),
        sp,
    )?;
    let (_, c_big) = b.emit_const(
        rid,
        ConstVal::Int(Int::from(i128::from(i64::MAX) * 5)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, has_popcnt) = b.emit_prim(
        rid,
        PrimOp::TargetHasIntrinsic(zed_zir::IntrinsicId::BitPopcount),
        &[],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, c_true) = b.emit_const(
        rid,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (gu0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, gu_u) = b.emit_const(gu0, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, gu_f) = b.emit_const(
        gu0,
        ConstVal::F64(zed_num::CanonF64::new(2.25)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    b.set_region_results(gu0, &[gu_u, gu_f])?;
    let (gu1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, gu_u1) = b.emit_const(gu1, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, gu_f1) = b.emit_const(
        gu1,
        ConstVal::F64(zed_num::CanonF64::new(3.25)),
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    b.set_region_results(gu1, &[gu_u1, gu_f1])?;
    let (_, g_const_outs) = b.emit_gamma(
        rid,
        c_true,
        &[],
        &[gu0, gu1],
        &[
            EdgeFact::typed(ZirType::Unit),
            EdgeFact::typed(ZirType::F64),
        ],
        sp,
    )?;
    let (_, tup) = b.emit_prim(
        rid,
        PrimOp::TupleMake,
        &[
            i_mod,
            f32_abs,
            f32_box_add,
            f64_abs,
            c_f32_fold,
            c_f64_fold,
            c_str,
            c_bytes,
            c_rat,
            c_big,
            f32_lt,
            f32_pow,
            f64_pow,
            has_popcnt,
            g_const_outs[0],
            g_const_outs[1],
        ],
        EdgeFact::unknown(),
        sp,
    )?;
    b.set_region_results(rid, &[tup])?;
    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    let jit = JitModule::compile(&module, &rc, JitConfig::default())?;
    let mut rt = RtContext::default();
    #[expect(
        unsafe_code,
        reason = "testing raw JitModule::call_func and RtHeap::tuple_get on valid JIT-returned tuple"
    )]
    // SAFETY: `fid` takes 5 valid Words (`Int, Int, F64, F64, F64`) and returns a live Tuple Word.
    unsafe {
        let out = jit.call_func(
            fid,
            &mut rt,
            &[
                Word::int(7),
                Word::int(4),
                Word::f64(-3.5),
                Word::f64(-2.5),
                Word::f64(1.0),
            ],
        )?;
        assert_eq!(rt.heap.tuple_get(out, 0)?, Word::int(3));
        assert_eq!(rt.heap.tuple_get(out, 1)?, Word::f64(3.5));
        assert_eq!(rt.heap.tuple_get(out, 3)?, Word::f64(2.5));
        assert_eq!(rt.heap.tuple_get(out, 4)?, Word::f64(4.0));
        assert_eq!(rt.heap.tuple_get(out, 5)?, Word::f64(4.0));
        rt.heap.dec_rc(out)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}
