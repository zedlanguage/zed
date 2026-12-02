//! Direct unit coverage for `zed_jit_record_*` C-ABI shims (null guards, odd
//! lengths, non-atom keys, Perceus reuse, atom bubbling, and OOM cleanup) and
//! `match_plan` defensive edge cases.

use std::ptr;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_rt::{RtContext, Word, builtin_atom};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType, plan_module_rc,
};

use crate::abi_map::AtomTable;
use crate::rt_atoms::{
    zed_jit_record_get_owned, zed_jit_record_make_owned, zed_jit_record_make_reuse_owned,
    zed_jit_record_with_owned,
};
use crate::{JitConfig, JitModule, OptLevel, dump_module_clif};

#[test]
#[expect(
    unsafe_code,
    reason = "direct unit coverage of C-ABI zed_jit_record_* null, error, reuse, and OOM paths"
)]
fn record_shims_cover_null_odd_reuse_bubbling_and_oom() {
    let atoms = AtomTable::default();
    let tm = Word::atom(builtin_atom::TYPE_MISMATCH);
    let oom = Word::atom(builtin_atom::ALLOC_FAILED);
    let mut rt = RtContext::default();
    let (ctx, at) = (&raw mut rt, &raw const atoms);

    // SAFETY: Testing null-context and validated live-context C-ABI contracts.
    unsafe {
        assert_eq!(
            zed_jit_record_make_owned(ptr::null_mut(), at, ptr::null(), 0),
            tm
        );
        assert_eq!(
            zed_jit_record_make_reuse_owned(ptr::null_mut(), at, 0, 0, ptr::null(), 0),
            tm
        );
        assert_eq!(zed_jit_record_get_owned(ptr::null_mut(), at, 0, 0, 1), tm);
        assert_eq!(
            zed_jit_record_with_owned(ptr::null_mut(), at, 0, 0, 1, 0, 0),
            tm
        );

        let odd = [Word::atom(10)];
        let bad_key = [Word::int(10), Word::int(1)];
        assert_eq!(
            zed_jit_record_make_owned(ctx, at, odd.as_ptr(), odd.len()),
            tm
        );
        assert_eq!(
            zed_jit_record_make_owned(ctx, at, bad_key.as_ptr(), bad_key.len()),
            tm
        );

        let pair = [Word::atom(10), Word::int(5)];
        let r0 = zed_jit_record_make_owned(ctx, at, pair.as_ptr(), pair.len());
        assert_eq!(
            zed_jit_record_get_owned(ctx, at, r0.tag(), r0.payload_bits(), 99),
            tm
        );
        let err_atom = Word::atom(77);
        assert_eq!(
            zed_jit_record_get_owned(ctx, at, err_atom.tag(), err_atom.payload_bits(), 10),
            err_atom
        );
        let r1 = zed_jit_record_make_reuse_owned(
            ctx,
            at,
            r0.tag(),
            r0.payload_bits(),
            pair.as_ptr(),
            pair.len(),
        );
        assert_eq!(
            zed_jit_record_make_reuse_owned(
                ctx,
                at,
                r1.tag(),
                r1.payload_bits(),
                odd.as_ptr(),
                odd.len()
            ),
            tm
        );

        let (not_rec, val) = (Word::int(3), Word::int(4));
        assert_eq!(
            zed_jit_record_with_owned(
                ctx,
                at,
                not_rec.tag(),
                not_rec.payload_bits(),
                10,
                val.tag(),
                val.payload_bits()
            ),
            tm
        );
        assert_eq!(rt.heap.live_objects(), 0);

        let mut tight = RtContext::with_limits(64, 64);
        let tctx = &raw mut tight;
        let tr = zed_jit_record_make_owned(tctx, at, pair.as_ptr(), pair.len());
        let big_pair = [
            Word::atom(1),
            Word::int(1),
            Word::atom(2),
            Word::int(2),
            Word::atom(3),
            Word::int(3),
        ];
        assert_eq!(
            zed_jit_record_make_owned(tctx, at, pair.as_ptr(), pair.len()),
            oom
        );
        assert_eq!(
            zed_jit_record_make_reuse_owned(
                tctx,
                at,
                tr.tag(),
                tr.payload_bits(),
                big_pair.as_ptr(),
                big_pair.len()
            ),
            oom
        );
        let mut tight_w = RtContext::with_limits(64, 64);
        let twctx = &raw mut tight_w;
        let tw_r = zed_jit_record_make_owned(twctx, at, pair.as_ptr(), pair.len());
        assert_eq!(
            zed_jit_record_with_owned(
                twctx,
                at,
                tw_r.tag(),
                tw_r.payload_bits(),
                20,
                val.tag(),
                val.payload_bits()
            ),
            oom
        );
        assert_eq!(tight.heap.live_objects(), 0);
        assert_eq!(tight_w.heap.live_objects(), 0);
    }
}

fn bi(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn const_branch(b: &mut ModuleBuilder, k: i64, fact: EdgeFact) -> zed_zir::RegionId {
    let (r, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, v) = b
        .emit_const(r, ConstVal::Int(Int::from(k)), fact, Span::synthetic())
        .unwrap();
    b.set_region_results(r, &[v]).unwrap();
    r
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn match_plan_edge_cases_and_outer_rc_preservation() {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let bf = EdgeFact::typed(ZirType::Bool);
        let sf = EdgeFact::typed(ZirType::Str);

        // 1. Local computed scrutinee `y = x + 1` with owned string consumed in arm 1.
        let (fid_rc, r_rc, p_rc) = b
            .begin_function(
                interner.intern("rc_mid"),
                &[ParamSpec::new(bi(0, 100))],
                true,
                sp,
            )
            .unwrap();
        b.set_entry(fid_rc);
        let (_, one) = b
            .emit_const(r_rc, ConstVal::Int(Int::from(1)), bi(1, 1), sp)
            .unwrap();
        let (_, y_loc) = b
            .emit_prim(r_rc, PrimOp::Add, &[p_rc[0], one], bi(1, 101), sp)
            .unwrap();
        let (_, owned_s) = b
            .emit_const(
                r_rc,
                ConstVal::Str("owned-in-root".to_owned()),
                sf.clone(),
                sp,
            )
            .unwrap();
        let mut cur = r_rc;
        let mut chain = Vec::new();
        for k in 1..=4_i64 {
            let (_, ck) = b
                .emit_const(cur, ConstVal::Int(Int::from(k)), bi(k, k), sp)
                .unwrap();
            let (_, pr) = b
                .emit_prim(cur, PrimOp::Eq, &[y_loc, ck], bf.clone(), sp)
                .unwrap();
            let (th, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
            let (el, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
            if k == 2 {
                let (_, tup) = b
                    .emit_prim(th, PrimOp::TupleMake, &[owned_s], EdgeFact::unknown(), sp)
                    .unwrap();
                let (_, elem) = b
                    .emit_prim(th, PrimOp::TupleGet(0), &[tup], sf.clone(), sp)
                    .unwrap();
                b.set_region_results(th, &[elem]).unwrap();
            } else {
                let (_, s) = b
                    .emit_const(th, ConstVal::Str(format!("arm-{k}")), sf.clone(), sp)
                    .unwrap();
                b.set_region_results(th, &[s]).unwrap();
            }
            chain.push((cur, pr, el, th));
            cur = el;
        }
        let (_, ds) = b
            .emit_const(cur, ConstVal::Str("def".to_owned()), sf.clone(), sp)
            .unwrap();
        b.set_region_results(cur, &[ds]).unwrap();
        let mut cv = ds;
        while let Some((ow, pr, el, th)) = chain.pop() {
            b.set_region_results(el, &[cv]).unwrap();
            cv = b
                .emit_gamma(ow, pr, &[], &[el, th], std::slice::from_ref(&sf), sp)
                .unwrap()
                .1[0];
        }
        b.set_region_results(r_rc, &[cv]).unwrap();

        // 2. Non-compatible F64 scrutinee + BigInt const equality (`to_i64() == None`).
        let (fid_f, r_f, p_f) = b
            .begin_function(
                interner.intern("f64_bail"),
                &[ParamSpec::new(EdgeFact::typed(ZirType::F64))],
                false,
                sp,
            )
            .unwrap();
        let (_, z0) = b
            .emit_const(r_f, ConstVal::Int(Int::from(0)), bi(0, 0), sp)
            .unwrap();
        let (_, pf) = b
            .emit_prim(r_f, PrimOp::Eq, &[p_f[0], z0], bf.clone(), sp)
            .unwrap();
        let (tf, ef) = (
            const_branch(&mut b, 1, bi(1, 2)),
            const_branch(&mut b, 2, bi(1, 2)),
        );
        let (_, gf) = b
            .emit_gamma(r_f, pf, &[], &[ef, tf], &[bi(1, 2)], sp)
            .unwrap();
        b.set_region_results(r_f, &[gf[0]]).unwrap();

        // 3. Escaped pred const (`then1` returns `c1`), mixed scrutinee, guarded CloseGuard.
        let tag_ok = interner.intern("ok");
        let (fid_b, r_b, p_b) = b
            .begin_function(
                interner.intern("bail_mix"),
                &[
                    ParamSpec::new(bi(0, 10)),
                    ParamSpec::new(bi(0, 10)),
                    ParamSpec::new(EdgeFact::unknown()),
                ],
                false,
                sp,
            )
            .unwrap();
        let (_, c0) = b
            .emit_const(r_b, ConstVal::Int(Int::from(0)), bi(0, 0), sp)
            .unwrap();
        let (_, p0) = b
            .emit_prim(r_b, PrimOp::Eq, &[p_b[0], c0], bf.clone(), sp)
            .unwrap();
        let th0 = const_branch(&mut b, 10, bi(0, 100));
        let (el0, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
        let (_, c1) = b
            .emit_const(el0, ConstVal::Int(Int::from(1)), bi(1, 1), sp)
            .unwrap();
        let (_, px1) = b
            .emit_prim(el0, PrimOp::Eq, &[p_b[0], c1], bf.clone(), sp)
            .unwrap();
        let (th1, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
        b.set_region_results(th1, &[c1]).unwrap();
        let (el1, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
        let (_, py1) = b
            .emit_prim(el1, PrimOp::Eq, &[p_b[1], c0], bf.clone(), sp)
            .unwrap();
        let th2 = const_branch(&mut b, 20, bi(0, 100));
        let (el2, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
        let (_, tp) = b
            .emit_prim(el2, PrimOp::AtomIs(tag_ok), &[p_b[2]], bf.clone(), sp)
            .unwrap();
        let (cg_f, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
        let (_, bfv) = b
            .emit_const(cg_f, ConstVal::Bool(false), bf.clone(), sp)
            .unwrap();
        b.set_region_results(cg_f, &[bfv]).unwrap();
        let (cg_s, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
        let (_, pay) = b
            .emit_prim(
                cg_s,
                PrimOp::AtomPayload,
                &[p_b[2]],
                EdgeFact::unknown(),
                sp,
            )
            .unwrap();
        let (_, peq) = b
            .emit_prim(cg_s, PrimOp::Eq, &[pay, c0], bf.clone(), sp)
            .unwrap();
        b.set_region_results(cg_s, &[peq]).unwrap();
        let (_, cg_p) = b
            .emit_gamma(el2, tp, &[], &[cg_f, cg_s], std::slice::from_ref(&bf), sp)
            .unwrap();
        let (th3, el3) = (
            const_branch(&mut b, 30, bi(0, 100)),
            const_branch(&mut b, 40, bi(0, 100)),
        );
        let (_, g3) = b
            .emit_gamma(el2, cg_p[0], &[], &[el3, th3], &[bi(0, 100)], sp)
            .unwrap();
        b.set_region_results(el2, &[g3[0]]).unwrap();
        let (_, g2) = b
            .emit_gamma(el1, py1, &[], &[el2, th2], &[bi(0, 100)], sp)
            .unwrap();
        b.set_region_results(el1, &[g2[0]]).unwrap();
        let (_, g1) = b
            .emit_gamma(el0, px1, &[], &[el1, th1], &[bi(0, 100)], sp)
            .unwrap();
        b.set_region_results(el0, &[g1[0]]).unwrap();
        let (_, g0) = b
            .emit_gamma(r_b, p0, &[], &[el0, th0], &[bi(0, 100)], sp)
            .unwrap();
        b.set_region_results(r_b, &[g0[0]]).unwrap();

        // 4. Arm 0 matches x == 0; else0 has a 3-way Gamma (`valid_shape == false`) + BigInt const + mixed Or.
        let (fid_m, r_m, p_m) = b
            .begin_function(
                interner.intern("three_way_and_big"),
                &[ParamSpec::new(bi(0, 10)), ParamSpec::new(bi(0, 10))],
                false,
                sp,
            )
            .unwrap();
        let (_, m0) = b
            .emit_const(r_m, ConstVal::Int(Int::from(0)), bi(0, 0), sp)
            .unwrap();
        let (_, mx) = b
            .emit_prim(r_m, PrimOp::Eq, &[p_m[0], m0], bf.clone(), sp)
            .unwrap();
        let mth = const_branch(&mut b, 7, bi(0, 10));
        let (mel, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
        let b3 = [
            const_branch(&mut b, 0, bi(0, 10)),
            const_branch(&mut b, 1, bi(0, 10)),
            const_branch(&mut b, 2, bi(0, 10)),
        ];
        let (_, g3w) = b
            .emit_gamma(mel, p_m[0], &[], &b3, &[bi(0, 10)], sp)
            .unwrap();
        b.set_region_results(mel, &[g3w[0]]).unwrap();
        let (_, gm) = b
            .emit_gamma(r_m, mx, &[], &[mel, mth], &[bi(0, 10)], sp)
            .unwrap();
        b.set_region_results(r_m, &[gm[0]]).unwrap();

        let (_, r_or, p_or) = b
            .begin_function(
                interner.intern("mixed_or_and_big"),
                &[ParamSpec::new(bi(0, 10)), ParamSpec::new(bi(0, 10))],
                false,
                sp,
            )
            .unwrap();
        let (_, oc0) = b
            .emit_const(r_or, ConstVal::Int(Int::from(0)), bi(0, 0), sp)
            .unwrap();
        let (_, big_k) = b
            .emit_const(
                r_or,
                ConstVal::Int(Int::from(i128::MAX)),
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .unwrap();
        let (_, obig) = b
            .emit_prim(r_or, PrimOp::Eq, &[p_or[0], big_k], bf.clone(), sp)
            .unwrap();
        let (_, ox) = b
            .emit_prim(r_or, PrimOp::Eq, &[p_or[0], oc0], bf.clone(), sp)
            .unwrap();
        let (_, oy) = b
            .emit_prim(r_or, PrimOp::Eq, &[p_or[1], oc0], bf.clone(), sp)
            .unwrap();
        let (_, oor) = b
            .emit_prim(r_or, PrimOp::Or, &[ox, oy], bf.clone(), sp)
            .unwrap();
        let (ot, oe) = (
            const_branch(&mut b, 1, bi(0, 1)),
            const_branch(&mut b, 0, bi(0, 1)),
        );
        let (_, og1) = b
            .emit_gamma(r_or, obig, &[], &[oe, ot], &[bi(0, 1)], sp)
            .unwrap();
        let (ot2, oe2) = (
            const_branch(&mut b, 1, bi(0, 1)),
            const_branch(&mut b, 0, bi(0, 1)),
        );
        let (_, og2) = b
            .emit_gamma(r_or, oor, &[], &[oe2, ot2], &[bi(0, 1)], sp)
            .unwrap();
        let (_, osum) = b
            .emit_prim(r_or, PrimOp::Add, &[og1[0], og2[0]], bi(0, 2), sp)
            .unwrap();
        b.set_region_results(r_or, &[osum]).unwrap();

        let m = b.finish();
        let rc = plan_module_rc(&m).unwrap();
        let clif = dump_module_clif(&m, &rc, AtomTable::default(), OptLevel::Speed, true).unwrap();
        assert!(clif.contains("br_table"));
        let jit = JitModule::compile(&m, &rc, JitConfig::default()).unwrap();
        let mut rt = RtContext::default();
        for x in [0_i64, 1, 2, 3, 9] {
            let out = jit.call_func(fid_rc, &mut rt, &[Word::int(x)]).unwrap();
            let s = rt.heap.rope_to_string(out).unwrap();
            if x == 1 {
                assert_eq!(s, "owned-in-root");
            } else if x == 9 {
                assert_eq!(s, "def");
            }
            rt.heap.dec_rc(out).unwrap();
        }
        assert_eq!(
            jit.call_func(fid_f, &mut rt, &[Word::f64(CanonF64::new(0.0).get())])
                .unwrap(),
            Word::int(2)
        );
        let ok0 = rt.heap.alloc_atom_payload(tag_ok.0, Word::int(0)).unwrap();
        assert_eq!(
            jit.call_func(fid_b, &mut rt, &[Word::int(5), Word::int(5), ok0])
                .unwrap(),
            Word::int(30)
        );
        rt.heap.dec_rc(ok0).unwrap();
        assert_eq!(
            jit.call_func(fid_m, &mut rt, &[Word::int(1), Word::int(2)])
                .unwrap(),
            Word::int(1)
        );
        assert_eq!(rt.heap.live_objects(), 0);
    }
}
