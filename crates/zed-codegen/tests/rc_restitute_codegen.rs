//! End-to-end JIT and standalone AOT ELF tests for §2.4.1 outcome-conditioned
//! restitution (`zed_fn_*_rest`, dynamic propagation, `Gamma` tag-guard `ArrayPop`,
//! partial multi-error `unhandled_drops`) and §2.4.2 residual-shell dismantling
//! (`Record` and `Tuple` `DismantleTake`, `DropResidual`, `ShellRefill`).

use std::error::Error;

use zed_codegen::{AotConfig, AtomTable, JitConfig, JitModule, OptLevel, emit_module_object};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::{BytePos, FileId, Span};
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
fn jit_executes_restitute_dismantle_user_checked_transitive_and_tuple_refill() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let nf = interner.intern("notFound");
        let bad = interner.intern("badKey");
        let oob = interner.intern("outOfBounds");
        let empty = interner.intern("empty");
        let sp = Span::synthetic();

        let map_t = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
        let arr_t = ZirType::Array(Box::new(ZirType::Int));
        let tup_t = ZirType::Tuple(vec![arr_t.clone(), ZirType::Int]);
        let map_f = EdgeFact::typed(map_t.clone());
        let arr_f = EdgeFact::typed(arr_t.clone());
        let tup_f = EdgeFact::typed(tup_t);
        let int_f = bounded(-100, 100);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let nf_f = EdgeFact::typed(ZirType::Atom(Some(nf)));
        let bad_f = EdgeFact::typed(ZirType::Atom(Some(bad)));
        let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
        let map_res_f = EdgeFact::typed(ZirType::Union(vec![
            map_t,
            ZirType::Atom(Some(nf)),
            ZirType::Atom(Some(bad)),
        ]));
        let arr_res_f = EdgeFact::typed(ZirType::Union(vec![
            arr_t.clone(),
            ZirType::Atom(Some(oob)),
        ]));
        let pop_res_f = EdgeFact::typed(ZirType::Union(vec![
            ZirType::Tuple(vec![arr_t, ZirType::Int]),
            ZirType::Atom(Some(empty)),
        ]));

        let mut b = ModuleBuilder::new();
        // 1. update_checked(m, k, v) -> Map | #notFound | #badKey
        let (fid_u, ru, pu) = b.begin_function(
            interner.intern("upd"),
            &[
                ParamSpec::new(map_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
            false,
            sp,
        )?;
        let (_, z) = b.emit_const(ru, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
        let (_, neg) = b.emit_prim(ru, PrimOp::Lt, &[pu[1], z], bool_f.clone(), sp)?;
        let (br_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, has) = b.emit_prim(
            br_ok,
            PrimOp::MapContains,
            &[pu[0], pu[1]],
            bool_f.clone(),
            sp,
        )?;
        let (br_miss, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c_nf) = b.emit_const(br_miss, ConstVal::Atom(nf), nf_f.clone(), sp)?;
        b.set_region_results(br_miss, &[c_nf])?;
        let (br_hit, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, m2) = b.emit_prim(
            br_hit,
            PrimOp::MapSet,
            &[pu[0], pu[1], pu[2]],
            map_f.clone(),
            sp,
        )?;
        b.set_region_results(br_hit, &[m2])?;
        let (_, g_in) = b.emit_gamma(
            br_ok,
            has,
            &[],
            &[br_miss, br_hit],
            std::slice::from_ref(&map_res_f),
            sp,
        )?;
        b.set_region_results(br_ok, &[g_in[0]])?;
        let (br_bad, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c_bad) = b.emit_const(br_bad, ConstVal::Atom(bad), bad_f, sp)?;
        b.set_region_results(br_bad, &[c_bad])?;
        let (_, g_u) = b.emit_gamma(
            ru,
            neg,
            &[],
            &[br_ok, br_bad],
            std::slice::from_ref(&map_res_f),
            sp,
        )?;
        b.set_region_results(ru, &[g_u[0]])?;

        // 2. Transitive wrapper: wrap(m, k, v) = upd(m, k, v)
        let (fid_w, rw, pw) = b.begin_function(
            interner.intern("wrap"),
            &[
                ParamSpec::new(map_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
            false,
            sp,
        )?;
        let (_, wout) = b.emit_apply(
            rw,
            ApplyTarget::Direct(fid_u),
            &[pw[0], pw[1], pw[2]],
            std::slice::from_ref(&map_res_f),
            sp,
        )?;
        b.set_region_results(rw, &[wout[0]])?;

        // 3. Partial caller catching ONLY #notFound (exercises unhandled_drops on #badKey + _rest propagation!)
        let (fid_c, rc_r, pc) = b.begin_function(
            interner.intern("call_partial"),
            &[
                ParamSpec::new(map_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
            true,
            sp,
        )?;
        b.set_entry(fid_c);
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, call_w) = b.emit_apply(
            eb,
            ApplyTarget::Direct(fid_w),
            &[pc[0], pc[1], pc[2]],
            std::slice::from_ref(&map_res_f),
            sp,
        )?;
        b.set_region_results(eb, &[call_w[0]])?;
        let (h_nf, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f)])?;
        b.set_region_results(h_nf, &[pc[0]])?;
        let (_, eh_c) = b.emit_else_handle(
            rc_r,
            eb,
            &[ElseArm {
                atom: nf,
                handler: h_nf,
            }],
            None,
            &[],
            &[map_res_f],
            sp,
        )?;
        b.set_region_results(rc_r, &[eh_c[0]])?;

        // 4. Tuple Version-2 shell dismantle + refill: t = (xs, tag); (t.0.set(i, v) else #outOfBounds -> t.0)
        let (fid_t, rt_r, pt) = b.begin_function(
            interner.intern("tup_v2"),
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f),
            ],
            false,
            sp,
        )?;
        let (_, local_tup) = b.emit_prim(rt_r, PrimOp::TupleMake, &[pt[0], pt[1]], tup_f, sp)?;
        let (teb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, txs) = b.emit_prim(teb, PrimOp::TupleGet(0), &[local_tup], arr_f.clone(), sp)?;
        let (_, tset) = b.emit_prim(teb, PrimOp::ArraySet, &[txs, pt[2], pt[3]], arr_res_f, sp)?;
        b.set_region_results(teb, &[tset])?;
        let (tha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
        let (_, thxs) = b.emit_prim(tha, PrimOp::TupleGet(0), &[local_tup], arr_f.clone(), sp)?;
        b.set_region_results(tha, &[thxs])?;
        let (_, teh) = b.emit_else_handle(
            rt_r,
            teb,
            &[ElseArm {
                atom: oob,
                handler: tha,
            }],
            None,
            &[],
            std::slice::from_ref(&arr_f),
            sp,
        )?;
        b.set_region_results(rt_r, &[teh[0]])?;

        // 5. Gamma tag-guard ArrayPop restitution: match xs.pop() { #empty -> xs, (rest, _) -> rest }
        let (fid_p, rp, pp) = b.begin_function(
            interner.intern("pop_or_keep"),
            &[ParamSpec::new(arr_f.clone())],
            false,
            sp,
        )?;
        let (_, popped) = b.emit_prim(rp, PrimOp::ArrayPop, &[pp[0]], pop_res_f, sp)?;
        let (_, is_e) = b.emit_prim(rp, PrimOp::AtomIs(empty), &[popped], bool_f, sp)?;
        let (br_o, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, rest_a) = b.emit_prim(br_o, PrimOp::TupleGet(0), &[popped], arr_f.clone(), sp)?;
        b.set_region_results(br_o, &[rest_a])?;
        let (br_e, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(br_e, &[pp[0]])?;
        let (_, gp) = b.emit_gamma(rp, is_e, &[], &[br_o, br_e], &[arr_f], sp)?;
        b.set_region_results(rp, &[gp[0]])?;

        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        verify_rc_balance(&m, &rc)?;
        assert_eq!(rc.restitute_count(), 3);
        assert!(rc.dismantle_take_count() >= 2);
        assert_eq!(rc.drop_residual_count(), 1);

        // Also compile the full restitution/dismantle module via standalone AOT object emitter!
        let aot = emit_module_object(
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
        assert!(!aot.bytes.is_empty());

        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            enable_proof_opts: true,
        };
        let jit = JitModule::compile(&m, &rc, cfg)?;
        let mut rt = RtContext::default();

        // Hit path (k = 1 -> updated to 99; call_func retains m0 so caller releases m0).
        let m0 = rt.heap.alloc_pmap(&[(Word::int(1), Word::int(10))])?;
        let hit = jit.call_func(fid_c, &mut rt, &[m0, Word::int(1), Word::int(99)])?;
        assert_eq!(rt.heap.pmap_get(hit, Word::int(1))?, Some(Word::int(99)));
        assert_eq!(rt.heap.pmap_get(m0, Word::int(1))?, Some(Word::int(10)));
        rt.heap.dec_rc(hit)?;
        rt.heap.dec_rc(m0)?;

        // Miss path (k = 2 -> #notFound restitutes map untouched!).
        let m1 = rt.heap.alloc_pmap(&[(Word::int(1), Word::int(10))])?;
        let miss = jit.call_func(fid_c, &mut rt, &[m1, Word::int(2), Word::int(99)])?;
        assert_eq!(rt.heap.pmap_get(miss, Word::int(1))?, Some(Word::int(10)));
        rt.heap.dec_rc(miss)?;
        rt.heap.dec_rc(m1)?;

        // Unhandled #badKey path (k = -1 -> returns #badKey AND drops callee's owned copy!).
        let m2 = rt.heap.alloc_pmap(&[(Word::int(1), Word::int(10))])?;
        let err = jit.call_func(fid_c, &mut rt, &[m2, Word::int(-1), Word::int(99)])?;
        assert_eq!(err, Word::atom(bad.0));
        rt.heap.dec_rc(m2)?;

        // Tuple Version-2 dismantle + refill: OOB + in-bounds + shared persistence.
        let v0 = rt.heap.alloc_pvec(&[Word::int(1), Word::int(2)])?;
        let out_oob = jit.call_func(
            fid_t,
            &mut rt,
            &[v0, Word::int(5), Word::int(9), Word::int(7)],
        )?;
        assert_eq!(rt.heap.pvec_get(out_oob, 0)?, Word::int(1));
        rt.heap.dec_rc(out_oob)?;
        let out_ok = jit.call_func(
            fid_t,
            &mut rt,
            &[v0, Word::int(5), Word::int(0), Word::int(88)],
        )?;
        assert_eq!(rt.heap.pvec_get(out_ok, 0)?, Word::int(88));
        assert_eq!(rt.heap.pvec_get(v0, 0)?, Word::int(1));
        rt.heap.dec_rc(out_ok)?;
        rt.heap.dec_rc(v0)?;

        // Gamma tag-guard ArrayPop: empty AND non-empty.
        let empty_v = rt.heap.alloc_pvec(&[])?;
        let pe = jit.call_func(fid_p, &mut rt, &[empty_v])?;
        assert_eq!(rt.heap.pvec_len(pe)?, 0);
        rt.heap.dec_rc(pe)?;
        rt.heap.dec_rc(empty_v)?;

        let two_v = rt.heap.alloc_pvec(&[Word::int(3), Word::int(4)])?;
        let pne = jit.call_func(fid_p, &mut rt, &[two_v])?;
        assert_eq!(rt.heap.pvec_len(pne)?, 1);
        assert_eq!(rt.heap.pvec_get(pne, 0)?, Word::int(3));
        assert_eq!(rt.heap.pvec_len(two_v)?, 2);
        rt.heap.dec_rc(pne)?;
        rt.heap.dec_rc(two_v)?;

        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn jit_and_aot_restitute_record_refill_nonzero_param_slots_theta_default_and_spans() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let nf = interner.intern("notFound");
        let oob = interner.intern("outOfBounds");
        let f_xs = interner.intern("xs");
        let f_cnt = interner.intern("count");
        let sp = Span::new(FileId(0), BytePos(4), BytePos(24));
        let int_f = bounded(0, 1000);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let arr_t = ZirType::Array(Box::new(ZirType::Int));
        let arr_f = EdgeFact::typed(arr_t.clone());
        let map_t = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
        let map_f = EdgeFact::typed(map_t.clone());
        let rec_t = ZirType::Record(vec![(f_cnt, ZirType::Int), (f_xs, arr_t.clone())]);
        let rec_f = EdgeFact::typed(rec_t);
        let nf_f = EdgeFact::typed(ZirType::Atom(Some(nf)));
        let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
        let map_ret_f = EdgeFact::typed(ZirType::Union(vec![map_t, ZirType::Atom(Some(nf))]));
        let arr_ret_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));

        let mut b = ModuleBuilder::new();
        // 1. Callee with restituted map at slot 1 (non-zero slot!) + non-synthetic span.
        let (fid_inner, ri, pi) = b.begin_function(
            interner.intern("inner_slot1"),
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(map_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
            false,
            sp,
        )?;
        let (_, has) = b.emit_prim(ri, PrimOp::MapContains, &[pi[1], pi[0]], bool_f.clone(), sp)?;
        let (bm, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, cnf) = b.emit_const(bm, ConstVal::Atom(nf), nf_f.clone(), sp)?;
        b.set_region_results(bm, &[cnf])?;
        let (bh, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, m2) = b.emit_prim(
            bh,
            PrimOp::MapSet,
            &[pi[1], pi[0], pi[2]],
            map_f.clone(),
            sp,
        )?;
        b.set_region_results(bh, &[m2])?;
        let (_, gi) = b.emit_gamma(
            ri,
            has,
            &[],
            &[bm, bh],
            std::slice::from_ref(&map_ret_f),
            sp,
        )?;
        b.set_region_results(ri, &[gi[0]])?;

        // 2. Transitive wrapper with restituted map at param 1 (non-zero parent_p!) -> calls inner at slot 1.
        let (fid_wrap, rw, pw) = b.begin_function(
            interner.intern("wrap_slot1"),
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(map_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
            false,
            sp,
        )?;
        let (_, cw) = b.emit_apply(
            rw,
            ApplyTarget::Direct(fid_inner),
            &[pw[0], pw[1], pw[2]],
            std::slice::from_ref(&map_ret_f),
            sp,
        )?;
        b.set_region_results(rw, &[cw[0]])?;

        // 3. Caller with ElseHandle + default_arm + Theta + RegionParam-returning ElseBody.
        let (fid_call, rc_r, pc) = b.begin_function(
            interner.intern("call_wrap_slot1"),
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(map_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
            true,
            sp,
        )?;
        b.set_entry(fid_call);
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, cw2) = b.emit_apply(
            eb,
            ApplyTarget::Direct(fid_wrap),
            &[pc[0], pc[1], pc[2]],
            std::slice::from_ref(&map_ret_f),
            sp,
        )?;
        b.set_region_results(eb, &[cw2[0]])?;
        let (hd, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(nf_f)])?;
        b.set_region_results(hd, &[pc[1]])?;
        let (_, m_res) = b.emit_else_handle(
            rc_r,
            eb,
            &[ElseArm {
                atom: nf,
                handler: hd,
            }],
            None,
            &[],
            std::slice::from_ref(&map_f),
            sp,
        )?;
        // Tiny Theta + RegionParam ElseBody to exercise map_regions_to_funcs and RegionParam guard.
        let (th_b, tp) =
            b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
        let (_, fls) = b.emit_const(th_b, ConstVal::Bool(false), bool_f, sp)?;
        b.set_region_results(th_b, &[fls, tp[0]])?;
        let (_, _th_out) = b.emit_theta(rc_r, th_b, &[pc[0]], std::slice::from_ref(&int_f), sp)?;
        let (eb_p, ebp) =
            b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f.clone())])?;
        b.set_region_results(eb_p, &[ebp[0]])?;
        let (hd_p, _) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
                ParamSpec::new(int_f.clone()),
            ],
        )?;
        b.set_region_results(hd_p, &[pc[0]])?;
        let (_, _eh_p) = b.emit_else_handle(
            rc_r,
            eb_p,
            &[],
            Some(hd_p),
            &[pc[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(rc_r, &[m_res[0]])?;

        // 4. Record Version-2 ShellRefill: state with { xs = state.xs.set(idx, val) else #outOfBounds -> state.xs }.
        let (fid_rec, rr, pr) = b.begin_function(
            interner.intern("record_v2_refill"),
            &[
                ParamSpec::new(arr_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
            false,
            sp,
        )?;
        let (_, c0) = b.emit_const(rr, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
        let (_, k_c) = b.emit_const(
            rr,
            ConstVal::Atom(f_cnt),
            EdgeFact::typed(ZirType::Atom(Some(f_cnt))),
            sp,
        )?;
        let (_, k_x) = b.emit_const(
            rr,
            ConstVal::Atom(f_xs),
            EdgeFact::typed(ZirType::Atom(Some(f_xs))),
            sp,
        )?;
        let (_, st) = b.emit_prim(
            rr,
            PrimOp::RecordMake,
            &[k_c, c0, k_x, pr[0]],
            rec_f.clone(),
            sp,
        )?;
        let (eb_r, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, xs_t) = b.emit_prim(eb_r, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
        let (_, set_r) =
            b.emit_prim(eb_r, PrimOp::ArraySet, &[xs_t, pr[1], pr[2]], arr_ret_f, sp)?;
        b.set_region_results(eb_r, &[set_r])?;
        let (ha_r, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
        let (_, xs_h) = b.emit_prim(ha_r, PrimOp::RecordGet(f_xs), &[st], arr_f.clone(), sp)?;
        b.set_region_results(ha_r, &[xs_h])?;
        let (_, xs_next) = b.emit_else_handle(
            rr,
            eb_r,
            &[ElseArm {
                atom: oob,
                handler: ha_r,
            }],
            None,
            &[],
            std::slice::from_ref(&arr_f),
            sp,
        )?;
        let (_, st2) = b.emit_prim(rr, PrimOp::RecordWith(f_xs), &[st, xs_next[0]], rec_f, sp)?;
        let (_, out_xs) = b.emit_prim(rr, PrimOp::RecordGet(f_xs), &[st2], arr_f, sp)?;
        b.set_region_results(rr, &[out_xs])?;

        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        verify_rc_balance(&m, &rc)?;
        assert!(rc.restitute_count() >= 2);
        assert!(rc.dismantle_take_count() >= 2);

        // Emit BOTH AOT object and JIT module to cover both `Module` instantiations!
        let aot = emit_module_object(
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
        assert!(!aot.bytes.is_empty());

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
        let m0 = rt.heap.alloc_pmap(&[(Word::int(1), Word::int(10))])?;
        let hit = jit.call_func(fid_call, &mut rt, &[Word::int(1), m0, Word::int(55)])?;
        assert_eq!(rt.heap.pmap_get(hit, Word::int(1))?, Some(Word::int(55)));
        rt.heap.dec_rc(hit)?;
        let miss = jit.call_func(fid_call, &mut rt, &[Word::int(9), m0, Word::int(55)])?;
        assert_eq!(rt.heap.pmap_get(miss, Word::int(1))?, Some(Word::int(10)));
        rt.heap.dec_rc(miss)?;
        rt.heap.dec_rc(m0)?;

        let v0 = rt.heap.alloc_pvec(&[Word::int(4), Word::int(5)])?;
        let r_oob = jit.call_func(fid_rec, &mut rt, &[v0, Word::int(9), Word::int(77)])?;
        assert_eq!(rt.heap.pvec_get(r_oob, 0)?, Word::int(4));
        rt.heap.dec_rc(r_oob)?;
        let r_ok = jit.call_func(fid_rec, &mut rt, &[v0, Word::int(1), Word::int(88)])?;
        assert_eq!(rt.heap.pvec_get(r_ok, 1)?, Word::int(88));
        assert_eq!(rt.heap.pvec_get(v0, 1)?, Word::int(5));
        rt.heap.dec_rc(r_ok)?;
        rt.heap.dec_rc(v0)?;
        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    }
}
