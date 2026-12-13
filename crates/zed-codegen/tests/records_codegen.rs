//! Native `ObjTag::Record` / `IsAnyAtom` SSA lowering, Perceus reuse, tagged
//! record/tuple `br_table` switches, and iterative deep record equality &
//! canonical formatting tests (`R2-02` `switch-gen`).

use std::error::Error;

use zed_codegen::rt_cmp::{format_word_canonical, word_surface_eq};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{RtContext, Word, builtin_atom};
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

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn tagged_record_and_tuple_switches_emit_br_table_and_record_ops_reuse_cleanly() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let bf = EdgeFact::typed(ZirType::Bool);
        let unk = EdgeFact::unknown();
        let f_tag = interner.intern("tag");
        let f_val = interner.intern("val");
        let f_ext = interner.intern("ext");
        let tags: Vec<SymId> = (0..4).map(|i| interner.intern(&format!("k{i}"))).collect();

        // 1. Tagged record switch (`RecordGet(tag)` -> `AtomIs` across 4 variants -> `br_table`).
        let (fid_rs, root_rs, prs) = b.begin_function(
            interner.intern("rec_sw"),
            &[ParamSpec::new(unk.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid_rs);
        let mut cur = root_rs;
        let mut chain = Vec::new();
        for (idx, &tsym) in tags.iter().enumerate() {
            let (_, tf) = b.emit_prim(cur, PrimOp::RecordGet(f_tag), &[prs[0]], unk.clone(), sp)?;
            let (_, pr) = b.emit_prim(cur, PrimOp::AtomIs(tsym), &[tf], bf.clone(), sp)?;
            let (th, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (el, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, vf) = b.emit_prim(th, PrimOp::RecordGet(f_val), &[prs[0]], unk.clone(), sp)?;
            let (_, k) = b.emit_const(
                th,
                ConstVal::Int(Int::from((idx as i64) * 100)),
                unk.clone(),
                sp,
            )?;
            let (_, out) = b.emit_prim(th, PrimOp::Add, &[vf, k], unk.clone(), sp)?;
            b.set_region_results(th, &[out])?;
            chain.push((cur, pr, el, th));
            cur = el;
        }
        let (_, def_v) = b.emit_const(cur, ConstVal::Int(Int::from(-7)), unk.clone(), sp)?;
        b.set_region_results(cur, &[def_v])?;
        let mut cv = def_v;
        while let Some((ow, pr, el, th)) = chain.pop() {
            b.set_region_results(el, &[cv])?;
            cv = b
                .emit_gamma(ow, pr, &[], &[el, th], std::slice::from_ref(&unk), sp)?
                .1[0];
        }
        b.set_region_results(root_rs, &[cv])?;

        // 2. Tagged tuple switch (`TupleGet(0)` -> `Eq` across 4 keys -> `br_table`).
        let (fid_ts, root_ts, pts) = b.begin_function(
            interner.intern("tup_sw"),
            &[ParamSpec::new(unk.clone())],
            true,
            sp,
        )?;
        let mut cur_t = root_ts;
        let mut chain_t = Vec::new();
        for k in 0..4_i64 {
            let (_, e0) = b.emit_prim(cur_t, PrimOp::TupleGet(0), &[pts[0]], unk.clone(), sp)?;
            let (_, ck) =
                b.emit_const(cur_t, ConstVal::Int(Int::from(k)), bounded_int(k, k), sp)?;
            let (_, pr) = b.emit_prim(cur_t, PrimOp::Eq, &[e0, ck], bf.clone(), sp)?;
            let (th, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (el, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, rv) = b.emit_const(th, ConstVal::Int(Int::from(k + 10)), unk.clone(), sp)?;
            b.set_region_results(th, &[rv])?;
            chain_t.push((cur_t, pr, el, th));
            cur_t = el;
        }
        let (_, dtv) = b.emit_const(cur_t, ConstVal::Int(Int::from(-3)), unk.clone(), sp)?;
        b.set_region_results(cur_t, &[dtv])?;
        let mut cvt = dtv;
        while let Some((ow, pr, el, th)) = chain_t.pop() {
            b.set_region_results(el, &[cvt])?;
            cvt = b
                .emit_gamma(ow, pr, &[], &[el, th], std::slice::from_ref(&unk), sp)?
                .1[0];
        }
        b.set_region_results(root_ts, &[cvt])?;

        // 3. RecordMake + RecordWith (Perceus in-place reuse + width insert) + IsAnyAtom.
        let (fid_rw, root_rw, prw) = b.begin_function(
            interner.intern("rec_ops"),
            &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
            true,
            sp,
        )?;
        let (_, k_tag) = b.emit_const(
            root_rw,
            ConstVal::Atom(f_tag),
            EdgeFact::typed(ZirType::Atom(Some(f_tag))),
            sp,
        )?;
        let (_, k_val) = b.emit_const(
            root_rw,
            ConstVal::Atom(f_val),
            EdgeFact::typed(ZirType::Atom(Some(f_val))),
            sp,
        )?;
        let (_, rec0) = b.emit_prim(
            root_rw,
            PrimOp::RecordMake,
            &[k_tag, prw[0], k_val, prw[1]],
            unk.clone(),
            sp,
        )?;
        let (_, new_v) = b.emit_const(root_rw, ConstVal::Int(Int::from(77)), unk.clone(), sp)?;
        let (_, rec1) = b.emit_prim(
            root_rw,
            PrimOp::RecordWith(f_val),
            &[rec0, new_v],
            unk.clone(),
            sp,
        )?;
        let (_, ext_v) = b.emit_const(
            root_rw,
            ConstVal::Str("ext".to_owned()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )?;
        let (_, rec2) = b.emit_prim(
            root_rw,
            PrimOp::RecordWith(f_ext),
            &[rec1, ext_v],
            unk.clone(),
            sp,
        )?;
        b.set_region_results(root_rw, &[rec2])?;

        let (fid_ia, root_ia, pia) = b.begin_function(
            interner.intern("is_atom_fn"),
            &[
                ParamSpec::new(unk.clone()),
                ParamSpec::new(bounded_int(0, 10)),
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(tags[0])))),
            ],
            true,
            sp,
        )?;
        let (_, b0) = b.emit_prim(root_ia, PrimOp::IsAnyAtom, &[pia[0]], bf.clone(), sp)?;
        let (_, b1) = b.emit_prim(root_ia, PrimOp::IsAnyAtom, &[pia[1]], bf.clone(), sp)?;
        let (_, b2) = b.emit_prim(root_ia, PrimOp::IsAnyAtom, &[pia[2]], bf, sp)?;
        let (_, tup_b) = b.emit_prim(root_ia, PrimOp::TupleMake, &[b0, b1, b2], unk, sp)?;
        b.set_region_results(root_ia, &[tup_b])?;

        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        let clif = dump_module_clif(&m, &rc, AtomTable::default(), OptLevel::Speed, true)?;
        assert!(clif.contains("br_table"));
        assert!(clif.contains("load.i64 notrap aligned readonly"));

        let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
        let mut rt = RtContext::default();
        for (idx, &tsym) in tags.iter().enumerate() {
            let r = rt
                .heap
                .alloc_record(&[(f_tag.0, Word::atom(tsym.0)), (f_val.0, Word::int(5))])?;
            assert_eq!(
                jit.call_func(fid_rs, &mut rt, &[r])?,
                Word::int((idx as i64) * 100 + 5)
            );
            rt.heap.dec_rc(r)?;
        }
        let tup = rt.heap.alloc_tuple(&[Word::int(2), Word::int(9)])?;
        assert_eq!(jit.call_func(fid_ts, &mut rt, &[tup])?, Word::int(12));
        rt.heap.dec_rc(tup)?;

        let allocs_before = rt.heap.stats().total_allocs;
        let out_rec = jit.call_func(fid_rw, &mut rt, &[Word::atom(tags[1].0), Word::int(1)])?;
        assert_eq!(rt.heap.stats().total_allocs, allocs_before + 2);
        assert_eq!(rt.heap.record_get(out_rec, f_val.0)?, Word::int(77));
        assert!(format_word_canonical(&rt, out_rec).starts_with("record:{"));
        let out_rec2 = jit.call_func(fid_rw, &mut rt, &[Word::atom(tags[1].0), Word::int(2)])?;
        assert!(word_surface_eq(&rt, out_rec, out_rec2));
        rt.heap.dec_rc(out_rec)?;
        rt.heap.dec_rc(out_rec2)?;

        let ia_res = jit.call_func(
            fid_ia,
            &mut rt,
            &[Word::atom(tags[0].0), Word::int(3), Word::atom(tags[0].0)],
        )?;
        assert_eq!(
            format_word_canonical(&rt, ia_res),
            "tuple:(bool:true,bool:false,bool:true)"
        );
        rt.heap.dec_rc(ia_res)?;

        let ia_rec = rt.heap.alloc_record(&[(f_val.0, Word::int(1))])?;
        let ia_res2 = jit.call_func(
            fid_ia,
            &mut rt,
            &[ia_rec, Word::int(3), Word::atom(tags[0].0)],
        )?;
        assert_eq!(
            format_word_canonical(&rt, ia_res2),
            "tuple:(bool:false,bool:false,bool:true)"
        );
        rt.heap.dec_rc(ia_rec)?;
        rt.heap.dec_rc(ia_res2)?;

        let mut deep_a = Word::int(0);
        let mut deep_b = Word::int(0);
        for i in 0..2_000_i64 {
            let na = rt.heap.alloc_record(&[(1, Word::int(i)), (2, deep_a)])?;
            let nb = rt.heap.alloc_record(&[(1, Word::int(i)), (2, deep_b)])?;
            rt.heap.dec_rc(deep_a)?;
            rt.heap.dec_rc(deep_b)?;
            deep_a = na;
            deep_b = nb;
        }
        assert!(word_surface_eq(&rt, deep_a, deep_b));
        assert!(!format_word_canonical(&rt, deep_a).is_empty());
        rt.heap.dec_rc(deep_a)?;
        rt.heap.dec_rc(deep_b)?;
        assert_eq!(rt.heap.live_objects(), 0);
        assert_eq!(
            Word::atom(builtin_atom::TYPE_MISMATCH).as_atom(),
            Some(builtin_atom::TYPE_MISMATCH)
        );
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn one_arm_multi_key_or_pattern_on_unique_heap_scrutinee_avoids_uaf() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let bf = EdgeFact::typed(ZirType::Bool);
        let unk = EdgeFact::unknown();
        let ta = interner.intern("a");
        let tb = interner.intern("b");
        let tc = interner.intern("c");
        let f_tag = interner.intern("tag");

        // 1. Unique rc==1 heap AtomPayload in 1-arm 3-key or-pattern (#a | #b | #c -> 1, _ -> 0)
        //    where neither arm uses scrutinee (pred0.post frees it before Gamma0).
        let (fid_atom, ra, _) = b.begin_function(interner.intern("or_atom"), &[], true, sp)?;
        b.set_entry(fid_atom);
        let (_, one) = b.emit_const(ra, ConstVal::Int(Int::from(1)), unk.clone(), sp)?;
        let (_, atom_s) = b.emit_prim(ra, PrimOp::AtomWrap(ta), &[one], unk.clone(), sp)?;
        let (_, pa) = b.emit_prim(ra, PrimOp::AtomIs(ta), &[atom_s], bf.clone(), sp)?;
        let (_, pb) = b.emit_prim(ra, PrimOp::AtomIs(tb), &[atom_s], bf.clone(), sp)?;
        let (_, pc) = b.emit_prim(ra, PrimOp::AtomIs(tc), &[atom_s], bf.clone(), sp)?;
        let (_, p1) = b.emit_prim(ra, PrimOp::Or, &[pa, pb], bf.clone(), sp)?;
        let (_, p2) = b.emit_prim(ra, PrimOp::Or, &[p1, pc], bf.clone(), sp)?;
        let (t0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, v1) = b.emit_const(t0, ConstVal::Int(Int::from(1)), unk.clone(), sp)?;
        b.set_region_results(t0, &[v1])?;
        let (e0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, v0) = b.emit_const(e0, ConstVal::Int(Int::from(0)), unk.clone(), sp)?;
        b.set_region_results(e0, &[v0])?;
        let (_, ga) = b.emit_gamma(ra, p2, &[], &[e0, t0], std::slice::from_ref(&unk), sp)?;
        b.set_region_results(ra, &[ga[0]])?;

        // 2. Unique rc==1 heap Record in 1-arm 3-key or-pattern on RecordGet(tag).
        let (fid_rec, rr, _) = b.begin_function(interner.intern("or_rec"), &[], true, sp)?;
        let (_, kt) = b.emit_const(
            rr,
            ConstVal::Atom(f_tag),
            EdgeFact::typed(ZirType::Atom(Some(f_tag))),
            sp,
        )?;
        let (_, va) = b.emit_const(
            rr,
            ConstVal::Atom(ta),
            EdgeFact::typed(ZirType::Atom(Some(ta))),
            sp,
        )?;
        let (_, rec_s) = b.emit_prim(rr, PrimOp::RecordMake, &[kt, va], unk.clone(), sp)?;
        let (_, ft) = b.emit_prim(rr, PrimOp::RecordGet(f_tag), &[rec_s], unk.clone(), sp)?;
        let (_, rpa) = b.emit_prim(rr, PrimOp::AtomIs(ta), &[ft], bf.clone(), sp)?;
        let (_, rpb) = b.emit_prim(rr, PrimOp::AtomIs(tb), &[ft], bf.clone(), sp)?;
        let (_, rpc) = b.emit_prim(rr, PrimOp::AtomIs(tc), &[ft], bf.clone(), sp)?;
        let (_, rp1) = b.emit_prim(rr, PrimOp::Or, &[rpa, rpb], bf.clone(), sp)?;
        let (_, rp2) = b.emit_prim(rr, PrimOp::Or, &[rp1, rpc], bf, sp)?;
        let (rt0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, rv1) = b.emit_const(rt0, ConstVal::Int(Int::from(1)), unk.clone(), sp)?;
        b.set_region_results(rt0, &[rv1])?;
        let (re0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, rv0) = b.emit_const(re0, ConstVal::Int(Int::from(0)), unk.clone(), sp)?;
        b.set_region_results(re0, &[rv0])?;
        let (_, gr) = b.emit_gamma(rr, rp2, &[], &[re0, rt0], &[unk], sp)?;
        b.set_region_results(rr, &[gr[0]])?;

        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
        let mut rt = RtContext::default();
        assert_eq!(jit.call_func(fid_atom, &mut rt, &[])?, Word::int(1));
        assert_eq!(jit.call_func(fid_rec, &mut rt, &[])?, Word::int(1));
        assert_eq!(rt.heap.live_objects(), 0);
        assert_eq!(rt.heap.stats().live_bytes, 0);
        Ok(())
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "invoking finalized JIT entry wrapper to verify first-arm-wins duplicate ElseHandle dispatch"
)]
fn else_switch_duplicate_atom_keeps_first_arm_with_zero_leaks() -> TestRes {
    use cranelift_codegen::settings::{self, Configurable};
    use cranelift_jit::{JITBuilder, JITModule};
    use cranelift_module::default_libcall_names;
    use zed_codegen::proof_opts::analyze_module_opts;
    use zed_codegen::rt_symbols::{declare_rt_symbols, register_rt_symbols};
    use zed_codegen::ssa_lower::lower_module;
    use zed_zir::ElseArm;

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let unk = EdgeFact::unknown();
    let (ta, tb, tc) = (
        interner.intern("dup_a"),
        interner.intern("dup_b"),
        interner.intern("dup_c"),
    );

    let (fid, root, params) = b.begin_function(
        interner.intern("dup_else"),
        &[ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (ebody, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(ebody, &[params[0]])?;
    let mut earms = Vec::new();
    for (idx, sym) in [ta, tb, tc].into_iter().enumerate() {
        let (hr, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(sym))))],
        )?;
        let (_, hv) = b.emit_const(
            hr,
            ConstVal::Int(Int::from((idx as i64 + 1) * 10)),
            unk.clone(),
            sp,
        )?;
        b.set_region_results(hr, &[hv])?;
        earms.push(ElseArm {
            atom: sym,
            handler: hr,
        });
    }
    let (_, eout) = b.emit_else_handle(root, ebody, &earms, None, &[], &[unk], sp)?;
    b.set_region_results(root, &[eout[0]])?;

    let mut m = b.finish();
    let rc = plan_module_rc(&m)?;
    // Rewrite arm 2 to duplicate `ta` (`#dup_a -> 10, #dup_b -> 20, #dup_a -> 30`) and lower directly.
    m.else_arm_pool[2].atom = ta;
    let opt = analyze_module_opts(&m, &rc, true);
    let mut fb = settings::builder();
    fb.set("opt_level", "speed")?;
    let isa = cranelift_native::builder()?.finish(settings::Flags::new(fb))?;
    let mut jb = JITBuilder::with_isa(isa, default_libcall_names());
    register_rt_symbols(&mut jb);
    let mut jit = JITModule::new(jb);
    let rt_syms = declare_rt_symbols(&mut jit)?;
    let atoms = Box::new(AtomTable::default());
    let atoms_ptr = (&raw const *atoms) as usize as i64;
    let lowered = lower_module(&m, &rc, &opt, &mut jit, rt_syms, *atoms, atoms_ptr)?;
    jit.finalize_definitions()?;
    let wrap_ptr = jit.get_finalized_function(lowered.funcs.get(fid).ok_or("missing")?.wrapper_id);
    let mut rt = RtContext::default();
    // SAFETY: `wrap_ptr` is the finalized C-ABI `zed_entry_0(ctx, args, len) -> Word` wrapper.
    unsafe {
        let entry: unsafe extern "C" fn(*mut RtContext, *const Word, usize) -> Word =
            std::mem::transmute(wrap_ptr);
        let bare = [Word::atom(ta.0)];
        assert_eq!(entry(&raw mut rt, bare.as_ptr(), 1), Word::int(10));
        let s = rt.heap.alloc_rope_str("pay")?;
        let pay = rt.heap.alloc_atom_payload(ta.0, s)?;
        rt.heap.dec_rc(s)?;
        let args = [pay];
        assert_eq!(entry(&raw mut rt, args.as_ptr(), 1), Word::int(10));
        rt.heap.dec_rc(pay)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}
