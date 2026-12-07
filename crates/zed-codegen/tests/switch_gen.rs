//! Direct Cranelift CLIF IR inspection (`br_table` & balanced `icmp slt`)
//! and RC-preserving switch collapsing tests for `R2-02` `switch-gen`.

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ModuleRcPlan,
    ParamSpec, PrimOp, RegionKind, ValueId, ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_int(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn build_int_match_module(
    keys: &[i64],
    boxed: bool,
    with_outer_heap: bool,
) -> Result<(ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let p_fact = if boxed {
        EdgeFact::unknown()
    } else {
        bounded_int(i64::MIN, i64::MAX)
    };
    let (fid, root, params) =
        b.begin_function(interner.intern("sw"), &[ParamSpec::new(p_fact)], true, sp)?;
    b.set_entry(fid);
    let scrut = params[0];
    let outer_str = if with_outer_heap {
        Some(
            b.emit_const(
                root,
                ConstVal::Str("outer-heap-owned".to_owned()),
                EdgeFact::typed(ZirType::Str),
                sp,
            )?
            .1,
        )
    } else {
        None
    };

    let mut pending = Vec::with_capacity(keys.len());
    let mut cur = root;
    for (idx, &k) in keys.iter().enumerate() {
        let (_, ck) = b.emit_const(cur, ConstVal::Int(Int::from(k)), bounded_int(k, k), sp)?;
        let eq_args = if idx % 2 == 1 {
            [ck, scrut]
        } else {
            [scrut, ck]
        };
        let (_, pred) = b.emit_prim(
            cur,
            PrimOp::Eq,
            &eq_args,
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (then_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (else_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let res_v = if idx == 0
            && let Some(s) = outer_str
        {
            let (_, tup) = b.emit_prim(then_r, PrimOp::TupleMake, &[s], EdgeFact::unknown(), sp)?;
            b.emit_prim(then_r, PrimOp::ArrayLen, &[tup], EdgeFact::unknown(), sp)?
                .1
        } else {
            let rv = (idx as i64) * 10 + 1;
            b.emit_const(
                then_r,
                ConstVal::Int(Int::from(rv)),
                EdgeFact::unknown(),
                sp,
            )?
            .1
        };
        b.set_region_results(then_r, &[res_v])?;
        pending.push((cur, pred, else_r, then_r));
        cur = else_r;
    }
    let (_, def_v) = b.emit_const(cur, ConstVal::Int(Int::from(-999)), EdgeFact::unknown(), sp)?;
    b.set_region_results(cur, &[def_v])?;

    let mut cur_val = def_v;
    while let Some((owner, pred, else_r, then_r)) = pending.pop() {
        b.set_region_results(else_r, &[cur_val])?;
        cur_val = b
            .emit_gamma(
                owner,
                pred,
                &[],
                &[else_r, then_r],
                &[EdgeFact::unknown()],
                sp,
            )?
            .1[0];
    }
    b.set_region_results(root, &[cur_val])?;
    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    Ok((module, rc))
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn dense_32_arm_int_and_negative_range_emit_br_table_with_zero_leaks() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let keys: Vec<i64> = (0..32).collect();
        let (m_unboxed, rc_unboxed) = build_int_match_module(&keys, false, false)?;
        let clif = dump_module_clif(
            &m_unboxed,
            &rc_unboxed,
            AtomTable::default(),
            OptLevel::Speed,
            true,
        )?;
        assert!(
            clif.contains("load.i64 notrap aligned readonly") && !clif.contains("br_table"),
            "expected dense pure-constant int switch to emit readonly .rodata LUT load:\n{clif}"
        );

        let jit = JitModule::compile(&m_unboxed, &rc_unboxed, JitConfig::default())?;
        let fid = m_unboxed.entry.ok_or("missing entry")?;
        let mut rt = RtContext::default();
        for k in 0..32_i64 {
            assert_eq!(
                jit.call_func(fid, &mut rt, &[Word::int(k)])?,
                Word::int(k * 10 + 1)
            );
        }
        for miss in [-1, 32, i64::MIN, i64::MAX] {
            assert_eq!(
                jit.call_func(fid, &mut rt, &[Word::int(miss)])?,
                Word::int(-999)
            );
        }
        assert_eq!(rt.heap.live_objects(), 0);

        let neg_keys: Vec<i64> = (-16..16).collect();
        let (m_boxed, rc_boxed) = build_int_match_module(&neg_keys, true, true)?;
        let clif_box = dump_module_clif(
            &m_boxed,
            &rc_boxed,
            AtomTable::default(),
            OptLevel::Speed,
            true,
        )?;
        assert!(clif_box.contains("br_table"));

        let jit_box = JitModule::compile(&m_boxed, &rc_boxed, JitConfig::default())?;
        let fid_box = m_boxed.entry.ok_or("missing entry")?;
        for (idx, &k) in neg_keys.iter().enumerate() {
            let got = jit_box.call_func(fid_box, &mut rt, &[Word::int(k)])?;
            let expect = if idx == 0 { 1 } else { (idx as i64) * 10 + 1 };
            assert_eq!(got, Word::int(expect), "key={k}");
        }
        let non_int = rt.heap.alloc_rope_str("not-an-int")?;
        assert_eq!(
            jit_box.call_func(fid_box, &mut rt, &[non_int])?,
            Word::int(-999)
        );
        rt.heap.dec_rc(non_int)?;
        assert_eq!(rt.heap.live_objects(), 0);
        assert_eq!(rt.heap.stats().live_bytes, 0);
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn sparse_switch_emits_balanced_binary_split_without_br_table() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let sparse = [0, 10_000, 20_000, 30_000, 40_000, 50_000];
        let (m, rc) = build_int_match_module(&sparse, false, false)?;
        let clif = dump_module_clif(&m, &rc, AtomTable::default(), OptLevel::Speed, true)?;
        assert!(!clif.contains("br_table"));
        assert!(clif.contains("icmp slt"));

        let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
        let fid = m.entry.ok_or("missing entry")?;
        let mut rt = RtContext::default();
        for (idx, &k) in sparse.iter().enumerate() {
            assert_eq!(
                jit.call_func(fid, &mut rt, &[Word::int(k)])?,
                Word::int((idx as i64) * 10 + 1)
            );
        }
        for miss in [-5, 5_000, 25_000, 99_999] {
            assert_eq!(
                jit.call_func(fid, &mut rt, &[Word::int(miss)])?,
                Word::int(-999)
            );
        }
        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn atom_close_guard_or_pattern_nway_gamma_and_else_handle_emit_br_table() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let bf = EdgeFact::typed(ZirType::Bool);
        let unk = EdgeFact::unknown();
        let tags: Vec<SymId> = (0..6).map(|i| interner.intern(&format!("t{i}"))).collect();

        // 1. Atom switch with Or-pattern, shadowed duplicate key, and CloseGuard payloads.
        let (fid_a, root_a, pa) = b.begin_function(
            interner.intern("atom_sw"),
            &[ParamSpec::new(unk.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid_a);
        let scrut = pa[0];
        let (_, p_t0) = b.emit_prim(root_a, PrimOp::AtomIs(tags[0]), &[scrut], bf.clone(), sp)?;
        let (_, p_t1) = b.emit_prim(root_a, PrimOp::AtomIs(tags[1]), &[scrut], bf.clone(), sp)?;
        let (_, p_or) = b.emit_prim(root_a, PrimOp::Or, &[p_t0, p_t1], bf.clone(), sp)?;
        let (then0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (else0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, v0) = b.emit_const(then0, ConstVal::Int(Int::from(100)), unk.clone(), sp)?;
        b.set_region_results(then0, &[v0])?;

        let (_, dup_p) = b.emit_prim(else0, PrimOp::AtomIs(tags[0]), &[scrut], bf.clone(), sp)?;
        let (then_dup, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (else_dup, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, v_dup) = b.emit_const(then_dup, ConstVal::Int(Int::from(999)), unk.clone(), sp)?;
        b.set_region_results(then_dup, &[v_dup])?;

        let mut cur = else_dup;
        let mut chain: Vec<(
            zed_zir::RegionId,
            ValueId,
            zed_zir::RegionId,
            zed_zir::RegionId,
        )> = vec![
            (root_a, p_or, else0, then0),
            (else0, dup_p, else_dup, then_dup),
        ];
        for (offset, &tag_sym) in tags[2..5].iter().enumerate() {
            let (_, tp) = b.emit_prim(cur, PrimOp::AtomIs(tag_sym), &[scrut], bf.clone(), sp)?;
            let (f_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, fv) = b.emit_const(f_r, ConstVal::Bool(false), bf.clone(), sp)?;
            b.set_region_results(f_r, &[fv])?;
            let (sub_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let _ = b.emit_prim(sub_r, PrimOp::AtomPayload, &[scrut], unk.clone(), sp)?;
            let (_, tv) = b.emit_const(sub_r, ConstVal::Bool(true), bf.clone(), sp)?;
            b.set_region_results(sub_r, &[tv])?;
            let (_, cg) =
                b.emit_gamma(cur, tp, &[], &[f_r, sub_r], std::slice::from_ref(&bf), sp)?;
            let (th, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (el, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, pay) = b.emit_prim(th, PrimOp::AtomPayload, &[scrut], unk.clone(), sp)?;
            let (_, k) = b.emit_const(
                th,
                ConstVal::Int(Int::from((offset as i64) + 1)),
                unk.clone(),
                sp,
            )?;
            let (_, sum) = b.emit_prim(th, PrimOp::Add, &[pay, k], unk.clone(), sp)?;
            b.set_region_results(th, &[sum])?;
            chain.push((cur, cg[0], el, th));
            cur = el;
        }
        let (_, def_a) = b.emit_const(cur, ConstVal::Int(Int::from(-1)), unk.clone(), sp)?;
        b.set_region_results(cur, &[def_a])?;
        let mut cv = def_a;
        while let Some((ow, pr, el, th)) = chain.pop() {
            b.set_region_results(el, &[cv])?;
            cv = b
                .emit_gamma(ow, pr, &[], &[el, th], std::slice::from_ref(&unk), sp)?
                .1[0];
        }
        b.set_region_results(root_a, &[cv])?;

        // 2. Direct 5-way Gamma -> `br_table`.
        let (fid_n, root_n, pn) = b.begin_function(
            interner.intern("nway"),
            &[ParamSpec::new(bounded_int(0, 10))],
            true,
            sp,
        )?;
        let mut n_brs = Vec::new();
        for i in 0..5_i64 {
            let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, v) = b.emit_const(
                br,
                ConstVal::Int(Int::from(i * 11)),
                bounded_int(0, 100),
                sp,
            )?;
            b.set_region_results(br, &[v])?;
            n_brs.push(br);
        }
        let (_, n_out) = b.emit_gamma(root_n, pn[0], &[], &n_brs, &[bounded_int(0, 100)], sp)?;
        b.set_region_results(root_n, &[n_out[0]])?;

        // 3. Multi-arm ElseHandle (4 atom arms + duplicate shadowed arm + default) -> `br_table`.
        let (fid_e, root_e, pe) = b.begin_function(
            interner.intern("else_sw"),
            &[ParamSpec::new(unk.clone())],
            true,
            sp,
        )?;
        let (ebody, _) = b.create_region(RegionKind::ElseBody, &[])?;
        b.set_region_results(ebody, &[pe[0]])?;
        let mut earms = Vec::new();
        for (idx, &sym) in tags[0..4].iter().enumerate() {
            let (hr, _) = b.create_region(
                RegionKind::ElseHandler,
                &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(sym))))],
            )?;
            let (_, hv) = b.emit_const(
                hr,
                ConstVal::Int(Int::from((idx as i64) + 50)),
                unk.clone(),
                sp,
            )?;
            b.set_region_results(hr, &[hv])?;
            earms.push(ElseArm {
                atom: sym,
                handler: hr,
            });
        }

        let (edef, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
        )?;
        let (_, dv) = b.emit_const(edef, ConstVal::Int(Int::from(99)), unk.clone(), sp)?;
        b.set_region_results(edef, &[dv])?;
        let (_, eout) = b.emit_else_handle(root_e, ebody, &earms, Some(edef), &[], &[unk], sp)?;
        b.set_region_results(root_e, &[eout[0]])?;

        let m = b.finish();
        let rc = plan_module_rc(&m)?;
        let clif = dump_module_clif(&m, &rc, AtomTable::default(), OptLevel::Speed, true)?;
        assert!(clif.matches("br_table").count() >= 3);

        let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
        let mut rt = RtContext::default();
        assert_eq!(
            jit.call_func(fid_a, &mut rt, &[Word::atom(tags[0].0)])?,
            Word::int(100)
        );
        assert_eq!(
            jit.call_func(fid_a, &mut rt, &[Word::atom(tags[1].0)])?,
            Word::int(100)
        );
        let pay_t2 = rt.heap.alloc_atom_payload(tags[2].0, Word::int(41))?;
        assert_eq!(jit.call_func(fid_a, &mut rt, &[pay_t2])?, Word::int(42));
        rt.heap.dec_rc(pay_t2)?;
        assert_eq!(
            jit.call_func(fid_a, &mut rt, &[Word::int(7)])?,
            Word::int(-1)
        );
        for i in 0..5_i64 {
            assert_eq!(
                jit.call_func(fid_n, &mut rt, &[Word::int(i)])?,
                Word::int(i * 11)
            );
        }
        assert_eq!(
            jit.call_func(fid_n, &mut rt, &[Word::int(9)])?,
            Word::int(44)
        );
        assert_eq!(
            jit.call_func(fid_e, &mut rt, &[Word::atom(tags[0].0)])?,
            Word::int(50)
        );
        assert_eq!(
            jit.call_func(fid_e, &mut rt, &[Word::atom(tags[2].0)])?,
            Word::int(52)
        );
        assert_eq!(
            jit.call_func(fid_e, &mut rt, &[Word::atom(tags[5].0)])?,
            Word::int(99)
        );
        assert_eq!(
            jit.call_func(fid_e, &mut rt, &[Word::int(12)])?,
            Word::int(12)
        );
        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn extreme_i64_bounds_and_f64_scrutinee_switches_dispatch_cleanly() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        // 1. Extreme i64::MIN / i64::MAX switch keys (unboxed & boxed) must not overflow range math.
        let extreme_keys = [i64::MIN, i64::MIN + 1, -1, 0, 1, i64::MAX - 1, i64::MAX];
        for boxed in [false, true] {
            let (m, rc) = build_int_match_module(&extreme_keys, boxed, false)?;
            let clif = dump_module_clif(&m, &rc, AtomTable::default(), OptLevel::Speed, true)?;
            assert!(
                !clif.contains("br_table"),
                "extreme i64::MIN..=i64::MAX span must use binary split, not br_table"
            );
            assert!(
                clif.contains("icmp slt") || clif.contains("icmp.i64 slt"),
                "expected binary split `icmp[.i64] slt` for boxed={boxed}, got:\n{clif}"
            );
            let jit = JitModule::compile(&m, &rc, JitConfig::default())?;
            let fid = m.entry.ok_or("missing extreme switch entry")?;
            let mut rt = RtContext::default();
            for (idx, &k) in extreme_keys.iter().enumerate() {
                assert_eq!(
                    jit.call_func(fid, &mut rt, &[Word::int(k)])?,
                    Word::int((idx as i64) * 10 + 1),
                    "boxed={boxed} key={k}"
                );
            }
            for miss in [i64::MIN + 2, -2, 2, 42, i64::MAX - 2] {
                assert_eq!(
                    jit.call_func(fid, &mut rt, &[Word::int(miss)])?,
                    Word::int(-999),
                    "boxed={boxed} miss={miss}"
                );
            }
            assert_eq!(rt.heap.live_objects(), 0);
        }

        // 2. f64 scrutinee switch chain (`0.0`, `1.5`, `-2.25`, default) preserves IEEE-754 semantics
        //    (`-0.0 == 0.0`, `NaN != anything` -> default, `+inf` -> default).
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let f64_f = EdgeFact::typed(ZirType::F64);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let unk = EdgeFact::unknown();
        let (fid_f, root_f, pf) = b.begin_function(
            interner.intern("f64_sw"),
            &[ParamSpec::new(f64_f.clone())],
            true,
            sp,
        )?;
        b.set_entry(fid_f);
        let f_keys = [0.0f64, 1.5f64, -2.25f64];
        let mut pending = Vec::with_capacity(f_keys.len());
        let mut cur = root_f;
        for (idx, &k) in f_keys.iter().enumerate() {
            let (_, ck) = b.emit_const(
                cur,
                ConstVal::F64(zed_num::CanonF64::new(k)),
                f64_f.clone(),
                sp,
            )?;
            let (_, pred) = b.emit_prim(cur, PrimOp::Eq, &[pf[0], ck], bool_f.clone(), sp)?;
            let (then_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (else_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, rv) = b.emit_const(
                then_r,
                ConstVal::Int(Int::from((idx as i64) * 10 + 1)),
                unk.clone(),
                sp,
            )?;
            b.set_region_results(then_r, &[rv])?;
            pending.push((cur, pred, else_r, then_r));
            cur = else_r;
        }
        let (_, def_v) = b.emit_const(cur, ConstVal::Int(Int::from(-999)), unk.clone(), sp)?;
        b.set_region_results(cur, &[def_v])?;
        let mut cur_val = def_v;
        while let Some((owner, pred, else_r, then_r)) = pending.pop() {
            b.set_region_results(else_r, &[cur_val])?;
            cur_val = b
                .emit_gamma(
                    owner,
                    pred,
                    &[],
                    &[else_r, then_r],
                    std::slice::from_ref(&unk),
                    sp,
                )?
                .1[0];
        }
        b.set_region_results(root_f, &[cur_val])?;
        let mf = b.finish();
        let rcf = plan_module_rc(&mf)?;
        let clif_f = dump_module_clif(&mf, &rcf, AtomTable::default(), OptLevel::Speed, true)?;
        assert!(
            !clif_f.contains("br_table"),
            "f64 equality switch must not lower to integer br_table"
        );
        let jit_f = JitModule::compile(&mf, &rcf, JitConfig::default())?;
        let mut rt = RtContext::default();
        assert_eq!(
            jit_f.call_func(fid_f, &mut rt, &[Word::f64(0.0)])?,
            Word::int(1)
        );
        assert_eq!(
            jit_f.call_func(fid_f, &mut rt, &[Word::f64(-0.0)])?,
            Word::int(1)
        );
        assert_eq!(
            jit_f.call_func(fid_f, &mut rt, &[Word::f64(1.5)])?,
            Word::int(11)
        );
        assert_eq!(
            jit_f.call_func(fid_f, &mut rt, &[Word::f64(-2.25)])?,
            Word::int(21)
        );
        assert_eq!(
            jit_f.call_func(fid_f, &mut rt, &[Word::f64(f64::NAN)])?,
            Word::int(-999)
        );
        assert_eq!(
            jit_f.call_func(fid_f, &mut rt, &[Word::f64(f64::INFINITY)])?,
            Word::int(-999)
        );
        assert_eq!(
            jit_f.call_func(fid_f, &mut rt, &[Word::f64(3.25)])?,
            Word::int(-999)
        );
        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    }
}
