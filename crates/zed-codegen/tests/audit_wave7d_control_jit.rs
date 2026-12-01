//! Wave 7d Part 2 regression tests for control-flow soundness, forward taint
//! propagation, safe JIT closure/argument boundaries, and compiler invariant checks.

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_i64(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn compile_pair(
    module: &ZirModule,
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
fn boxed_gamma_selector_propagates_atoms_rejects_wrong_tags_and_drops_owned_inputs() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let err_sym = interner.intern("boom");
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let str_f = EdgeFact::typed(ZirType::Str);
        let unk = EdgeFact::unknown();

        let (fid, rid, p) = b.begin_function(
            interner.intern("gamma_sel_check"),
            &[
                ParamSpec::new(unk.clone()),
                ParamSpec::new(str_f.clone()),
                ParamSpec::new(str_f.clone()),
            ],
            true,
            sp,
        )?;
        let (b0, bp0) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f.clone())])?;
        let (_, c0) = b.emit_prim(b0, PrimOp::Add, &[bp0[0], p[2]], str_f.clone(), sp)?;
        b.set_region_results(b0, &[c0])?;
        let (b1, bp1) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f.clone())])?;
        let (_, c1) = b.emit_prim(b1, PrimOp::Add, &[p[2], bp1[0]], str_f.clone(), sp)?;
        b.set_region_results(b1, &[c1])?;
        let (_, g) = b.emit_gamma(rid, p[0], &[p[1]], &[b0, b1], &[bounded_i64(0, 10)], sp)?;
        b.set_region_results(rid, &[g[0]])?;

        // Unboxed Atom and F64 selector short-circuit coverage.
        let (fid_atom, rid_atom, pa) = b.begin_function(
            interner.intern("gamma_atom_sel"),
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(err_sym)))),
                ParamSpec::new(str_f.clone()),
            ],
            true,
            sp,
        )?;
        let (ab0, abp0) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f.clone())])?;
        b.set_region_results(ab0, &[abp0[0]])?;
        let (ab1, abp1) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f.clone())])?;
        b.set_region_results(ab1, &[abp1[0]])?;
        let (_, ag) = b.emit_gamma(
            rid_atom,
            pa[0],
            &[pa[1]],
            &[ab0, ab1],
            std::slice::from_ref(&str_f),
            sp,
        )?;
        b.set_region_results(rid_atom, &[ag[0]])?;

        let (fid_f64, rid_f64, pf) = b.begin_function(
            interner.intern("gamma_f64_sel"),
            &[ParamSpec::new(EdgeFact::typed(ZirType::F64))],
            true,
            sp,
        )?;
        let (fb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, fc0) = b.emit_const(fb0, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
        b.set_region_results(fb0, &[fc0])?;
        let (fb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, fc1) = b.emit_const(fb1, ConstVal::Int(Int::from(2)), bounded_i64(2, 2), sp)?;
        b.set_region_results(fb1, &[fc1])?;
        let (_, fg) = b.emit_gamma(rid_f64, pf[0], &[], &[fb0, fb1], &[bounded_i64(1, 2)], sp)?;
        b.set_region_results(rid_f64, &[fg[0]])?;

        let module = b.finish();
        let (jit_on, jit_off) = compile_pair(&module, atoms)?;
        let mut rt = RtContext::default();

        for jit in [&jit_on, &jit_off] {
            let s1 = rt.heap.alloc_rope_str("fwd")?;
            let s2 = rt.heap.alloc_rope_str("outer")?;

            // 1. Bare failure atom selector propagates unchanged.
            let r_so = jit.call_func(fid, &mut rt, &[Word::atom(atoms.stack_overflow), s1, s2])?;
            assert_eq!(r_so, Word::atom(atoms.stack_overflow));

            // 2. Heap payload atom selector propagates with proper RC and drops owned fwd/outer strings.
            let pay_msg = rt.heap.alloc_rope_str("payload")?;
            let heap_atom = rt.heap.alloc_atom_payload(err_sym.0, pay_msg)?;
            rt.heap.dec_rc(pay_msg)?;
            let r_ha = jit.call_func(fid, &mut rt, &[heap_atom, s1, s2])?;
            assert_eq!(rt.heap.atom_payload_parts(r_ha)?.0, err_sym.0);
            rt.heap.dec_rc(r_ha)?;
            rt.heap.dec_rc(heap_atom)?;

            // 3. Wrong non-atom tags return #typeMismatch and drop owned inputs.
            for bad in [Word::unit(), Word::f64(1.0), s1] {
                let r_bad = jit.call_func(fid, &mut rt, &[bad, s1, s2])?;
                assert_eq!(r_bad, Word::atom(atoms.type_mismatch));
            }

            // 4. Valid bool selector still executes selected branch normally.
            let r_ok = jit.call_func(fid, &mut rt, &[Word::bool(false), s1, s2])?;
            assert_eq!(rt.heap.rope_to_string(r_ok)?, "fwdouter");
            rt.heap.dec_rc(r_ok)?;

            // 5. Unboxed Atom & F64 selectors short-circuit cleanly.
            assert_eq!(
                jit.call_func(fid_atom, &mut rt, &[Word::atom(err_sym.0), s1])?,
                Word::atom(err_sym.0)
            );
            assert_eq!(
                jit.call_func(fid_f64, &mut rt, &[Word::f64(2.5)])?,
                Word::atom(atoms.type_mismatch)
            );

            rt.heap.dec_rc(s1)?;
            rt.heap.dec_rc(s2)?;
            assert_eq!(rt.heap.live_objects(), 0);
        }
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn boxed_theta_condition_terminates_on_failure_atom_and_non_bool_with_zero_leaks() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let err_sym = interner.intern("loopErr");
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let unk = EdgeFact::unknown();
        let str_f = EdgeFact::typed(ZirType::Str);

        // Multi-output Theta where condition is passed as a boxed carried parameter:
        // returning failure atom or non-bool must exit immediately (not infinite loop!)
        // and drop freshly allocated next_carried heap values with zero leaks.
        let (fid, rid, p) = b.begin_function(
            interner.intern("theta_bad_cond"),
            &[ParamSpec::new(unk.clone()), ParamSpec::new(str_f.clone())],
            true,
            sp,
        )?;
        let (tbody, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(unk.clone()), ParamSpec::new(str_f.clone())],
        )?;
        let (_, fresh) =
            b.emit_const(tbody, ConstVal::Str("iter".to_owned()), str_f.clone(), sp)?;
        let (_, next_s) = b.emit_prim(tbody, PrimOp::Add, &[tp[1], fresh], str_f.clone(), sp)?;
        b.set_region_results(tbody, &[tp[0], tp[0], next_s])?;
        let (_, t_out) =
            b.emit_theta(rid, tbody, &[p[0], p[1]], &[unk.clone(), str_f.clone()], sp)?;
        let (_, pair) = b.emit_prim(rid, PrimOp::TupleMake, &[t_out[0], t_out[1]], unk, sp)?;
        b.set_region_results(rid, &[pair])?;

        let module = b.finish();
        let (jit_on, jit_off) = compile_pair(&module, atoms)?;
        let mut rt = RtContext::default();

        for jit in [&jit_on, &jit_off] {
            let init_s = rt.heap.alloc_rope_str("start")?;

            // 1. Bare failure atom terminates immediately and propagates into both outputs.
            let out_so =
                jit.call_func(fid, &mut rt, &[Word::atom(atoms.stack_overflow), init_s])?;
            assert_eq!(
                rt.heap.tuple_items(out_so)?,
                &[
                    Word::atom(atoms.stack_overflow),
                    Word::atom(atoms.stack_overflow)
                ]
            );
            rt.heap.dec_rc(out_so)?;

            // 2. Heap payload failure atom terminates immediately with exact RC retention across 2 outputs.
            let msg = rt.heap.alloc_rope_str("abort")?;
            let ha = rt.heap.alloc_atom_payload(err_sym.0, msg)?;
            rt.heap.dec_rc(msg)?;
            let out_ha = jit.call_func(fid, &mut rt, &[ha, init_s])?;
            let items = rt.heap.tuple_items(out_ha)?;
            assert_eq!(rt.heap.atom_payload_parts(items[0])?.0, err_sym.0);
            assert_eq!(rt.heap.atom_payload_parts(items[1])?.0, err_sym.0);
            rt.heap.dec_rc(out_ha)?;
            rt.heap.dec_rc(ha)?;

            // 3. Non-bool integer condition returns #typeMismatch instead of looping forever.
            let out_tm = jit.call_func(fid, &mut rt, &[Word::int(1), init_s])?;
            assert_eq!(
                rt.heap.tuple_items(out_tm)?,
                &[
                    Word::atom(atoms.type_mismatch),
                    Word::atom(atoms.type_mismatch)
                ]
            );
            rt.heap.dec_rc(out_tm)?;

            // 4. False condition exits normally with next_carried values.
            let out_ok = jit.call_func(fid, &mut rt, &[Word::bool(false), init_s])?;
            let ok_items = rt.heap.tuple_items(out_ok)?;
            assert_eq!(ok_items[0], Word::bool(false));
            assert_eq!(rt.heap.rope_to_string(ok_items[1])?, "startiter");
            rt.heap.dec_rc(out_ok)?;

            rt.heap.dec_rc(init_s)?;
            assert_eq!(rt.heap.live_objects(), 0);
        }
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn taint_propagates_stack_overflow_through_unboxed_ops_helpers_and_closures_and_pure_tail_skips_guard()
-> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let f64_f = EdgeFact::typed(ZirType::F64);
        let bool_f = EdgeFact::typed(ZirType::Bool);

        // Leaf helper: inc_f64(x: f64) -> f64 = x + 1.0 (must become tainted via caller passing guarded call!).
        let (fid_inc, rid_inc, p_inc) = b.begin_function(
            interner.intern("inc_f64"),
            &[ParamSpec::new(f64_f.clone())],
            true,
            sp,
        )?;
        let (_, one_f) = b.emit_const(
            rid_inc,
            ConstVal::F64(zed_num::CanonF64::new(1.0)),
            f64_f.clone(),
            sp,
        )?;
        let (_, sum_f) =
            b.emit_prim(rid_inc, PrimOp::Add, &[p_inc[0], one_f], f64_f.clone(), sp)?;
        b.set_region_results(rid_inc, &[sum_f])?;

        // Non-tail recursive f64 function: rec_f64(n: int[0..=100]) -> f64 = if n == 0 { 0.0 } else { inc_f64(rec_f64(n-1)) }
        let (fid_rec_f, rid_rec_f, p_rf) = b.begin_function(
            interner.intern("rec_f64"),
            &[ParamSpec::new(bounded_i64(0, 100))],
            true,
            sp,
        )?;
        let (_, rz) = b.emit_const(
            rid_rec_f,
            ConstVal::Int(Int::from(0)),
            bounded_i64(0, 0),
            sp,
        )?;
        let (_, r1) = b.emit_const(
            rid_rec_f,
            ConstVal::Int(Int::from(1)),
            bounded_i64(1, 1),
            sp,
        )?;
        let (_, is0) = b.emit_prim(rid_rec_f, PrimOp::Eq, &[p_rf[0], rz], bool_f.clone(), sp)?;
        let (rf_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, rn1) = b.emit_prim(
            rf_rec,
            PrimOp::Sub,
            &[p_rf[0], r1],
            bounded_i64(-1, 100),
            sp,
        )?;
        let (_, rsub) = b.emit_apply(
            rf_rec,
            ApplyTarget::Direct(fid_rec_f),
            &[rn1],
            std::slice::from_ref(&f64_f),
            sp,
        )?;
        let (_, rinc) = b.emit_apply(
            rf_rec,
            ApplyTarget::Direct(fid_inc),
            &[rsub[0]],
            std::slice::from_ref(&f64_f),
            sp,
        )?;
        b.set_region_results(rf_rec, &[rinc[0]])?;
        let (rf_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, zf) = b.emit_const(
            rf_base,
            ConstVal::F64(zed_num::CanonF64::new(0.0)),
            f64_f.clone(),
            sp,
        )?;
        b.set_region_results(rf_base, &[zf])?;
        let (_, rfg) = b.emit_gamma(
            rid_rec_f,
            is0,
            &[],
            &[rf_rec, rf_base],
            std::slice::from_ref(&f64_f),
            sp,
        )?;
        b.set_region_results(rid_rec_f, &[rfg[0]])?;

        // Non-tail bool recursion -> Not(rec_bool(n-1)), plus Mod & Lt & closure capture tests.
        let (fid_not, rid_not, p_not) = b.begin_function(
            interner.intern("rec_not"),
            &[ParamSpec::new(bounded_i64(0, 100))],
            true,
            sp,
        )?;
        let (_, nz) = b.emit_const(rid_not, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
        let (_, n1) = b.emit_const(rid_not, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
        let (_, nis0) = b.emit_prim(rid_not, PrimOp::Eq, &[p_not[0], nz], bool_f.clone(), sp)?;
        let (nb_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, nn1) = b.emit_prim(
            nb_rec,
            PrimOp::Sub,
            &[p_not[0], n1],
            bounded_i64(-1, 100),
            sp,
        )?;
        let (_, nsub) = b.emit_apply(
            nb_rec,
            ApplyTarget::Direct(fid_not),
            &[nn1],
            std::slice::from_ref(&bool_f),
            sp,
        )?;
        let (_, ninv) = b.emit_prim(nb_rec, PrimOp::Not, &[nsub[0]], bool_f.clone(), sp)?;
        b.set_region_results(nb_rec, &[ninv])?;
        let (nb_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, nt) = b.emit_const(nb_base, ConstVal::Bool(true), bool_f.clone(), sp)?;
        b.set_region_results(nb_base, &[nt])?;
        let (_, nfg) = b.emit_gamma(
            rid_not,
            nis0,
            &[],
            &[nb_rec, nb_base],
            std::slice::from_ref(&bool_f),
            sp,
        )?;
        b.set_region_results(rid_not, &[nfg[0]])?;

        // Caller applying Lt, Mod, and closure capture over rec_f64 result.
        let (fid_lt, rid_lt, p_lt) = b.begin_function(
            interner.intern("lt_over_rec"),
            &[ParamSpec::new(bounded_i64(0, 100))],
            true,
            sp,
        )?;
        let (_, rf_v) = b.emit_apply(
            rid_lt,
            ApplyTarget::Direct(fid_rec_f),
            &[p_lt[0]],
            std::slice::from_ref(&f64_f),
            sp,
        )?;
        let (_, five_f) = b.emit_const(
            rid_lt,
            ConstVal::F64(zed_num::CanonF64::new(5.0)),
            f64_f.clone(),
            sp,
        )?;
        let (_, lt_v) = b.emit_prim(rid_lt, PrimOp::Lt, &[rf_v[0], five_f], bool_f.clone(), sp)?;
        b.set_region_results(rid_lt, &[lt_v])?;

        let (fid_clo, rid_clo, p_clo) = b.begin_function(
            interner.intern("clo_over_rec"),
            &[ParamSpec::new(bounded_i64(0, 100))],
            true,
            sp,
        )?;
        let (_, cv) = b.emit_apply(
            rid_clo,
            ApplyTarget::Direct(fid_rec_f),
            &[p_clo[0]],
            std::slice::from_ref(&f64_f),
            sp,
        )?;
        let (lam_r, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f64_f.clone())])?;
        let (_, l1) = b.emit_const(
            lam_r,
            ConstVal::F64(zed_num::CanonF64::new(2.0)),
            f64_f.clone(),
            sp,
        )?;
        let (_, lsum) = b.emit_prim(lam_r, PrimOp::Add, &[lp[0], l1], f64_f.clone(), sp)?;
        b.set_region_results(lam_r, &[lsum])?;
        let (_, clo) = b.emit_lambda(rid_clo, lam_r, 0, 1, &[cv[0]], EdgeFact::unknown(), sp)?;
        let (_, cout) = b.emit_apply(
            rid_clo,
            ApplyTarget::Indirect,
            &[clo],
            std::slice::from_ref(&f64_f),
            sp,
        )?;
        b.set_region_results(rid_clo, &[cout[0]])?;

        // Pure self-tail-recursive accumulator (must skip stack_enter and stay unboxed!).
        let (fid_tail, rid_tail, pt) = b.begin_function(
            interner.intern("pure_tail_sum"),
            &[
                ParamSpec::new(bounded_i64(0, 200_000)),
                ParamSpec::new(bounded_i64(0, 1_000_000_000_000)),
            ],
            true,
            sp,
        )?;
        let (_, tz) = b.emit_const(rid_tail, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
        let (_, t1) = b.emit_const(rid_tail, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
        let (_, tdone) = b.emit_prim(rid_tail, PrimOp::Le, &[pt[0], tz], bool_f, sp)?;
        let (tb_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, tn1) = b.emit_prim(
            tb_rec,
            PrimOp::Sub,
            &[pt[0], t1],
            bounded_i64(-1, 200_000),
            sp,
        )?;
        let (_, tacc) = b.emit_prim(
            tb_rec,
            PrimOp::Add,
            &[pt[1], pt[0]],
            bounded_i64(0, 1_000_000_000_000),
            sp,
        )?;
        let (_, tcall) = b.emit_apply(
            tb_rec,
            ApplyTarget::Direct(fid_tail),
            &[tn1, tacc],
            &[bounded_i64(0, 1_000_000_000_000)],
            sp,
        )?;
        b.set_region_results(tb_rec, &[tcall[0]])?;
        let (tb_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(tb_base, &[pt[1]])?;
        let (_, tg) = b.emit_gamma(
            rid_tail,
            tdone,
            &[],
            &[tb_rec, tb_base],
            &[bounded_i64(0, 1_000_000_000_000)],
            sp,
        )?;
        b.set_region_results(rid_tail, &[tg[0]])?;

        let module = b.finish();
        let (jit_on, jit_off) = compile_pair(&module, atoms)?;
        let mut rt = RtContext::new(4);

        for jit in [&jit_on, &jit_off] {
            // Under stack_limit = 4, deep non-tail calls must return #stackOverflow (never subnormal f64 or wrong bool!).
            assert_eq!(
                jit.call_func(fid_rec_f, &mut rt, &[Word::int(2)])?,
                Word::f64(2.0)
            );
            assert_eq!(
                jit.call_func(fid_rec_f, &mut rt, &[Word::int(20)])?,
                Word::atom(atoms.stack_overflow)
            );
            assert_eq!(
                jit.call_func(fid_not, &mut rt, &[Word::int(1)])?,
                Word::bool(false)
            );
            assert_eq!(
                jit.call_func(fid_not, &mut rt, &[Word::int(20)])?,
                Word::atom(atoms.stack_overflow)
            );
            assert_eq!(
                jit.call_func(fid_lt, &mut rt, &[Word::int(2)])?,
                Word::bool(true)
            );
            assert_eq!(
                jit.call_func(fid_lt, &mut rt, &[Word::int(20)])?,
                Word::atom(atoms.stack_overflow)
            );
            assert_eq!(
                jit.call_func(fid_clo, &mut rt, &[Word::int(20)])?,
                Word::atom(atoms.stack_overflow)
            );
            assert_eq!(rt.heap.live_objects(), 0);
        }

        // Pure self-tail-recursive function skips stack_enter and runs 100k iterations under stack_limit = 2.
        let mut rt_tiny = RtContext::new(2);
        assert_eq!(
            jit_on.call_func(fid_tail, &mut rt_tiny, &[Word::int(100_000), Word::int(0)])?,
            Word::int(5_000_050_000)
        );
        let mut b_only = ModuleBuilder::new();
        let (ft_only, rt_only, pt_only) = b_only.begin_function(
            interner.intern("pure_tail_only"),
            &[
                ParamSpec::new(bounded_i64(0, 200_000)),
                ParamSpec::new(bounded_i64(0, 1_000_000_000_000)),
            ],
            true,
            sp,
        )?;
        let (_, tz2) =
            b_only.emit_const(rt_only, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
        let (_, t12) =
            b_only.emit_const(rt_only, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
        let (_, td2) = b_only.emit_prim(
            rt_only,
            PrimOp::Le,
            &[pt_only[0], tz2],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (tr2, _) = b_only.create_region(RegionKind::GammaBranch, &[])?;
        let (_, tn2) = b_only.emit_prim(
            tr2,
            PrimOp::Sub,
            &[pt_only[0], t12],
            bounded_i64(-1, 200_000),
            sp,
        )?;
        let (_, ta2) = b_only.emit_prim(
            tr2,
            PrimOp::Add,
            &[pt_only[1], pt_only[0]],
            bounded_i64(0, 1_000_000_000_000),
            sp,
        )?;
        let (_, tc2) = b_only.emit_apply(
            tr2,
            ApplyTarget::Direct(ft_only),
            &[tn2, ta2],
            &[bounded_i64(0, 1_000_000_000_000)],
            sp,
        )?;
        b_only.set_region_results(tr2, &[tc2[0]])?;
        let (tb2, _) = b_only.create_region(RegionKind::GammaBranch, &[])?;
        b_only.set_region_results(tb2, &[pt_only[1]])?;
        let (_, tg2) = b_only.emit_gamma(
            rt_only,
            td2,
            &[],
            &[tr2, tb2],
            &[bounded_i64(0, 1_000_000_000_000)],
            sp,
        )?;
        b_only.set_region_results(rt_only, &[tg2[0]])?;
        let m_only = b_only.finish();
        let rc_only = plan_module_rc(&m_only)?;
        let clif = dump_module_clif(&m_only, &rc_only, atoms, OptLevel::Speed, true)?;
        assert!(
            !clif.contains("zed_rt_stack_enter"),
            "pure self-tail-recursive function should not emit stack_enter:\n{clif}"
        );
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn lambda_domain_bounds_guard_and_i64_div_rem_zero_guards() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let err_sym = interner.intern("badArg");
        let sp = Span::synthetic();
        let unk = EdgeFact::unknown();
        let str_f = EdgeFact::typed(ZirType::Str);

        let mut b = ModuleBuilder::new();
        // Helper performing indirect apply prevents contification so the closure trampoline runs.
        let (f_inv, r_inv, pi) = b.begin_function(
            interner.intern("invoke_dyn"),
            &[
                ParamSpec::new(unk.clone()),
                ParamSpec::new(unk.clone()),
                ParamSpec::new(str_f.clone()),
            ],
            true,
            sp,
        )?;
        let (_, ires) = b.emit_apply(
            r_inv,
            ApplyTarget::Indirect,
            &[pi[0], pi[1], pi[2]],
            std::slice::from_ref(&unk),
            sp,
        )?;
        b.set_region_results(r_inv, &[ires[0]])?;

        // Non-contified `(n: int[1..=10], _s: str) -> 100 div n` and `100 mod n`.
        let (f_div, r_div, pd) = b.begin_function(
            interner.intern("run_div"),
            &[ParamSpec::new(unk.clone()), ParamSpec::new(str_f.clone())],
            true,
            sp,
        )?;
        let (ld, ldp) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(bounded_i64(1, 10)),
                ParamSpec::new(str_f.clone()),
            ],
        )?;
        let (_, c100) =
            b.emit_const(ld, ConstVal::Int(Int::from(100)), bounded_i64(100, 100), sp)?;
        let (_, q) = b.emit_prim(ld, PrimOp::Div, &[c100, ldp[0]], bounded_i64(10, 100), sp)?;
        b.set_region_results(ld, &[q])?;
        let (_, clo_d) = b.emit_lambda(r_div, ld, 2, 1, &[], unk.clone(), sp)?;
        let (_, out_d) = b.emit_apply(
            r_div,
            ApplyTarget::Direct(f_inv),
            &[clo_d, pd[0], pd[1]],
            std::slice::from_ref(&unk),
            sp,
        )?;
        b.set_region_results(r_div, &[out_d[0]])?;

        let (f_mod, r_mod, pm) = b.begin_function(
            interner.intern("run_mod"),
            &[ParamSpec::new(unk.clone()), ParamSpec::new(str_f.clone())],
            true,
            sp,
        )?;
        let (lm, lmp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(bounded_i64(1, 10)), ParamSpec::new(str_f)],
        )?;
        let (_, m100) =
            b.emit_const(lm, ConstVal::Int(Int::from(100)), bounded_i64(100, 100), sp)?;
        let (_, rem) = b.emit_prim(lm, PrimOp::Mod, &[m100, lmp[0]], bounded_i64(0, 9), sp)?;
        b.set_region_results(lm, &[rem])?;
        let (_, clo_m) = b.emit_lambda(r_mod, lm, 2, 1, &[], unk.clone(), sp)?;
        let (_, out_m) = b.emit_apply(
            r_mod,
            ApplyTarget::Direct(f_inv),
            &[clo_m, pm[0], pm[1]],
            std::slice::from_ref(&unk),
            sp,
        )?;
        b.set_region_results(r_mod, &[out_m[0]])?;

        let m = b.finish();
        let (jit_on, jit_off) = compile_pair(&m, atoms)?;
        let mut rt = RtContext::default();
        let owned_s = rt.heap.alloc_rope_str("drop-on-bounds-fail")?;
        for jit in [&jit_on, &jit_off] {
            assert_eq!(
                jit.call_func(f_div, &mut rt, &[Word::int(5), owned_s])?,
                Word::int(20)
            );
            assert_eq!(
                jit.call_func(f_div, &mut rt, &[Word::atom(err_sym.0), owned_s])?,
                Word::atom(err_sym.0)
            );
            assert_eq!(
                jit.call_func(f_mod, &mut rt, &[Word::int(3), owned_s])?,
                Word::int(1)
            );
        }
        // With proof opts enabled, out-of-domain 0 / 11 must fail with #typeMismatch (never SIGABRT!).
        assert_eq!(
            jit_on.call_func(f_div, &mut rt, &[Word::int(0), owned_s])?,
            Word::atom(atoms.type_mismatch)
        );
        assert_eq!(
            jit_on.call_func(f_div, &mut rt, &[Word::int(11), owned_s])?,
            Word::atom(atoms.type_mismatch)
        );
        assert_eq!(
            jit_on.call_func(f_mod, &mut rt, &[Word::int(0), owned_s])?,
            Word::atom(atoms.type_mismatch)
        );
        rt.heap.dec_rc(owned_s)?;
        assert_eq!(rt.heap.live_objects(), 0);

        // Direct FFI shims defensively avoid panicking on b == 0.
        assert_eq!(zed_codegen::rt_arith::zed_jit_i64_div_euclid(100, 0), 0);
        assert_eq!(zed_codegen::rt_arith::zed_jit_i64_rem_pos(100, 0), 0);
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn indirect_apply_bubbles_callee_stack_overflow_and_payload_atoms() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let no_fn = interner.intern("noFn");
        let sp = Span::synthetic();
        let unk = EdgeFact::unknown();
        let str_f = EdgeFact::typed(ZirType::Str);

        let mut b = ModuleBuilder::new();
        // Recursive `make_fn(d)` exceeds stack limit for large `d`, returning `#stackOverflow`.
        let (f_mk, r_mk, p_mk) = b.begin_function(
            interner.intern("make_fn"),
            &[ParamSpec::new(bounded_i64(0, 100))],
            true,
            sp,
        )?;
        let (_, z0) = b.emit_const(r_mk, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
        let (_, k1) = b.emit_const(r_mk, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
        let (_, is_z) = b.emit_prim(
            r_mk,
            PrimOp::Eq,
            &[p_mk[0], z0],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, dm1) = b.emit_prim(
            br_rec,
            PrimOp::Sub,
            &[p_mk[0], k1],
            bounded_i64(-1, 100),
            sp,
        )?;
        let (_, rec_c) = b.emit_apply(
            br_rec,
            ApplyTarget::Direct(f_mk),
            &[dm1],
            std::slice::from_ref(&unk),
            sp,
        )?;
        let (_, wrap_t) = b.emit_prim(br_rec, PrimOp::TupleMake, &[rec_c[0]], unk.clone(), sp)?;
        let (_, unwrapped) =
            b.emit_prim(br_rec, PrimOp::TupleGet(0), &[wrap_t], unk.clone(), sp)?;
        b.set_region_results(br_rec, &[unwrapped])?;
        let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (lid, lps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(str_f.clone())])?;
        b.set_region_results(lid, &[lps[0]])?;
        let (_, clo) = b.emit_lambda(br_base, lid, 1, 1, &[], unk.clone(), sp)?;
        b.set_region_results(br_base, &[clo])?;
        let (_, gm) = b.emit_gamma(
            r_mk,
            is_z,
            &[],
            &[br_rec, br_base],
            std::slice::from_ref(&unk),
            sp,
        )?;
        b.set_region_results(r_mk, &[gm[0]])?;

        // `call_made(d, s)` evaluates `make_fn(d)(s)`.
        let (f_call, r_call, p_call) = b.begin_function(
            interner.intern("call_made"),
            &[
                ParamSpec::new(bounded_i64(0, 100)),
                ParamSpec::new(str_f.clone()),
            ],
            true,
            sp,
        )?;
        let (_, callee_v) = b.emit_apply(
            r_call,
            ApplyTarget::Direct(f_mk),
            &[p_call[0]],
            std::slice::from_ref(&unk),
            sp,
        )?;
        let (_, out_v) = b.emit_apply(
            r_call,
            ApplyTarget::Indirect,
            &[callee_v[0], p_call[1]],
            std::slice::from_ref(&unk),
            sp,
        )?;
        b.set_region_results(r_call, &[out_v[0]])?;

        // `call_any(callee, s)` evaluates `callee(s)`.
        let (f_any, r_any, p_any) = b.begin_function(
            interner.intern("call_any"),
            &[ParamSpec::new(unk.clone()), ParamSpec::new(str_f)],
            true,
            sp,
        )?;
        let (_, any_out) = b.emit_apply(
            r_any,
            ApplyTarget::Indirect,
            &[p_any[0], p_any[1]],
            std::slice::from_ref(&unk),
            sp,
        )?;
        b.set_region_results(r_any, &[any_out[0]])?;

        let m = b.finish();
        let (jit_on, jit_off) = compile_pair(&m, atoms)?;
        let mut rt = RtContext::new(4);
        let owned_arg = rt.heap.alloc_rope_str("owned-indirect-arg")?;
        let detail = rt.heap.alloc_rope_str("detail")?;
        let payload_atom = rt.heap.alloc_atom_payload(no_fn.0, detail)?;
        rt.heap.dec_rc(detail)?;

        for jit in [&jit_on, &jit_off] {
            // 1. Recursive make_fn(20)(owned_arg) bubbles #stackOverflow (not #typeMismatch).
            assert_eq!(
                jit.call_func(f_call, &mut rt, &[Word::int(20), owned_arg])?,
                Word::atom(atoms.stack_overflow)
            );
            // 2. Heap payload atom callee #noFn("detail")(owned_arg) bubbles #noFn("detail").
            let got = jit.call_func(f_any, &mut rt, &[payload_atom, owned_arg])?;
            let (gid, gpay) = rt.heap.atom_payload_parts(got)?;
            assert_eq!(gid, no_fn.0);
            assert_eq!(rt.heap.rope_to_string(gpay)?, "detail");
            rt.heap.dec_rc(got)?;
            // 3. Non-atom non-closure callee still returns #typeMismatch and drops owned_arg.
            assert_eq!(
                jit.call_func(f_any, &mut rt, &[Word::int(99), owned_arg])?,
                Word::atom(atoms.type_mismatch)
            );
        }
        rt.heap.dec_rc(payload_atom)?;
        rt.heap.dec_rc(owned_arg)?;
        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    }
}
