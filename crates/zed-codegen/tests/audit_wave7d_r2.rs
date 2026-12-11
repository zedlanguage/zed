//! Wave 7d Part 2 Round-2 regression tests for zero-output `Gamma` RC cleanup,
//! shifted-interner `AtomTable` OOM atom mapping, and structural compiler guards.

use std::error::Error;

use zed_codegen::{AtomTable, CodegenError, JitConfig, JitModule, OptLevel, rt_arith};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_rt::{RtContext, Word, builtin_atom};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ZirModule, ZirType, plan_module_rc,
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
) -> Result<(JitModule, JitModule), CodegenError> {
    let rc = plan_module_rc(module).map_err(|e| CodegenError::Backend(e.to_string()))?;
    let on = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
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
fn compiler_rejects_multi_result_guarded_fn_bad_arity_64_restitute_params_and_bottom_domain()
-> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let sp = Span::synthetic();

        // 1. Multi-result stack-guarded function rejected cleanly.
        let mut b1 = ModuleBuilder::new();
        let (fid, rid, _) = b1.begin_function(interner.intern("multi_rec"), &[], true, sp)?;
        let (_, c) = b1.emit_apply(
            rid,
            ApplyTarget::Direct(fid),
            &[],
            &[EdgeFact::unknown(), EdgeFact::unknown()],
            sp,
        )?;
        b1.set_region_results(rid, &[c[1], c[0]])?;
        let m1 = b1.finish();
        let rc1 = plan_module_rc(&m1)?;
        assert!(matches!(
            JitModule::compile(&m1, &rc1, JitConfig::default()),
            Err(CodegenError::Backend(ref msg)) if msg.contains("stack-guarded")
        ));

        // 2. DomainSummary::bottom() does not fold to (0, 0) or UnboxedI64.
        let mut b2 = ModuleBuilder::new();
        let bot = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::bottom());
        let (_, rid2, p2) =
            b2.begin_function(interner.intern("bot_fn"), &[ParamSpec::new(bot)], true, sp)?;
        b2.set_region_results(rid2, &[p2[0]])?;
        let m2 = b2.finish();
        let rc2 = plan_module_rc(&m2)?;
        let plan2 = zed_codegen::analyze_module_opts(&m2, &rc2, true);
        assert_eq!(plan2.repr(p2[0]), zed_codegen::ValRepr::BoxedWord);

        // 3. Non-contified lambda parameter tag guard drops owned sibling args cleanly.
        let mut b3 = ModuleBuilder::new();
        let (f_invoke, r_invoke, pi) = b3.begin_function(
            interner.intern("invoke_clo"),
            &[
                ParamSpec::new(EdgeFact::unknown()),
                ParamSpec::new(EdgeFact::unknown()),
                ParamSpec::new(EdgeFact::typed(ZirType::Str)),
            ],
            true,
            sp,
        )?;
        let (_, ires) = b3.emit_apply(
            r_invoke,
            ApplyTarget::Indirect,
            &[pi[0], pi[1], pi[2]],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b3.set_region_results(r_invoke, &[ires[0]])?;

        let (f3, r3, p3) = b3.begin_function(
            interner.intern("lam_tag_guard"),
            &[
                ParamSpec::new(EdgeFact::unknown()),
                ParamSpec::new(EdgeFact::typed(ZirType::Str)),
            ],
            true,
            sp,
        )?;
        let (lr3, lp3) = b3.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(bounded_i64(0, 100)),
                ParamSpec::new(EdgeFact::typed(ZirType::Str)),
            ],
        )?;
        let (_, c1) = b3.emit_const(lr3, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
        let (_, add) = b3.emit_prim(lr3, PrimOp::Add, &[lp3[0], c1], bounded_i64(1, 101), sp)?;
        b3.set_region_results(lr3, &[add])?;
        let (_, clo3) = b3.emit_lambda(r3, lr3, 2, 1, &[], EdgeFact::unknown(), sp)?;
        let (_, res3) = b3.emit_apply(
            r3,
            ApplyTarget::Direct(f_invoke),
            &[clo3, p3[0], p3[1]],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b3.set_region_results(r3, &[res3[0]])?;
        let m3 = b3.finish();
        let (jit3_on, jit3_off) = compile_pair(&m3, atoms)?;
        let mut rt = RtContext::default();
        let owned_str = rt.heap.alloc_rope_str("dropped-on-bad-tag")?;
        for jit in [&jit3_on, &jit3_off] {
            assert_eq!(
                jit.call_func(f3, &mut rt, &[Word::int(41), owned_str])?,
                Word::int(42)
            );
            assert_eq!(
                jit.call_func(f3, &mut rt, &[Word::atom(atoms.stack_overflow), owned_str])?,
                Word::atom(atoms.stack_overflow)
            );
            assert_eq!(
                jit.call_func(f3, &mut rt, &[Word::bool(true), owned_str])?,
                Word::atom(atoms.type_mismatch)
            );
        }
        rt.heap.dec_rc(owned_str)?;
        assert_eq!(rt.heap.live_objects(), 0);

        // 4. Restitution callee with 64 parameters is rejected cleanly instead of shifting 1u64 << 64.
        let mut b4 = ModuleBuilder::new();
        let oob = interner.intern("outOfBounds");
        let arr_t = ZirType::Array(Box::new(ZirType::Int));
        let arr_f = EdgeFact::typed(arr_t.clone());
        let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
        let set_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));
        let params64: Vec<ParamSpec> = (0..64).map(|_| ParamSpec::new(arr_f.clone())).collect();
        let (f_cal, r_cal, pc) =
            b4.begin_function(interner.intern("wide64"), &params64, false, sp)?;
        let (_, cz) = b4.emit_const(r_cal, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
        let (_, sr) = b4.emit_prim(
            r_cal,
            PrimOp::ArraySet,
            &[pc[63], cz, cz],
            set_f.clone(),
            sp,
        )?;
        b4.set_region_results(r_cal, &[sr])?;
        let (_, r_main, pm) = b4.begin_function(interner.intern("call64"), &params64, true, sp)?;
        let (eb, _) = b4.create_region(RegionKind::ElseBody, &[])?;
        let (_, ac) = b4.emit_apply(eb, ApplyTarget::Direct(f_cal), &pm, &[set_f], sp)?;
        b4.set_region_results(eb, &[ac[0]])?;
        let (ha, _) = b4.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f)])?;
        b4.set_region_results(ha, &[pm[63]])?;
        let (_, eh) = b4.emit_else_handle(
            r_main,
            eb,
            &[ElseArm {
                atom: oob,
                handler: ha,
            }],
            None,
            &[],
            &[arr_f],
            sp,
        )?;
        b4.set_region_results(r_main, &[eh[0]])?;
        let m4 = b4.finish();
        let rc4 = plan_module_rc(&m4)?;
        let res4 = JitModule::compile(
            &m4,
            &rc4,
            JitConfig {
                atoms,
                ..JitConfig::default()
            },
        );
        assert!(
            rc4.restitute_count() > 0,
            "64-param restitution fixture must unconditionally plan restitution"
        );
        let err4 = res4.err();
        assert!(
            matches!(err4, Some(CodegenError::Backend(ref msg)) if msg.contains("64")),
            "64-param restitution callee must be rejected cleanly, got {err4:?}"
        );
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn zero_output_gamma_short_circuit_drops_owned_fwd_and_moved_outer_values() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let err_sym = interner.intern("selErr");
        let sp = Span::synthetic();
        let unk = EdgeFact::unknown();
        let str_f = EdgeFact::typed(ZirType::Str);

        let mut b = ModuleBuilder::new();
        let (f_sink, r_sink, _ps) = b.begin_function(
            interner.intern("sink"),
            &[ParamSpec::new(unk.clone())],
            true,
            sp,
        )?;
        let (_, s_unit) =
            b.emit_const(r_sink, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
        b.set_region_results(r_sink, &[s_unit])?;

        let (f_zero, r_zero, p_zero) = b.begin_function(
            interner.intern("zero_out_gamma"),
            &[ParamSpec::new(unk.clone())],
            true,
            sp,
        )?;
        let (_, fwd_s) = b.emit_const(
            r_zero,
            ConstVal::Str("fwd-owned".to_owned()),
            str_f.clone(),
            sp,
        )?;
        let (_, outer_s) = b.emit_const(
            r_zero,
            ConstVal::Str("outer-moved".to_owned()),
            str_f.clone(),
            sp,
        )?;
        let (b0, bp0) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f.clone())])?;
        let (_, t0) = b.emit_prim(b0, PrimOp::TupleMake, &[bp0[0], outer_s], unk.clone(), sp)?;
        let _ = b.emit_apply(
            b0,
            ApplyTarget::Direct(f_sink),
            &[t0],
            &[EdgeFact::typed(ZirType::Unit)],
            sp,
        )?;
        b.set_region_results(b0, &[])?;

        let (b1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(str_f)])?;
        let (_, t1) = b.emit_prim(b1, PrimOp::TupleMake, &[bp1[0], outer_s], unk, sp)?;
        let _ = b.emit_apply(
            b1,
            ApplyTarget::Direct(f_sink),
            &[t1],
            &[EdgeFact::typed(ZirType::Unit)],
            sp,
        )?;
        b.set_region_results(b1, &[])?;

        let _ = b.emit_gamma(r_zero, p_zero[0], &[fwd_s], &[b0, b1], &[], sp)?;
        let (_, k42) = b.emit_const(
            r_zero,
            ConstVal::Int(Int::from(42)),
            bounded_i64(42, 42),
            sp,
        )?;
        b.set_region_results(r_zero, &[k42])?;

        let m = b.finish();
        let (jit_on, jit_off) = compile_pair(&m, atoms)?;
        let mut rt = RtContext::default();
        for jit in [&jit_on, &jit_off] {
            for sel in [
                Word::bool(false),
                Word::bool(true),
                Word::atom(err_sym.0),
                Word::unit(),
            ] {
                assert_eq!(jit.call_func(f_zero, &mut rt, &[sel])?, Word::int(42));
                assert_eq!(rt.heap.live_objects(), 0, "leaked on selector {sel:?}");
            }
        }
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn shifted_interner_atom_table_oom_returns_mapped_alloc_failed() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        for i in 0..48 {
            let _ = interner.intern(&format!("shifted_dummy_{i}"));
        }
        let atoms = AtomTable::from_interner(&mut interner);
        assert_ne!(
            atoms.alloc_failed,
            builtin_atom::ALLOC_FAILED,
            "test requires shifted alloc_failed atom ID"
        );

        let sp = Span::synthetic();
        let unk = EdgeFact::unknown();
        let mut b = ModuleBuilder::new();

        let (f_add, r_add, pa) = b.begin_function(
            interner.intern("oom_add"),
            &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
            true,
            sp,
        )?;
        let (_, v_add) = b.emit_prim(r_add, PrimOp::Add, &[pa[0], pa[1]], unk.clone(), sp)?;
        b.set_region_results(r_add, &[v_add])?;

        let (f_neg, r_neg, pn) = b.begin_function(
            interner.intern("oom_neg"),
            &[ParamSpec::new(unk.clone())],
            true,
            sp,
        )?;
        let (_, v_neg) = b.emit_prim(r_neg, PrimOp::Neg, &[pn[0]], unk.clone(), sp)?;
        b.set_region_results(r_neg, &[v_neg])?;

        let (f_abs, r_abs, pab) = b.begin_function(
            interner.intern("oom_abs"),
            &[ParamSpec::new(unk.clone())],
            true,
            sp,
        )?;
        let (_, v_abs) = b.emit_prim(r_abs, PrimOp::Abs, &[pab[0]], unk.clone(), sp)?;
        b.set_region_results(r_abs, &[v_abs])?;

        let (f_bnot, r_bnot, pb) = b.begin_function(
            interner.intern("oom_bnot"),
            &[ParamSpec::new(unk.clone())],
            true,
            sp,
        )?;
        let (_, v_bnot) = b.emit_prim(r_bnot, PrimOp::BitNot, &[pb[0]], unk.clone(), sp)?;
        b.set_region_results(r_bnot, &[v_bnot])?;

        let (f_shl, r_shl, ps) = b.begin_function(
            interner.intern("oom_shl"),
            &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
            true,
            sp,
        )?;
        let (_, v_shl) = b.emit_prim(r_shl, PrimOp::Shl, &[ps[0], ps[1]], unk.clone(), sp)?;
        b.set_region_results(r_shl, &[v_shl])?;

        let (f_len, r_len, pl) = b.begin_function(
            interner.intern("oom_len"),
            &[ParamSpec::new(unk.clone())],
            true,
            sp,
        )?;
        let (_, v_len) = b.emit_prim(r_len, PrimOp::ArrayLen, &[pl[0]], unk.clone(), sp)?;
        b.set_region_results(r_len, &[v_len])?;

        let (f_rget, r_rget, prg) = b.begin_function(
            interner.intern("oom_rget"),
            &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
            true,
            sp,
        )?;
        let (_, v_rget) = b.emit_prim(r_rget, PrimOp::RangeGet, &[prg[0], prg[1]], unk, sp)?;
        b.set_region_results(r_rget, &[v_rget])?;

        let m = b.finish();
        let (jit, _) = compile_pair(&m, atoms)?;
        let want_oom = Word::atom(atoms.alloc_failed);

        // Zero-byte heap triggers OOM immediately for i64->BigInt promotions.
        let mut rt0 = RtContext::with_limits(64, 0);
        assert_eq!(
            jit.call_func(f_add, &mut rt0, &[Word::int(i64::MAX), Word::int(1)])?,
            want_oom
        );
        assert_eq!(
            jit.call_func(f_neg, &mut rt0, &[Word::int(i64::MIN)])?,
            want_oom
        );
        assert_eq!(
            jit.call_func(f_abs, &mut rt0, &[Word::int(i64::MIN)])?,
            want_oom
        );
        assert_eq!(
            jit.call_func(f_shl, &mut rt0, &[Word::int(1), Word::int(100)])?,
            want_oom
        );
        assert_eq!(rt0.heap.live_objects(), 0);

        // Exact-fit budget for BitNot(BigInt), Rat+Rat, len(i64::MIN..=i64::MAX), and (i64::MAX..)[1].
        let mut probe = RtContext::default();
        let big_p = rt_arith::int_to_word(&mut probe, &Int::from(i128::MAX));
        let big_bytes = probe.heap.stats().live_bytes;
        probe.heap.dec_rc(big_p)?;
        let mut rt_big = RtContext::with_limits(64, big_bytes);
        let big_w = rt_arith::int_to_word(&mut rt_big, &Int::from(i128::MAX));
        assert_eq!(jit.call_func(f_bnot, &mut rt_big, &[big_w])?, want_oom);
        rt_big.heap.dec_rc(big_w)?;
        assert_eq!(rt_big.heap.live_objects(), 0);

        let r1 = Rat::new(Int::from(1), Int::from(3))?;
        let r2 = Rat::new(Int::from(1), Int::from(2))?;
        let rp1 = rt_arith::rat_to_word(&mut probe, &r1);
        let rp2 = rt_arith::rat_to_word(&mut probe, &r2);
        let rat_bytes = probe.heap.stats().live_bytes;
        probe.heap.dec_rc(rp1)?;
        probe.heap.dec_rc(rp2)?;
        let mut rt_rat = RtContext::with_limits(64, rat_bytes);
        let rw1 = rt_arith::rat_to_word(&mut rt_rat, &r1);
        let rw2 = rt_arith::rat_to_word(&mut rt_rat, &r2);
        assert_eq!(jit.call_func(f_add, &mut rt_rat, &[rw1, rw2])?, want_oom);
        rt_rat.heap.dec_rc(rw1)?;
        rt_rat.heap.dec_rc(rw2)?;
        assert_eq!(rt_rat.heap.live_objects(), 0);

        let rng_p = probe.heap.alloc_range(i64::MIN, i64::MAX, 1, true)?;
        let rng_bytes = probe.heap.stats().live_bytes;
        probe.heap.dec_rc(rng_p)?;
        let mut rt_len = RtContext::with_limits(64, rng_bytes);
        let rng_full = rt_len.heap.alloc_range(i64::MIN, i64::MAX, 1, true)?;
        assert_eq!(jit.call_func(f_len, &mut rt_len, &[rng_full])?, want_oom);
        rt_len.heap.dec_rc(rng_full)?;
        assert_eq!(rt_len.heap.live_objects(), 0);

        let mut rt_rg = RtContext::with_limits(64, rng_bytes);
        let rng_open = rt_rg.heap.alloc_range_open(i64::MAX, 1)?;
        assert_eq!(
            jit.call_func(f_rget, &mut rt_rg, &[rng_open, Word::int(1)])?,
            want_oom
        );
        rt_rg.heap.dec_rc(rng_open)?;
        assert_eq!(rt_rg.heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn jit_boundary_rejects_escaping_and_forged_closures_and_validates_args_with_rollback() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let tag_sym = interner.intern("box");
        let field_sym = interner.intern("f");
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();
        let unk = EdgeFact::unknown();

        // Module with a lambda that escapes via direct, tuple, record, pvec, pmap, nested, atom payload.
        let (fid_esc, rid_esc, p_esc) = b.begin_function(
            interner.intern("make_esc"),
            &[ParamSpec::new(bounded_i64(0, 6))],
            true,
            sp,
        )?;
        let (lbody, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
        b.set_region_results(lbody, &[lp[0]])?;
        let (_, clo) = b.emit_lambda(rid_esc, lbody, 1, 1, &[], unk.clone(), sp)?;
        let (_, fk) = b.emit_const(
            rid_esc,
            ConstVal::Atom(field_sym),
            EdgeFact::typed(ZirType::Atom(Some(field_sym))),
            sp,
        )?;
        let (_, k0) = b.emit_const(rid_esc, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;

        let mut brs = Vec::new();
        for mode in 0..7_usize {
            let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let out = match mode {
                0 => clo,
                1 => {
                    b.emit_prim(br, PrimOp::TupleMake, &[clo], unk.clone(), sp)?
                        .1
                }
                2 => {
                    b.emit_prim(br, PrimOp::RecordMake, &[fk, clo], unk.clone(), sp)?
                        .1
                }
                3 => {
                    b.emit_prim(br, PrimOp::ArrayMake, &[clo], unk.clone(), sp)?
                        .1
                }
                4 => {
                    b.emit_prim(br, PrimOp::MapMake, &[k0, clo], unk.clone(), sp)?
                        .1
                }
                5 => {
                    let (_, arr) = b.emit_prim(br, PrimOp::ArrayMake, &[clo], unk.clone(), sp)?;
                    let (_, rec) =
                        b.emit_prim(br, PrimOp::RecordMake, &[fk, arr], unk.clone(), sp)?;
                    b.emit_prim(br, PrimOp::TupleMake, &[rec], unk.clone(), sp)?
                        .1
                }
                _ => {
                    b.emit_prim(br, PrimOp::AtomWrap(tag_sym), &[clo], unk.clone(), sp)?
                        .1
                }
            };
            b.set_region_results(br, &[out])?;
            brs.push(br);
        }
        let (_, g) = b.emit_gamma(rid_esc, p_esc[0], &[], &brs, std::slice::from_ref(&unk), sp)?;
        b.set_region_results(rid_esc, &[g[0]])?;

        let (fid_ind, rid_ind, p_ind) = b.begin_function(
            interner.intern("call_ind"),
            &[ParamSpec::new(unk.clone())],
            true,
            sp,
        )?;
        let (_, ind_k0) =
            b.emit_const(rid_ind, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
        let (_, ic) = b.emit_apply(
            rid_ind,
            ApplyTarget::Indirect,
            &[p_ind[0], ind_k0],
            std::slice::from_ref(&unk),
            sp,
        )?;
        b.set_region_results(rid_ind, &[ic[0]])?;

        let (fid_val, rid_val, pv) = b.begin_function(
            interner.intern("typed_params"),
            &[
                ParamSpec::new(EdgeFact::typed(ZirType::Str)),
                ParamSpec::new(bounded_i64(0, 10)),
                ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
                ParamSpec::new(EdgeFact::typed(ZirType::F64)),
                ParamSpec::new(EdgeFact::typed(ZirType::F32)),
                ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(tag_sym)))),
                ParamSpec::new(EdgeFact::typed(ZirType::Unit)),
            ],
            true,
            sp,
        )?;
        b.set_region_results(rid_val, &[pv[1]])?;

        let dup_sym = interner.intern("overloaded");
        let (_, r_dup1, _) = b.begin_function(dup_sym, &[], true, sp)?;
        let (_, d1) = b.emit_const(r_dup1, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
        b.set_region_results(r_dup1, &[d1])?;
        let (_, r_dup2, _) = b.begin_function(dup_sym, &[], true, sp)?;
        let (_, d2) = b.emit_const(r_dup2, ConstVal::Int(Int::from(2)), bounded_i64(2, 2), sp)?;
        b.set_region_results(r_dup2, &[d2])?;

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

        assert_eq!(jit.func_by_name(dup_sym), None);
        let mut rt = RtContext::default();
        assert!(matches!(
            jit.call_by_name(dup_sym, &mut rt, &[]),
            Err(CodegenError::Backend(_))
        ));

        for mode in 0..7_i64 {
            let res = jit.call_func(fid_esc, &mut rt, &[Word::int(mode)]);
            assert!(
                matches!(res, Err(CodegenError::Runtime(_))),
                "escape mode {mode} should be rejected, got {res:?}"
            );
            assert_eq!(rt.heap.live_objects(), 0);
        }

        let forged = rt.heap.alloc_closure(0xDEAD_BEEF, 1, &[])?;
        assert!(matches!(
            jit.call_func(fid_ind, &mut rt, &[forged]),
            Err(CodegenError::Runtime(_))
        ));
        let forged_arr = rt.heap.alloc_array(&[forged])?;
        assert!(matches!(
            jit.call_func(fid_ind, &mut rt, &[forged_arr]),
            Err(CodegenError::Runtime(_))
        ));
        rt.heap.dec_rc(forged_arr)?;
        rt.heap.dec_rc(forged)?;
        assert_eq!(
            jit.call_func(fid_ind, &mut rt, &[Word::int(7)])?,
            Word::atom(atoms.type_mismatch)
        );
        assert_eq!(rt.heap.live_objects(), 0);

        let s = rt.heap.alloc_rope_str("keep")?;
        let valid_args = [
            s,
            Word::int(5),
            Word::bool(true),
            Word::f64(1.5),
            Word::f64(2.5),
            Word::atom(tag_sym.0),
            Word::unit(),
        ];
        assert_eq!(jit.call_func(fid_val, &mut rt, &valid_args)?, Word::int(5));

        let null_heap_ptr = Word::from_raw_parts(zed_rt::tag::HEAP_PTR, 0);
        for (idx, bad) in [
            (1, Word::int(99)),
            (1, Word::bool(false)),
            (2, Word::int(1)),
            (3, Word::int(1)),
            (4, Word::int(1)),
            (5, Word::int(1)),
            (6, Word::int(1)),
            (0, null_heap_ptr),
        ] {
            let mut args = valid_args;
            args[idx] = bad;
            assert!(matches!(
                jit.call_func(fid_val, &mut rt, &args),
                Err(CodegenError::Runtime(_))
            ));
        }
        rt.heap.dec_rc(s)?;
        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
#[expect(
    unsafe_code,
    reason = "testing per-function closure-boundary flags via raw JitModule::call_func"
)]
fn per_function_closure_flags_propagate_transitively_and_skip_unrelated_funcs() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let unk = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();

    // 1. Direct indirect-apply callee: `ind(f) = f(1)`.
    let (fid_ind, rid_ind, p_ind) = b.begin_function(
        interner.intern("ind_leaf"),
        &[ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    let (_, c1) = b.emit_const(rid_ind, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    let (_, iout) = b.emit_apply(
        rid_ind,
        ApplyTarget::Indirect,
        &[p_ind[0], c1],
        std::slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(rid_ind, &[iout[0]])?;

    // 2. Transitive indirect-apply caller: `wrap_ind(f) = ind_leaf(f)`.
    let (fid_wrap_ind, rid_wi, p_wi) = b.begin_function(
        interner.intern("wrap_ind"),
        &[ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    let (_, wout) = b.emit_apply(
        rid_wi,
        ApplyTarget::Direct(fid_ind),
        &[p_wi[0]],
        std::slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(rid_wi, &[wout[0]])?;

    // 3. Callback prim caller: `cb_sort(xs, kf) = SeqSort(xs, kf)`.
    let (fid_cb, rid_cb, p_cb) = b.begin_function(
        interner.intern("cb_sort"),
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    let (_, sout) = b.emit_prim(
        rid_cb,
        PrimOp::SeqSort,
        &[p_cb[0], p_cb[1]],
        unk.clone(),
        sp,
    )?;
    b.set_region_results(rid_cb, &[sout])?;

    // 4. Transitive lambda creator: `mk_clo() -> |x| x`, `wrap_clo() -> mk_clo()`.
    let (fid_mk, rid_mk, _) = b.begin_function(interner.intern("mk_clo"), &[], true, sp)?;
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(lb, &[lp[0]])?;
    let (_, clo) = b.emit_lambda(rid_mk, lb, 1, 1, &[], unk.clone(), sp)?;
    b.set_region_results(rid_mk, &[clo])?;
    let (fid_wrap_clo, rid_wc, _) = b.begin_function(interner.intern("wrap_clo"), &[], true, sp)?;
    let (_, wclo) = b.emit_apply(
        rid_wc,
        ApplyTarget::Direct(fid_mk),
        &[],
        std::slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(rid_wc, &[wclo[0]])?;

    // 5. Pure unrelated function in the same module: `pure_len(x) = 42`.
    let (fid_pure, rid_pure, _p_pure) = b.begin_function(
        interner.intern("pure_const"),
        &[ParamSpec::new(unk)],
        true,
        sp,
    )?;
    let (_, c42) = b.emit_const(
        rid_pure,
        ConstVal::Int(Int::from(42)),
        bounded_i64(42, 42),
        sp,
    )?;
    b.set_region_results(rid_pure, &[c42])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            atoms,
            ..JitConfig::default()
        },
    )?;
    let mut rt = RtContext::new(32);

    // SAFETY: All heap words passed to `call_func` belong to `rt.heap` and are released below.
    unsafe {
        let forged = rt.heap.alloc_closure(0xDEAD_BEEF, 1, &[])?;
        let seq = rt.heap.alloc_array(&[Word::int(2), Word::int(1)])?;
        assert!(matches!(
            jit.call_func(fid_ind, &mut rt, &[forged]),
            Err(CodegenError::Runtime(msg)) if msg.contains("closure argument")
        ));
        assert!(matches!(
            jit.call_func(fid_wrap_ind, &mut rt, &[forged]),
            Err(CodegenError::Runtime(msg)) if msg.contains("closure argument")
        ));
        assert!(matches!(
            jit.call_func(fid_cb, &mut rt, &[seq, forged]),
            Err(CodegenError::Runtime(msg)) if msg.contains("closure argument")
        ));
        assert!(matches!(
            jit.call_func(fid_wrap_clo, &mut rt, &[]),
            Err(CodegenError::Runtime(msg)) if msg.contains("closure value cannot escape")
        ));
        // Unrelated pure function skips `contains_closure` completely (`O(1)` boundary).
        assert_eq!(jit.call_func(fid_pure, &mut rt, &[forged])?, Word::int(42));
        rt.heap.dec_rc(seq)?;
        rt.heap.dec_rc(forged)?;
        assert_eq!(rt.heap.live_objects(), 0);
    }
    Ok(())
}
