//! Targeted soundness regression tests (`R1-08a` audit fixes):
//! 1. LVN/CSE producer liveness vs `cascade_pure_dce`,
//! 2. Stack guard on unboxed-return recursive functions and recursive closures,
//! 3. `ElseHandle` `AtomPayload` caught by bare `UnboxedAtom` handler arm.

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_i64(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn compile_pair(
    module: &zed_zir::ZirModule,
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
fn lvn_cse_keeps_unused_first_producer_alive_and_cascades_dead_chains() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();

        // v1 = x + d (only consumed by dead v3 = v1 + 1), v2 = x + d (returned via cse_alias -> v1)
        // Plus a completely dead LVN pair d1 = x - d, d2 = x - d (both eliminated by cascading DCE)
        let (fid, rid, p) = b.begin_function(
            interner.intern("lvn_dce"),
            &[
                ParamSpec::new(bounded_i64(0, 100)),
                ParamSpec::new(bounded_i64(0, 100)),
            ],
            true,
            sp,
        )?;
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
        let (_, v1) = b.emit_prim(rid, PrimOp::Add, &[p[0], p[1]], bounded_i64(0, 200), sp)?;
        let _dead_v3 = b.emit_prim(rid, PrimOp::Add, &[v1, c1], bounded_i64(1, 201), sp)?;
        let (_, v2) = b.emit_prim(rid, PrimOp::Add, &[p[0], p[1]], bounded_i64(0, 200), sp)?;
        let (_, d1) = b.emit_prim(rid, PrimOp::Sub, &[p[0], p[1]], bounded_i64(-100, 100), sp)?;
        let _d2 = b.emit_prim(rid, PrimOp::Sub, &[p[0], p[1]], bounded_i64(-100, 100), sp)?;
        let _ = d1;
        b.set_region_results(rid, &[v2])?;

        let module = b.finish();
        let (jit_on, jit_off) = compile_pair(&module, atoms)?;
        let stats = jit_on.opt_stats();
        assert!(stats.lvn_eliminated >= 2, "expected LVN hits: {stats:?}");
        assert!(
            stats.dce_eliminated >= 3,
            "expected cascading DCE: {stats:?}"
        );

        let mut rt = RtContext::default();
        let args = [Word::int(10), Word::int(5)];
        assert_eq!(jit_on.call_func(fid, &mut rt, &args)?, Word::int(15));
        assert_eq!(jit_off.call_func(fid, &mut rt, &args)?, Word::int(15));
        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn stack_guard_protects_unboxed_recursive_fn_and_recursive_closure() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();

        // 1. Unboxed-typed non-tail recursive function:
        //    boom(n: int[0..=10]) -> int[0..=10] = if n == 0 { 0 } else { 0 + boom(n) }
        let (fid_boom, rid_boom, p_boom) = b.begin_function(
            interner.intern("boom"),
            &[ParamSpec::new(bounded_i64(0, 10))],
            true,
            sp,
        )?;
        let (_, c0) = b.emit_const(rid_boom, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
        let (_, is_zero) = b.emit_prim(
            rid_boom,
            PrimOp::Eq,
            &[p_boom[0], c0],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, rec_v) = b.emit_apply(
            br_rec,
            ApplyTarget::Direct(fid_boom),
            &[p_boom[0]],
            &[bounded_i64(0, 10)],
            sp,
        )?;
        let (_, rec_add) = b.emit_prim(
            br_rec,
            PrimOp::Add,
            &[c0, rec_v[0]],
            EdgeFact::unknown(),
            sp,
        )?;
        b.set_region_results(br_rec, &[rec_add])?;
        let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(br_base, &[c0])?;
        let (_, g_res) = b.emit_gamma(
            rid_boom,
            is_zero,
            &[],
            &[br_rec, br_base],
            &[bounded_i64(0, 10)],
            sp,
        )?;
        b.set_region_results(rid_boom, &[g_res[0]])?;

        // 2. Non-tail recursive closure:
        //    self_call(self_fn, n, owned_str) -> 0 + self_fn(...) until n == 0 or #stackOverflow
        let (fid_clo, rid_clo, p_clo) = b.begin_function(
            interner.intern("run_rec_clo"),
            &[
                ParamSpec::new(bounded_i64(0, 100)),
                ParamSpec::new(EdgeFact::typed(ZirType::Str)),
            ],
            true,
            sp,
        )?;
        let (lam_rid, lp) = b.create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(EdgeFact::unknown()),
                ParamSpec::new(bounded_i64(0, 100)),
                ParamSpec::new(EdgeFact::typed(ZirType::Str)),
            ],
        )?;
        let (_, lz) = b.emit_const(lam_rid, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
        let (_, l1) = b.emit_const(lam_rid, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
        let (_, done) = b.emit_prim(
            lam_rid,
            PrimOp::Eq,
            &[lp[1], lz],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (l_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, n_dec) = b.emit_prim(l_rec, PrimOp::Sub, &[lp[1], l1], bounded_i64(-1, 100), sp)?;
        let (_, next_v) = b.emit_apply(
            l_rec,
            ApplyTarget::Indirect,
            &[lp[0], lp[0], n_dec, lp[2]],
            &[EdgeFact::unknown()],
            sp,
        )?;
        let (_, next_add) = b.emit_prim(
            l_rec,
            PrimOp::Add,
            &[lz, next_v[0]],
            EdgeFact::unknown(),
            sp,
        )?;
        b.set_region_results(l_rec, &[next_add])?;
        let (l_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, ok_v) = b.emit_const(
            l_base,
            ConstVal::Int(Int::from(77)),
            bounded_i64(77, 77),
            sp,
        )?;
        b.set_region_results(l_base, &[ok_v])?;
        let (_, lg) = b.emit_gamma(
            lam_rid,
            done,
            &[],
            &[l_rec, l_base],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(lam_rid, &[lg[0]])?;

        let (_, clo) = b.emit_lambda(rid_clo, lam_rid, 3, 1, &[], EdgeFact::unknown(), sp)?;
        let (_, clo_out) = b.emit_apply(
            rid_clo,
            ApplyTarget::Indirect,
            &[clo, clo, p_clo[0], p_clo[1]],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(rid_clo, &[clo_out[0]])?;

        let module = b.finish();
        let (jit_on, jit_off) = compile_pair(&module, atoms)?;
        let mut rt = RtContext::new(4);

        for jit in [&jit_on, &jit_off] {
            assert_eq!(
                jit.call_func(fid_boom, &mut rt, &[Word::int(0)])?,
                Word::int(0)
            );
            assert_eq!(
                jit.call_func(fid_boom, &mut rt, &[Word::int(5)])?,
                Word::atom(atoms.stack_overflow)
            );
            let msg = rt.heap.alloc_rope_str("owned-closure-arg")?;
            assert_eq!(
                jit.call_func(fid_clo, &mut rt, &[Word::int(2), msg])?,
                Word::int(77)
            );
            assert_eq!(
                jit.call_func(fid_clo, &mut rt, &[Word::int(50), msg])?,
                Word::atom(atoms.stack_overflow)
            );
            rt.heap.dec_rc(msg)?;
            assert_eq!(rt.heap.live_objects(), 0);
        }
        Ok(())
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn else_handle_bare_atom_handler_binds_true_atom_id_from_atom_payload() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let err_sym = interner.intern("err");
        let mut b = ModuleBuilder::new();
        let sp = Span::synthetic();

        let (fid, rid, _) = b.begin_function(interner.intern("catch_bare"), &[], true, sp)?;
        let (body_rid, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, msg) = b.emit_const(
            body_rid,
            ConstVal::Str("boom".to_owned()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )?;
        let (_, payload_atom) = b.emit_prim(
            body_rid,
            PrimOp::AtomWrap(err_sym),
            &[msg],
            EdgeFact::typed(ZirType::Atom(None)),
            sp,
        )?;
        b.set_region_results(body_rid, &[payload_atom])?;

        let (arm_rid, arm_p) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(
                err_sym,
            ))))],
        )?;
        b.set_region_results(arm_rid, &[arm_p[0]])?;

        let (_, res) = b.emit_else_handle(
            rid,
            body_rid,
            &[ElseArm {
                atom: err_sym,
                handler: arm_rid,
            }],
            None,
            &[],
            &[EdgeFact::typed(ZirType::Atom(Some(err_sym)))],
            sp,
        )?;
        b.set_region_results(rid, &[res[0]])?;

        let module = b.finish();
        let (jit_on, jit_off) = compile_pair(&module, atoms)?;
        let mut rt = RtContext::default();
        for jit in [&jit_on, &jit_off] {
            let out = jit.call_func(fid, &mut rt, &[])?;
            assert_eq!(out, Word::atom(err_sym.0));
            assert_eq!(rt.heap.live_objects(), 0);
        }
        Ok(())
    }
}
