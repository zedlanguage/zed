//! `1x -> 8x` scaling benchmarks for `R2-04` Part 2 (`tail-codegen`):
//! 1. `zed_codegen_tail_rec_exec`: `O(N)` work and `O(1)` (`1.00x`) heap bytes on
//!    self-tail-recursive record update under tight `stack_limit = 32`.
//! 2. `zed_codegen_contify_and_lower`: `O(N log N)` (`<= 9.0x`) work and bytes
//!    compiling `N` contified local tail-lambdas + self-tail-recursive functions.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder,
    ModuleRcPlan, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn assert_scaling(rep: &ScalingReport, max_bytes_ratio: f64) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} exceeded {:.1}x work ratio: {:.2}x",
        rep.name,
        PREFERRED_RATIO,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes_ratio,
            "{} exceeded {:.1}x bytes ratio: {:.2}x",
            rep.name,
            max_bytes_ratio,
            br
        );
    }
}

fn build_tail_record_loop() -> Result<(ZirModule, ModuleRcPlan, AtomTable, SymId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let f_val = interner.intern("v");
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let rec_f = EdgeFact::typed(ZirType::Record(vec![(f_val, ZirType::Int)]));
    let int_f = bounded(0, 1_000_000);

    let (fid, root, params) = b.begin_function(
        interner.intern("rec_tail"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(rec_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, o) = b.emit_const(root, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, done) = b.emit_prim(
        root,
        PrimOp::Le,
        &[params[0], z],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;

    let (br_rec, br_rec_p) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(rec_f.clone())])?;
    let (_, cur_v) = b.emit_prim(
        br_rec,
        PrimOp::RecordGet(f_val),
        &[br_rec_p[0]],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, next_v) = b.emit_prim(br_rec, PrimOp::Add, &[cur_v, o], EdgeFact::unknown(), sp)?;
    let (_, next_rec) = b.emit_prim(
        br_rec,
        PrimOp::RecordWith(f_val),
        &[br_rec_p[0], next_v],
        rec_f.clone(),
        sp,
    )?;
    let (_, next_n) = b.emit_prim(br_rec, PrimOp::Sub, &[params[0], o], int_f, sp)?;
    let (_, tail_r) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &[next_n, next_rec],
        std::slice::from_ref(&rec_f),
        sp,
    )?;
    b.set_region_results(br_rec, &[tail_r[0]])?;

    let (br_base, br_base_p) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(rec_f.clone())])?;
    b.set_region_results(br_base, &[br_base_p[0]])?;

    let (_, g) = b.emit_gamma(root, done, &[params[1]], &[br_rec, br_base], &[rec_f], sp)?;
    b.set_region_results(root, &[g[0]])?;

    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    Ok((module, rc, atoms, f_val))
}

fn build_contify_and_tail_batch(
    count: usize,
) -> Result<(ZirModule, ModuleRcPlan, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = bounded(0, 100_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    for i in 0..count {
        let name = interner.intern(&format!("fn_{i}"));
        let (fid, root, params) = b.begin_function(
            name,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
            i == 0,
            sp,
        )?;
        if i == 0 {
            b.set_entry(fid);
        }
        let (lam_r, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
        let (_, k1) = b.emit_const(lam_r, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
        let (_, kadd) = b.emit_prim(lam_r, PrimOp::Add, &[lp[0], k1], int_f.clone(), sp)?;
        b.set_region_results(lam_r, &[kadd])?;
        let (_, clo) = b.emit_lambda(root, lam_r, 1, 1, &[], EdgeFact::unknown(), sp)?;

        let (_, z) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
        let (_, o) = b.emit_const(root, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
        let (_, done) = b.emit_prim(root, PrimOp::Le, &[params[0], z], bool_f.clone(), sp)?;

        let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, n_dec) = b.emit_prim(br_rec, PrimOp::Sub, &[params[0], o], int_f.clone(), sp)?;
        let (_, acc_inc) = b.emit_prim(br_rec, PrimOp::Add, &[params[1], o], int_f.clone(), sp)?;
        let (_, tail_call) = b.emit_apply(
            br_rec,
            ApplyTarget::Direct(fid),
            &[n_dec, acc_inc],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(br_rec, &[tail_call[0]])?;

        let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, join_call) = b.emit_apply(
            br_base,
            ApplyTarget::Indirect,
            &[clo, params[1]],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(br_base, &[join_call[0]])?;

        let (_, g) = b.emit_gamma(
            root,
            done,
            &[],
            &[br_rec, br_base],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(root, &[g[0]])?;
    }

    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    Ok((module, rc, atoms))
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn r2_tail_exec_and_contify_compile_scale_cleanly() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        // 1. Tail-recursive record update execution: O(N) work and O(1) (1.00x) heap bytes!
        let (m_exec, rc_exec, atoms_exec, f_val) = build_tail_record_loop()?;
        let jit = JitModule::compile(
            &m_exec,
            &rc_exec,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: atoms_exec,
            },
        )?;
        assert_eq!(jit.opt_stats().tail_calls_lowered, 1);
        let fid = FuncId(0);

        let rep_exec = check_scaling(
            "zed_codegen_tail_rec_exec",
            20_000,
            5,
            |n| n as i64,
            |&steps| {
                let mut rt = RtContext::new(32);
                let init = rt
                    .heap
                    .alloc_record(&[(f_val.0, Word::int(0))])
                    .unwrap_or(Word::unit());
                let out = jit
                    .call_func(fid, &mut rt, &[Word::int(steps), init])
                    .unwrap_or(Word::unit());
                let got_v = rt.heap.record_get(out, f_val.0).unwrap_or(Word::unit());
                assert_eq!(got_v, Word::int(steps));
                let _ = rt.heap.dec_rc(init);
                let _ = rt.heap.dec_rc(out);
                assert_eq!(rt.heap.live_objects(), 0);
                black_box(got_v);
            },
        )?;
        assert_scaling(&rep_exec, 1.5);

        // 2. Contification + RC re-plan + tail analysis + Cranelift JIT compilation scaling: <= 9.0x!
        let rep_comp = check_scaling(
            "zed_codegen_contify_and_lower",
            20,
            3,
            |n| build_contify_and_tail_batch(n).ok().map(|t| (n, t)),
            |entry| {
                assert!(entry.is_some());
                if let Some((n, (m, rc, atoms))) = entry {
                    let compiled = JitModule::compile(
                        m,
                        rc,
                        JitConfig {
                            opt_level: OptLevel::Fast,
                            enable_proof_opts: true,
                            atoms: *atoms,
                        },
                    );
                    assert!(compiled.is_ok());
                    if let Ok(j) = compiled {
                        assert_eq!(j.opt_stats().contified_lambdas, *n);
                        assert_eq!(j.opt_stats().tail_calls_lowered, *n);
                        black_box(j.opt_stats().tail_calls_lowered);
                    }
                }
            },
        )?;
        assert_scaling(&rep_comp, PREFERRED_RATIO);
        Ok(())
    }
}
