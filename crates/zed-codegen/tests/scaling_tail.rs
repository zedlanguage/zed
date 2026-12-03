//! `1x -> 8x` scaling benchmarks for `R2-04` Part 2 (`tail-codegen`, hardened for `S6-21`):
//! 1. `zed_codegen_tail_rec_exec`: `O(N)` work and `O(1)` (`<= 1.5x`) heap bytes on
//!    self-tail-recursive record update under tight `stack_limit = 32` (zero setup/teardown in closure).
//! 2. `zed_codegen_contify_and_lower_64_to_512`: `O(N log N)` (`<= 9.0x`) work and bytes
//!    compiling `64 -> 512` contified local tail-lambdas + self-tail-recursive functions.
//!
//! Also includes a quadratic negative control proving `zed-benchkit` rejects `O(n^2)` regressions.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating, check_scaling_fresh,
};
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

struct TailExecGuard {
    rt: RtContext,
    init: Word,
    out: Word,
}

impl Drop for TailExecGuard {
    #[expect(
        unsafe_code,
        reason = "releasing owned RtHeap words outside PMU window"
    )]
    fn drop(&mut self) {
        // SAFETY: `self.init` and `self.out` are owned live Words in `self.rt.heap`.
        unsafe {
            let _ = self.rt.heap.dec_rc(self.init);
            let _ = self.rt.heap.dec_rc(self.out);
            assert_eq!(self.rt.heap.live_objects(), 0);
        }
    }
}

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn assert_scaling(rep: &ScalingReport, bytes_exp: BytesExpectation, max_bytes_ratio: f64) {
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
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} failed Linear work expectation: {rep:?}",
        rep.name
    );
    assert!(
        rep.assert_bytes(bytes_exp).is_ok(),
        "{} failed bytes expectation {bytes_exp:?}: {rep:?}",
        rep.name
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
        // 1. Tail-recursive record update execution: O(N) work and O(1) (<= 1.5x) heap bytes!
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

        let rep_exec = check_scaling_fresh(
            "zed_codegen_tail_rec_exec",
            20_000,
            5,
            |n| {
                let mut rt = RtContext::new(32);
                let init = rt
                    .heap
                    .alloc_record(&[(f_val.0, Word::int(0))])
                    .expect("alloc init record");
                (n as i64, rt, init)
            },
            |(steps, mut rt, init)| {
                let out = jit
                    .call_func(fid, &mut rt, &[Word::int(steps), init])
                    .expect("tail rec call");
                let got_v = rt.heap.record_get(out, f_val.0).expect("record_get");
                assert_eq!(got_v, Word::int(steps));
                black_box((TailExecGuard { rt, init, out }, got_v))
            },
        )?;
        assert_scaling(&rep_exec, BytesExpectation::MustAllocate, 1.5);

        // 2. Contification + RC re-plan + tail analysis + Cranelift JIT compilation (64 -> 512).
        let rep_comp = check_scaling_allocating(
            "zed_codegen_contify_and_lower_64_to_512",
            64,
            3,
            |n| {
                (
                    n,
                    build_contify_and_tail_batch(n).expect("build contify batch"),
                )
            },
            |(n, (m, rc, atoms))| {
                let compiled = JitModule::compile(
                    m,
                    rc,
                    JitConfig {
                        opt_level: OptLevel::Fast,
                        enable_proof_opts: true,
                        atoms: *atoms,
                    },
                )
                .expect("contify compile");
                assert_eq!(compiled.opt_stats().contified_lambdas, *n);
                assert_eq!(compiled.opt_stats().tail_calls_lowered, *n);
                black_box(compiled)
            },
        )?;
        assert_scaling(&rep_comp, BytesExpectation::MustAllocate, PREFERRED_RATIO);

        // 3. Quadratic negative control proving PMU check rejects `O(n^2)` regressions.
        let quad = check_scaling(
            "zed_codegen_tail_quadratic_negative_control",
            256,
            3,
            |n| (0..n as u64).collect::<Vec<u64>>(),
            |xs| {
                let mut acc = 0u64;
                for &x in xs {
                    for &y in xs {
                        acc = acc.wrapping_add(black_box(x ^ y));
                    }
                }
                black_box(acc)
            },
        );
        assert!(
            matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
            "quadratic negative control must fail with WorkLimitExceeded, got {quad:?}"
        );
        Ok(())
    }
}
