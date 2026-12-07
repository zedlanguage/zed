//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for `R9-00b/repl-futamura`:
//! 1. `O(1)` (`<= 1.5x`): cold `:mode auto` single-expression `interpret_source`
//!    (`fparse_compile_source` + `fzir_eval_zir`, zero native codegen) + `:redef`
//!    body-only swap + `:undo` on a pre-built `128 -> 1,024` live-function &
//!    `Clean`-binding session (`check_scaling_fresh`, zero interior mutability).
//! 2. `O(1)` (`<= 1.5x`, `ExpectZero` `0 -> 0 B`): `FnSlotId` & ZIR `alpha_hash`
//!    open-addressed lookup over proportionally populated (`cap / 16`)
//!    `2,048 -> 16,384` tables (`check_scaling_fresh`, zero interior mutability).
//! 3. `O(N)` (`<= 9.0x` preferred, `MustAllocate`):
//!    - Multi-cell REPL session batch evaluation & adaptive promotion (`64 -> 512`).
//!    - `:zir` + `:compile-zir` W^X promotion & 4-mode parity pipeline (`64 -> 512`).
//! 4. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`,
//!    and `SublinearLimitExceeded` all fail when invariants are violated.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, compile_source};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct CompiledUnitJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledUnitJit {
    fn compile_src(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source(name, src, CompileConfig::default())?;
        assert!(!unit.has_errors(), "compile errors in `{name}`");
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let cfg = JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
        Ok(Self { unit, jit })
    }

    fn sym(&self, fn_name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing symbol `{fn_name}`").into())
    }
}

fn read_tooling_file(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/tooling")
        .join(rel);
    Ok(fs::read_to_string(path)?)
}

fn read_composed_futamura_with_o1_driver() -> Result<String, Box<dyn Error>> {
    let p = read_tooling_file("repl/futamura_parse.zed")?;
    let z = read_tooling_file("repl/futamura_zir.zed")?;
    let f = read_tooling_file("repl/futamura.zed")?;
    let o1_driver = r#"
rfut_bench_cold_interp_and_redef_o1(s: FutamuraSession, target_slot: int, reps: int) -> int = {
    local cold_src = Bytes(54, 32, 42, 32, 55);
    local cold_v = match fparse_compile_source(cold_src, 0, 0, false) {
        #invalidZir -> -1,
        pkt -> {
            local m = FzirModule(
                ops: pkt.ops, arg_a: pkt.arg_a, arg_b: pkt.arg_b,
                param_count: pkt.param_count, ret_ty: pkt.ret_ty,
                sig_hash: pkt.sig_hash, alpha_hash: pkt.alpha_hash,
                required_caps: pkt.required_caps, taint_level: pkt.taint_level,
                reads_secret: pkt.reads_secret, cryptosafe: pkt.cryptosafe,
                rc_allocs: pkt.rc_allocs, rc_dups: pkt.rc_dups,
                rc_drops: pkt.rc_drops, rc_live_out: pkt.rc_live_out,
                node_ranks: pkt.node_ranks, rank_from: pkt.rank_from,
                rank_to: pkt.rank_to, verified: false,
            );
            match fzir_eval_zir(m, 0, 256, 1) {
                #invalidZir -> -1, #capDenied -> -1, #divByZero -> -1,
                out -> if out.live_objects == 0 { out.val } else { -1 },
            }
        },
    };
    if cold_v != 42 { -1 }
    else { rfut_bench_cold_and_redef_o1(s, target_slot, reps) }
};
"#;
    Ok(format!("{p}\n{z}\n{f}\n{o1_driver}\n"))
}

fn slot_bucket(key: i64, mask: i64) -> usize {
    (((key & 268_435_455) ^ 16_777_213)
        .wrapping_mul(1_000_003)
        .wrapping_add(14_695_981)
        & mask) as usize
}

fn alpha_bucket(key: i64, mask: i64) -> usize {
    (((key & 268_435_455) ^ 33_554_393)
        .wrapping_mul(1_000_003)
        .wrapping_add(21_990_232)
        & mask) as usize
}

struct PrebuiltFutamuraFixture {
    ctx: RtContext,
    session: Option<OwnedWord>,
    target_slot: OwnedWord,
    reps: OwnedWord,
    baseline_live: u64,
}

impl PrebuiltFutamuraFixture {
    fn new(jit: &JitModule, build_sym: SymId, n: usize, reps: i64) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let n_word = OwnedWord::int(n as i64);
        let built = jit.call_by_name_owned(build_sym, &mut ctx, &[&n_word]);
        assert!(built.is_ok(), "failed to build sized FutamuraSession");
        let session = built.ok();
        let baseline_live = ctx.heap.live_objects();
        assert!(baseline_live > 0, "expected live heap objects in session");
        Self {
            ctx,
            session,
            target_slot: OwnedWord::int((n / 2) as i64),
            reps: OwnedWord::int(reps),
            baseline_live,
        }
    }
}

impl Drop for PrebuiltFutamuraFixture {
    fn drop(&mut self) {
        if let Some(word) = self.session.take() {
            let rel = self.ctx.heap.release(word);
            assert!(rel.is_ok(), "failed to release prebuilt FutamuraSession");
            assert_eq!(
                self.ctx.heap.live_objects(),
                0,
                "leaked objects after releasing prebuilt FutamuraSession"
            );
        }
    }
}

struct O1LookupTableFixture {
    ctx: RtContext,
    slot_keys: Option<OwnedWord>,
    slot_vals: Option<OwnedWord>,
    alpha_keys: Option<OwnedWord>,
    alpha_vals: Option<OwnedWord>,
    mask: OwnedWord,
    q_slot: OwnedWord,
    q_alpha: OwnedWord,
    reps: OwnedWord,
    baseline_live: u64,
}

impl O1LookupTableFixture {
    fn new(cap: usize, reps: i64) -> Self {
        assert!(cap.is_power_of_two() && cap >= 64);
        let mask = (cap - 1) as i64;
        let mut sk = vec![-1_i64; cap];
        let mut sv = vec![0_i64; cap];
        let mut hk = vec![-1_i64; cap];
        let mut hv = vec![0_i64; cap];

        // Scale occupancy proportionally: `cap / 16` live FnSlotIds & ZIR alpha_hashes.
        let count = (cap / 16) as i64;
        let mut q_slot = -1_i64;
        let mut q_alpha = -1_i64;
        for i in 1..=count {
            let s_key = i * 7_919 + 1_000_003;
            let mut idx = slot_bucket(s_key, mask);
            let mut dist = 0usize;
            while sk[idx] != -1 {
                idx = (idx + 1) & (cap - 1);
                dist += 1;
            }
            sk[idx] = s_key;
            sv[idx] = i * 13;
            if dist == 0 && i >= count / 2 && q_slot < 0 {
                q_slot = s_key;
            }

            let a_key = i * 10_472 + 2_000_003;
            let mut a_idx = alpha_bucket(a_key, mask);
            let mut a_dist = 0usize;
            while hk[a_idx] != -1 {
                a_idx = (a_idx + 1) & (cap - 1);
                a_dist += 1;
            }
            hk[a_idx] = a_key;
            hv[a_idx] = i * 19;
            if a_dist == 0 && i >= count / 2 && q_alpha < 0 {
                q_alpha = a_key;
            }
        }
        assert!(q_slot > 0 && q_alpha > 0, "failed to pick zero-probe keys");

        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let mk_vec = |ctx: &mut RtContext, xs: &[i64]| -> OwnedWord {
            let words: Vec<OwnedWord> = xs.iter().map(|&v| OwnedWord::int(v)).collect();
            let refs: Vec<&OwnedWord> = words.iter().collect();
            let allocated = ctx.heap.alloc_array_owned(&refs);
            assert!(allocated.is_ok(), "alloc_array_owned failed");
            allocated.unwrap_or_else(|_| OwnedWord::int(0))
        };
        let slot_keys = Some(mk_vec(&mut ctx, &sk));
        let slot_vals = Some(mk_vec(&mut ctx, &sv));
        let alpha_keys = Some(mk_vec(&mut ctx, &hk));
        let alpha_vals = Some(mk_vec(&mut ctx, &hv));
        let baseline_live = ctx.heap.live_objects();
        assert_eq!(baseline_live, 4, "expected exactly 4 prebuilt table arrays");
        Self {
            ctx,
            slot_keys,
            slot_vals,
            alpha_keys,
            alpha_vals,
            mask: OwnedWord::int(mask),
            q_slot: OwnedWord::int(q_slot),
            q_alpha: OwnedWord::int(q_alpha),
            reps: OwnedWord::int(reps),
            baseline_live,
        }
    }
}

impl Drop for O1LookupTableFixture {
    fn drop(&mut self) {
        for slot in [
            self.slot_keys.take(),
            self.slot_vals.take(),
            self.alpha_keys.take(),
            self.alpha_vals.take(),
        ]
        .into_iter()
        .flatten()
        {
            let rel = self.ctx.heap.release(slot);
            assert!(rel.is_ok(), "failed to release O(1) table vec");
        }
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "leaked objects after releasing O(1) lookup table fixture"
        );
    }
}

fn invoke_positive_checked(
    jit: &JitModule,
    sym: SymId,
    ctx: &mut RtContext,
    args: &[&OwnedWord],
    expected_live: u64,
) -> u64 {
    let res = jit.call_by_name_owned(sym, ctx, args);
    assert!(res.is_ok(), "JIT scaling call failed");
    if let Ok(out) = res {
        let val = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|w| w.as_word().as_int())
            .unwrap_or(-1);
        assert!(val > 0, "scaling driver returned non-positive value {val}");
        let rel = ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        let live = ctx.heap.live_objects();
        assert_eq!(live, expected_live, "heap leak during PMU scaling");
        black_box((val as u64) ^ live)
    } else {
        u64::MAX
    }
}

fn assert_report(
    report: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_repl_futamura_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x in `{}`",
        report.work_ratio,
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x in `{}`",
            br,
            report.name
        );
    }
    Ok(())
}

#[test]
fn r9_repl_futamura_pmu_scaling_and_negative_controls() -> TestRes {
    let composed_src = read_composed_futamura_with_o1_driver()?;
    let fut = CompiledUnitJit::compile_src("r9_repl_futamura_composed", &composed_src)?;

    // 1. O(1) <= 1.5x: Cold `:mode auto` single-expr `interpret_source` + `:redef` body-only swap
    //    preserving all unrelated `Clean` bindings across `128 -> 1,024` session size.
    let sym_build_sess = fut.sym("rfut_build_sized_session")?;
    let sym_cold_redef = fut.sym("rfut_bench_cold_interp_and_redef_o1")?;
    let r_o1_redef = check_scaling_fresh(
        "r9_rfut_cold_interp_and_redef_o1_128_to_1024",
        128,
        3,
        |n| PrebuiltFutamuraFixture::new(&fut.jit, sym_build_sess, n, 128),
        |mut fx| {
            let acc = if let Some(sess_w) = fx.session.as_ref() {
                invoke_positive_checked(
                    &fut.jit,
                    sym_cold_redef,
                    &mut fx.ctx,
                    &[sess_w, &fx.target_slot, &fx.reps],
                    fx.baseline_live,
                )
            } else {
                u64::MAX
            };
            (black_box(acc), fx)
        },
    )?;
    assert_report(&r_o1_redef, BytesExpectation::MustAllocate, O1_CAP, O1_CAP)?;

    // 2. O(1) <= 1.5x, ExpectZero (0 -> 0 B): FnSlotId + ZIR alpha_hash lookup over
    //    proportionally populated (`cap / 16`) `2,048 -> 16,384` tables.
    let sym_lookup = fut.sym("fzir_bench_lookup_o1")?;
    let r_o1_lookup = check_scaling_fresh(
        "r9_rfut_slot_alpha_lookup_o1_2048_to_16384",
        2_048,
        3,
        |cap| O1LookupTableFixture::new(cap, 4_096),
        |mut fx| {
            let acc = if let (Some(sk), Some(sv), Some(hk), Some(hv)) = (
                fx.slot_keys.as_ref(),
                fx.slot_vals.as_ref(),
                fx.alpha_keys.as_ref(),
                fx.alpha_vals.as_ref(),
            ) {
                invoke_positive_checked(
                    &fut.jit,
                    sym_lookup,
                    &mut fx.ctx,
                    &[sk, sv, hk, hv, &fx.mask, &fx.q_slot, &fx.q_alpha, &fx.reps],
                    fx.baseline_live,
                )
            } else {
                u64::MAX
            };
            (black_box(acc), fx)
        },
    )?;
    assert_report(&r_o1_lookup, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // 3a. O(N) <= 9.0x, MustAllocate: Linear multi-cell REPL session batch evaluation (`64 -> 512`).
    let sym_multi_cell = fut.sym("rfut_bench_multi_cell_eval")?;
    let mut ctx_lin_a = RtContext::new(DEFAULT_STACK_LIMIT);
    let r_multi = check_scaling(
        "r9_rfut_multi_cell_batch_64_to_512",
        64,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| invoke_positive_checked(&fut.jit, sym_multi_cell, &mut ctx_lin_a, &[arg], 0),
    )?;
    r_multi.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_multi,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // 3b. O(N) <= 9.0x, MustAllocate: Linear `:zir` + `:compile-zir` promotion batch (`64 -> 512`).
    let sym_promote = fut.sym("fzir_bench_compile_promote_batch")?;
    let mut ctx_lin_b = RtContext::new(DEFAULT_STACK_LIMIT);
    let r_promote = check_scaling(
        "r9_rfut_zir_promote_batch_64_to_512",
        64,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| invoke_positive_checked(&fut.jit, sym_promote, &mut ctx_lin_b, &[arg], 0),
    )?;
    r_promote.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_promote,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // 4. Negative controls: WorkLimitExceeded (quadratic), UnexpectedAllocation (ExpectZero),
    //    and SublinearLimitExceeded (linear scan under Sublinear 1.5x).
    let quad_err = check_scaling(
        "r9_rfut_neg_ctrl_quadratic",
        96,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(black_box(a).wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad_err {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(
                ratio >= HARD_LIMIT_RATIO,
                "expected >= {HARD_LIMIT_RATIO}x, got {ratio:.2}x"
            );
            eprintln!("[r9_repl_futamura_scaling] neg_ctrl_quadratic rejected: {ratio:.2}x");
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let alloc_rep = check_scaling(
        "r9_rfut_neg_ctrl_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let v = black_box(vec![1u8; n]);
            black_box(v.len() as u64)
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating closure must fail ExpectZero"
    );
    assert!(
        matches!(
            r_multi.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating multi-cell batch must fail ExpectZero"
    );
    assert!(
        matches!(
            r_promote.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "linear promotion batch must fail Sublinear(1.5x)"
    );
    Ok(())
}
