//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for `R9-00b/repl-futamura`:
//! 1. `O(1)` (`<= 1.5x`): cold `:mode auto` single-expr + `:redef` body swap (`128 -> 1,024`)
//!    AND signature-change `:redef` + `:undo` indexed drop/restore (`64 -> 512`).
//! 2. `O(1)` (`<= 1.5x`, `ExpectZero` `0 -> 0 B`): `FnSlotId` & ZIR `alpha_hash` lookup (`2,048 -> 16,384`).
//! 3. `O(N)` (`<= 9.0x` preferred, `MustAllocate`): multi-cell eval, source-path `:compile-zir`
//!    promote batch, and linear ZIR verifier (`64 -> 512`).
//! 4. Negative controls: `WorkLimitExceeded`, `UnexpectedAllocation`, and O(B) binding scan
//!    failing `SublinearLimitExceeded`.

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
use zed_driver::{CompileConfig, CompiledUnit, compile_source_with_mode};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_syntax::SyntaxMode;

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
        let unit =
            compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(!unit.has_errors(), "compile errors in `{name}`");
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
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
    Ok(fs::read_to_string(
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../zed/tooling")
            .join(rel),
    )?)
}

fn read_composed_futamura_with_o1_driver() -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for rel in [
        "repl/futamura_parse.zed",
        "repl/futamura_parse_expr.zed",
        "repl/futamura_zir.zed",
        "repl/futamura_zir_wx.zed",
        "repl/futamura_native.zed",
        "repl/futamura.zed",
        "repl/futamura_redef.zed",
        "repl/futamura_bench.zed",
    ] {
        out.push_str(&read_tooling_file(rel)?);
        out.push('\n');
    }
    out.push_str(
        r#"
rfut_bench_cold_interp_and_redef_o1(s: FutamuraSession, target_slot: int, reps: int) -> int = {
    cold_src = Bytes(54, 32, 42, 32, 55);
    cold_v = match fparse_compile_source(cold_src, 0, 0, false) {
        #invalidZir -> -1,
        pkt -> match fzir_eval_zir(fzir_from_packet(pkt), 0, 256, 1) {
            #invalidZir -> -1, #capDenied -> -1, #divByZero -> -1,
            out -> out.val,
        },
    };
    if cold_v != 42 { -1 } else { rfut_bench_cold_and_redef_o1(s, target_slot, reps) }
};
"#,
    );
    Ok(out)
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
        let built = jit.call_by_name_owned(build_sym, &mut ctx, &[&OwnedWord::int(n as i64)]);
        assert!(built.is_ok(), "failed to build sized FutamuraSession");
        let baseline_live = ctx.heap.live_objects();
        assert!(baseline_live > 0);
        Self {
            ctx,
            session: built.ok(),
            target_slot: OwnedWord::int((n / 2) as i64),
            reps: OwnedWord::int(reps),
            baseline_live,
        }
    }
}
impl Drop for PrebuiltFutamuraFixture {
    fn drop(&mut self) {
        if let Some(word) = self.session.take() {
            assert!(self.ctx.heap.release(word).is_ok());
            assert_eq!(
                self.ctx.heap.live_objects(),
                0,
                "leaked prebuilt FutamuraSession"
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
        let (mut sk, mut sv, mut hk, mut hv) = (
            vec![-1_i64; cap],
            vec![0_i64; cap],
            vec![-1_i64; cap],
            vec![0_i64; cap],
        );
        let (count, mut q_slot, mut q_alpha) = ((cap / 16) as i64, -1_i64, -1_i64);
        for i in 1..=count {
            let (s_key, mut idx, mut dist) = (
                i * 7_919 + 1_000_003,
                slot_bucket(i * 7_919 + 1_000_003, mask),
                0usize,
            );
            while sk[idx] != -1 {
                idx = (idx + 1) & (cap - 1);
                dist += 1;
            }
            sk[idx] = s_key;
            sv[idx] = i * 13;
            if dist == 0 && i >= count / 2 && q_slot < 0 {
                q_slot = s_key;
            }
            let (a_key, mut ai, mut ad) = (
                i * 10_472 + 2_000_003,
                alpha_bucket(i * 10_472 + 2_000_003, mask),
                0usize,
            );
            while hk[ai] != -1 {
                ai = (ai + 1) & (cap - 1);
                ad += 1;
            }
            hk[ai] = a_key;
            hv[ai] = i * 19;
            if ad == 0 && i >= count / 2 && q_alpha < 0 {
                q_alpha = a_key;
            }
        }
        assert!(q_slot > 0 && q_alpha > 0);
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let mk = |ctx: &mut RtContext, xs: &[i64]| -> OwnedWord {
            let ws: Vec<OwnedWord> = xs.iter().map(|&v| OwnedWord::int(v)).collect();
            let refs: Vec<&OwnedWord> = ws.iter().collect();
            let a = ctx.heap.alloc_array_owned(&refs);
            assert!(a.is_ok());
            a.unwrap_or_else(|_| OwnedWord::int(0))
        };
        let (slot_keys, slot_vals, alpha_keys, alpha_vals) = (
            Some(mk(&mut ctx, &sk)),
            Some(mk(&mut ctx, &sv)),
            Some(mk(&mut ctx, &hk)),
            Some(mk(&mut ctx, &hv)),
        );
        let baseline_live = ctx.heap.live_objects();
        assert_eq!(baseline_live, 4);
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
            assert!(self.ctx.heap.release(slot).is_ok());
        }
        assert_eq!(self.ctx.heap.live_objects(), 0, "leaked O(1) lookup table");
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
        assert!(ctx.heap.release(out).is_ok());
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
        report.bytes_large
    );
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x in `{}`",
        report.work_ratio,
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes {:.2}x > {max_bytes:.2}x in `{}`",
            br,
            report.name
        );
    }
    Ok(())
}

#[test]
fn r9_repl_futamura_o1_redef_and_sig_undo_pmu() -> TestRes {
    let fut =
        CompiledUnitJit::compile_src("r9_rfut_o1", &read_composed_futamura_with_o1_driver()?)?;
    let (sym_build, sym_cold, sym_sig) = (
        fut.sym("rfut_build_sized_session")?,
        fut.sym("rfut_bench_cold_interp_and_redef_o1")?,
        fut.sym("rfut_bench_sig_redef_undo_o1")?,
    );
    let r_o1 = check_scaling_fresh(
        "r9_rfut_cold_interp_and_redef_o1_128_to_1024",
        128,
        3,
        |n| PrebuiltFutamuraFixture::new(&fut.jit, sym_build, n, 128),
        |mut fx| {
            let acc = fx.session.as_ref().map_or(u64::MAX, |w| {
                invoke_positive_checked(
                    &fut.jit,
                    sym_cold,
                    &mut fx.ctx,
                    &[w, &fx.target_slot, &fx.reps],
                    fx.baseline_live,
                )
            });
            (black_box(acc), fx)
        },
    )?;
    assert_report(&r_o1, BytesExpectation::MustAllocate, O1_CAP, O1_CAP)?;

    let r_sig = check_scaling_fresh(
        "r9_rfut_sig_redef_undo_o1_64_to_512",
        64,
        3,
        |n| PrebuiltFutamuraFixture::new(&fut.jit, sym_build, n, 64),
        |mut fx| {
            let acc = fx.session.as_ref().map_or(u64::MAX, |w| {
                invoke_positive_checked(
                    &fut.jit,
                    sym_sig,
                    &mut fx.ctx,
                    &[w, &fx.target_slot, &fx.reps],
                    fx.baseline_live,
                )
            });
            (black_box(acc), fx)
        },
    )?;
    assert_report(&r_sig, BytesExpectation::MustAllocate, O1_CAP, O1_CAP)
}

#[test]
fn r9_repl_futamura_o1_lookup_zero_alloc_pmu() -> TestRes {
    let fut =
        CompiledUnitJit::compile_src("r9_rfut_lookup", &read_composed_futamura_with_o1_driver()?)?;
    let sym_lookup = fut.sym("fzir_bench_lookup_o1")?;
    let r_o1 = check_scaling_fresh(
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
    assert_report(&r_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)
}

#[test]
fn r9_repl_futamura_linear_batches_pmu() -> TestRes {
    let fut =
        CompiledUnitJit::compile_src("r9_rfut_lin", &read_composed_futamura_with_o1_driver()?)?;
    for (name, fn_name) in [
        (
            "r9_rfut_multi_cell_batch_64_to_512",
            "rfut_bench_multi_cell_eval",
        ),
        (
            "r9_rfut_zir_promote_batch_64_to_512",
            "fzir_bench_compile_promote_batch",
        ),
        (
            "r9_rfut_zir_verify_linear_64_to_512",
            "fzir_bench_verify_linear",
        ),
    ] {
        let sym = fut.sym(fn_name)?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let rep = check_scaling(
            name,
            64,
            3,
            |n| OwnedWord::int(n as i64),
            |arg| invoke_positive_checked(&fut.jit, sym, &mut ctx, &[arg], 0),
        )?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
        assert_report(
            &rep,
            BytesExpectation::MustAllocate,
            LINEAR_WORK_CAP,
            PREFERRED_RATIO,
        )?;
    }
    Ok(())
}

#[test]
fn r9_repl_futamura_negative_controls_pmu() -> TestRes {
    let fut =
        CompiledUnitJit::compile_src("r9_rfut_neg", &read_composed_futamura_with_o1_driver()?)?;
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
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio >= HARD_LIMIT_RATIO)
    );
    let alloc_rep = check_scaling(
        "r9_rfut_neg_ctrl_alloc",
        128,
        3,
        |n| n,
        |&n| black_box(black_box(vec![1u8; n]).len() as u64),
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let (sym_build, sym_scan) = (
        fut.sym("rfut_build_sized_session")?,
        fut.sym("rfut_bench_binding_scan_neg")?,
    );
    let scan_rep = check_scaling_fresh(
        "r9_rfut_neg_ctrl_binding_scan_64_to_512",
        64,
        3,
        |n| PrebuiltFutamuraFixture::new(&fut.jit, sym_build, n, 1),
        |mut fx| {
            let acc = fx.session.as_ref().map_or(u64::MAX, |w| {
                invoke_positive_checked(&fut.jit, sym_scan, &mut fx.ctx, &[w], fx.baseline_live)
            });
            (black_box(acc), fx)
        },
    )?;
    assert!(matches!(
        scan_rep.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
