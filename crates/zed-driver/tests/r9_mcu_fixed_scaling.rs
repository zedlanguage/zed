//! Pinned hardware-PMU `1x -> 8x` scaling verification suite for `R9-02a/mcu-fixed`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Pre-compiles the pure-Zed MCU backend (`zed/backend/mcu.zed` + `zed/backend/mcu/*.zed`)
//! via Cranelift JIT once outside measured closures, pre-allocates `1x -> 8x` `Bytes`
//! fixtures on `RtHeap` (`live_objects() == 0` verified on every call and `Drop`, zero
//! interior mutability), and proves:
//! 1. `O(N)` full MCU static layout + RV32IM lowering/emission + post-emit verifier
//!    (`mcu_lower_and_emit_checksum`, `64 -> 512` slots/ops, `MustAllocate`, `<= 9.0x` work & B);
//! 2. `O(N)` zero-allocation integer-only CORDIC Q1.30 batch (`cordic_batch_checksum_q30`,
//!    `64 -> 512` evaluations, `ExpectZero` `0 -> 0 B`, `<= 9.0x` work);
//! 3. `O(1)` zero-allocation exhaustive `TargetHooks` + `Fixed(m, n)` Q-format lookup
//!    (`mcu_o1_hooks_and_fixed_probe`, `1_024 -> 8_192`, `ExpectZero` `0 -> 0 B`, `<= 1.5x` work);
//! 4. Negative controls proving BOTH quadratic (`WorkLimitExceeded`) and unexpected heap
//!    allocation (`UnexpectedAllocation`) fail deterministically.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const MCU_SUBMODULES: &[&str] = &[
    "mcu/targets.zed",
    "mcu/fixed.zed",
    "mcu/cordic.zed",
    "mcu/layout.zed",
    "mcu/emit.zed",
];

fn backend_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/backend")
}

fn assemble_full_mcu_backend() -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for rel in MCU_SUBMODULES {
        out.push_str(&fs::read_to_string(backend_dir().join(rel))?);
        out.push('\n');
    }
    out.push_str(&fs::read_to_string(backend_dir().join("mcu.zed"))?);
    out.push('\n');
    Ok(out)
}

fn compile_mcu_jit(tag: &str, driver_main: &str) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let base = assemble_full_mcu_backend()?;
    let src = format!("{base}\n\n{driver_main}\n");
    let mut unit =
        compile_source_with_mode(tag, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "compile errors in `{tag}`:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let entry = res.residual_module.entry.ok_or("missing entry function")?;
    let residual_mod = res.residual_module.clone();
    let residual_rc = res.residual_rc_plan.clone();
    let jit = JitModule::compile(
        &residual_mod,
        &residual_rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut unit.interner),
        },
    )?;
    Ok((jit, entry))
}

struct DualBytesFixture {
    ctx: RtContext,
    slots: Option<OwnedWord>,
    ir: Option<OwnedWord>,
}

impl DualBytesFixture {
    fn new(n: usize) -> Self {
        let mut ctx = RtContext::default();
        let slots = ctx.heap.alloc_bytes_owned(&build_mcu_slots_bytes(n)).ok();
        let ir = ctx.heap.alloc_bytes_owned(&build_mcu_ir_bytes(n)).ok();
        Self { ctx, slots, ir }
    }
}

impl Drop for DualBytesFixture {
    fn drop(&mut self) {
        if let Some(w) = self.slots.take() {
            let _ = self.ctx.heap.release(w);
        }
        if let Some(w) = self.ir.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "DualBytesFixture leaked RtHeap objects"
        );
    }
}

fn build_mcu_slots_bytes(n_slots: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity((n_slots + 4) * 4);
    for _ in 0..4 {
        out.extend_from_slice(&[3, 4, 0, 2]);
    }
    for idx in 0..n_slots {
        let kind = if idx % 2 == 0 { 1 } else { 2 };
        out.extend_from_slice(&[kind, 4, 0, 2]);
    }
    out
}

fn build_mcu_ir_bytes(n_ops: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(n_ops * 4);
    for idx in 0..n_ops {
        if idx + 1 == n_ops {
            out.extend_from_slice(&[10, 0, 0, 0]);
        } else {
            let rd = ((idx % 6) + 5) as u8;
            let r1 = (((idx + 1) % 6) + 5) as u8;
            let r2 = (((idx + 2) % 6) + 5) as u8;
            let rec: [u8; 4] = match idx % 6 {
                0 => [1, rd, r1, r2],
                1 => [2, rd, r1, r2],
                2 => [4, rd, r1, r2],
                3 => [6, rd, r1, 4],
                4 => [7, rd, 0, 0],
                _ => [9, rd, r1, 3],
            };
            out.extend_from_slice(&rec);
        }
    }
    out
}

fn extract_i64_and_release(ctx: &mut RtContext, out: Option<OwnedWord>) -> i64 {
    let val = out.as_ref().and_then(OwnedWord::as_int).unwrap_or(-1);
    if let Some(owned) = out {
        let _ = ctx.heap.release(owned);
    }
    val
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> BenchRes {
    eprintln!(
        "[r9_mcu_fixed_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(bytes_exp)?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "{} work {:.2}x >= hard cap {:.1}x ({:?})",
        rep.name,
        rep.work_ratio,
        HARD_LIMIT_RATIO,
        rep.metric
    );
    if !cfg!(debug_assertions) {
        assert!(
            !rep.above_preferred,
            "{} work {:.2}x > preferred {:.1}x ({:?})",
            rep.name, rep.work_ratio, PREFERRED_RATIO, rep.metric
        );
        if let Some(br) = rep.bytes_ratio {
            assert!(
                br <= PREFERRED_RATIO,
                "{} bytes {:.2}x > preferred {:.1}x",
                rep.name,
                br,
                PREFERRED_RATIO
            );
        }
    }
    Ok(())
}

fn assert_constant(rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[r9_mcu_fixed_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn bench_mcu_lower_and_emit_linear() -> BenchRes {
    let (jit, entry) = compile_mcu_jit(
        "r9_mcu_bench_lower_emit",
        "main(slots_bs: Bytes, ir_bs: Bytes) -> int = mcu_lower_and_emit_checksum(mcu_target_rv32im(), slots_bs, ir_bs);",
    )?;
    let mut small_fix = DualBytesFixture::new(64);
    let mut large_fix = DualBytesFixture::new(512);
    let rep = check_scaling(
        "r9_mcu_lower_layout_rv32im_emit_64_to_512",
        64,
        8,
        |n| n > 64,
        |&is_large| {
            let fix = if is_large {
                &mut large_fix
            } else {
                &mut small_fix
            };
            let DualBytesFixture { ctx, slots, ir } = fix;
            assert!(slots.is_some() && ir.is_some(), "fixture alloc failed");
            let (Some(s_ref), Some(i_ref)) = (slots.as_ref(), ir.as_ref()) else {
                return black_box(0i64);
            };
            let live_before = ctx.heap.live_objects();
            let out = jit.call_func_owned(entry, ctx, &[s_ref, i_ref]).ok();
            let val = extract_i64_and_release(ctx, out);
            assert!(val > 0, "MCU lower/emit returned error code {val}");
            assert_eq!(ctx.heap.live_objects(), live_before);
            black_box(val)
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn bench_cordic_batch_linear_zero_alloc() -> BenchRes {
    let (jit, entry) = compile_mcu_jit(
        "r9_mcu_bench_cordic_batch",
        "main(n: int) -> int = cordic_batch_checksum_q30(n);",
    )?;
    let mut ctx = RtContext::default();
    let rep = check_scaling(
        "r9_mcu_cordic_q30_batch_zero_alloc_64_to_512",
        64,
        8,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let live_before = ctx.heap.live_objects();
            let out = jit.call_func_owned(entry, &mut ctx, &[arg]).ok();
            let val = extract_i64_and_release(&mut ctx, out);
            assert!(val >= 0, "CORDIC batch returned negative value {val}");
            assert_eq!(ctx.heap.live_objects(), live_before);
            black_box(val)
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_linear(&rep, BytesExpectation::ExpectZero)
}

fn bench_target_hooks_and_fixed_o1_zero_alloc() -> BenchRes {
    let (jit, entry) = compile_mcu_jit(
        "r9_mcu_bench_hooks_fixed_o1",
        r#"
local o1_probe_tail(rem: int, seed: int, acc: int) -> int =
    if rem <= 0 {
        acc
    } else {
        next = (acc + mcu_o1_hooks_and_fixed_probe(seed)) mod 1000000007;
        o1_probe_tail(rem - 1, seed + 1, next)
    };

main(seed: int) -> int = o1_probe_tail(512, seed, 0);
"#,
    )?;
    let mut ctx = RtContext::default();
    let rep = check_scaling(
        "r9_mcu_target_hooks_fixed_o1_lookup_1024_to_8192",
        1024,
        8,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let live_before = ctx.heap.live_objects();
            let out = jit.call_func_owned(entry, &mut ctx, &[arg]).ok();
            let val = extract_i64_and_release(&mut ctx, out);
            assert!(val > 0, "O(1) hooks/fixed lookup returned {val}");
            assert_eq!(ctx.heap.live_objects(), live_before);
            black_box(val)
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_constant(&rep)
}

fn verify_negative_controls() -> BenchRes {
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_r9_mcu_fixed",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 31) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_under_expect_zero_r9_mcu_fixed",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn r9_mcu_fixed_all_scaling_and_negative_controls() -> BenchRes {
    bench_mcu_lower_and_emit_linear()?;
    bench_cordic_batch_linear_zero_alloc()?;
    bench_target_hooks_and_fixed_o1_zero_alloc()?;
    verify_negative_controls()
}
