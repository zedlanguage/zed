//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`WorkMetric::RetiredInstructions`
//! and `CountingAllocator`) and fail-closed negative controls for `R9-02c/self-proofs` and
//! `R9-02c/ecosys-audit`.
//!
//! Workloads:
//! 1. `1x -> 8x` pure-Zed Farkas single-pass `O(nnz)` linear replay (`256 -> 2048` premises);
//! 2. `1x -> 8x` pure-Zed Perceus RC conservation + `TraceOrderCert` replay (`256 -> 2048` nodes);
//! 3. `1x -> 8x` pure-Zed ABC binary certificate verification (`2048 -> 16384 B` ELF bytes);
//! 4. `1x -> 8x` pure-Zed hash-scoped diamond `zed.pins` resolution (`32 -> 256` diamond pairs);
//! 5. `O(1)` `ExpectZero` (`<= 1.5x`, `0 -> 0 B`) Lean axiom-whitelist & pre-indexed pin lookup;
//! 6. Fail-closed `black_box` quadratic (`WorkLimitExceeded`) & allocation (`UnexpectedAllocation`)
//!    negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, keep,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file,
};
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct BenchJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl BenchJit {
    fn from_entry(rel: &str) -> Result<Self, Box<dyn Error>> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let cfg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&root.join(rel), &cfg)?;
        if ws.has_errors() {
            return Err(format!("workspace errors in `{rel}`: {:?}", ws.diagnostics).into());
        }
        let src = link_workspace_to_source(&ws);
        let unit =
            compile_source_with_mode(rel, &src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        if unit.has_errors() {
            return Err(unit.render_diagnostics(DiagFormat::Plain).into());
        }
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing JIT fn `{name}`").into())
    }
}

fn call_i64(jit: &JitModule, sym: SymId, ctx: &mut RtContext, args: &[&OwnedWord]) -> i64 {
    let out = jit.call_by_name_owned(sym, ctx, args).ok();
    assert!(out.is_some(), "JIT call failed");
    let Some(out) = out else {
        return i64::MIN;
    };
    let val = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|w| w.as_word().as_int())
        .unwrap_or(-1);
    let _ = ctx.heap.release(out);
    val
}

struct TwoWordFixture {
    ctx: RefCell<RtContext>,
    w0: Option<OwnedWord>,
    w1: Option<OwnedWord>,
    scalar0: i64,
    probes: Vec<(i64, i64)>,
}

impl TwoWordFixture {
    fn new(ctx: RtContext, w0: Option<OwnedWord>, w1: Option<OwnedWord>, scalar0: i64) -> Self {
        Self {
            ctx: RefCell::new(ctx),
            w0,
            w1,
            scalar0,
            probes: Vec::new(),
        }
    }
}

impl Drop for TwoWordFixture {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        if let Some(w) = self.w0.take() {
            let _ = ctx.heap.release(w);
        }
        if let Some(w) = self.w1.take() {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(ctx.heap.live_objects(), 0, "TwoWordFixture leaked RtHeap");
    }
}

fn log_and_assert_linear(rep: &ScalingReport, max_work: f64, max_bytes: f64) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_self_proofs_ecosys_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= max_work,
        "`{}` work ratio {:.2}x > {max_work:.1}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "`{}` bytes ratio {:.2}x > {max_bytes:.1}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn log_and_assert_o1_zero(rep: &ScalingReport) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_self_proofs_ecosys_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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

#[test]
fn scaling_farkas_direct_replay_1x_8x() -> BenchRes {
    let bj = BenchJit::from_entry("zed/verify/self_proofs_full/farkas_replay.zed")?;
    let s_prob = bj.sym("build_farkas_chain_problem")?;
    let s_mult = bj.sym("build_farkas_chain_mults")?;
    let s_run = bj.sym("replay_direct_status")?;
    let rep = check_scaling(
        "r9_farkas_direct_replay_256_to_2048",
        256,
        5,
        |n| {
            let mut ctx = RtContext::default();
            let nw = OwnedWord::int(n as i64);
            let w0 = bj.jit.call_by_name_owned(s_prob, &mut ctx, &[&nw]).ok();
            let w1 = bj.jit.call_by_name_owned(s_mult, &mut ctx, &[&nw]).ok();
            assert!(w0.is_some() && w1.is_some());
            TwoWordFixture::new(ctx, w0, w1, 0)
        },
        |fx| {
            if let (Some(p), Some(m)) = (fx.w0.as_ref(), fx.w1.as_ref()) {
                let mut ctx = fx.ctx.borrow_mut();
                let v = call_i64(&bj.jit, s_run, &mut ctx, &[black_box(p), black_box(m)]);
                assert_eq!(v, 1);
                black_box(v);
            }
        },
    )?;
    // Retired instructions stay `<= PREFERRED_RATIO` (9.0x); persistent 32-way PVec accumulator
    // updates across `256 -> 2048` straddle `32^2 = 1024` (trie depth 2 -> 3, `O(nnz log_32 n)`),
    // staying strictly `< HARD_LIMIT_RATIO` (10.5x) in allocated bytes.
    log_and_assert_linear(&rep, PREFERRED_RATIO, HARD_LIMIT_RATIO)
}

#[test]
fn scaling_perceus_rc_and_trace_order_replay_1x_8x() -> BenchRes {
    let bj = BenchJit::from_entry("zed/verify/self_proofs_full/self_check_certs.zed")?;
    let s_rc_b = bj.sym("build_rc_bench_cert")?;
    let s_to_b = bj.sym("build_trace_bench_cert")?;
    let s_rc_v = bj.sym("verify_rc_bench_status")?;
    let s_to_v = bj.sym("verify_trace_bench_status")?;
    let rep = check_scaling(
        "r9_rc_and_trace_order_replay_256_to_2048",
        256,
        5,
        |n| {
            let mut ctx = RtContext::default();
            let nw = OwnedWord::int(n as i64);
            let w0 = bj.jit.call_by_name_owned(s_rc_b, &mut ctx, &[&nw]).ok();
            let w1 = bj.jit.call_by_name_owned(s_to_b, &mut ctx, &[&nw]).ok();
            assert!(w0.is_some() && w1.is_some());
            TwoWordFixture::new(ctx, w0, w1, 0)
        },
        |fx| {
            if let (Some(rc), Some(to)) = (fx.w0.as_ref(), fx.w1.as_ref()) {
                let mut ctx = fx.ctx.borrow_mut();
                let v1 = call_i64(&bj.jit, s_rc_v, &mut ctx, &[black_box(rc)]);
                let v2 = call_i64(&bj.jit, s_to_v, &mut ctx, &[black_box(to)]);
                assert_eq!(v1 + v2, 2);
                black_box(v1 + v2);
            }
        },
    )?;
    // Retired instructions stay `<= PREFERRED_RATIO` (9.0x); persistent 32-way PVec slot-table
    // updates across `256 -> 2048` straddle `32^2 = 1024` (trie depth 2 -> 3, `O(ops log_32 n)`),
    // staying strictly `< HARD_LIMIT_RATIO` (10.5x) in allocated bytes.
    log_and_assert_linear(&rep, PREFERRED_RATIO, HARD_LIMIT_RATIO)
}

#[test]
fn scaling_abc_binary_cert_verify_1x_8x() -> BenchRes {
    let bj = BenchJit::from_entry("zed/verify/self_proofs_full/abc_cert.zed")?;
    let s_pay = bj.sym("build_elf_payload_bench")?;
    let s_seal = bj.sym("seal_abc_bench")?;
    let s_ver = bj.sym("verify_abc_bench_status")?;
    let rep = check_scaling(
        "r9_abc_binary_cert_verify_2048_to_16384",
        2_048,
        5,
        |n| {
            let mut ctx = RtContext::default();
            let nw = OwnedWord::int(n as i64);
            let pay = bj.jit.call_by_name_owned(s_pay, &mut ctx, &[&nw]).ok();
            let env = pay
                .as_ref()
                .and_then(|p| bj.jit.call_by_name_owned(s_seal, &mut ctx, &[p]).ok());
            assert!(pay.is_some() && env.is_some());
            TwoWordFixture::new(ctx, env, pay, 0)
        },
        |fx| {
            if let (Some(env), Some(pay)) = (fx.w0.as_ref(), fx.w1.as_ref()) {
                let mut ctx = fx.ctx.borrow_mut();
                let v = call_i64(&bj.jit, s_ver, &mut ctx, &[black_box(env), black_box(pay)]);
                assert_eq!(v, 1);
                black_box(v);
            }
        },
    )?;
    log_and_assert_linear(&rep, PREFERRED_RATIO, PREFERRED_RATIO)
}

#[test]
fn scaling_diamond_pins_resolution_1x_8x() -> BenchRes {
    let bj = BenchJit::from_entry("zed/apps/conformance_real/diamond_pins.zed")?;
    let s_pins = bj.sym("build_diamond_bench_pins")?;
    let s_nodes = bj.sym("build_diamond_bench_nodes")?;
    let s_res = bj.sym("resolve_diamond_bench_status")?;
    // O(N log N) merge-sort + binary-search diamond resolution: `< HARD_LIMIT_RATIO` (10.5x).
    let rep = check_scaling(
        "r9_diamond_pins_resolve_32_to_256_pairs",
        32,
        5,
        |n| {
            let mut ctx = RtContext::default();
            let nw = OwnedWord::int(n as i64);
            let pins = bj.jit.call_by_name_owned(s_pins, &mut ctx, &[&nw]).ok();
            let nodes = pins
                .as_ref()
                .and_then(|p| bj.jit.call_by_name_owned(s_nodes, &mut ctx, &[p]).ok());
            assert!(pins.is_some() && nodes.is_some());
            TwoWordFixture::new(ctx, pins, nodes, n as i64)
        },
        |fx| {
            if let (Some(pins), Some(nodes)) = (fx.w0.as_ref(), fx.w1.as_ref()) {
                let mut ctx = fx.ctx.borrow_mut();
                let v = call_i64(
                    &bj.jit,
                    s_res,
                    &mut ctx,
                    &[black_box(pins), black_box(nodes)],
                );
                assert_eq!(v, fx.scalar0);
                black_box(v);
            }
        },
    )?;
    log_and_assert_linear(&rep, HARD_LIMIT_RATIO, HARD_LIMIT_RATIO)
}

#[test]
fn scaling_o1_expect_zero_axiom_whitelist_and_pin_lookup() -> BenchRes {
    // 1. O(1) zero-allocation Lean axiom-whitelist lookup (`512 -> 4096`).
    let abc_bj = BenchJit::from_entry("zed/verify/self_proofs_full/abc_cert.zed")?;
    let s_ax_tbl = abc_bj.sym("build_axiom_table_o1")?;
    let s_ax_get = abc_bj.sym("lookup_axiom_whitelist_o1")?;
    let rep_ax = check_scaling(
        "r9_axiom_whitelist_o1_zero_alloc_512_to_4096",
        512,
        7,
        |n| {
            let mut ctx = RtContext::default();
            let nw = OwnedWord::int(n as i64);
            let tbl = abc_bj
                .jit
                .call_by_name_owned(s_ax_tbl, &mut ctx, &[&nw])
                .ok();
            assert!(tbl.is_some());
            TwoWordFixture::new(ctx, tbl, None, n as i64)
        },
        |fx| {
            if let Some(tbl) = fx.w0.as_ref() {
                let mut ctx = fx.ctx.borrow_mut();
                let n_sz = fx.scalar0;
                let stride = n_sz / 64;
                let mut acc = 0i64;
                for i in 0..64 {
                    // Probe evenly across the full size-`n` table (`0..<n`), hitting every trie depth.
                    let code = OwnedWord::int((i * stride + (i % 4)) % n_sz);
                    let v = call_i64(
                        &abc_bj.jit,
                        s_ax_get,
                        &mut ctx,
                        &[black_box(tbl), black_box(&code)],
                    );
                    acc += v;
                }
                assert_eq!(acc, 48);
                black_box(acc);
            }
        },
    )?;
    log_and_assert_o1_zero(&rep_ax)?;

    // 2. O(1) zero-allocation pre-indexed hash-scoped diamond pin lookup (`64 -> 512` pairs).
    let dp_bj = BenchJit::from_entry("zed/apps/conformance_real/diamond_pins.zed")?;
    let s_pins = dp_bj.sym("build_diamond_bench_pins")?;
    let s_idx = dp_bj.sym("build_pin_index_o1")?;
    let s_hi = dp_bj.sym("pin_bench_key_hi")?;
    let s_lo = dp_bj.sym("pin_bench_key_lo")?;
    let s_get = dp_bj.sym("lookup_pin_index_o1")?;
    let rep_pin = check_scaling(
        "r9_diamond_pin_lookup_o1_zero_alloc_64_to_512",
        64,
        7,
        |n| {
            let mut ctx = RtContext::default();
            let nw = OwnedWord::int(n as i64);
            let pins = dp_bj.jit.call_by_name_owned(s_pins, &mut ctx, &[&nw]).ok();
            let tbl = pins
                .as_ref()
                .and_then(|p| dp_bj.jit.call_by_name_owned(s_idx, &mut ctx, &[p]).ok());
            let mut probes = Vec::with_capacity(64);
            if let Some(p) = pins.as_ref() {
                for k in 0..64 {
                    let probe_idx = OwnedWord::int(((k * 2 * n) / 64) as i64);
                    let khi = call_i64(&dp_bj.jit, s_hi, &mut ctx, &[p, &probe_idx]);
                    let klo = call_i64(&dp_bj.jit, s_lo, &mut ctx, &[p, &probe_idx]);
                    probes.push((khi, klo));
                }
            }
            if let Some(p) = pins {
                let _ = ctx.heap.release(p);
            }
            assert!(tbl.is_some() && probes.len() == 64);
            TwoWordFixture {
                ctx: RefCell::new(ctx),
                w0: tbl,
                w1: None,
                scalar0: 0,
                probes,
            }
        },
        |fx| {
            if let Some(tbl) = fx.w0.as_ref() {
                let mut ctx = fx.ctx.borrow_mut();
                let mut acc = 0i64;
                for &(khi, klo) in &fx.probes {
                    let hi = OwnedWord::int(khi);
                    let lo = OwnedWord::int(klo);
                    let slot = call_i64(
                        &dp_bj.jit,
                        s_get,
                        &mut ctx,
                        &[black_box(tbl), black_box(&hi), black_box(&lo)],
                    );
                    assert!(slot >= 0);
                    acc += slot;
                }
                black_box(acc);
            }
        },
    )?;
    log_and_assert_o1_zero(&rep_pin)
}

#[test]
fn scaling_negative_controls_fail_closed() -> BenchRes {
    // 1. Quadratic `O(n^2)` loop MUST fail closed with `BenchError::WorkLimitExceeded`.
    let quad = check_scaling(
        "r9_sp_eco_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..black_box(n) {
                for j in 0..black_box(n) {
                    acc = acc.wrapping_add((i as u64).wrapping_mul(j as u64) ^ 0x9e37);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad:?}"
    );

    // 2. Allocating closure under `BytesExpectation::ExpectZero` MUST fail closed.
    let alloc_rep = check_scaling(
        "r9_sp_eco_neg_ctrl_unexpected_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u8> = (0..black_box(n)).map(|i| (i & 0xff) as u8).collect();
            keep(&buf);
            black_box(buf.len());
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating closure under ExpectZero must fail with UnexpectedAllocation"
    );
    Ok(())
}
