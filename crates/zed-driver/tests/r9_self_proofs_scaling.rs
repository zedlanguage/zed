//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for `R9-02c/self-proofs`:
//! 1. Self-hosted `TraceOrderCert` + Tarjan SCC + Perceus RC + `@cryptosafe`
//!    self-proof replay (`1x -> 8x`, `MustAllocate`, `<= 9.0x` preferred).
//! 2. Differential oracle trace comparison & release manifest BLAKE3-256
//!    verification (`1x -> 8x`, `MustAllocate`, `<= 9.0x` preferred).
//! 3. `O(1)` release-manifest digest & symbol-denylist open-addressed lookup
//!    over proportionally populated `2,048 -> 16,384` tables (`<= 1.5x`, `0 -> 0 B`
//!    `ExpectZero`, zero interior mutability via `check_scaling_fresh`).
//! 4. Negative controls: quadratic `WorkLimitExceeded` and `UnexpectedAllocation`
//!    under `BytesExpectation::ExpectZero`.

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
use zed_driver::{CompileConfig, CompiledUnit, SyntaxMode, compile_source_with_mode};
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
        let unit =
            compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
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

fn read_stripped(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    let src = fs::read_to_string(path)?;
    Ok(src
        .lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n"))
}

struct FreshLinearFixture {
    ctx: RtContext,
    arg: OwnedWord,
}

impl FreshLinearFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RtContext::new(DEFAULT_STACK_LIMIT),
            arg: OwnedWord::int(n as i64),
        }
    }
}

// Returns `(val, fx)` so `RtContext::drop` executes OUTSIDE the `check_scaling_fresh` PMU window
// and each sample starts with a cold `FlatSlab` (no cross-sample small-cap pooling distortion).
fn invoke_linear_positive_fresh(
    jit: &JitModule,
    sym: SymId,
    mut fx: FreshLinearFixture,
) -> (u64, FreshLinearFixture) {
    let refs = [&fx.arg];
    let res = jit.call_by_name_owned(sym, &mut fx.ctx, &refs);
    assert!(res.is_ok(), "JIT linear bench call failed");
    let out_val = if let Ok(out) = res {
        let val = out
            .as_ref(&fx.ctx.heap)
            .ok()
            .and_then(|w| w.as_word().as_int())
            .unwrap_or(-1);
        assert!(val > 0, "scaling driver returned non-positive result {val}");
        let rel = fx.ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        let live = fx.ctx.heap.live_objects();
        assert_eq!(live, 0, "heap leak during linear PMU scaling");
        black_box((val as u64) ^ live)
    } else {
        u64::MAX
    };
    (out_val, fx)
}

fn manifest_slot(key: i64, mask: i64) -> usize {
    (((key & 268_435_455) ^ 16_777_213)
        .wrapping_mul(1_000_003)
        .wrapping_add(14_695_981)
        & mask) as usize
}

fn deny_slot(key: i64, mask: i64) -> usize {
    (((key & 268_435_455) ^ 33_554_393)
        .wrapping_mul(1_000_003)
        .wrapping_add(21_990_232)
        & mask) as usize
}

struct O1TableFixture {
    ctx: RtContext,
    tbl_keys: Option<OwnedWord>,
    tbl_vals: Option<OwnedWord>,
    deny_keys: Option<OwnedWord>,
    mask: OwnedWord,
    manifest_key: OwnedWord,
    sym_key: OwnedWord,
    live_before: u64,
}

impl O1TableFixture {
    fn new(cap: usize) -> Self {
        assert!(cap.is_power_of_two() && cap >= 64);
        let mask = (cap - 1) as i64;
        let mut tbl_k = vec![-1_i64; cap];
        let mut tbl_v = vec![0_i64; cap];
        let mut deny_k = vec![-1_i64; cap];

        // Scale table occupancy proportionally: `cap / 16` manifests & `cap / 64` denylist entries.
        let manifest_cnt = (cap / 16) as i64;
        let mut query_mkey = -1_i64;
        for i in 1..=manifest_cnt {
            let mk = i * 7_919 + 1_000_003;
            let s0 = manifest_slot(mk, mask);
            let mut slot = s0;
            let mut dist = 0usize;
            while tbl_k[slot] != -1 {
                slot = (slot + 1) & (cap - 1);
                dist += 1;
            }
            tbl_k[slot] = mk;
            tbl_v[slot] = i * 17;
            if dist == 0 && i >= manifest_cnt / 2 && query_mkey < 0 {
                query_mkey = mk;
            }
        }
        assert!(query_mkey > 0, "failed to select zero-probe manifest key");

        let deny_cnt = (cap / 64) as i64;
        for i in 1..=deny_cnt {
            let dk = i * 104_729 + 55_555;
            let mut slot = deny_slot(dk, mask);
            while deny_k[slot] != -1 {
                slot = (slot + 1) & (cap - 1);
            }
            deny_k[slot] = dk;
        }
        let mut clean_sym = 42_424_242_i64;
        while deny_k[deny_slot(clean_sym, mask)] != -1 {
            clean_sym += 1;
        }

        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let tk_o: Vec<OwnedWord> = tbl_k.iter().map(|&v| OwnedWord::int(v)).collect();
        let tv_o: Vec<OwnedWord> = tbl_v.iter().map(|&v| OwnedWord::int(v)).collect();
        let dk_o: Vec<OwnedWord> = deny_k.iter().map(|&v| OwnedWord::int(v)).collect();
        let tk_r: Vec<&OwnedWord> = tk_o.iter().collect();
        let tv_r: Vec<&OwnedWord> = tv_o.iter().collect();
        let dk_r: Vec<&OwnedWord> = dk_o.iter().collect();
        let tbl_keys = ctx.heap.alloc_pvec_owned(&tk_r).ok();
        let tbl_vals = ctx.heap.alloc_pvec_owned(&tv_r).ok();
        let deny_keys = ctx.heap.alloc_pvec_owned(&dk_r).ok();
        assert!(tbl_keys.is_some() && tbl_vals.is_some() && deny_keys.is_some());
        let live_before = ctx.heap.live_objects();
        Self {
            ctx,
            tbl_keys,
            tbl_vals,
            deny_keys,
            mask: OwnedWord::int(mask),
            manifest_key: OwnedWord::int(query_mkey),
            sym_key: OwnedWord::int(clean_sym),
            live_before,
        }
    }
}

impl Drop for O1TableFixture {
    fn drop(&mut self) {
        if let Some(w) = self.tbl_keys.take() {
            let _ = self.ctx.heap.release(w);
        }
        if let Some(w) = self.tbl_vals.take() {
            let _ = self.ctx.heap.release(w);
        }
        if let Some(w) = self.deny_keys.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "O1 fixture heap leak on drop"
        );
    }
}

// Returns `(acc, fx)` so `O1TableFixture::drop` executes OUTSIDE the `check_scaling_fresh` PMU window.
fn invoke_o1_lookup_zero_alloc(
    jit: &JitModule,
    sym: SymId,
    mut fx: O1TableFixture,
) -> (u64, O1TableFixture) {
    let mut acc = 0_u64;
    if let (Some(tk), Some(tv), Some(dk)) = (&fx.tbl_keys, &fx.tbl_vals, &fx.deny_keys) {
        let args = [tk, tv, dk, &fx.mask, &fx.manifest_key, &fx.sym_key];
        for _ in 0..256 {
            let res = jit.call_by_name_owned(sym, &mut fx.ctx, &args);
            assert!(res.is_ok(), "O1 JIT call failed");
            if let Ok(out) = res {
                let val = out
                    .as_ref(&fx.ctx.heap)
                    .ok()
                    .and_then(|w| w.as_word().as_int())
                    .unwrap_or(-1);
                assert!(val > 0, "O1 lookup returned non-positive verdict {val}");
                let rel = fx.ctx.heap.release(out);
                assert!(rel.is_ok(), "O1 release failed");
                acc = acc.wrapping_add(val as u64);
            }
        }
    }
    assert_eq!(
        fx.ctx.heap.live_objects(),
        fx.live_before,
        "O1 lookup leaked heap objects"
    );
    (black_box(acc), fx)
}

fn assert_report(
    report: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_self_proofs_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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
fn r9_self_proofs_pmu_scaling_and_negative_controls() -> TestRes {
    let verify_src = format!(
        "{}\n\n{}\n\n{}\n",
        read_stripped("zed/verify/self_proofs/trace_order_self.zed")?,
        read_stripped("zed/verify/self_proofs/checker_invariants.zed")?,
        r#"
sp_bench_trace_and_checker(n: int) -> int {
  r1 = to_bench_verify_linear(n);
  r2 = ci_bench_self_proofs_linear(n);
  if r1 > 0 && r2 > 0 then r1 + r2 else -1
}
main() -> int = sp_bench_trace_and_checker(8);
"#
    );

    let oracle_rel_src = format!(
        "{}\n\n{}\n\n{}\n",
        read_stripped("zed/verify/self_proofs/release_pkg.zed")?,
        read_stripped("zed/verify/self_proofs/llvm_oracle.zed")?,
        r#"
sp_bench_oracle_and_release(n: int) -> int {
  count = if n < 4 then 4 else n;
  tr = loop i {
    initial .ks: Vec(int) = [];
    initial .los: Vec(int) = [];
    initial .his: Vec(int) = [];
    initial .fas: Vec(int) = [];
    initial .sym_o: Vec(int) = [0];
    initial .sym_b: Vec(int) = [];
    initial .man: Vec(int) = [];
    while i < count;
    ks' = ks.push(if i mod 4 == 0 then 1 else 0);
    los' = los.push(i * 13 + 7);
    his' = his.push(if i mod 4 == 0 then 2147483648 else 0);
    fas' = fas.push(0);
    sym_b' = sym_b.push(102).push(110).push(95).push(97 + i mod 20);
    sym_o' = sym_o.push(sym_b.len + 4);
    man' = man.push(65 + i mod 26).push(48 + i mod 10).push(44).push(32);
  };
  empty_v: Vec(int) = [];
  ov = lo_compare_traces(0, tr.ks, tr.los, tr.his, tr.fas, 0, tr.ks, tr.los, tr.his, tr.fas, empty_v);
  mdig = rp_blake3_256(tr.man);
  rv = rp_verify_release_pkg(
    [127, 69, 76, 70, 2, 1, 1, 0], [1, 5, 6], 0, 524288,
    tr.sym_o, tr.sym_b, [0], empty_v, 0, 0, 0, 493, 12,
    tr.man, mdig, mdig, mdig
  );
  if ov.status == 0 && rv.status == 0 then ov.steps_matched + rv.symbols_checked else -1
}
main() -> int = sp_bench_oracle_and_release(8);
"#
    );

    let verify_jit = CompiledUnitJit::compile_src("r9_sp_verify_scaling.zed", &verify_src)?;
    let oracle_jit = CompiledUnitJit::compile_src("r9_sp_oracle_rel_scaling.zed", &oracle_rel_src)?;

    // 1. Self-hosted TraceOrderCert + Tarjan SCC + RC conservation + @cryptosafe replay (`MustAllocate`).
    let sym_verify = verify_jit.sym("sp_bench_trace_and_checker")?;
    let rep_verify = check_scaling_fresh(
        "r9_sp_trace_order_rc_cryptosafe_128_to_1024",
        128,
        3,
        FreshLinearFixture::new,
        |fx| invoke_linear_positive_fresh(&verify_jit.jit, sym_verify, fx),
    )?;
    rep_verify.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &rep_verify,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // 2. Differential oracle trace comparison & release manifest BLAKE3-256 verification (`MustAllocate`).
    let sym_oracle = oracle_jit.sym("sp_bench_oracle_and_release")?;
    let rep_oracle = check_scaling_fresh(
        "r9_sp_oracle_trace_and_release_pkg_64_to_512",
        64,
        3,
        FreshLinearFixture::new,
        |fx| invoke_linear_positive_fresh(&oracle_jit.jit, sym_oracle, fx),
    )?;
    rep_oracle.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &rep_oracle,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // 3. O(1) zero-allocation release-manifest digest & symbol-denylist lookup (`ExpectZero`).
    let sym_o1 = oracle_jit.sym("rp_o1_lookup_manifest_and_denylist")?;
    let rep_o1 = check_scaling_fresh(
        "r9_sp_release_manifest_denylist_o1_2048_to_16384",
        2_048,
        3,
        O1TableFixture::new,
        |fx| invoke_o1_lookup_zero_alloc(&oracle_jit.jit, sym_o1, fx),
    )?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&rep_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // 4. Negative control A: quadratic workload MUST fail with `BenchError::WorkLimitExceeded`.
    let quad_res = check_scaling(
        "r9_sp_neg_quadratic_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) as u64).wrapping_mul(31));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control did not trigger WorkLimitExceeded: {quad_res:?}"
    );

    // 5. Negative control B: allocating closure MUST fail `BytesExpectation::ExpectZero`.
    let alloc_rep = check_scaling(
        "r9_sp_neg_unexpected_alloc_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(|x| x.wrapping_mul(7)).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "UnexpectedAllocation negative control did not fire"
    );
    Ok(())
}
