#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for pure-Zed verification hardening
//! (`R9-02c/verification-hardening`) and agent/reviewer CLI core
//! (`R9-04c/agent-review-surface`) under `zed/tooling/agent_review/`
//! (`ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test --all-features
//! -p zed-driver --test r9_agent_review_hardening_scaling -- --test-threads=1`).
//!
//! Pre-compiles JIT modules and constructs every fixture outside measured closures
//! (`live_objects() == 0`), proving:
//! 1. `O(1)` (`<= 1.5x` work, `0 -> 0 B` `ExpectZero`) diagnostic-code lookup.
//! 2. `1x -> 8x` (`<= 9.0x` preferred / `< 10.5x` hard cap) context packing,
//!    `@realtime` call-graph check, proof reconciliation, and Merkle replay verification.
//! 3. `black_box` quadratic work, unexpected allocation, and sublinear negative controls.

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics,
};
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const AGENT_REVIEW_FILES: [&str; 13] = [
    "zed/tooling/agent_review/b3_compress.zed",
    "zed/tooling/agent_review/codec.zed",
    "zed/tooling/agent_review/context_pack.zed",
    "zed/tooling/agent_review/distrust_gen.zed",
    "zed/tooling/agent_review/explain_catalog.zed",
    "zed/tooling/agent_review/interval_probe.zed",
    "zed/tooling/agent_review/merkle_replay.zed",
    "zed/tooling/agent_review/proof_reconcile.zed",
    "zed/tooling/agent_review/realtime_check.zed",
    "zed/tooling/agent_review/sort_util.zed",
    "zed/tooling/agent_review/spec_and_diff.zed",
    "zed/tooling/agent_review/typed_holes.zed",
    "zed/tooling/agent_review/vacuity_hostile.zed",
];

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_agent_review_scale_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct BenchJit {
    jit: JitModule,
    build_ctx: SymId,
    probe_ctx: SymId,
    build_rt: SymId,
    probe_rt: SymId,
    build_obs: SymId,
    build_ems: SymId,
    probe_rec: SymId,
    build_rep: SymId,
    probe_rep: SymId,
    build_exp_tbl: SymId,
    probe_exp_idx: SymId,
}

fn compile_bench_jit() -> Result<BenchJit, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let tmp = TempDirGuard::new("jit")?;
    let pkg_dir = root.join("zed/tooling/agent_review");
    fs::copy(
        pkg_dir.join("zed.manifest"),
        tmp.path().join("zed.manifest"),
    )?;
    for rel in AGENT_REVIEW_FILES {
        let src_path = root.join(rel);
        let fname = src_path
            .file_name()
            .ok_or_else(|| format!("missing filename for {rel}"))?;
        fs::copy(&src_path, tmp.path().join(fname))?;
    }
    let driver = r##"
import context_pack.{ContextGraph, ContextNode, pack_context_json};
import explain_catalog.{build_explain_index_o1, lookup_explain_index_o1};
import merkle_replay.{
  ReplayEvidenceBundle, ReplayStepEvent, append_event, finalize_bundle, new_replay_builder, verify_chain,
};
import proof_reconcile.{CheckObligation, EmittedCheck, reconcile_proof_checks};
import realtime_check.{RtFnNode, check_realtime_graph};

bench_build_ctx(n: int) -> ContextGraph {
  nodes = for i in 0..<n {
    imps: [int] = if i + 2 < n { [i + 1, i + 2] } else if i + 1 < n { [i + 1] } else { [] };
    ContextNode(id: i, name: "mod.fn", signature: "(x: int) -> int",
      effects: if i mod 4 == 0 then ["readsExternal"] else [],
      capabilities: if i mod 4 == 0 then ["clock"] else [],
      contracts: ["@ensure(result >= 0)"], token_cost: 8, imports: imps)
  };
  ContextGraph(nodes:)
}
bench_probe_ctx(g: ContextGraph) -> int = pack_context_json(g, 0, 10000000).byte_len;

bench_build_rt(n: int) -> [RtFnNode] = for i in 0..<n {
  l = i * 2 + 1;
  r = i * 2 + 2;
  cs: [int] = if r < n { [l, r] } else if l < n { [l] } else { [] };
  RtFnNode(id: i, name: "rt.step", is_realtime: true, is_preallocated: true, allocates_heap: false,
    has_blocking_io: false, has_external_io: false, has_structural_termination: false,
    fuel_bound: 0, own_insns: 12, callees: cs)
};
bench_probe_rt(nodes: [RtFnNode]) -> int = check_realtime_graph(nodes, 0, 1000000000).total_insns;

bench_build_obs(n: int) -> [CheckObligation] = for i in 0..<n {
  raw = n - 1 - i;
  sid = if raw < 0 then 0 else raw;
  el = sid mod 2 == 0;
  CheckObligation(site_id: sid, fn_name: "f", kind: "bounds", claimed_elided: el, has_verified_proof: el)
};
bench_build_ems(n: int) -> [EmittedCheck] = loop i {
  initial .out: [EmittedCheck] = [];
  while i < n;
  raw = n - 1 - i;
  sid = if raw < 0 then 0 else raw;
  if sid mod 2 == 1 {
    out' = out.push(EmittedCheck(site_id: sid, fn_name: "f", kind: "bounds", trap_opcode: "ud2"));
  };
}.out;
bench_probe_rec(obs: [CheckObligation], ems: [EmittedCheck]) -> int {
  rep = reconcile_proof_checks(obs, ems);
  rep.proved_elisions + rep.emitted_verified
}

bench_build_rep(n: int) -> ReplayEvidenceBundle {
  key32 = for k in 0..<32 { (k * 11 + 5) mod 256 };
  b = loop i {
    initial .cur = new_replay_builder(key32);
    while i < n;
    ev = ReplayStepEvent(seq: i, capability: "fs.read",
      inputs_payload: [i mod 256, (i * 3) mod 256, 7, 19],
      outputs_payload: [(i + 1) mod 256, 42], outcome_atom: "#ok");
    cur' = append_event(cur, ev);
  }.cur;
  finalize_bundle(b)
}
bench_probe_rep(bun: ReplayEvidenceBundle) -> int = verify_chain(bun).verified_count;
bench_build_exp_tbl(n: int) -> [int] = build_explain_index_o1(n);
bench_probe_exp_idx(tbl: [int], idx: int) -> int = lookup_explain_index_o1(tbl, idx);
main() -> int = 0;
"##;
    let entry = tmp.path().join("_bench_entry.zed");
    fs::write(&entry, driver)?;
    let ws = load_workspace_from_file(
        &entry,
        &PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    let linked = link_workspace_to_source(&ws);
    let unit = compile_source_with_mode(
        "agent_review_bench_jit",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "bench JIT compile failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let sym = |name: &str| -> Result<SymId, Box<dyn Error>> {
        unit.interner
            .get(name)
            .ok_or_else(|| format!("missing JIT symbol `{name}`").into())
    };
    Ok(BenchJit {
        jit,
        build_ctx: sym("bench_build_ctx")?,
        probe_ctx: sym("bench_probe_ctx")?,
        build_rt: sym("bench_build_rt")?,
        probe_rt: sym("bench_probe_rt")?,
        build_obs: sym("bench_build_obs")?,
        build_ems: sym("bench_build_ems")?,
        probe_rec: sym("bench_probe_rec")?,
        build_rep: sym("bench_build_rep")?,
        probe_rep: sym("bench_probe_rep")?,
        build_exp_tbl: sym("bench_build_exp_tbl")?,
        probe_exp_idx: sym("bench_probe_exp_idx")?,
    })
}

struct OwnedFixture {
    ctx: RefCell<RtContext>,
    words: Vec<OwnedWord>,
    n: usize,
}

impl Drop for OwnedFixture {
    fn drop(&mut self) {
        let ctx = self.ctx.get_mut();
        for w in self.words.drain(..) {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(ctx.heap.live_objects(), 0, "OwnedFixture leaked RtHeap");
    }
}

fn call_i64(jit: &JitModule, sym: SymId, ctx: &mut RtContext, args: &[&OwnedWord]) -> i64 {
    let Ok(out) = jit.call_by_name_owned(sym, ctx, args) else {
        return -999;
    };
    let val = out
        .as_ref(&ctx.heap)
        .ok()
        .and_then(|r| r.as_int())
        .unwrap_or(-999);
    let _ = ctx.heap.release(out);
    val
}

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[r9_agent_review_hardening_scaling] {}: metric={:?} work={:.2}x ({}->{}) \
         bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_scaled(rep: &ScalingReport, allow_nlogn_hard_cap: bool) -> BenchRes {
    log_rep(rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    let ceil = if allow_nlogn_hard_cap {
        HARD_LIMIT_RATIO
    } else {
        PREFERRED_RATIO
    };
    assert!(
        rep.work_ratio <= ceil,
        "{} work {:.2}x exceeded {ceil:.1}x",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.bytes_ratio.is_some_and(|r| r <= ceil),
        "{} bytes {:?} exceeded {ceil:.1}x",
        rep.name,
        rep.bytes_ratio
    );
    Ok(())
}

fn run_single_arg_bench(
    jit: &JitModule,
    name: &str,
    base_n: usize,
    build_sym: SymId,
    probe_sym: SymId,
    allow_nlogn: bool,
    check_val: fn(i64, usize) -> bool,
) -> BenchRes {
    let rep = check_scaling(
        name,
        base_n,
        5,
        |n| {
            let mut ctx = RtContext::default();
            let nw = OwnedWord::int(n as i64);
            let w = jit.call_by_name_owned(build_sym, &mut ctx, &[&nw]).ok();
            assert!(w.is_some());
            OwnedFixture {
                ctx: RefCell::new(ctx),
                words: w.into_iter().collect(),
                n,
            }
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let v = call_i64(jit, probe_sym, &mut ctx, &[&fx.words[0]]);
            assert!(check_val(v, fx.n), "[{name}] bad probe {v} for n={}", fx.n);
            black_box(v);
        },
    )?;
    assert_scaled(&rep, allow_nlogn)
}

#[test]
fn agent_review_o1_explain_lookup_expect_zero() -> BenchRes {
    let b = compile_bench_jit()?;
    let rep = check_scaling(
        "explain_catalog_o1_table_lookup_64_to_512",
        64,
        7,
        |n| {
            let mut ctx = RtContext::default();
            let nw = OwnedWord::int(n as i64);
            let tbl = b
                .jit
                .call_by_name_owned(b.build_exp_tbl, &mut ctx, &[&nw])
                .ok();
            assert!(tbl.is_some());
            OwnedFixture {
                ctx: RefCell::new(ctx),
                words: tbl.into_iter().collect(),
                n,
            }
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let tbl = &fx.words[0];
            let mut acc = 0_i64;
            for k in 0..128_usize {
                // Probe indices spanning the full size-`n` table (including tail slots).
                let slot = OwnedWord::int(((fx.n - 1) - (k * 7) % fx.n) as i64);
                acc = acc.wrapping_add(call_i64(
                    &b.jit,
                    b.probe_exp_idx,
                    &mut ctx,
                    &[black_box(tbl), black_box(&slot)],
                ));
            }
            assert!(acc > 0);
            black_box(acc);
        },
    )?;
    log_rep(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn agent_review_context_pack_realtime_reconcile_and_merkle_scaling() -> BenchRes {
    let b = compile_bench_jit()?;
    run_single_arg_bench(
        &b.jit,
        "context_pack_bfs_json_32_to_256",
        32,
        b.build_ctx,
        b.probe_ctx,
        false,
        |v, n| v > (n as i64) * 50,
    )?;
    run_single_arg_bench(
        &b.jit,
        "realtime_check_call_graph_64_to_512",
        64,
        b.build_rt,
        b.probe_rt,
        false,
        |v, n| v >= (n as i64) * 12,
    )?;
    let rec_rep = check_scaling(
        "proof_reconcile_nlogn_256_to_2048",
        256,
        5,
        |n| {
            let mut ctx = RtContext::default();
            let nw = OwnedWord::int(n as i64);
            let obs = b.jit.call_by_name_owned(b.build_obs, &mut ctx, &[&nw]).ok();
            let ems = b.jit.call_by_name_owned(b.build_ems, &mut ctx, &[&nw]).ok();
            assert!(obs.is_some() && ems.is_some());
            OwnedFixture {
                ctx: RefCell::new(ctx),
                words: obs.into_iter().chain(ems).collect(),
                n,
            }
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let v = call_i64(&b.jit, b.probe_rec, &mut ctx, &[&fx.words[0], &fx.words[1]]);
            assert_eq!(v, fx.n as i64);
            black_box(v);
        },
    )?;
    // `reconcile_proof_checks` sorts unsorted obligations/emitted checks in O(N log N).
    assert_scaled(&rec_rep, true)?;
    run_single_arg_bench(
        &b.jit,
        "merkle_replay_verify_chain_16_to_128",
        16,
        b.build_rep,
        b.probe_rep,
        false,
        |v, n| v == n as i64,
    )
}

#[test]
fn agent_review_scaling_negative_controls_fail_closed() -> BenchRes {
    let quad = check_scaling(
        "neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let unexp = check_scaling(
        "neg_unexpected_alloc",
        32,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = vec![black_box(1); n];
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        unexp.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let sub = check_scaling(
        "neg_sublinear_violation",
        512,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..(n as u64) {
                acc = acc.wrapping_add(black_box(i));
            }
            black_box(acc);
        },
    )?;
    assert!(matches!(
        sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
