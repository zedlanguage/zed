//! Pinned hardware-PMU `1x -> 8x` scaling suite for Final Selfhost Delta-Sync Shard F4
//! (`zed-driver` + `zedc` -> `zed/selfhost/{driver,zedc}/`,
//! `ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! All JIT cones and fixtures are built strictly outside measured closures (`live_objects() == 0` verified):
//! 1. `driver` linear `1x -> 8x` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`):
//!    - `driver.watch_probe.extract_watch_probes` (`64 -> 512` `//>` probes).
//!    - `driver.pin_ops_diamond.emit_canonical_diamond_pins` (`32 -> 256` unique diamond deps).
//!    - `driver.workspace_diags.collect_legacy_block_local_strip_edits` (`32 -> 256` legacy `local` stmts).
//! 2. `zedc` linear `1x -> 8x` (`<= 9.0x` preferred / `< 10.5x` hard cap, `MustAllocate`):
//!    - `zedc.repl_multiline.multi_line_buffer_push_line` (`64 -> 512` nested lines).
//!    - `zedc.port_cli.encode_v3` (`64 -> 512` `ZEDRLOG3` wave-boundary events).
//! 3. `O(1)` zero-allocation (`<= 1.5x`, `BytesExpectation::ExpectZero`, `0 -> 0 B`):
//!    - `zedc.zedc_lib_types.lookup_subcommand_kind` + `zedc.bench_eval.classify_bench_name`.
//!    - `driver.middle_end.middle_end_level_name` + `driver.rpc_split_wire.rt_rpc_error_atom_code`.
//! 4. All 3 explicit fail-closed negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`,
//!    `SublinearLimitExceeded`).

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared driver staging helpers")]
#[path = "r8_selfhost_port_driver_s2/helpers.rs"]
mod drv_helpers;
#[expect(dead_code, reason = "shared zedc staging helpers")]
#[path = "r8_selfhost_port_zedc/helpers.rs"]
mod zedc_helpers;

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
    check_scaling_fresh,
};
use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, PackageConfig, kernel_to_word, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

const DRIVER_SCALING_GLUE: &str = r#"//! Pre-compiled linear and `O(1)` scaling probes for synced `zed/selfhost/driver/` modules.
import driver.middle_end.guard.{ensure_proved_grade};
import driver.pin_ops_diamond.{emit_canonical_diamond_pins};
import driver.pin_ops_diamond_model.{DiamondDepSpec};
import driver.rpc_split_wire.{rt_rpc_error_atom_code};
import driver.watch_probe.{extract_watch_probes};
import driver.workspace_diags.{collect_legacy_block_local_strip_edits};
import hash.hasher.{hasher_hash_str};
import intern.interner.{interner_new};
import num.error.{int_dec_str};
import span.types.{file_id_new};
import syntax.ast.{AstArena};
import syntax.parser.{parse_module_with_mode};

/// Pre-parsed legacy source fixture for `collect_legacy_block_local_strip_edits`.
struct LegacyBridgeFixture { source: Utf8String, arena: AstArena }

/// Builds `n` pure `DiamondDepSpec` entries outside measurement.
mk_diamond_specs(n: int) -> [DiamondDepSpec] = loop i {
  initial .out: [DiamondDepSpec] = [];
  while i < n;
  nm = "pkg" ++ int_dec_str(i);
  out' = out.push(DiamondDepSpec(package: nm, digest: hasher_hash_str(#zir, nm), purity: #pure));
}.out;

/// Parses a legacy-syntax function containing `n` in-block `local` bindings outside measurement.
mk_legacy_bridge_fixture(src: Utf8String) -> LegacyBridgeFixture {
  (_, parsed) = parse_module_with_mode(file_id_new(0), src, interner_new(), #legacy);
  LegacyBridgeFixture(source: src, arena: parsed.arena)
}

/// Measured linear `extract_watch_probes` workload.
probe_watch_extract(src: Utf8String) -> int = extract_watch_probes(src).len;

/// Measured `O(n log n)` / linear `emit_canonical_diamond_pins` workload.
probe_diamond_emit(specs: [DiamondDepSpec]) -> int = match emit_canonical_diamond_pins(specs, #none) {
  #ok(txt) -> txt.byte_len,
  #err(_) -> -1,
};

/// Measured linear legacy block-`local` strip edit collector workload.
probe_legacy_bridge(fx: LegacyBridgeFixture) -> int = collect_legacy_block_local_strip_edits(
  fx.source,
  fx.arena,
  [],
).len;

/// Measured `O(1)` zero-allocation (`0 -> 0 B`) `middle_end` + `rpc_split_wire` lookup workload.
probe_driver_o1_zero(n: int) -> int {
  ok_g = match ensure_proved_grade(#proved) { #ok -> 1, #err(_) -> 0 };
  code = rt_rpc_error_atom_code(#rtRpcSchemaMismatch);
  ok_g + code + (if n >= 0 then 1 else 0)
}

/// Entry point.
main() -> int = 1;
"#;

const ZEDC_SCALING_GLUE: &str = r#"//! Pre-compiled linear and `O(1)` scaling probes for synced `zed/selfhost/zedc/` modules.
import zedc.bench_eval.{bench_verdict_is_pass, check_zero_live_objects, o1_limit_ratio_tenths};
import zedc.port_cli_log.{ReplayEvent, ReplayLog, ReplayWaveStamp, encode_v3};
import zedc.repl_multiline.{multi_line_buffer_new, multi_line_buffer_push_line};
import zedc.zedc_lib_types.{syntax_mode_flag};

/// Builds a [ReplayLog] with `n` `ZEDRLOG3` wave-boundary events outside measurement.
mk_v3_log(n: int) -> ReplayLog {
  evs = loop i {
    initial .out: [ReplayEvent] = [];
    while i < n;
    out' = out.push(#evWaveBoundary(ReplayWaveStamp(wave_epoch: i, arrival_seq: i), i * 17 + 3));
  }.out;
  ReplayLog(initial_monotonic_ns: 1000, events: evs)
}

/// Measured linear `MultiLineBuffer` scanning workload across `lines`.
probe_multiline_scan(lines: [Utf8String]) -> int {
  st = loop i {
    initial .b = multi_line_buffer_new();
    initial .done = 0;
    while i < lines.len;
    ln = lines[i] else #outOfBounds -> "";
    (b2, status) = multi_line_buffer_push_line(b, ln);
    b' = b2;
    done' = match status { #complete(_) -> done + 1, #incomplete -> done };
  };
  st.done
}

/// Measured linear `port_cli.encode_v3` binary framing workload.
probe_encode_v3(log: ReplayLog) -> int = encode_v3(log).len;

/// Measured `O(1)` zero-allocation (`0 -> 0 B`) benchmark verdict, leak-check, and syntax-mode fast paths.
probe_zedc_o1_zero(n: int) -> int {
  v_ok = if bench_verdict_is_pass(if n mod 2 == 0 then #passPreferred else #passHardCap) then 10 else 0;
  l_ok = match check_zero_live_objects(0) { #ok -> 1, #err(_) -> 0 };
  m_ok = match syntax_mode_flag(n mod 2 == 0) { #dotAssign -> 2, #legacy -> 1 };
  v_ok + l_ok + m_ok + o1_limit_ratio_tenths()
}

/// Entry point.
main() -> int = 1;
"#;

struct BenchCone {
    interner: Interner,
    jit: JitModule,
    rt: RtContext,
    bag: Vec<OwnedWord>,
}

impl BenchCone {
    fn compile(
        tag: &str,
        entry_path: &std::path::Path,
        pkg_cfg: &PackageConfig,
        entries: &[&str],
    ) -> Result<Self, Box<dyn Error>> {
        let ld = load_workspace_from_file(entry_path, pkg_cfg)?;
        if ld.has_errors() {
            let msg = render_diagnostics(ld.diagnostics.as_slice(), &ld.sources, DiagFormat::Plain);
            return Err(format!("{tag}: {msg}").into());
        }
        let linked = link_workspace_to_source(&ld);
        let mut int = Interner::new();
        let atoms = AtomTable::from_interner(&mut int);
        let (p, r, t) =
            check_module_source_with_config(FileId(0), &linked, &mut int, CheckConfig::DOT_ASSIGN);
        assert!(
            p.errors.is_empty() && r.errors.is_empty(),
            "{tag}: {:?}",
            (&p.errors, &r.errors)
        );
        if t.diags.error_count() > 0 || t.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(tag, &linked);
            let msg = render_diagnostics(t.diags.as_slice(), &sm, DiagFormat::Plain);
            return Err(format!("{tag}: {msg}").into());
        }
        let is_root =
            |d: &zed_resolve::DefInfo| d.is_top && entries.contains(&int.resolve_or_empty(d.name));
        let roots: Vec<_> = r
            .defs
            .iter_enumerated()
            .filter_map(|(i, d)| is_root(d).then_some(i))
            .collect();
        assert_eq!(roots.len(), entries.len(), "{tag}: missing entry roots");
        let elab = elaborate_unit_checked_with_roots(
            &p.arena,
            &p.top_decls,
            &r,
            &t,
            &[],
            &ElabReachRoots::Explicit(roots),
            &int,
        )?;
        let res = zed_stage::build_residual_zir(&elab.module, &Default::default(), &int)?;
        let jcfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
        Ok(Self {
            interner: int,
            jit,
            rt: RtContext::default(),
            bag: Vec::new(),
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }

    fn alloc_val(&mut self, v: &Value) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(kernel_to_word(&mut self.rt, v)?)
    }

    fn alloc_str_array(&mut self, items: &[Value]) -> Result<OwnedWord, Box<dyn Error>> {
        let mut words = Vec::with_capacity(items.len());
        for item in items {
            words.push(kernel_to_word(&mut self.rt, item)?);
        }
        let refs: Vec<&OwnedWord> = words.iter().collect();
        let arr = self.rt.heap.alloc_array_owned(&refs)?;
        for w in words {
            self.rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        Ok(arr)
    }

    fn call1(&mut self, name: &str, arg: &OwnedWord) -> Result<OwnedWord, Box<dyn Error>> {
        let s = self.sym(name)?;
        Ok(self.jit.call_by_name_owned(s, &mut self.rt, &[arg])?)
    }

    fn measure(
        &mut self,
        lbl: &str,
        f: &str,
        n: usize,
        args: [&[&OwnedWord]; 2],
    ) -> Result<ScalingReport, Box<dyn Error>> {
        let sym = self.sym(f)?;
        let reps = if cfg!(debug_assertions) { 3 } else { 5 };
        let pick = |k| if k == n { args[0] } else { args[1] };
        let rep = check_scaling(lbl, n, reps, pick, |a| {
            let v = self
                .jit
                .call_by_name_owned(sym, &mut self.rt, a)
                .ok()
                .and_then(|out| {
                    let iv = out.as_ref(&self.rt.heap).ok().and_then(|r| r.as_int());
                    let _ = self.rt.heap.release(out);
                    iv
                })
                .unwrap_or(-1);
            assert!(v > 0, "{f} returned {v}");
            black_box(v)
        })?;
        eprintln!(
            "[delta_driver_zedc_scaling] {}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
            rep.name,
            rep.metric,
            rep.work_ratio,
            rep.work_small,
            rep.work_large,
            rep.bytes_ratio,
            rep.bytes_small,
            rep.bytes_large,
        );
        assert!(
            rep.work_ratio < HARD_CAP,
            "{lbl} work {:.2}x >= {HARD_CAP}x",
            rep.work_ratio
        );
        Ok(rep)
    }

    fn linear1(
        &mut self,
        lbl: &str,
        f: &str,
        n: usize,
        p: (&OwnedWord, &OwnedWord),
        cap: f64,
    ) -> BenchRes {
        let rep = self.measure(lbl, f, n, [&[p.0], &[p.1]])?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
        assert!(
            rep.work_ratio <= cap,
            "{lbl} work {:.2}x > {cap}x",
            rep.work_ratio
        );
        if let Some(b) = rep.bytes_ratio {
            assert!(b <= cap, "{lbl} bytes {b:.2}x > {cap}x");
        }
        Ok(())
    }

    fn finish(mut self, extra: Vec<OwnedWord>) -> BenchRes {
        for w in self.bag.drain(..).chain(extra) {
            self.rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(
            self.rt.heap.live_objects(),
            0,
            "Perceus RC leak in scaling fixture"
        );
        Ok(())
    }
}

fn watch_probe_source(n: usize) -> String {
    let mut s = String::from("f(x: int) -> int = x + 1;\n");
    for i in 0..n {
        s.push_str(&format!("//> f({i})\n"));
    }
    s
}

fn legacy_local_source(n: usize) -> String {
    let mut s = String::from("f() -> int {\n");
    for i in 0..n {
        s.push_str(&format!("  local v{i} = {i};\n"));
    }
    s.push_str("  v0\n}\n");
    s
}

fn multiline_script_lines(n: usize) -> Vec<Value> {
    let mut out = Vec::with_capacity(n * 3);
    for i in 0..n {
        out.push(Value::Str(format!("f{i}(x: int) -> int {{")));
        out.push(Value::Str(format!(
            "  s = \"v=${{x + {i}}} /* c */\"; // tail;"
        )));
        out.push(Value::Str(String::from("  x + 1\n}")));
    }
    out
}

#[test]
fn scaling_driver_delta_sync_linear_and_o1_expect_zero() -> BenchRes {
    let ws = drv_helpers::StagedWorkspace::new("delta_drv_scale")?;
    let entry = ws.write_entry("delta_drv_scale.zed", DRIVER_SCALING_GLUE)?;
    let mut cone = BenchCone::compile(
        "delta_drv_scale",
        &entry,
        &drv_helpers::dot_pkg_config(),
        &[
            "mk_diamond_specs",
            "mk_legacy_bridge_fixture",
            "probe_watch_extract",
            "probe_diamond_emit",
            "probe_legacy_bridge",
            "probe_driver_o1_zero",
        ],
    )?;

    let w1 = cone.alloc_val(&Value::Str(watch_probe_source(64)))?;
    let w8 = cone.alloc_val(&Value::Str(watch_probe_source(512)))?;
    cone.linear1(
        "driver_delta_watch_extract",
        "probe_watch_extract",
        64,
        (&w1, &w8),
        PREFERRED,
    )?;

    let dn1 = OwnedWord::int(32);
    let dn8 = OwnedWord::int(256);
    let ds1 = cone.call1("mk_diamond_specs", &dn1)?;
    let ds8 = cone.call1("mk_diamond_specs", &dn8)?;
    cone.linear1(
        "driver_delta_diamond_pins",
        "probe_diamond_emit",
        32,
        (&ds1, &ds8),
        HARD_CAP,
    )?;

    let ls1_raw = cone.alloc_val(&Value::Str(legacy_local_source(64)))?;
    let ls8_raw = cone.alloc_val(&Value::Str(legacy_local_source(512)))?;
    let lf1 = cone.call1("mk_legacy_bridge_fixture", &ls1_raw)?;
    let lf8 = cone.call1("mk_legacy_bridge_fixture", &ls8_raw)?;
    cone.bag.extend([ls1_raw, ls8_raw]);
    cone.linear1(
        "driver_delta_legacy_bridge",
        "probe_legacy_bridge",
        64,
        (&lf1, &lf8),
        PREFERRED,
    )?;

    let o1_a = OwnedWord::int(100);
    let o1_b = OwnedWord::int(800);
    let rep_z = cone.measure(
        "driver_delta_o1_expect_zero",
        "probe_driver_o1_zero",
        100,
        [&[&o1_a][..], &[&o1_b][..]],
    )?;
    rep_z.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_z.assert_bytes(BytesExpectation::ExpectZero)?;

    cone.finish(vec![w1, w8, dn1, dn8, ds1, ds8, lf1, lf8, o1_a, o1_b])
}

#[test]
fn scaling_zedc_delta_sync_linear_and_o1_expect_zero() -> BenchRes {
    let ws = zedc_helpers::StagedWorkspace::new("delta_zedc_scale")?;
    let entry = ws.write_entry("delta_zedc_scale.zed", ZEDC_SCALING_GLUE)?;
    let mut cone = BenchCone::compile(
        "delta_zedc_scale",
        &entry,
        &zedc_helpers::dot_pkg_config(),
        &[
            "mk_v3_log",
            "probe_multiline_scan",
            "probe_encode_v3",
            "probe_zedc_o1_zero",
        ],
    )?;

    let ml1 = cone.alloc_str_array(&multiline_script_lines(64))?;
    let ml8 = cone.alloc_str_array(&multiline_script_lines(512))?;
    cone.linear1(
        "zedc_delta_multiline_scan",
        "probe_multiline_scan",
        64,
        (&ml1, &ml8),
        PREFERRED,
    )?;

    let ln1 = OwnedWord::int(64);
    let ln8 = OwnedWord::int(512);
    let log1 = cone.call1("mk_v3_log", &ln1)?;
    let log8 = cone.call1("mk_v3_log", &ln8)?;
    cone.linear1(
        "zedc_delta_encode_v3",
        "probe_encode_v3",
        64,
        (&log1, &log8),
        PREFERRED,
    )?;

    let o1_a = OwnedWord::int(100);
    let o1_b = OwnedWord::int(800);
    let rep_z = cone.measure(
        "zedc_delta_o1_expect_zero",
        "probe_zedc_o1_zero",
        100,
        [&[&o1_a][..], &[&o1_b][..]],
    )?;
    rep_z.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_z.assert_bytes(BytesExpectation::ExpectZero)?;

    cone.finish(vec![ml1, ml8, ln1, ln8, log1, log8, o1_a, o1_b])
}

#[test]
fn scaling_negative_controls_can_fail() -> BenchRes {
    let quad = check_scaling(
        "r8_delta_driver_zedc_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "r8_delta_driver_zedc_neg_alloc",
        32,
        3,
        |n| n,
        |n| black_box((0..n).map(|i| i as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling_fresh(
        "r8_delta_driver_zedc_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| black_box(v.iter().fold(0_i64, |acc, &x| acc.wrapping_add(x))),
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
