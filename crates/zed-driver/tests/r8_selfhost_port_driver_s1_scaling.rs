//! Pinned hardware-PMU `1x -> 8x` scaling suite for the pure-Zed Shard 1 driver port
//! (`zed/selfhost/driver/`, `ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers:
//! 1. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `doc_site` full module HTML render (`N = 16 -> 128`).
//! 2. Linear/near-linear `O(N log N)` (`<= 9.0x`, `MustAllocate`) `dirty_cone` wave propagation (`N = 16 -> 128`).
//! 3. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `live_eval` region topological sort (`N = 32 -> 256`).
//! 4. Constant `O(1)` (`<= 1.5x`, `ExpectZero`) `LiveCodeTable` snapshot lookup and `DirtyConeGraph` pair rank check.
//! 5. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and `SublinearLimitExceeded` fail closed.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_check::elab::{ElabReachRoots, compute_live_top_decls, lower_unit_to_zir};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, PackageConfig, SyntaxMode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap};
use zed_syntax::ast::{AstArena, Decl, DeclId};
use zed_zir::{apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const STAGE_PKGS: [&str; 15] = [
    "driver", "verify", "zir", "syntax", "resolve", "types", "domains", "diag", "rt", "kernel",
    "num", "hash", "ds", "intern", "span",
];

const LINEAR_SCALING_GLUE: &str = "//! Linear scaling.\nimport driver.tests_s1.probe_dirty_cone.{probe_dirty_cone_chain_scale};\nimport driver.tests_s1.probe_doc_site.{probe_doc_site_render_scale};\nimport driver.tests_s1.probe_live_eval.{probe_live_eval_topo_scale};\n/// Entry.\nmain() -> int = 1;\n";
const O1_TABLE_GLUE: &str = "//! O(1) table.\nimport driver.tests_s1.probe_live_eval.{bench_build_live_table, probe_live_table_snapshot_o1};\n/// Entry.\nmain() -> int = 1;\n";
const O1_RANK_GLUE: &str = "//! O(1) rank.\nimport driver.tests_s1.probe_dirty_cone.{build_chain_graph, probe_dirty_cone_rank_o1};\n/// Entry.\nmain() -> int = 1;\n";

struct StagedBenchWs {
    root: PathBuf,
}

impl StagedBenchWs {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!(
            "zed-driver-s1-scale-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let sh = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
        for pkg in STAGE_PKGS {
            let dir = sh.join(pkg);
            if !dir.exists() {
                continue;
            }
            for src in zed_files(&dir)? {
                let dst = root.join(src.strip_prefix(&sh)?);
                fs::create_dir_all(dst.parent().ok_or("no parent dir")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        Ok(Self { root })
    }
}

impl Drop for StagedBenchWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            out.extend(zed_files(&path)?);
        } else if path.extension().is_some_and(|e| e == "zed") {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

fn unwrap_decl(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

fn strip_pub_mangle(sym: &str) -> &str {
    let Some(rest) = sym.strip_prefix("__zed_u") else {
        return sym;
    };
    let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
    if digits == 0 {
        return sym;
    }
    rest[digits..].strip_prefix("_pub_").unwrap_or(sym)
}

struct BenchOracle {
    entry_syms: BTreeMap<String, SymId>,
    jit: JitModule,
    _ws: Option<StagedBenchWs>,
}

impl BenchOracle {
    fn compile_staged(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let mut all = Self::compile_groups(tag, glue, &[entries])?;
        Ok(all.remove(0))
    }

    /// Parses and checks `glue` once under a single `Interner`/`AtomTable`, then lowers and
    /// JIT-compiles each entry group independently so `O(1)` lookup probes omit builder indirect calls.
    fn compile_groups(
        tag: &str,
        glue: &str,
        groups: &[&[&str]],
    ) -> Result<Vec<Self>, Box<dyn Error>> {
        let ws = StagedBenchWs::new(tag)?;
        let entry = ws.root.join("bench_glue.zed");
        fs::write(&entry, glue)?;
        let cfg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let loaded = load_workspace_from_file(&entry, &cfg)?;
        assert!(
            !loaded.has_errors(),
            "{tag}: {}",
            render_diagnostics(
                loaded.diagnostics.as_slice(),
                &loaded.sources,
                DiagFormat::Plain
            )
        );
        let linked = link_workspace_to_source(&loaded);
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let (parsed, resolved, typed) = check_module_source_with_config(
            FileId(0),
            &linked,
            &mut interner,
            CheckConfig::DOT_ASSIGN,
        );
        assert!(parsed.errors.is_empty(), "{tag}: {:?}", parsed.errors);
        assert!(resolved.errors.is_empty(), "{tag}: {:?}", resolved.errors);
        if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(tag, &linked);
            return Err(format!(
                "{tag}: {}",
                render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain)
            )
            .into());
        }
        let mut ws_opt = Some(ws);
        let mut out = Vec::with_capacity(groups.len());
        for &entries in groups {
            let mut entry_syms = BTreeMap::new();
            let mut roots = Vec::new();
            for (id, d) in resolved.defs.iter_enumerated() {
                if !d.is_top {
                    continue;
                }
                let raw = interner.resolve_or_empty(d.name);
                let logical = strip_pub_mangle(raw);
                if let Some(&want) = entries.iter().find(|&&e| raw == e || logical == e) {
                    entry_syms.insert(want.to_owned(), d.name);
                    roots.push(id);
                }
            }
            assert_eq!(roots.len(), entries.len(), "{tag}: missing entry roots");
            let reach = compute_live_top_decls(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
                &ElabReachRoots::Explicit(roots),
            );
            let live_decls: Vec<DeclId> = parsed
                .top_decls
                .iter()
                .copied()
                .filter(|&raw_id| {
                    if reach.kept_all_fallback {
                        return true;
                    }
                    let inner = unwrap_decl(&parsed.arena, raw_id);
                    match parsed.arena.decl(inner) {
                        Some(Decl::Function { .. } | Decl::Method { .. }) => resolved
                            .decl_def(inner)
                            .is_some_and(|def_id| reach.live_defs.contains(&def_id)),
                        _ => true,
                    }
                })
                .collect();
            let (mut module, _) =
                lower_unit_to_zir(&parsed.arena, &live_decls, &resolved, &typed, &interner)?;
            validate_module(&module)?;
            let rc_plan = plan_module_rc(&module)?;
            apply_alias_facts(&mut module, &rc_plan);
            verify_rc_balance(&module, &rc_plan)?;
            let res = zed_stage::build_residual_zir(&module, &Default::default(), &interner)?;
            let jit = JitModule::compile(
                &res.residual_module,
                &res.residual_rc_plan,
                JitConfig {
                    opt_level: OptLevel::Speed,
                    atoms,
                    ..JitConfig::default()
                },
            )?;
            out.push(Self {
                entry_syms,
                jit,
                _ws: ws_opt.take(),
            });
        }
        Ok(out)
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        Ok(*self
            .entry_syms
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`"))?)
    }

    fn call_sym(
        &self,
        sym: SymId,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self.jit.call_by_name_owned(sym, rt, args)?)
    }
}

fn measure(
    sh: &BenchOracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> Result<ScalingReport, Box<dyn Error>> {
    let sym = sh.sym(fn_name)?;
    let pick = |n: usize| if n == small_n { args[0] } else { args[1] };
    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let rep = check_scaling(label, small_n, reps, pick, |a| {
        let v = sh
            .call_sym(sym, rt, a)
            .ok()
            .and_then(|out| {
                let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                let _ = rt.heap.release(out);
                iv
            })
            .unwrap_or(-1);
        assert!(v > 0, "{fn_name} returned {v}");
        black_box(v)
    })?;
    eprintln!(
        "[r8_selfhost_port_driver_s1_scaling] {}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
        "{label} work {:.2}x >= {HARD_CAP}x",
        rep.work_ratio
    );
    Ok(rep)
}

fn check_linear(
    sh: &BenchOracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
) -> BenchRes {
    let (n_s, n_l) = (
        OwnedWord::int(small_n as i64),
        OwnedWord::int((small_n * 8) as i64),
    );
    let rep = measure(sh, rt, label, fn_name, small_n, [&[&n_s][..], &[&n_l][..]])?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED,
        "{label} work {:.2}x > {PREFERRED}x",
        rep.work_ratio
    );
    if let Some(b) = rep.bytes_ratio {
        assert!(b <= PREFERRED, "{label} bytes {b:.2}x > {PREFERRED}x");
    }
    Ok(())
}

#[test]
fn scaling_driver_s1_linear_doc_site_dirty_cone_and_live_eval_topo() -> BenchRes {
    let sh = BenchOracle::compile_staged(
        "s1_linear",
        LINEAR_SCALING_GLUE,
        &[
            "probe_doc_site_render_scale",
            "probe_dirty_cone_chain_scale",
            "probe_live_eval_topo_scale",
        ],
    )?;
    let mut rt = RtContext::default();
    let doc_n = if cfg!(debug_assertions) { 8 } else { 16 };
    let dc_n = if cfg!(debug_assertions) { 16 } else { 32 };
    let topo_n = if cfg!(debug_assertions) { 32 } else { 64 };
    check_linear(
        &sh,
        &mut rt,
        "driver_s1_doc_site_render",
        "probe_doc_site_render_scale",
        doc_n,
    )?;
    check_linear(
        &sh,
        &mut rt,
        "driver_s1_dirty_cone_wave",
        "probe_dirty_cone_chain_scale",
        dc_n,
    )?;
    check_linear(
        &sh,
        &mut rt,
        "driver_s1_live_eval_topo",
        "probe_live_eval_topo_scale",
        topo_n,
    )?;
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_driver_s1_constant_o1_expect_zero_table_and_rank_lookups() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 8 } else { 16 };
    let large_n = small_n * 8;

    let tbl_mods = BenchOracle::compile_groups(
        "s1_o1_tbl",
        O1_TABLE_GLUE,
        &[
            &["bench_build_live_table"],
            &["probe_live_table_snapshot_o1"],
        ],
    )?;
    let rk_mods = BenchOracle::compile_groups(
        "s1_o1_rk",
        O1_RANK_GLUE,
        &[&["build_chain_graph"], &["probe_dirty_cone_rank_o1"]],
    )?;
    let mut rt = RtContext::default();
    let ns = OwnedWord::int(small_n as i64);
    let nl = OwnedWord::int(large_n as i64);

    let b_tbl = tbl_mods[0].sym("bench_build_live_table")?;
    let tbl_s = tbl_mods[0].call_sym(b_tbl, &mut rt, &[&ns])?;
    let tbl_l = tbl_mods[0].call_sym(b_tbl, &mut rt, &[&nl])?;
    let slot_s = OwnedWord::int((small_n - 1) as i64);
    let slot_l = OwnedWord::int((large_n - 1) as i64);
    let rep_t = measure(
        &tbl_mods[1],
        &mut rt,
        "driver_s1_live_table_snapshot_o1",
        "probe_live_table_snapshot_o1",
        small_n,
        [&[&tbl_s, &slot_s][..], &[&tbl_l, &slot_l][..]],
    )?;
    rep_t.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_t.assert_bytes(BytesExpectation::ExpectZero)?;

    let b_gr = rk_mods[0].sym("build_chain_graph")?;
    let gr_s = rk_mods[0].call_sym(b_gr, &mut rt, &[&ns])?;
    let gr_l = rk_mods[0].call_sym(b_gr, &mut rt, &[&nl])?;
    let rep_r = measure(
        &rk_mods[1],
        &mut rt,
        "driver_s1_dirty_cone_rank_o1",
        "probe_dirty_cone_rank_o1",
        small_n,
        [&[&gr_s, &ns][..], &[&gr_l, &nl][..]],
    )?;
    rep_r.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_r.assert_bytes(BytesExpectation::ExpectZero)?;

    for w in [tbl_s, tbl_l, gr_s, gr_l] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_driver_s1_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_driver_s1_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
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
        "r8_driver_s1_neg_alloc",
        32,
        3,
        |n| n,
        |n| black_box((0..n).map(|i| i as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling(
        "r8_driver_s1_neg_sublin",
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
