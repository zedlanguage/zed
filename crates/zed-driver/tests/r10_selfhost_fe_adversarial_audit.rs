#![forbid(unsafe_code)]
//! Pre-retirement adversarial audit, regression, 4-way stripped AOT ELF parity, and hardware-PMU
//! `1x -> 8x` scaling suite for the pure-Zed selfhost frontend (`zed/selfhost/{resolve,zir}/`).

#[expect(dead_code, reason = "shared staging and 4-way ELF helpers")]
#[path = "r8_selfhost_port_zir/helpers.rs"]
mod helpers;

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use helpers::{assert_4way_and_elf, dot_pkg_config, run_staged_jit, selfhost_dir, zed_files};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
    check_scaling_fresh,
};
use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    SyntaxMode, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, run_jit, verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static SEQ: AtomicU64 = AtomicU64::new(0);
const PREFERRED_CAP: f64 = 9.0;

struct StagedResolve {
    root: PathBuf,
}

impl StagedResolve {
    fn new(tag: &str, entry: &str, src: &str) -> Result<(Self, PathBuf), Box<dyn Error>> {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!("zed-fe-{tag}-{}-{id}", std::process::id()));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let sh = selfhost_dir();
        for pkg in ["resolve", "span"] {
            for p in zed_files(&sh.join(pkg))? {
                let dst = root.join(p.strip_prefix(&sh)?);
                fs::create_dir_all(dst.parent().ok_or("no parent")?)?;
                fs::copy(&p, &dst)?;
            }
        }
        let ep = root.join(entry);
        fs::write(&ep, src)?;
        Ok((Self { root }, ep))
    }
}

impl Drop for StagedResolve {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

const RESOLVE_PROBE: &str = r#"//! Pure-Zed resolve capture-avoidance regression and scaling probe.
import resolve.deps.intern.{SymId};
import resolve.model.{DefId, DefInfo, ScopeId, UnitId};
import resolve.scope_graph.{ScopeGraph, ScopeRefRecord, scope_graph_depth};
import resolve.scope_graph_capture.{would_capture_rename};
import span.types.{BytePos, FileId, Span};

local mk_span() -> Span = Span(file: FileId(raw: 0), start: BytePos(raw: 0), end: BytePos(raw: 1));

bench_graph(n: int, with_hit: bool) -> (ScopeGraph, [DefInfo]) {
  sp = mk_span();
  p0: [#none | #some(ScopeId)] = [#none];
  d0: [int] = [0];
  s0: [Span] = [sp];
  built = loop i {
    initial .ps = p0; initial .ds = d0; initial .ss = s0;
    while i < n + 1;
    ps' = ps.push(#some(ScopeId(raw: 0)));
    ds' = ds.push(1);
    ss' = ss.push(sp);
  };
  mk_def = (nm: int, sc: int) -> DefInfo(name: SymId(raw: nm), kind: #dkLocal, visibility: #visLocal,
    unit: UnitId(raw: 0), scope: ScopeId(raw: sc), span: sp, is_top: false);
  mk_ref = (sc: int, off: int) -> ScopeRefRecord(scope: ScopeId(raw: sc), name: SymId(raw: 1),
    namespace: #nsValue, byte_offset: off, resolution: #resSingle(DefId(raw: 0)));
  d1: [DefInfo] = [mk_def(1, 0)];
  defs = loop i { initial .df = d1; while i < n; df' = df.push(mk_def(2, i + 1)); }.df;
  r1: [ScopeRefRecord] = [];
  refs0 = loop i { initial .rs = r1; while i < n; rs' = rs.push(mk_ref(n + 1, i)); }.rs;
  refs = if with_hit then refs0.push(mk_ref(n, n)) else refs0;
  (ScopeGraph(root_scope: ScopeId(raw: 0), parents: built.ps, depths: built.ds, spans: built.ss,
    decl_edges: [], refs:, foreign_nodes: []), defs)
}

bench_scope(i: int) -> ScopeId = ScopeId(raw: i);
probe_depth(fx: (ScopeGraph, [DefInfo]), s: ScopeId) -> int = scope_graph_depth(fx[0], s);
probe_capture(fx: (ScopeGraph, [DefInfo])) -> int = match would_capture_rename(
  fx[0], fx[1], DefId(raw: 0), SymId(raw: 2), #nsValue,
) { #none -> 0, #some(c) -> match c.kind { #shadowedByInner -> 1, _ -> 2 } };
main() -> int = probe_capture(bench_graph(8, true)) * 10 + probe_capture(bench_graph(8, false));
"#;

const ZIR_PROBE_PORTS_AND_LP: &str = r#"//! ZIR probe: `module_ids_in_bounds` & `LoadParam` idx.
import intern.interner.{SymId};
import span.types.{span_synthetic};
import zir.ir.{FuncDef, Node, Region, zir_module_new};
import zir.ir_ops.{IdSpan};
import zir.port_ops.{module_ids_in_bounds};
import zir.rc_restitute_gamma_idx.{region_use_index_build};

main() -> int {
  r0 = Region(kind: #function, params: [], nodes: [], results: []);
  f0 = FuncDef(name: SymId(raw: 0), body: 0, exported: true, span: span_synthetic());
  m = zir_module_new() with { regions = [r0], funcs = [f0] };
  ok_valid = if module_ids_in_bounds(m) then 1 else 0;
  ok_bad = if !module_ids_in_bounds(m with { funcs = [f0 with { body = 99 }] }) then 1 else 0;
  z = IdSpan(start: 0, len: 0);
  n0 = Node(kind: #constVal(0), inputs: z, outputs: z, region: 0);
  n1 = Node(kind: #loadParam(0), inputs: z, outputs: z, region: 0);
  m2 = m with { regions = [r0 with { params = [0] }], nodes = [n0, n1, n0] };
  idx = region_use_index_build(m2, [0, 1, 2]);
  empty_row: [int] = [];
  pos_ok = match idx.val_slot.get(0) {
    #notFound -> 0,
    slot -> {
      row = idx.direct_buckets[slot] else #outOfBounds -> empty_row;
      if row.len == 1 && (row[0] else #outOfBounds -> -1) == 1 then 1 else 0
    },
  };
  other_absent = match idx.val_slot.get(9) { #notFound -> 1, _ -> 0 };
  (ok_valid + ok_bad) * 10 + (pos_ok + other_absent)
}
"#;

const ZIR_PROBE_CONSUME_MALFORMED: &str = r#"//! ZIR probe: malformed module rejection.
import intern.interner.{SymId};
import span.types.{span_synthetic};
import zir.ir.{FuncDef, Region, zir_module_new};
import zir.validate_ports.consume.{validate_must_consume};
import zir.validate_ports.consume_types.{MustConsumeSpec};

main() -> int {
  r0 = Region(kind: #function, params: [], nodes: [], results: []);
  f_bad = FuncDef(name: SymId(raw: 0), body: 99, exported: true, span: span_synthetic());
  bad_m = zir_module_new() with { regions = [r0], funcs = [f_bad] };
  spec = MustConsumeSpec(resource_tag: SymId(raw: 1), consumers: [], else_msg: "leaked", on_abort: #none);
  match validate_must_consume(bad_m, [spec]) { #ok -> 0, #err(_) -> 1 }
}
"#;

const ZIR_PROBE_PAR_AND_FORK: &str = r#"//! ZIR probe: parallel `#lambda` & guarded `ParForkPlan`.
import zir.ir.{Node, Region, zir_module_new};
import zir.ir_ops.{IdSpan};
import zir.par_fork.{ParForkPlan};
import zir.par_fork_validate_plans.{validate_par_fork_plan};
import zir.share.{share_roots_new};
import zir.share_graph_walk.{collect_region_forest};

main() -> int {
  r0 = Region(kind: #function, params: [], nodes: [0], results: []);
  r_lam = Region(kind: #lambda, params: [], nodes: [], results: []);
  z = IdSpan(start: 0, len: 0);
  n_lam = Node(kind: #lambda(1, 0, 0), inputs: z, outputs: z, region: 0);
  m_lam = zir_module_new() with { regions = [r0, r_lam], nodes = [n_lam] };
  roots0 = share_roots_new();
  roots_par = roots0 with { parallel_nodes = roots0.parallel_nodes.set(0, true) };
  f_par = collect_region_forest(m_lam, roots_par);
  f_seq = collect_region_forest(m_lam, roots0);
  e_par = f_par.is_par_boundary[1] else #outOfBounds -> false;
  e_seq = f_seq.is_par_boundary[1] else #outOfBounds -> true;
  lam_ok = (if e_par then 1 else 0) + (if !e_seq then 1 else 0);

  n_pf = Node(kind: #parFork(#all, #guarded, 0, z), inputs: IdSpan(start: 0, len: 1), outputs: z, region: 0);
  m_pf = zir_module_new() with { regions = [r0], nodes = [n_pf], value_pool = [0] };
  p_bad = ParForkPlan(
    node: 0, branch_quanta: [], guard: #some(7), spec_mem_headroom_pct: 0, cryptosafe: false,
  );
  pf_bad = match validate_par_fork_plan(m_pf, 0, p_bad) { #ok -> 0, #err(_) -> 1 };
  lam_ok * 10 + pf_bad
}
"#;

fn assert_resolve_4way_and_elf(tag: &str, entry_src: &str, expected: &str) -> TestRes {
    let (ws, entry) = StagedResolve::new(tag, "four_way.zed", entry_src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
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
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit.live_objects, 0, "{tag}: Perceus leak");
    assert_eq!(jit.surface, expected, "{tag}: unexpected surface");
    let aot = build_aot(&unit, &BuildConfig::new(ws.root.join("audit_bin")))?;
    assert!(aot.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let bytes = fs::read(&aot.binary.path)?;
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "{tag}: non-zero debug bytes");
    assert!(extract_elf_rpaths(&bytes)?.is_empty());
    Ok(())
}

struct ResolveJit {
    interner: Interner,
    jit: JitModule,
    _ws: StagedResolve,
}

impl ResolveJit {
    fn compile(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let (ws, entry) = StagedResolve::new(tag, "probe.zed", glue)?;
        let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
        assert!(
            !loaded.has_errors(),
            "{}",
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
        assert!(parsed.errors.is_empty() && resolved.errors.is_empty());
        if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(tag, &linked);
            return Err(render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain).into());
        }
        let roots: Vec<_> = resolved
            .defs
            .iter_enumerated()
            .filter_map(|(id, d)| {
                (d.is_top && entries.contains(&interner.resolve_or_empty(d.name))).then_some(id)
            })
            .collect();
        assert_eq!(roots.len(), entries.len(), "{tag}: missing entry roots");
        let elab = elaborate_unit_checked_with_roots(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &[],
            &ElabReachRoots::Explicit(roots),
            &interner,
        )?;
        let res = zed_stage::build_residual_zir(&elab.module, &Default::default(), &interner)?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            interner,
            jit,
            _ws: ws,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }

    fn bench_pair(
        &self,
        rt: &mut RtContext,
        n: usize,
    ) -> Result<(OwnedWord, OwnedWord), Box<dyn Error>> {
        let f = self.sym("bench_graph")?;
        let s = self.jit.call_by_name_owned(
            f,
            rt,
            &[&OwnedWord::int(n as i64), &OwnedWord::bool(false)],
        )?;
        let l = self.jit.call_by_name_owned(
            f,
            rt,
            &[&OwnedWord::int((n * 8) as i64), &OwnedWord::bool(false)],
        )?;
        Ok((s, l))
    }
}

fn call_int(
    jit: &JitModule,
    f: SymId,
    rt: &mut RtContext,
    args: &[&OwnedWord],
) -> Result<i64, Box<dyn Error>> {
    let out = jit.call_by_name_owned(f, rt, args)?;
    let v = out
        .as_ref(&rt.heap)
        .map_err(|e| format!("{e:?}"))?
        .as_int()
        .ok_or("expected int result")?;
    rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
    Ok(v)
}

fn release_all(rt: &mut RtContext, words: Vec<OwnedWord>) -> TestRes {
    for w in words {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn resolve_capture_regression_and_4way_elf() -> TestRes {
    assert_resolve_4way_and_elf("r10_resolve_capture", RESOLVE_PROBE, "10")
}

#[test]
fn zir_ports_bounds_and_load_param_4way_elf() -> TestRes {
    assert_4way_and_elf("r10_zir_ports_lp", ZIR_PROBE_PORTS_AND_LP, "22")?;
    let out = run_staged_jit("r10_zir_consume_malformed", ZIR_PROBE_CONSUME_MALFORMED)?;
    assert_eq!(
        out, "1",
        "validate_must_consume must reject malformed module"
    );
    Ok(())
}

#[test]
fn zir_par_lambda_and_fork_guard_4way_elf() -> TestRes {
    assert_4way_and_elf("r10_zir_par_fork", ZIR_PROBE_PAR_AND_FORK, "21")
}

#[test]
fn pmu_scaling_resolve_would_capture_rename_is_linear() -> TestRes {
    let small_n: usize = if cfg!(debug_assertions) { 32 } else { 64 };
    let sh = ResolveJit::compile("pmu_cap", RESOLVE_PROBE, &["bench_graph", "probe_capture"])?;
    let mut rt = RtContext::default();
    let f_pr = sh.sym("probe_capture")?;
    let (fx_s, fx_l) = sh.bench_pair(&mut rt, small_n)?;
    let rt_cell = std::cell::RefCell::new(rt);
    let rep = check_scaling(
        "r10_resolve_would_capture_linear",
        small_n,
        3,
        |n| usize::from(n != small_n),
        |&idx| {
            let arg = if idx == 0 { &fx_s } else { &fx_l };
            black_box(call_int(&sh.jit, f_pr, &mut rt_cell.borrow_mut(), &[arg]).expect("jit"))
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio < PREFERRED_CAP,
        "work {:.2}x",
        rep.work_ratio
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if let Some(b) = rep.bytes_ratio {
        assert!(b < PREFERRED_CAP, "bytes {b:.2}x >= {PREFERRED_CAP}x");
    }
    release_all(&mut rt_cell.into_inner(), vec![fx_s, fx_l])
}

#[test]
fn pmu_scaling_scope_graph_depth_is_constant() -> TestRes {
    let small_n: usize = if cfg!(debug_assertions) { 32 } else { 64 };
    let sh = ResolveJit::compile(
        "pmu_depth",
        RESOLVE_PROBE,
        &["bench_graph", "bench_scope", "probe_depth"],
    )?;
    let mut rt = RtContext::default();
    let (f_sc, f_pd) = (sh.sym("bench_scope")?, sh.sym("probe_depth")?);
    let (fx_s, fx_l) = sh.bench_pair(&mut rt, small_n)?;
    let s_s = sh
        .jit
        .call_by_name_owned(f_sc, &mut rt, &[&OwnedWord::int(small_n as i64)])?;
    let s_l = sh
        .jit
        .call_by_name_owned(f_sc, &mut rt, &[&OwnedWord::int((small_n * 8) as i64)])?;
    let rt_cell = std::cell::RefCell::new(rt);
    let rep = check_scaling(
        "r10_scope_graph_depth_constant",
        small_n,
        3,
        |n| usize::from(n != small_n),
        |&idx| {
            let (fx, sc) = if idx == 0 {
                (&fx_s, &s_s)
            } else {
                (&fx_l, &s_l)
            };
            black_box(call_int(
                &sh.jit,
                f_pd,
                &mut rt_cell.borrow_mut(),
                &[fx, sc],
            ))
        },
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    release_all(&mut rt_cell.into_inner(), vec![fx_s, fx_l, s_s, s_l])
}

#[test]
fn pmu_scaling_negative_controls_fail_loudly() -> TestRes {
    let quad = check_scaling(
        "r10_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * 31 + j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let rep_alloc = check_scaling_fresh(
        "r10_neg_alloc",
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
        "r10_neg_sublin",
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
