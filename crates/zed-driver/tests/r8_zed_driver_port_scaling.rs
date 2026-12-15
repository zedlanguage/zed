//! Pinned hardware-PMU `1x -> 8x` scaling verification for the self-hosted
//! incremental compiler driver and CLI frontend (`R8-01/zed-driver-port`).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --offline --profile bench-test --all-features -p zed-driver --test r8_zed_driver_port_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_codegen::{AtomTable, JitArg, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, SyntaxMode, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn link_driver_bench_source(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    if !src.contains("import libzed.") {
        return Ok(src.to_owned());
    }
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let mut imports: Vec<&str> = Vec::new();
    let mut body = String::with_capacity(src.len());
    for line in src.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("import libzed.") {
            if !imports.contains(&trimmed) {
                imports.push(trimmed);
            }
        } else {
            body.push_str(line);
            body.push('\n');
        }
    }
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("zed-r8-drv-sc-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let entry = dir.join("entry.zed");
    fs::write(&entry, format!("{}\n{body}", imports.join("\n")))?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    let _ = fs::remove_dir_all(&dir);
    assert!(
        !ws.has_errors(),
        "bench workspace load error for {tag}:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    Ok(link_workspace_to_source(&ws))
}

fn compile_zed_jit(tag: &str, src: &str) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let linked = link_driver_bench_source(tag, src)?;
    let mut unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "bench compile error for {tag}:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let entry = res.residual_module.entry.ok_or("missing entry")?;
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

fn compile_zed_jit_named(
    tag: &str,
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<FuncId>), Box<dyn Error>> {
    let linked = link_driver_bench_source(tag, src)?;
    let mut unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "bench compile error for {tag}:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let residual_mod = res.residual_module.clone();
    let residual_rc = res.residual_rc_plan.clone();
    let mut fids = Vec::with_capacity(names.len());
    for &nm in names {
        let sym = unit
            .interner
            .get(nm)
            .ok_or_else(|| format!("missing symbol `{nm}`"))?;
        let fid = residual_mod
            .funcs
            .iter_enumerated()
            .find_map(|(id, f)| (f.name == sym).then_some(id))
            .ok_or_else(|| format!("missing residual func `{nm}`"))?;
        fids.push(fid);
    }
    let jit = JitModule::compile(
        &residual_mod,
        &residual_rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut unit.interner),
        },
    )?;
    Ok((jit, fids))
}

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    eprintln!(
        "[r8_driver_port_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

struct PreparedDag {
    ctx: RtContext,
    dag_val: OwnedWord,
    target_id: i64,
    seq: i64,
}

impl Drop for PreparedDag {
    fn drop(&mut self) {
        let owned = std::mem::replace(&mut self.dag_val, OwnedWord::int(0));
        let _ = self.ctx.heap.release(owned);
        assert_eq!(self.ctx.heap.live_objects(), 0);
    }
}

#[test]
fn r8_driver_port_hardware_pmu_scaling_and_negative_controls() -> BenchRes {
    let pins_src = read_rel("zed/compiler/driver/pins.zed")?;
    let cost_src = read_rel("zed/compiler/driver/cost.zed")?;
    let graph_src = read_rel("zed/compiler/driver/graph.zed")?;
    let dag_src = read_rel("zed/compiler/driver/dag.zed")?;
    let args_src = read_rel("zed/compiler/zedc/args.zed")?;
    let zedc_src = read_rel("zed/compiler/zedc.zed")?;

    // 1. Full multi-unit topological `CompileDag` build + grants + `@cost(#required)` audit (`96 -> 768`).
    let build_bench_src = format!(
        r#"{pins_src}
{cost_src}
{graph_src}
{dag_src}

main(n: int) -> int = {{
    prep = loop i {{
        while i < n;
        initial .units: [DagUnitInput] = [];
        initial .edges: [(int, int)] = [];
        initial .direct: [int] = [];
        initial .granted: [int] = [];
        units' = units.push(DagUnitInput(
            unit_id: i, iface_lo: i * 17 + 3, iface_hi: i * 19 + 5,
            body_lo: i * 23 + 7, body_hi: i * 29 + 11, reexports_deps: true,
        ));
        edges' = if i > 0 {{ edges.push((i, i - 1)) }} else {{ edges }};
        direct' = direct.push(if i == 0 {{ drv_cap_fs() }} else {{ 0 }});
        granted' = granted.push(drv_cap_fs());
    }};
    cost_ok = if cost_check_pipeline(cost_default_compiler_specs(), true, false).len == 0 {{ 1 }} else {{ 0 }};
    match graph_analyze_imports(n, prep.edges) {{
        #graphAcyclic(tg) -> {{
            g_ok = match drv_verify_grants_topo(n, tg.topo_order, tg.fwd_adj, prep.direct, prep.granted) {{
                #grantsOk(reqs) -> if reqs.len == n {{ 1 }} else {{ 0 }},
                _ -> 0,
            }};
            match dag_init_from_topo(n, tg.topo_order, tg.topo_rank, tg.fwd_adj, tg.rev_adj, prep.units) {{
                #dagOk(d) -> if cost_ok == 1 && g_ok == 1 && d.last_max_check_exec == 1 {{ d.total_checked }} else {{ -1 }},
                _ -> -1,
            }}
        }},
        _ -> -1,
    }}
}};
"#
    );
    let (build_jit, build_entry) = compile_zed_jit("r8_drv_build_bench", &build_bench_src)?;
    let rep_build = check_scaling(
        "r8_driver_port_compile_dag_build_on",
        96,
        3,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| {
            let mut g = cell.borrow_mut();
            let (n, ctx) = &mut *g;
            let arg = OwnedWord::int(*n);
            let val = match build_jit.call_func_owned(build_entry, ctx, &[&arg]) {
                Ok(out) => out.as_int().unwrap_or(-1),
                Err(_) => -1,
            };
            assert_eq!(val, *n);
            assert_eq!(ctx.heap.live_objects(), 0);
            val
        },
    )?;
    assert_report(
        &rep_build,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 2 & 3. Pre-built `128 -> 1024` `CompileDag`: unrelated-unit body-edit early cutoff O(1)
    // AND zero-allocation O(1) cutoff probe (`ExpectZero`).
    let incr_src = format!(
        r#"{graph_src}
{dag_src}

setup_workspace_dag(n: int) -> CompileDag = {{
    prep = loop i {{
        while i < n;
        initial .units: [DagUnitInput] = [];
        initial .edges: [(int, int)] = [];
        units' = units.push(DagUnitInput(
            unit_id: i, iface_lo: i * 17 + 3, iface_hi: i * 19 + 5,
            body_lo: i * 23 + 7, body_hi: i * 29 + 11, reexports_deps: true,
        ));
        // Units `0..n-2` form a chain; unit `n-1` is an unrelated workspace unit.
        edges' = if i > 0 && i < n - 1 {{ edges.push((i, i - 1)) }} else {{ edges }};
    }};
    match graph_analyze_imports(n, prep.edges) {{
        #graphAcyclic(tg) -> match dag_init_from_topo(n, tg.topo_order, tg.topo_rank, tg.fwd_adj, tg.rev_adj, prep.units) {{
            #dagOk(d) -> d,
            _ -> CompileDag(
                num_units: 0, topo_order: [], topo_rank: [], fwd_adj: [], rev_adj: [],
                iface_lo: [], iface_hi: [], eff_iface_lo: [], eff_iface_hi: [],
                body_lo: [], body_hi: [], art_lo: [], art_hi: [], reexports_deps: [],
                wave_epoch: 0, last_max_check_exec: 0, total_checked: 0, total_cutoffs: 0,
            ),
        }},
        _ -> CompileDag(
            num_units: 0, topo_order: [], topo_rank: [], fwd_adj: [], rev_adj: [],
            iface_lo: [], iface_hi: [], eff_iface_lo: [], eff_iface_hi: [],
            body_lo: [], body_hi: [], art_lo: [], art_hi: [], reexports_deps: [],
            wave_epoch: 0, last_max_check_exec: 0, total_checked: 0, total_cutoffs: 0,
        ),
    }}
}};

bench_body_edit_cutoff(d: CompileDag, uid: int, seq: int) -> CompileDag | int = {{
    ilo = uid * 17 + 3;
    ihi = uid * 19 + 5;
    match dag_apply_edit(d, uid, ilo, ihi, seq * 31 + 1, seq * 37 + 2) {{
        #editOk(rep) -> if rep.checked_units.len == 1 && rep.early_cutoff && rep.max_check_exec == 1 {{ rep.dag }} else {{ 0 }},
        _ -> -1,
    }}
}};

bench_probe_cutoff_zero_alloc(d: CompileDag, uid: int) -> int =
    dag_probe_cutoff_o1(d, uid, uid * 17 + 3, uid * 19 + 5, 999999, 888888);

main() -> int = 0;
"#
    );
    let (incr_jit, fids) = compile_zed_jit_named(
        "r8_drv_incr_bench",
        &incr_src,
        &[
            "setup_workspace_dag",
            "bench_body_edit_cutoff",
            "bench_probe_cutoff_zero_alloc",
        ],
    )?;
    let (f_setup, f_edit, f_probe) = (fids[0], fids[1], fids[2]);

    let make_prepared = |n: usize| {
        let mut ctx = RtContext::default();
        let n_arg = OwnedWord::int(n as i64);
        let dag_val = match incr_jit.call_func_owned(f_setup, &mut ctx, &[&n_arg]) {
            Ok(w) => w,
            Err(_) => OwnedWord::int(0),
        };
        RefCell::new(PreparedDag {
            ctx,
            dag_val,
            target_id: (n as i64) - 1,
            seq: 1,
        })
    };

    let rep_edit_o1 = check_scaling(
        "r8_driver_port_unrelated_body_edit_cutoff_o1",
        128,
        3,
        make_prepared,
        |cell| {
            let mut g = cell.borrow_mut();
            g.seq += 1;
            let uid = OwnedWord::int(g.target_id);
            let seq = OwnedWord::int(g.seq);
            let st = &mut *g;
            let moved_dag = std::mem::replace(&mut st.dag_val, OwnedWord::unit());
            let mut args = [
                JitArg::Move(moved_dag),
                JitArg::Borrow(&uid),
                JitArg::Borrow(&seq),
            ];
            let out = incr_jit
                .call_func_move(f_edit, &mut st.ctx, &mut args)
                .unwrap_or_else(|_| OwnedWord::int(-1));
            assert!(
                out.as_int().is_none(),
                "expected updated CompileDag from early cutoff"
            );
            st.dag_val = out;
            1_i64
        },
    )?;
    assert_report(
        &rep_edit_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::MustAllocate,
        1.5,
        1.5,
    )?;

    let rep_probe_o1 = check_scaling(
        "r8_driver_port_cutoff_probe_o1_zero_alloc",
        128,
        3,
        make_prepared,
        |cell| {
            let mut g = cell.borrow_mut();
            let uid = OwnedWord::int(g.target_id);
            let st = &mut *g;
            let val = match incr_jit.call_func_owned(f_probe, &mut st.ctx, &[&st.dag_val, &uid]) {
                Ok(out) => out.as_int().unwrap_or(-1),
                Err(_) => -1,
            };
            assert_eq!(val, 1);
            val
        },
    )?;
    assert_report(
        &rep_probe_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
        1.0,
    )?;

    // 4. Compiled CLI parser/dispatcher `O(1)` zero-allocation benchmark (`ExpectZero`).
    let cli_o1_src = format!(
        r#"{args_src}
{zedc_src}

main(n: int) -> int = {{
    cid = (n mod 19) + 1;
    d1 = cli_dispatch_cmd_o1(cid, 1, 5, 1, false, true, true);
    d2 = zedc_o1_dispatch_probe(cid, true, false, true);
    bad = cli_dispatch_cmd_o1(99, 0, 0, 0, false, false, false);
    if d1 == 0 && d2 == 0 && bad == 2 {{ 1 }} else {{ 0 }}
}};
"#
    );
    let (cli_jit, cli_entry) = compile_zed_jit("r8_drv_cli_o1", &cli_o1_src)?;
    let rep_cli_o1 = check_scaling(
        "r8_driver_port_cli_dispatch_o1_zero_alloc",
        64,
        3,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| {
            let mut g = cell.borrow_mut();
            let (n, ctx) = &mut *g;
            let arg = OwnedWord::int(*n);
            let val = match cli_jit.call_func_owned(cli_entry, ctx, &[&arg]) {
                Ok(out) => out.as_int().unwrap_or(-1),
                Err(_) => -1,
            };
            assert_eq!(val, 1);
            assert_eq!(ctx.heap.live_objects(), 0);
            val
        },
    )?;
    assert_report(
        &rep_cli_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
        1.0,
    )?;

    // 5. Negative controls proving quadratic O(n^2) and ExpectZero violations fail loudly.
    let quad_neg = check_scaling(
        "r8_driver_port_neg_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                for &y in xs {
                    acc = acc.wrapping_add((x ^ y).wrapping_mul(5));
                }
            }
            acc
        },
    );
    match quad_neg {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!(
                "[r8_driver_port_scaling] quadratic negative control rejected at {ratio:.2}x"
            );
            assert!(ratio > 20.0);
        }
        other => {
            return Err(format!("expected WorkLimitExceeded on O(n^2), got {other:?}").into());
        }
    }

    let alloc_rep = check_scaling(
        "r8_driver_port_neg_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let mut v = Vec::with_capacity(256);
            for i in 0..256u64 {
                v.push(i.wrapping_add(n as u64));
            }
            v
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {
            eprintln!("[r8_driver_port_scaling] ExpectZero negative control rejected cleanly");
        }
        other => {
            return Err(format!("expected UnexpectedAllocation, got {other:?}").into());
        }
    }
    Ok(())
}
