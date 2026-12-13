//! Pinned hardware-PMU `1x -> 8x` scaling verification for compiled
//! self-hosted Layer-2 compiler modules (`R8-01/zed-l2`:
//! `zed/compiler/{types,resolve,check}.zed`).
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --offline --profile bench-test --all-features -p zed-driver --test r8_zed_l2_scaling -- --test-threads=1 --nocapture`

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
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, SyntaxMode, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn compiler_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/compiler")
}

fn read_l2_module(name: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(compiler_dir().join(name))?)
}

fn compile_zed_jit(tag: &str, src: &str) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    // `resolve.zed` imports domain-qualified `libzed.*` units, which the workspace loader
    // discovers as a `libzed/` sibling of an ancestor directory. Stage the bench package under
    // Cargo's per-workspace integration-test scratch dir (never the system temp dir) so the
    // ancestor walk reaches the `libzed/` checkout beside this workspace.
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("zed-r8-l2-scale-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("types"))?;
    fs::create_dir_all(dir.join("check"))?;
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        dir.join("types/arena.zed"),
        read_l2_module("types/arena.zed")?,
    )?;
    fs::write(
        dir.join("check/blocks.zed"),
        read_l2_module("check/blocks.zed")?,
    )?;
    let entry_path = dir.join("entry.zed");
    fs::write(&entry_path, src)?;
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry_path, &pkg)?;
    let _ = fs::remove_dir_all(&dir);
    assert!(
        !ws.has_errors(),
        "workspace load error for {tag}:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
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

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    eprintln!(
        "[r8_zed_l2_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

#[test]
fn r8_zed_l2_hardware_pmu_scaling_and_negative_controls() -> BenchRes {
    let types_src = read_l2_module("types.zed")?;
    let resolve_src = read_l2_module("resolve.zed")?;
    let check_src = read_l2_module("check.zed")?;

    // 1. Self-hosted `types.zed` hash-consed arena + semantic subtyping (`64 -> 512`).
    let types_bench = format!(
        r#"{types_src}

main(n: int) -> int = {{
    a0 = arena_new();
    ri = mk_prim(a0, carrier_int());
    t_int = ri.id;
    sim = loop i {{
        while i < n;
        initial ar = ri.arena;
        initial .ok_cnt = 0;
        r1 = mk_int_range(ar, i, i + 10);
        r2 = mk_int_range(r1.arena, i, i + 10);
        sub = ty_is_subtype(r2.arena, r1.id, t_int);
        ar' = r2.arena;
        ok_cnt' = if r1.id == r2.id && sub {{ ok_cnt + 1 }} else {{ ok_cnt }};
    }};
    sim.ok_cnt
}};
"#
    );
    let (types_jit, types_entry) = compile_zed_jit("r8_l2_types_bench", &types_bench)?;
    let r_types = check_scaling(
        "r8_zed_l2_types_hash_cons_subtype_on",
        64,
        3,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| {
            let mut g = cell.borrow_mut();
            let (n, ctx) = &mut *g;
            let arg = OwnedWord::int(*n);
            let val = match types_jit.call_func_owned(types_entry, ctx, &[&arg]) {
                Ok(out) => out.as_int().unwrap_or(-1),
                Err(_) => -1,
            };
            assert_eq!(val, *n);
            assert_eq!(ctx.heap.live_objects(), 0);
            val
        },
    )?;
    assert_report(
        &r_types,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 2. Self-hosted `resolve.zed` O(V + E) Kahn DAG + transitive grant check + shared-env O(1) scopes (`64 -> 512`).
    let resolve_bench = format!(
        r#"{resolve_src}

main(n: int) -> int = {{
    outer = loop i {{
        while i < n;
        initial .env = lex_enter_scope(lex_new());
        initial .edges: [(int, int)] = [];
        initial .direct: [int] = [];
        initial .granted: [int] = [];
        env' = lex_bind(env, i, i + 100);
        edges' = if i + 1 < n {{ edges.push((i, i + 1)) }} else {{ edges }};
        direct' = direct.push(if i == n - 1 {{ cap_fs() }} else {{ 0 }});
        granted' = granted.push(cap_fs());
    }};
    // Enter/bind/lookup/pop `n` inner scopes on the SAME shared `LexEnv` with `n` outer bindings (`mark == n`):
    // proves amortized `O(1)` undo trail via `.pop()` (an `O(mark)` copy would blow up to `O(n^2)`!).
    scoped = loop i {{
        while i < n;
        initial .env = outer.env;
        initial .hits = 0;
        e1 = lex_enter_scope(env);
        e2 = lex_bind(e1, n + 7, i + 1000);
        ok_hit = match lex_lookup(e2, n + 7) {{ #unbound -> 0, v -> if v == i + 1000 {{ 1 }} else {{ 0 }} }};
        env' = lex_pop_scope(e2);
        hits' = hits + ok_hit;
    }};
    g_ok = match check_grants(n, outer.edges, outer.direct, outer.granted) {{
        #grantsOk(reqs) -> reqs.len,
        _ -> 0,
    }};
    if scoped.hits == n && lex_depth(scoped.env) == 1 {{ g_ok }} else {{ -1 }}
}};
"#
    );
    let (res_jit, res_entry) = compile_zed_jit("r8_l2_resolve_bench", &resolve_bench)?;
    let r_resolve = check_scaling(
        "r8_zed_l2_resolve_dag_grants_on",
        64,
        3,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| {
            let mut g = cell.borrow_mut();
            let (n, ctx) = &mut *g;
            let arg = OwnedWord::int(*n);
            let val = match res_jit.call_func_owned(res_entry, ctx, &[&arg]) {
                Ok(out) => out.as_int().unwrap_or(-1),
                Err(_) => -1,
            };
            assert_eq!(val, *n);
            assert_eq!(ctx.heap.live_objects(), 0);
            val
        },
    )?;
    assert_report(
        &r_resolve,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 3. Self-hosted `check.zed` bidirectional synth + narrowing + ZIR elaboration + eval (`64 -> 512`).
    let check_bench = format!(
        r#"{check_src}

main(n: int) -> int = {{
    env = env_bind_var(check_env_new(), 1, ty_join(ty_int(), atom_err()));
    vars = Map().set(1, #rv_int(10));
    empty_f: Map((int, int), ZirVal) = Map();
    sim = loop i {{
        while i < n;
        initial .sum = 0;
        a0 = ast_add(ast_new(), e_var(1));
        a1 = ast_add(a0.ast, e_int(i));
        a2 = ast_add(a1.ast, e_is(a0.id, ty_int()));
        a3 = ast_add(a2.ast, e_add(a0.id, a1.id));
        a4 = ast_add(a3.ast, e_if(a2.id, a3.id, a1.id));
        step = match elab_to_zir(a4.ast, env, a4.id) {{
            #elabOk(zu) -> match eval_zir(zu, vars, empty_f) {{
                #rv_int(v) -> v,
                _ -> 0,
            }},
            #elabErr(_) -> 0,
        }};
        sum' = sum + step;
    }};
    sim.sum
}};
"#
    );
    let (chk_jit, chk_entry) = compile_zed_jit("r8_l2_check_bench", &check_bench)?;
    let r_check = check_scaling(
        "r8_zed_l2_check_narrow_elab_eval_on",
        64,
        3,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| {
            let mut g = cell.borrow_mut();
            let (n, ctx) = &mut *g;
            let arg = OwnedWord::int(*n);
            let val = match chk_jit.call_func_owned(chk_entry, ctx, &[&arg]) {
                Ok(out) => out.as_int().unwrap_or(-1),
                Err(_) => -1,
            };
            let want = *n * 10 + (*n * (*n - 1)) / 2;
            assert_eq!(val, want);
            assert_eq!(ctx.heap.live_objects(), 0);
            val
        },
    )?;
    assert_report(
        &r_check,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4. Compiled `types.zed` `O(1)` zero-allocation `CarrierMask` algebra check.
    let mask_o1_src = format!(
        r#"{types_src}

main(n: int) -> int = {{
    m1 = mask_union(carrier_int(), carrier_bool());
    m2 = mask_union(m1, carrier_str());
    ok = mask_is_subset(m1, m2) && mask_disjoint(carrier_int(), carrier_str());
    if ok {{ n * 0 + 1 }} else {{ 0 }}
}};
"#
    );
    let (mask_jit, mask_entry) = compile_zed_jit("r8_l2_mask_o1", &mask_o1_src)?;
    let r_o1 = check_scaling(
        "r8_zed_l2_carrier_mask_o1_zero_alloc",
        64,
        3,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| {
            let mut g = cell.borrow_mut();
            let (n, ctx) = &mut *g;
            let arg = OwnedWord::int(*n);
            let val = match mask_jit.call_func_owned(mask_entry, ctx, &[&arg]) {
                Ok(out) => out.as_int().unwrap_or(-1),
                Err(_) => -1,
            };
            assert_eq!(val, 1);
            assert_eq!(ctx.heap.live_objects(), 0);
            val
        },
    )?;
    assert_report(
        &r_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
        1.0,
    )?;

    // 5. Explicit negative controls: prove quadratic O(n^2) and ExpectZero violations fail loudly.
    let quad_neg = check_scaling(
        "r8_zed_l2_neg_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                for &y in xs {
                    acc = acc.wrapping_add((x ^ y).wrapping_mul(3));
                }
            }
            acc
        },
    );
    match quad_neg {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[r8_zed_l2_scaling] quadratic negative control rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => {
            return Err(format!("expected WorkLimitExceeded on O(n^2), got {other:?}").into());
        }
    }

    let alloc_rep = check_scaling(
        "r8_zed_l2_neg_expect_zero",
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
            eprintln!("[r8_zed_l2_scaling] ExpectZero negative control rejected cleanly");
        }
        other => {
            return Err(format!("expected UnexpectedAllocation, got {other:?}").into());
        }
    }
    Ok(())
}
