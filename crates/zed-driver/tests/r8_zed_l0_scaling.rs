//! Hardware-PMU `1x -> 8x` scaling benchmarks for the compiled self-hosted
//! Layer-0 Zed compiler modules (`R8-01/zed-l0`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Compiles the real `zed/compiler/{span,ds,num,diag,intern,hash}.zed` modules
//! to native Cranelift JIT machine code outside `check_scaling`, then executes
//! each compiled Layer-0 algorithm across `1x -> 8x` input scales with ZERO
//! setup/teardown noise inside measured closures (`live_objects() == 0`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, DiagFormat, PackageConfig, compile_source, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics,
};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const SPAN_SRC: &str = include_str!("../../../zed/compiler/span.zed");
const DS_SRC: &str = include_str!("../../../zed/compiler/ds.zed");
const NUM_SRC: &str = include_str!("../../../zed/compiler/num.zed");
const DIAG_SRC: &str = include_str!("../../../zed/compiler/diag.zed");
const INTERN_SRC: &str = include_str!("../../../zed/compiler/intern.zed");
const HASH_SRC: &str = include_str!("../../../zed/compiler/hash.zed");

fn compile_l0_jit(
    tag: &str,
    mod_src: &str,
    entry_src: &str,
) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed-r8-l0-scale-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let mut raw = String::with_capacity(mod_src.len() + entry_src.len() + 2);
    raw.push_str(mod_src);
    raw.push('\n');
    raw.push_str(entry_src);
    let entry_path = dir.join("entry.zed");
    fs::write(&entry_path, &raw)?;
    let ws = load_workspace_from_file(&entry_path, &PackageConfig::default())?;
    let _ = fs::remove_dir_all(&dir);
    assert!(
        !ws.has_errors(),
        "{tag} workspace error:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let full = link_workspace_to_source(&ws);
    let mut unit = compile_source(tag, &full, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{tag} compile error:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let atoms = AtomTable::from_interner(&mut unit.interner);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let entry = res.residual_module.entry.ok_or("missing entry")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok((jit, entry))
}

fn assert_linear_alloc(rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[r8_zed_l0_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "{}: work {:.2}x >= hard limit {:.1}x",
        rep.name,
        rep.work_ratio,
        HARD_LIMIT_RATIO
    );
    let br = rep
        .bytes_ratio
        .ok_or_else(|| format!("{}: missing bytes_ratio", rep.name))?;
    assert!(
        br < HARD_LIMIT_RATIO,
        "{}: bytes {:.2}x >= hard limit {:.1}x",
        rep.name,
        br,
        HARD_LIMIT_RATIO
    );
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{}: work {:.2}x > preferred {:.1}x",
            rep.name,
            rep.work_ratio,
            PREFERRED_RATIO
        );
        assert!(
            br <= PREFERRED_RATIO,
            "{}: bytes {:.2}x > preferred {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn assert_constant_zero_alloc(rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[r8_zed_l0_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={}->{} B",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn run_i64_entry(jit: &JitModule, entry: FuncId, n: i64) -> i64 {
    let mut ctx = RtContext::default();
    let arg = OwnedWord::int(n);
    let res = jit.call_func_owned(entry, &mut ctx, &[&arg]);
    assert!(res.is_ok(), "JIT call failed: {res:?}");
    let val = res.ok().and_then(|v| v.as_int()).unwrap_or(0);
    assert_eq!(ctx.heap.live_objects(), 0);
    black_box(val)
}

#[test]
fn l0_span_line_index_scaling() -> BenchRes {
    let (jit, entry) = compile_l0_jit(
        "bench_l0_span.zed",
        SPAN_SRC,
        r#"
main(n: int) -> int = {
    local bs = loop {
        initial i = 0;
        initial out = [];
        while i < n;
        out' = out.push(if (i mod 16) == 15 { 10 } else { 97 + (i mod 26) });
        i' = i + 1;
    }.out;
    local idx = line_index_build(bs);
    local q_cnt = n div 16;
    loop {
        initial q = 0;
        initial acc = line_index_line_count(idx);
        while q < q_cnt;
        local off = ((q * 37) mod n) else #divByZero -> 0;
        acc' = acc + line_no_raw(line_index_line_at(idx, off));
        q' = q + 1;
    }.acc
};
"#,
    )?;
    let rep = check_scaling(
        "l0_span_line_index_512_to_4096",
        512,
        5,
        |n| n as i64,
        |&n| run_i64_entry(&jit, entry, n),
    )?;
    assert_linear_alloc(&rep)
}

#[test]
fn l0_ds_radix_and_uf_scaling() -> BenchRes {
    let (jit, entry) = compile_l0_jit(
        "bench_l0_ds.zed",
        DS_SRC,
        r#"
main(n: int) -> int = {
    local ks = loop {
        initial i = 0;
        initial out = [];
        while i < n;
        out' = out.push(((i * 97 + 13) mod 4096) else #divByZero -> 0);
        i' = i + 1;
    }.out;
    local sorted = radix_sort_nonneg(ks);
    local uf = loop {
        initial i = 0;
        initial cur = uf_new(n);
        while i + 1 < n;
        local step = uf_union(cur, i, i + 1);
        cur' = step[0];
        i' = i + 2;
    }.cur;
    (sorted[n - 1] else #outOfBounds -> 0) + uf_components(uf)
};
"#,
    )?;
    let rep = check_scaling(
        "l0_ds_radix_and_uf_256_to_2048",
        256,
        5,
        |n| n as i64,
        |&n| run_i64_entry(&jit, entry, n),
    )?;
    assert_linear_alloc(&rep)
}

#[test]
fn l0_ds_tarjan_scc_and_toposort_scaling() -> BenchRes {
    let (jit, entry) = compile_l0_jit(
        "bench_l0_graph.zed",
        DS_SRC,
        r#"
main(n: int) -> int = {
    local edges = loop {
        initial i = 0;
        initial ss = [];
        initial ds = [];
        while i + 1 < n;
        local next_v = if (i mod 8) == 7 { i - 7 } else { i + 1 };
        ss' = ss.push(i);
        ds' = ds.push(next_v);
        i' = i + 1;
    };
    local g = digraph_from_edges(n, edges.ss, edges.ds);
    local scc = tarjan_scc(g);
    local tlen = match topoSort(g) {
        #acyclic(o) -> o.len,
        #cyclic(r) -> r.len,
    };
    scc.comp_count + tlen
};
"#,
    )?;
    let rep = check_scaling(
        "l0_ds_tarjan_scc_and_toposort_96_to_768",
        96,
        5,
        |n| n as i64,
        |&n| run_i64_entry(&jit, entry, n),
    )?;
    assert_linear_alloc(&rep)
}

#[test]
fn l0_ds_bourdoncle_wto_disjoint_2cycles_scaling() -> BenchRes {
    let (jit, entry) = compile_l0_jit(
        "bench_l0_wto.zed",
        DS_SRC,
        r#"
main(n: int) -> int = {
    local edges = loop {
        initial i = 0;
        initial ss = [];
        initial ds = [];
        while i < n;
        local back = if (i mod 2) == 1 { i - 1 } else if i + 1 < n { i + 1 } else { i };
        local s1 = ss.push(i);
        local d1 = ds.push(back);
        local has_fwd = (i mod 2) == 1 && i + 1 < n;
        ss' = if has_fwd { s1.push(i) } else { s1 };
        ds' = if has_fwd { d1.push(i + 1) } else { d1 };
        i' = i + 1;
    };
    local g = digraph_from_edges(n, edges.ss, edges.ds);
    bourdoncle_wto(g, 0).len
};
"#,
    )?;
    let rep = check_scaling(
        "l0_ds_bourdoncle_wto_2cycles_64_to_512",
        64,
        5,
        |n| n as i64,
        |&n| run_i64_entry(&jit, entry, n),
    )?;
    assert_linear_alloc(&rep)
}

#[test]
fn l0_hash_blake3_and_dethash_scaling() -> BenchRes {
    let (jit, entry) = compile_l0_jit(
        "bench_l0_hash.zed",
        HASH_SRC,
        r#"
main(n: int) -> int = {
    local bs = loop {
        initial i = 0;
        initial out = [];
        while i < n;
        out' = out.push(i mod 251);
        i' = i + 1;
    }.out;
    local d = blake3_u8(bs);
    local dh = det_hash_u8(1, bs);
    (d.words[0] else #outOfBounds -> 0) + bitAnd(dh, 65535)
};
"#,
    )?;
    let rep = check_scaling(
        "l0_hash_blake3_and_dethash_256_to_2048",
        256,
        5,
        |n| n as i64,
        |&n| run_i64_entry(&jit, entry, n),
    )?;
    assert_linear_alloc(&rep)
}

#[test]
fn l0_diag_fix_plan_o_k_scaling() -> BenchRes {
    let (jit, entry) = compile_l0_jit(
        "bench_l0_diag.zed",
        DIAG_SRC,
        r#"
main(n: int) -> int = {
    local bag = loop {
        initial i = 0;
        initial cur = diag_bag_new();
        while i < n;
        local pos = (n - 1 - i) * 4;
        local sp = diag_span(0, pos, pos + 2);
        local doc = DiagDoc(
            code: "E_BENCH",
            severity: #error,
            title: "t",
            primary_span: sp,
            labels: [],
            notes: [],
            repairs: [Repair(title: "f", safety: #machineSafe, edits: [TextEdit(span: sp, replacement: "x")])],
        );
        cur' = diag_bag_push(cur, doc);
        i' = i + 1;
    }.cur;
    local fp = build_fix_plan(bag, #machineSafe);
    fp.entries.len + fp.skipped_overlapping
};
"#,
    )?;
    let rep = check_scaling(
        "l0_diag_fix_plan_64_to_512",
        64,
        5,
        |n| n as i64,
        |&n| run_i64_entry(&jit, entry, n),
    )?;
    assert_linear_alloc(&rep)
}

#[test]
fn l0_intern_symspell_insert_scaling() -> BenchRes {
    let (jit, entry) = compile_l0_jit(
        "bench_l0_intern.zed",
        INTERN_SRC,
        r#"
main(n: int) -> int = {
    local st = loop {
        initial i = 0;
        initial sp = spelling_new();
        while i < n;
        local b0 = 97 + ((i div 26) mod 26);
        local b1 = 97 + (i mod 26);
        local word = [105, 100, 95, b0, b1];
        sp' = spelling_insert(sp, sym_id(i), word);
        i' = i + 1;
    }.sp;
    spelling_len(st)
};
"#,
    )?;
    let rep = check_scaling(
        "l0_intern_symspell_insert_64_to_512",
        64,
        5,
        |n| n as i64,
        |&n| run_i64_entry(&jit, entry, n),
    )?;
    assert_linear_alloc(&rep)
}

#[test]
fn l0_num_gcd_total_order_o1_zero_alloc_scaling() -> BenchRes {
    let (jit, entry) = compile_l0_jit(
        "bench_l0_num.zed",
        NUM_SRC,
        r#"
local run_num_o1(k: int, n: int, acc: int) -> int =
    if k <= 0 {
        acc
    } else {
        local a = 240 + (n mod 17) + k;
        local b = 46 + (k mod 11);
        local q = floor_div(-a, b) else #divByZero -> 0;
        local g = gcd_canon(a, b);
        local ord = if is_lt(f64_total_cmp(-0.0, 0.0)) { 1 } else { 0 };
        run_num_o1(k - 1, n, acc + q + g + ord)
    };

main(n: int) -> int = run_num_o1(128, n, 0);
"#,
    )?;
    let rep = check_scaling(
        "l0_num_gcd_total_order_o1_zero_alloc",
        1_024,
        5,
        |n| n as i64,
        |&n| run_i64_entry(&jit, entry, n),
    )?;
    assert_constant_zero_alloc(&rep)
}

#[test]
fn l0_scaling_negative_controls_fail_as_required() -> BenchRes {
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_r8_zed_l0",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 15) as u64);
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
        "neg_ctrl_alloc_under_expect_zero_r8_zed_l0",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
