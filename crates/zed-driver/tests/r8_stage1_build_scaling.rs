//! Pinned hardware-PMU `1x -> 8x` scaling verification for the Stage-1
//! self-hosting bootstrap compiler.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --offline --profile bench-test --all-features -p zed-driver --test r8_stage1_build_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, compile_source};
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

fn compile_zed_jit_named(
    tag: &str,
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<FuncId>), Box<dyn Error>> {
    let mut unit = compile_source(tag, src, CompileConfig::default())?;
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
        "[r8_stage1_build_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

struct PreparedHeapWord {
    ctx: RtContext,
    word: OwnedWord,
    target_uid: i64,
}

impl Drop for PreparedHeapWord {
    fn drop(&mut self) {
        let owned = std::mem::replace(&mut self.word, OwnedWord::int(0));
        let _ = self.ctx.heap.release(owned);
        assert_eq!(self.ctx.heap.live_objects(), 0);
    }
}

const LINEAR_BENCH_BODY: &str = r#"
struct BenchInput {
    n: int,
    layers: [int],
    edges: [(int, int)],
    units: [S1UnitDigest],
    libzed_hex: Bytes,
    prog_bytes: Bytes,
}

local push_dec(buf0: [int], v: int) -> [int] =
    if v == 0 { buf0.push(48) }
    else {
        local d = loop {
            initial r = v;
            initial rev: [int] = [];
            while r > 0;
            rev' = rev.push(48 + (r mod 10));
            r' = r div 10;
        };
        local out = loop {
            initial i = d.rev.len - 1;
            initial b = buf0;
            while i >= 0;
            b' = b.push(d.rev[i] else #outOfBounds -> 48);
            i' = i - 1;
        };
        out.b
    };

local ints_to_bytes(xs: [int]) -> Bytes = {
    local sim = loop i {
        while i < xs.len;
        initial b = Bytes();
        b' = b ++ Bytes((xs[i] else #outOfBounds -> 0) mod 256);
    };
    sim.b
};

setup_linear_workload(n: int) -> BenchInput = {
    local h0 = s1_b3_raw_bytes_to_hex(Bytes(97, 98, 99));
    local g = loop i {
        while i < n;
        initial ls: [int] = [];
        initial es: [(int, int)] = [];
        initial us: [S1UnitDigest] = [];
        ls' = ls.push(if i < n div 2 { 0 } else { 1 });
        es' = if i > 0 { es.push((i, i - 1)) } else { es };
        us' = us.push(S1UnitDigest(unit_id: i, layer: if i < n div 2 { 0 } else { 1 }, loc: 100 + i, expected_hex: h0, actual_hex: h0));
    };
    local hdr = [109, 97, 105, 110, 40, 41, 45, 62, 105, 110, 116, 61, 123, 108, 111, 99, 97, 108, 32, 118, 48, 61, 49, 59];
    local body = loop k {
        while k < n - 1;
        initial buf = hdr;
        local b1 = push_dec(buf ++ [108, 111, 99, 97, 108, 32, 118], k + 1);
        local b2 = push_dec(b1 ++ [61, 118], k);
        buf' = b2 ++ [43, 49, 59];
    };
    local fin = push_dec(body.buf.push(118), n - 1) ++ [125, 59];
    BenchInput(n: n, layers: g.ls, edges: g.es, units: g.us, libzed_hex: h0, prog_bytes: ints_to_bytes(fin))
};

run_linear_stage1(inp: BenchInput) -> int = {
    local g_ok = match s1_validate_unit_graph(inp.n, inp.layers, inp.edges) {
        #s1GraphOk(topo) -> topo.len == inp.n,
        #s1GraphInvalid(_) -> false,
    };
    local m_ok = match s1_compute_source_manifest(inp.units, inp.libzed_hex) {
        #s1ManifestOk(h) -> h.len == 64,
        #s1ManifestTampered(_) -> false,
    };
    local fe = s1_frontend_compile(inp.prog_bytes);
    if !g_ok || !m_ok || !fe.ok { -1 }
    else {
        local z0 = s1_elab_to_zir(fe.fn_count, fe.fn_meta, fe.ast_flat, fe.main_fn_id);
        local z1 = s1_opt_zir(z0);
        local obls = s1_verify_zir_cert(z1);
        local cg = s1_codegen_clif_and_elf(z1, 0, 0);
        local ev = s1_eval_zir(z1);
        if obls > 0 && cg.ok && ev[0] && ev[1] == inp.n { ev[1] } else { -2 }
    }
};

main() -> int = 0;
"#;

const O1_BENCH_BODY: &str = r#"
setup_digest_tbl(n: int) -> Stage1DigestTable = s1_build_digest_table(n);

bench_o1_stage1(tbl: Stage1DigestTable, uid: int) -> int = {
    local d = s1_o1_lookup_unit_digest(tbl, uid);
    local p = s1_o1_release_probe(tbl.unit_count, 820000, 0, 0, true);
    if d > 0 && p == 0 { d } else { -1 }
};

main() -> int = 0;
"#;

fn bench_linear_pipeline(manifest_src: &str, frontend_src: &str, backend_src: &str) -> BenchRes {
    let lin_src = format!("{manifest_src}\n{frontend_src}\n{backend_src}\n{LINEAR_BENCH_BODY}");
    let (lin_jit, fids) = compile_zed_jit_named(
        "r8_stage1_linear_bench",
        &lin_src,
        &["setup_linear_workload", "run_linear_stage1"],
    )?;
    let (f_setup, f_run) = (fids[0], fids[1]);
    let make_lin = |n: usize| -> Result<PreparedHeapWord, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let n_arg = OwnedWord::int(n as i64);
        let word = lin_jit.call_func_owned(f_setup, &mut ctx, &[&n_arg])?;
        Ok(PreparedHeapWord {
            ctx,
            word,
            target_uid: n as i64,
        })
    };
    let mut small = make_lin(48)?;
    let mut large = make_lin(384)?;
    let rep = check_scaling(
        "r8_stage1_manifest_and_pipeline_linear",
        48,
        3,
        |n| n == 384,
        |&is_large| {
            let st = if is_large { &mut large } else { &mut small };
            let before = st.ctx.heap.live_objects();
            let val = match lin_jit.call_func_owned(f_run, &mut st.ctx, &[&st.word]) {
                Ok(out) => out.as_int().unwrap_or(-1),
                Err(_) => -1,
            };
            assert_eq!(val, st.target_uid);
            assert_eq!(st.ctx.heap.live_objects(), before);
            val
        },
    )?;
    drop(small);
    drop(large);
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )
}

fn bench_o1_digest_lookup(manifest_src: &str, facade_src: &str) -> BenchRes {
    let o1_src = format!("{manifest_src}\n{facade_src}\n{O1_BENCH_BODY}");
    let (o1_jit, fids) = compile_zed_jit_named(
        "r8_stage1_o1_bench",
        &o1_src,
        &["setup_digest_tbl", "bench_o1_stage1"],
    )?;
    let (f_setup, f_run) = (fids[0], fids[1]);
    let make_o1 = |n: usize| -> Result<PreparedHeapWord, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let n_arg = OwnedWord::int(n as i64);
        let word = o1_jit.call_func_owned(f_setup, &mut ctx, &[&n_arg])?;
        Ok(PreparedHeapWord {
            ctx,
            word,
            target_uid: (n as i64) - 1,
        })
    };
    let mut small = make_o1(256)?;
    let mut large = make_o1(2048)?;
    let rep = check_scaling(
        "r8_stage1_digest_table_lookup_o1_zero_alloc",
        256,
        3,
        |n| n == 2048,
        |&is_large| {
            let st = if is_large { &mut large } else { &mut small };
            let uid = OwnedWord::int(st.target_uid);
            let val = match o1_jit.call_func_owned(f_run, &mut st.ctx, &[&st.word, &uid]) {
                Ok(out) => out.as_int().unwrap_or(-1),
                Err(_) => -1,
            };
            assert!(val > 0);
            val
        },
    )?;
    drop(small);
    drop(large);
    assert_report(
        &rep,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
        1.0,
    )
}

fn run_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_stage1_neg_quadratic",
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
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!(
                "[r8_stage1_build_scaling] quadratic negative control rejected at {ratio:.2}x"
            );
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }
    let alloc_rep = check_scaling(
        "r8_stage1_neg_alloc_zero",
        32,
        2,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            v.iter().sum::<u64>()
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {
            eprintln!("[r8_stage1_build_scaling] ExpectZero negative control rejected cleanly");
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    let lin_rep = check_scaling(
        "r8_stage1_neg_sublinear",
        256,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            xs.iter()
                .fold(0u64, |a, &x| a.wrapping_add(x.wrapping_mul(3)))
        },
    )?;
    match lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }) {
        Err(BenchError::SublinearLimitExceeded { work_ratio, .. }) => {
            eprintln!(
                "[r8_stage1_build_scaling] Sublinear negative control rejected at {work_ratio:.2}x"
            );
        }
        other => return Err(format!("expected SublinearLimitExceeded, got {other:?}").into()),
    }
    Ok(())
}

#[test]
fn r8_stage1_hardware_pmu_scaling_and_negative_controls() -> BenchRes {
    let manifest_src = read_rel("zed/bootstrap/stage1/manifest.zed")?;
    let frontend_src = read_rel("zed/bootstrap/stage1/frontend.zed")?;
    let backend_src = read_rel("zed/bootstrap/stage1/backend.zed")?;
    let facade_src = read_rel("zed/bootstrap/stage1.zed")?;
    bench_linear_pipeline(&manifest_src, &frontend_src, &backend_src)?;
    bench_o1_digest_lookup(&manifest_src, &facade_src)?;
    run_negative_controls()
}
