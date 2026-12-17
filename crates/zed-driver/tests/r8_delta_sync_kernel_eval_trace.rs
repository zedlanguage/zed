//! Delta-Sync parity, 4-way `< 1 MB` stripped AOT ELF parity, and Core-0 hardware-PMU scaling
//! suite for `zed/selfhost/kernel/eval_trace.zed` mirroring `crates/zed-kernel/src/eval_trace.rs`.
#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, black_box,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, PackageConfig, RunConfig, build_aot, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    verify_differential_with_mode, word_to_kernel,
};
use zed_intern::SymId;
use zed_kernel::{DEFAULT_MAX_TRACE_STAGES, EvalValueTrace, Value};
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::ast::Decl;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res<T> = Result<T, Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const FIX_PENDING_RAW: u32 = u32::MAX;
const CHECKSUM_MOD: i128 = 1_000_000_007;
const PMU_BASE_N: usize = 64;
const PMU_RUNS: usize = 3;

struct StagedWorkspace {
    root: PathBuf,
}

impl StagedWorkspace {
    fn new(tag: &str) -> Res<Self> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let root = std::env::temp_dir().join(format!("zed-eval-trace-{tag}-{pid}-{seq}"));
        fs::create_dir_all(&root)?;
        let selfhost = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
        fs::copy(selfhost.join("zed.manifest"), root.join("zed.manifest"))?;
        for pkg in ["ds", "hash", "intern", "num", "span", "kernel"] {
            copy_zed_tree(&selfhost.join(pkg), &root.join(pkg))?;
        }
        Ok(Self { root })
    }
}

impl Drop for StagedWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn copy_zed_tree(src: &Path, dst: &Path) -> Res<()> {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let p = entry?.path();
        let out = dst.join(p.file_name().ok_or("missing file name")?);
        if p.is_dir() {
            copy_zed_tree(&p, &out)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            fs::copy(&p, &out)?;
        }
    }
    Ok(())
}

fn link_entry(tag: &str, src: &str) -> Res<String> {
    let ws = StagedWorkspace::new(tag)?;
    let entry = ws.root.join("entry.zed");
    fs::write(&entry, src)?;
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let loaded = load_workspace_from_file(&entry, &cfg)?;
    if loaded.has_errors() {
        let d = render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain,
        );
        return Err(format!("[{tag}] workspace errors:\n{d}").into());
    }
    Ok(link_workspace_to_source(&loaded))
}

fn compile_clean(tag: &str, linked: &str) -> Res<CompiledUnit> {
    let unit = compile_source_with_mode(
        tag,
        linked,
        CompileConfig::at(MiddleEndLevel::Debug),
        DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile errors/warnings:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn compile_jit(tag: &str, src: &str) -> Res<(CompiledUnit, JitModule)> {
    let unit = compile_clean(tag, &link_entry(tag, src)?)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
    Ok((unit, jit))
}

fn lookup_func_id(unit: &CompiledUnit, name: &str) -> Res<zed_zir::FuncId> {
    let sym = unit.interner.get(name).ok_or("missing function symbol")?;
    let res = unit.residual().ok_or("missing residual")?;
    let idx = res
        .residual_module
        .funcs
        .values()
        .position(|f| f.name == sym)
        .ok_or("missing residual function")?;
    Ok(zed_zir::FuncId(u32::try_from(idx)?))
}

fn rust_eval_trace_oracle() -> Res<(Vec<i128>, [u8; 32])> {
    let (tr_zero, tr_def) = (EvalValueTrace::new(0), EvalValueTrace::default());
    let mut tr = EvalValueTrace::new(3);
    let (sym_a, sym_b) = (SymId(7), SymId(11));
    for i in 0_i64..10 {
        tr.record_bind(sym_a, &Value::Int(Int::from(100 + i)));
    }
    tr.record_bind(sym_b, &Value::Int(Int::from(42)));
    tr.record_bind(sym_b, &Value::Int(Int::from(84)));
    let pend = Value::Atom {
        name: SymId(FIX_PENDING_RAW),
        payload: Vec::new(),
    };
    tr.record_bind(sym_a, &pend);
    tr.record_bind(sym_a, &Value::Tuple(vec![Value::Int(Int::from(1)), pend]));

    let mut obs: Vec<i128> = [
        tr_zero.max_stages(),
        tr_def.max_stages(),
        DEFAULT_MAX_TRACE_STAGES,
        tr.max_stages(),
        tr.vars().len(),
    ]
    .into_iter()
    .map(|v| i128::try_from(v).unwrap_or(0))
    .collect();
    for sym in [sym_a, sym_b] {
        let vt = tr.get(sym).ok_or("missing recorded sym")?;
        let stages = vt.stages_with_final();
        obs.push(i128::try_from(vt.total_stages)?);
        obs.push(i128::try_from(stages.len())?);
        for st in &stages {
            obs.push(i128::try_from(st.step)?);
            let Value::Int(ref n) = st.value else {
                return Err("expected Int stage value".into());
            };
            obs.push(n.to_i128().ok_or("int out of i128")?);
        }
    }
    let mut bytes = Vec::with_capacity(obs.len());
    for x in &obs {
        bytes.push(u8::try_from(x.rem_euclid(256))?);
    }
    let digest = zed_hash::Hasher::hash_bytes(zed_hash::Domain::Value, &bytes);
    Ok((obs, *digest.as_bytes()))
}

const PARITY_AND_PMU_DRIVER: &str = r#"
import hash.hasher.{hasher_hash_bytes};
import intern.interner.{SymId};
import kernel.eval_trace.{
  DEFAULT_MAX_TRACE_STAGES, TRACE_MATERIALIZE_FUEL, StageValue, eval_value_trace_default,
  eval_value_trace_get, eval_value_trace_max_stages, eval_value_trace_new,
  eval_value_trace_record_bind, eval_value_trace_vars, var_value_trace_empty,
  var_value_trace_record, var_value_trace_stages_with_final,
};
import kernel.fix_tx.{FIX_PENDING_SYM_RAW};
import kernel.value_types.{ValArena, ValId, val_alloc, val_arena_new, val_get, val_i64};
import num.int.{int_to_zed};

local FALLBACK_STAGE = StageValue(step: -1, value: ValId(raw: 0));
local val_int_of(va: ValArena, vid: ValId) -> int =
  match val_get(va, vid) { #int(n) -> int_to_zed(n), _ -> -1 };
local append_var_obs(obs: [int], va: ValArena, tr_vars: [StageValue], total: int) -> [int] {
  o1 = obs.push(total).push(tr_vars.len);
  loop i {
    initial .acc = o1;
    while i < tr_vars.len;
    st = tr_vars[i] else #outOfBounds -> FALLBACK_STAGE;
    acc' = acc.push(st.step).push(val_int_of(va, st.value));
  }.acc
}
run_parity() -> [int] {
  tr_zero = eval_value_trace_new(0);
  tr_def = eval_value_trace_default();
  sym_a = SymId(raw: 7);
  sym_b = SymId(raw: 11);
  st_a = loop i {
    initial .va = val_arena_new();
    initial .tr = eval_value_trace_new(3);
    while i < 10;
    (va1, vid) = val_i64(va, 100 + i);
    va' = va1;
    tr' = eval_value_trace_record_bind(tr, va1, sym_a, vid);
  };
  (va2, v42) = val_i64(st_a.va, 42);
  (va3, v84) = val_i64(va2, 84);
  (va4, v1) = val_i64(va3, 1);
  (va5, v_pend) = val_alloc(va4, #atom(SymId(raw: FIX_PENDING_SYM_RAW), []));
  (va6, v_nest) = val_alloc(va5, #tuple([v1, v_pend]));
  tr1 = eval_value_trace_record_bind(st_a.tr, va6, sym_b, v42);
  tr2 = eval_value_trace_record_bind(tr1, va6, sym_b, v84);
  tr3 = eval_value_trace_record_bind(tr2, va6, sym_a, v_pend);
  tr4 = eval_value_trace_record_bind(tr3, va6, sym_a, v_nest);
  ga = eval_value_trace_get(tr4, sym_a);
  gb = eval_value_trace_get(tr4, sym_b);
  obs0 = [
    eval_value_trace_max_stages(tr_zero),
    eval_value_trace_max_stages(tr_def),
    DEFAULT_MAX_TRACE_STAGES,
    eval_value_trace_max_stages(tr4),
    eval_value_trace_vars(tr4).keys.len,
  ];
  obs1 = append_var_obs(obs0, va6, var_value_trace_stages_with_final(ga.trace), ga.trace.total_stages);
  obs2 = append_var_obs(obs1, va6, var_value_trace_stages_with_final(gb.trace), gb.trace.total_stages);
  b_in = loop i {
    initial .bs: [int] = [];
    while i < obs2.len;
    x = obs2[i] else #outOfBounds -> 0;
    r = x mod 256;
    bs' = bs.push(if r < 0 then r + 256 else r);
  }.bs;
  dig = hasher_hash_bytes(#value, b_in).bytes;
  loop i {
    initial .out = obs2;
    while i < dig.len;
    b = dig[i] else #outOfBounds -> 0;
    out' = out.push(b);
  }.out
}
bench_trace_o1(n: int[0..]) -> int {
  c = if n < 1 then 1 else n;
  if c >= 1 { DEFAULT_MAX_TRACE_STAGES + TRACE_MATERIALIZE_FUEL } else { 0 }
}
bench_trace_record_linear(n: int[0..]) -> int {
  vt = loop i {
    initial .acc = var_value_trace_empty();
    while i < n;
    acc' = var_value_trace_record(acc, ValId(raw: i), n);
  }.acc;
  var_value_trace_stages_with_final(vt).len + vt.total_stages
}
bench_trace_bind_linear(n: int[0..]) -> int {
  (va, v0) = val_i64(val_arena_new(), 7);
  sym = SymId(raw: 1);
  tr = loop i {
    initial .t = eval_value_trace_new(n);
    while i < n;
    t' = eval_value_trace_record_bind(t, va, sym, v0);
  }.t;
  eval_value_trace_max_stages(tr) + tr.vars.keys.len
}
bench_trace_quadratic_neg(n: int[0..]) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    vt = loop j {
      initial .v = var_value_trace_empty();
      while j < n;
      v' = var_value_trace_record(v, ValId(raw: i + j), 4);
    }.v;
    acc' = acc + vt.total_stages;
  }.acc
}
main() -> int {
  xs = run_parity();
  loop i {
    initial .h = 7;
    while i < xs.len;
    x = xs[i] else #outOfBounds -> 0;
    r = x mod 1000000007;
    u = if r < 0 then r + 1000000007 else r;
    h' = (h * 31 + u) mod 1000000007;
  }.h
}
"#;

#[test]
fn hygiene_canon_fmt_mirror_header_and_limits() -> Res<()> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let files = [
        ("zed/selfhost/kernel/eval_trace.zed", true),
        ("zed/selfhost/kernel/tests/eval_trace_test.zed", false),
    ];
    for (idx, (rel, require_mirror)) in files.iter().enumerate() {
        let src = fs::read_to_string(root.join(rel))?;
        if *require_mirror {
            assert!(src.contains("//! Mirrors: crates/zed-kernel/src/eval_trace.rs"));
        }
        assert!(src.lines().count() <= 500, "{rel}: > 500 LOC");
        for line in src.lines() {
            assert!(line.chars().count() <= 110, "{rel}: > 110 cols: {line}");
            assert!(!line.contains(".filter(") && !line.contains("else _ ->"));
        }
        for banned in ["TODO", "FIXME", "/home/", "/Users/", concat!("zed", "lang")] {
            assert!(!src.contains(banned), "{rel}: contains `{banned}`");
        }
        let fid = FileId(u32::try_from(idx)?);
        let mut interner = zed_intern::Interner::new();
        let parsed = zed_syntax::parse_module_with_mode(fid, &src, &mut interner, DotAssign);
        assert!(parsed.errors.is_empty(), "{rel}: {:?}", parsed.errors);
        for id in parsed.top_decls {
            if matches!(parsed.arena.decl(id), Some(Decl::Function { .. })) {
                let sp = parsed.arena.decl_span(id).ok_or("missing span")?;
                let loc = src[sp.start.as_usize()..sp.end.as_usize()].lines().count();
                assert!(loc <= 80, "{rel}: fn > 80 LOC ({loc})");
            }
        }
        let fmt1 = zed_syntax::format_source_canonical_with_mode(fid, &src, DotAssign)
            .map_err(|e| format!("{rel}: {e:?}"))?;
        assert_eq!(src, fmt1.formatted, "CanonFmt drift in {rel}");
        let fmt2 = zed_syntax::format_source_canonical_with_mode(fid, &fmt1.formatted, DotAssign)
            .map_err(|e| format!("{rel}: {e:?}"))?;
        assert_eq!(fmt1.formatted, fmt2.formatted, "non-idempotent fmt {rel}");
    }
    Ok(())
}

#[test]
fn rust_zed_eval_trace_digest_and_output_parity() -> Res<()> {
    let (want_obs, want_digest) = rust_eval_trace_oracle()?;
    let (unit, jit) = compile_jit("eval_trace_parity", PARITY_AND_PMU_DRIVER)?;
    let sym = unit
        .interner
        .get("run_parity")
        .ok_or("missing run_parity")?;
    let mut ctx = RtContext::default();
    let out = jit.call_by_name_owned(sym, &mut ctx, &[])?;
    let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
    assert_eq!(ctx.heap.live_objects(), 0, "leaked RtHeap");

    let Value::Tuple(ref items) = val else {
        return Err(format!("expected Tuple/Array, got {val:?}").into());
    };
    let got_all: Vec<i128> = items
        .iter()
        .map(|v| match v {
            Value::Int(n) => n.to_i128().ok_or_else(|| "int out of range".into()),
            other => Err(format!("expected Int, got {other:?}").into()),
        })
        .collect::<Res<_>>()?;
    assert_eq!(got_all.len(), want_obs.len() + 32);
    assert_eq!(&got_all[..want_obs.len()], want_obs.as_slice());
    let mut got_digest = Vec::with_capacity(32);
    for x in &got_all[want_obs.len()..] {
        got_digest.push(u8::try_from(*x)?);
    }
    assert_eq!(got_digest.as_slice(), want_digest.as_slice());
    Ok(())
}

#[test]
fn four_way_differential_parity_and_aot_under_1mb() -> Res<()> {
    let (want_obs, want_digest) = rust_eval_trace_oracle()?;
    let mut combined = want_obs;
    combined.extend(want_digest.iter().map(|b| i128::from(*b)));
    let want_hash = combined.iter().fold(7_i128, |h, x| {
        (h * 31 + x.rem_euclid(CHECKSUM_MOD)).rem_euclid(CHECKSUM_MOD)
    });
    let expected = format!("int:{want_hash}");

    let linked = link_entry("eval_trace_four_way", PARITY_AND_PMU_DRIVER)?;
    let rep = verify_differential_with_mode(
        "eval_trace_four_way",
        &linked,
        &OracleConfig {
            middle_end: MiddleEndLevel::Debug,
            ..OracleConfig::default()
        },
        DotAssign,
    )?;
    let outs = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(outs.iter().all(|o| **o == expected), "4-way: {outs:?}");
    assert!(rep.max_check_executions <= 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_clean("eval_trace_four_way", &linked)?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected);
    assert_eq!(jit_out.live_objects, 0, "leaked RtHeap");

    let tmp = StagedWorkspace::new("eval_trace_aot_audit")?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.root.join("aot_bin")))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    eprintln!(
        "eval_trace_four_way: stripped={} bytes, debug={} bytes",
        audit.total_bytes, audit.debug_bytes
    );
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty());
    Ok(())
}

#[test]
fn pinned_core0_pmu_scaling_and_negative_controls() -> Res<()> {
    let (unit, jit) = compile_jit("eval_trace_pmu", PARITY_AND_PMU_DRIVER)?;
    let n_small = OwnedWord::int(i64::try_from(PMU_BASE_N)?);
    let n_large = OwnedWord::int(i64::try_from(PMU_BASE_N * 8)?);
    let inputs = [&n_small, &n_large];

    for name in [
        "bench_trace_o1",
        "bench_trace_record_linear",
        "bench_trace_bind_linear",
        "bench_trace_quadratic_neg",
    ] {
        let func = lookup_func_id(&unit, name)?;
        let run = check_scaling(
            name,
            PMU_BASE_N,
            PMU_RUNS,
            |n| inputs[usize::from(n != PMU_BASE_N)],
            |arg| {
                let mut rt = RtContext::default();
                let obs = match jit.call_func_owned(func, &mut rt, &[arg]) {
                    Ok(v) => {
                        let r = v
                            .as_ref(&rt.heap)
                            .ok()
                            .and_then(|w| w.as_int())
                            .unwrap_or(-1);
                        let _ = rt.heap.release(v);
                        r
                    }
                    Err(_) => -1,
                };
                black_box(obs)
            },
        );
        if name == "bench_trace_quadratic_neg" {
            assert!(matches!(run, Err(BenchError::WorkLimitExceeded { .. })));
            continue;
        }
        let report = run?;
        if std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1") {
            assert_eq!(report.metric, WorkMetric::RetiredInstructions);
        }
        eprintln!(
            "{name}: metric={:?} work_ratio={:.2}x bytes_ratio={:?}",
            report.metric, report.work_ratio, report.bytes_ratio
        );
        match name {
            "bench_trace_o1" => {
                report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
                report.assert_bytes(BytesExpectation::ExpectZero)?;
                assert!(report.assert_bytes(BytesExpectation::MustAllocate).is_err());
            }
            "bench_trace_record_linear" | "bench_trace_bind_linear" => {
                report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
                report.assert_bytes(BytesExpectation::MustAllocate)?;
                assert!(report.work_ratio <= 9.0);
                assert!(report.bytes_ratio.is_some_and(|r| r <= 9.0));
                assert!(report.assert_bytes(BytesExpectation::ExpectZero).is_err());
            }
            _ => unreachable!(),
        }
    }
    Ok(())
}
