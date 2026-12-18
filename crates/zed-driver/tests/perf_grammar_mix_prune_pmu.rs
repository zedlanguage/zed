//! End-to-end 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler
//! symbols, `debug_bytes == 0`, `live_objects() == 0` under `ZED_RT_ASSERT_UNIQUE=1`),
//! stripped ELF shrinkage, and Core-0 Hardware-PMU `1x -> 8x` scaling proof for
//! direct `S0` `struct ... grammar` dead-field projection pruning, `spec_dedup`
//! aggregate projection folding, and `tree_shake` dead-constant compaction.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule,
    LinkConfig, OptLevel, emit_module_object, link_executable,
};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    compile_source, emit_aot_object, inspect_elf64, link_aot_object, verify_differential,
};
use zed_intern::Interner;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::Span;
use zed_stage::StageLimits;
use zed_stage::grammar_mix::{
    GrammarFieldProjection, GrammarMixError, stage_user_grammar_source,
    stage_user_grammar_source_projected,
};
use zed_stage::tree_shake::{TreeShakeRoots, prune_unreachable_consts, shake_grammar_module};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncDef, FuncId, IdSpan, Node, NodeId, NodeKind, Region,
    RegionId, RegionKind, ValueDef, ValueOrigin, ZirModule, ZirType, plan_module_rc,
    validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const PREFERRED_RATIO: f64 = 9.0;
const HARD_RATIO: f64 = 10.5;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TmpDir(PathBuf);
impl TmpDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("zed-gprune-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&path)?;
        Ok(Self(path))
    }
}
impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const WIRE_GRAMMAR_SRC: &str = r#"
    struct UnusedA grammar { bytes(0xAA, 0xBB) a0: u32 with endian(#big) a1: u32 with endian(#little) }
    struct UnusedB grammar { bytes(0x11, 0x22) b0: u16 with endian(#big) b1: u32 with endian(#big) }
    struct UnusedC grammar { bytes(0x55, 0x66) g0: u64 with endian(#big) g1: u32 with endian(#little) }
    struct TelemetryFrame grammar {
        bytes(0x5A, 0x45) ver: u8 flags: u8 seq: u32 with endian(#big)
        temp_c: i16 with endian(#little) voltage_mv: u16 with endian(#big) crc: u32 with endian(#big)
    }
"#;

// magic=[0x5A,0x45], ver=3, flags=7, seq=0x00010203, temp_c=-125 LE, voltage=3300 BE, crc=DEADBEEF
const SAMPLE_FRAME: [u8; 16] = [
    0x5A, 0x45, 0x03, 0x07, 0x00, 0x01, 0x02, 0x03, 0x83, 0xFF, 0x0C, 0xE4, 0xDE, 0xAD, 0xBE, 0xEF,
];
const BAD_MAGIC_FRAME: [u8; 16] = [
    0x00, 0x45, 0x03, 0x07, 0x00, 0x01, 0x02, 0x03, 0x83, 0xFF, 0x0C, 0xE4, 0xDE, 0xAD, 0xBE, 0xEF,
];

const SRC_DEDUP_PRUNE_PARITY: &str = r#"
struct FrameRec { tag: int, temp: int, a: int, b: int }
unused_cold_a(n: int) -> int = n * 3 + 7;
unused_cold_b(n: int) -> int = n * 5 + 11;
project_frame(tag: int, temp: int, dead_a: int, dead_b: int) -> int {
  rec = FrameRec(tag: tag, temp: temp, a: dead_a, b: dead_b);
  rec.temp + rec.tag
}
main() -> int = project_frame(10, -125, 111, 222) + project_frame(10, 400, 333, 444);
"#;

fn find_func(m: &ZirModule, interner: &Interner, name: &str) -> Result<FuncId, Box<dyn Error>> {
    m.funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some(name))
        .map(|(fid, _)| fid)
        .ok_or_else(|| format!("missing function `{name}`").into())
}

fn build_atoms(interner: &Interner) -> AtomTable {
    let mut cloned = interner.clone();
    AtomTable::from_interner(&mut cloned)
}

fn wrap_with_main_call(
    base: &ZirModule,
    interner: &mut Interner,
    callee: FuncId,
    payload: &[u8],
) -> Result<ZirModule, Box<dyn Error>> {
    let mut m = base.clone();
    let sp = Span::synthetic();
    let rid = RegionId(m.regions.len() as u32);
    let cid = m.consts.try_push(ConstVal::Bytes(payload.to_vec()))?;
    let n_const = NodeId(m.nodes.len() as u32);
    let mk_val = |node| ValueDef {
        region: rid,
        name: None,
        origin: ValueOrigin::NodeOutput { node, index: 0 },
    };
    let v_arg = m.values.try_push(mk_val(n_const))?;
    m.edge_facts.push(EdgeFact::typed(ZirType::Bytes));
    let n_apply = NodeId((m.nodes.len() + 1) as u32);
    let v_out = m.values.try_push(mk_val(n_apply))?;
    m.edge_facts.push(EdgeFact::unknown());
    let s0 = m.value_pool.len() as u32;
    m.value_pool.extend_from_slice(&[v_arg, v_arg, v_out]);
    let _ = m.nodes.try_push(Node {
        region: rid,
        kind: NodeKind::Const(cid),
        inputs: IdSpan { start: 0, len: 0 },
        outputs: IdSpan { start: s0, len: 1 },
    })?;
    m.node_spans.push(sp);
    let _ = m.nodes.try_push(Node {
        region: rid,
        kind: NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        },
        inputs: IdSpan {
            start: s0 + 1,
            len: 1,
        },
        outputs: IdSpan {
            start: s0 + 2,
            len: 1,
        },
    })?;
    m.node_spans.push(sp);
    let _ = m.regions.try_push(Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes: vec![n_const, n_apply],
        results: vec![v_out],
    })?;
    let main_fid = m.funcs.try_push(FuncDef {
        name: interner.intern("main"),
        body: rid,
        exported: true,
        span: sp,
    })?;
    m.entry = Some(main_fid);
    validate_module(&m)?;
    Ok(m)
}

fn check_stripped_elf(tag: &str, elf_bytes: &[u8]) -> TestRes {
    assert!(
        (elf_bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        elf_bytes.len()
    );
    let elf = inspect_elf64(elf_bytes)?;
    assert_eq!(
        elf.debug_bytes, 0,
        "[{tag}] stripped ELF leaked debug bytes"
    );
    assert!(extract_elf_rpaths(elf_bytes)?.is_empty());
    for sym in &elf.defined {
        for denied in COMPILER_SYMBOL_DENYLIST {
            assert!(!sym.name.contains(denied), "[{tag}] leaked `{}`", sym.name);
        }
    }
    Ok(())
}

fn emit_and_run_elf(
    tag: &str,
    module: &ZirModule,
    interner: &Interner,
    out_dir: &Path,
) -> Result<(usize, String), Box<dyn Error>> {
    let rc_plan = plan_module_rc(module)?;
    let exe_path = out_dir.join(format!("{tag}_elf"));
    let obj = emit_module_object(
        module,
        &rc_plan,
        None,
        None,
        &AotConfig {
            opt_level: OptLevel::Speed,
            atoms: build_atoms(interner),
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&exe_path)?;
    check_stripped_elf(tag, &elf_bytes)?;
    let out = Command::new(&exe_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(out.status.success(), "[{tag}] AOT ELF failed: {out:?}");
    Ok((
        elf_bytes.len(),
        String::from_utf8(out.stdout)?.trim().to_owned(),
    ))
}

#[test]
fn part_a_grammar_projection_zero_heap_pmu_and_speedup() -> TestRes {
    let full = stage_user_grammar_source(WIRE_GRAMMAR_SRC, StageLimits::default())?;
    let proj = stage_user_grammar_source_projected(
        WIRE_GRAMMAR_SRC,
        &GrammarFieldProjection::new("TelemetryFrame", ["temp_c"]),
        StageLimits::default(),
    )?;
    assert_eq!(proj.retained_fields, vec!["temp_c"]);
    assert_eq!(proj.pruned_fields.len(), 5);
    assert_eq!(proj.total_fixed_bytes, Some(16));
    assert_eq!(proj.funcs_after, 1);
    assert!(proj.funcs_after < proj.funcs_before && proj.nodes_after < proj.nodes_before);

    let compile_jit = |m: &ZirModule, int: &Interner| -> Result<JitModule, Box<dyn Error>> {
        let rc = plan_module_rc(m)?;
        let cfg = JitConfig {
            atoms: build_atoms(int),
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        };
        Ok(JitModule::compile(m, &rc, cfg)?)
    };
    let jit_full = compile_jit(&full.parser_zir, &full.zir_interner)?;
    let jit_proj = compile_jit(&proj.parser_zir, &proj.zir_interner)?;
    let f_full = find_func(
        &full.parser_zir,
        &full.zir_interner,
        "TelemetryFrame__parse_bytes",
    )?;
    let f_proj = find_func(
        &proj.parser_zir,
        &proj.zir_interner,
        "TelemetryFrame__project_bytes",
    )?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let good_buf = ctx.heap.alloc_bytes_owned(&SAMPLE_FRAME)?;
    let bad_buf = ctx.heap.alloc_bytes_owned(&BAD_MAGIC_FRAME)?;
    let trunc_buf = ctx.heap.alloc_bytes_owned(&SAMPLE_FRAME[..10])?;

    for (buf, exp) in [
        (&good_buf, Some(-125)),
        (&bad_buf, None),
        (&trunc_buf, None),
    ] {
        let v = jit_proj.call_func_owned(f_proj, &mut ctx, &[buf])?;
        assert_eq!(v.as_int(), exp);
        ctx.heap.release(v)?;
    }

    let small = 512usize;
    let rep_proj = check_scaling(
        "grammar_project_1field_0heap_1x_to_8x",
        small,
        3,
        |n| n,
        |&n| {
            let mut acc = 0i64;
            for _ in 0..n {
                if let Ok(w) = jit_proj.call_func_owned(f_proj, &mut ctx, &[&good_buf]) {
                    acc = acc.wrapping_add(w.as_int().unwrap_or(0));
                }
            }
            black_box(acc)
        },
    )?;
    let rep_full = check_scaling(
        "grammar_full_6field_alloc_1x_to_8x",
        small,
        3,
        |n| n,
        |&n| {
            let mut cnt = 0usize;
            for _ in 0..n {
                if let Ok(w) = jit_full.call_func_owned(f_full, &mut ctx, &[&good_buf]) {
                    let _ = ctx.heap.release(w);
                    cnt += 1;
                }
            }
            black_box(cnt)
        },
    )?;
    for b in [good_buf, bad_buf, trunc_buf] {
        ctx.heap.release(b)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    let speedup = rep_full.work_large as f64 / rep_proj.work_large.max(1) as f64;
    eprintln!(
        "[perf-grammar-prune] {:?} proj={:.2}x ({}->{}, {}->{}B) full=({}->{}, {}->{}B) sp={:.2}x",
        rep_proj.metric,
        rep_proj.work_ratio,
        rep_proj.work_small,
        rep_proj.work_large,
        rep_proj.bytes_small,
        rep_proj.bytes_large,
        rep_full.work_small,
        rep_full.work_large,
        rep_full.bytes_small,
        rep_full.bytes_large,
        speedup
    );
    rep_proj.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(rep_proj.work_ratio <= PREFERRED_RATIO);
    assert!(rep_proj.work_ratio < HARD_RATIO);
    rep_proj.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_full.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        speedup >= 1.5,
        "expected >= 1.5x speedup, got {speedup:.2}x"
    );
    Ok(())
}

#[test]
fn part_b_tiny_stripped_elf_shrinkage_and_four_way_parity() -> TestRes {
    let tmp = TmpDir::new("elf_shrink")?;
    let mut full = stage_user_grammar_source(WIRE_GRAMMAR_SRC, StageLimits::default())?;
    let mut proj = stage_user_grammar_source_projected(
        WIRE_GRAMMAR_SRC,
        &GrammarFieldProjection::new("TelemetryFrame", ["temp_c"]),
        StageLimits::default(),
    )?;
    let f_full = find_func(
        &full.parser_zir,
        &full.zir_interner,
        "TelemetryFrame__parse_bytes",
    )?;
    let f_proj = find_func(
        &proj.parser_zir,
        &proj.zir_interner,
        "TelemetryFrame__project_bytes",
    )?;
    let full_m = wrap_with_main_call(
        &full.parser_zir,
        &mut full.zir_interner,
        f_full,
        &SAMPLE_FRAME,
    )?;
    let proj_m = wrap_with_main_call(
        &proj.parser_zir,
        &mut proj.zir_interner,
        f_proj,
        &SAMPLE_FRAME,
    )?;
    let (full_sz, _) = emit_and_run_elf("full_gram", &full_m, &full.zir_interner, &tmp.0)?;
    let (proj_sz, proj_out) = emit_and_run_elf("proj_gram", &proj_m, &proj.zir_interner, &tmp.0)?;
    eprintln!(
        "[perf-grammar-prune] ELF: full={full_sz}B -> proj={proj_sz}B (-{}B) out={proj_out}",
        full_sz.saturating_sub(proj_sz)
    );
    assert!(
        proj_sz < full_sz,
        "expected proj ({proj_sz} B) < full ({full_sz} B)"
    );
    assert_eq!(proj_out, "int:-125");

    let rep = verify_differential(
        "dedup_prune",
        SRC_DEDUP_PRUNE_PARITY,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.max_check_executions, 1);
    for canon in [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ] {
        assert_eq!(canon, "int:295");
    }
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source(
        "dedup_prune.zed",
        SRC_DEDUP_PRUNE_PARITY,
        CompileConfig {
            middle_end: MiddleEndLevel::Release,
            ..CompileConfig::default()
        },
    )?;
    assert!(!unit.has_errors(), "diagnostics: {:?}", unit.diagnostics);
    let exe_path = tmp.0.join("dedup_prune_bin");
    let build_cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe_path)
    };
    let obj = emit_aot_object(&unit, &build_cfg)?;
    let linked = link_aot_object(&obj, &build_cfg)?;
    check_stripped_elf("dedup_prune", &fs::read(&linked.binary.path)?)?;
    Ok(())
}

#[test]
fn part_c_fail_closed_negative_controls() -> TestRes {
    let err_quad = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        err_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let rep_alloc = check_scaling(
        "neg_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_zero = check_scaling(
        "neg_zero",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                acc = acc.wrapping_add(i);
            }
            black_box(acc)
        },
    )?;
    assert!(
        rep_zero
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "0 B heap must fail MustAllocate"
    );

    let err_rule = stage_user_grammar_source_projected(
        WIRE_GRAMMAR_SRC,
        &GrammarFieldProjection::new("NoSuchRule", ["x"]),
        StageLimits::default(),
    );
    assert!(matches!(err_rule, Err(GrammarMixError::Exec(_))));

    let mut empty = ZirModule::new();
    assert_eq!(prune_unreachable_consts(&mut empty), 0);
    assert!(shake_grammar_module(empty, &TreeShakeRoots::Explicit(vec![FuncId(99)])).is_err());
    Ok(())
}
