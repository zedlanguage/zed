//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for the full Pure-Zed x86-64
//! native backend (`zed/backend/x64_full/`, `R9-02c/pure-zed-be`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, PackageConfig, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_x64_full_scale_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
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

struct CompiledBackendJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledBackendJit {
    fn build(driver_src: &str) -> Result<Self, Box<dyn Error>> {
        let src_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/backend/x64_full");
        let tmp = TempDirGuard::new("driver")?;
        fs::copy(
            src_dir.join("zed.manifest"),
            tmp.path().join("zed.manifest"),
        )?;
        let mut files = Vec::new();
        for entry in fs::read_dir(&src_dir)? {
            let p = entry?.path();
            if p.extension().is_some_and(|e| e == "zed") {
                files.push(p);
            }
        }
        files.sort();
        for p in files {
            let name = p.file_name().ok_or("missing file name")?;
            fs::copy(&p, tmp.path().join(name))?;
        }
        let entry = tmp.path().join("_bench_driver.zed");
        fs::write(&entry, driver_src)?;

        let pkg_cfg = PackageConfig {
            syntax_mode: DotAssign,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&entry, &pkg_cfg)?;
        assert!(
            !ws.has_errors(),
            "workspace errors:\n{}",
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
        );
        let linked = link_workspace_to_source(&ws);
        let unit = compile_source_with_mode(
            "x64_full_scaling.zed",
            &linked,
            CompileConfig::default(),
            DotAssign,
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.warning_count() == 0,
            "compile diagnostics:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn sym(&self, fn_name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing symbol `{fn_name}`").into())
    }
}

struct BenchFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

impl BenchFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        }
    }
}

fn invoke_int(jit: &JitModule, sym: SymId, fx: &BenchFixture, min_val: i64) -> u64 {
    let mut ctx = fx.ctx.borrow_mut();
    let refs = [&fx.arg];
    let res = jit.call_by_name_owned(sym, &mut ctx, &refs);
    assert!(res.is_ok(), "JIT bench call failed");
    if let Ok(out) = res {
        let val = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|w| w.as_word().as_int())
            .unwrap_or(i64::MIN);
        assert!(
            val >= min_val,
            "unexpected benchmark return {val} < {min_val}"
        );
        let rel = ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        let live = ctx.heap.live_objects();
        assert_eq!(live, 0, "heap leak during PMU scaling");
        black_box(val as u64 ^ live)
    } else {
        u64::MAX
    }
}

fn assert_report(
    report: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_pure_zed_be_x64_full_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x in `{}`",
        report.work_ratio,
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x in `{}`",
            br,
            report.name
        );
    }
    Ok(())
}

struct PrebuiltFixture {
    ctx: RefCell<RtContext>,
    val: Option<OwnedWord>,
    arg_n: OwnedWord,
    base_live: u64,
}

impl PrebuiltFixture {
    fn build(jit: &JitModule, build_sym: SymId, args: &[OwnedWord], n: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let refs: Vec<&OwnedWord> = args.iter().collect();
        let res = jit.call_by_name_owned(build_sym, &mut ctx, &refs);
        assert!(res.is_ok(), "JIT fixture builder failed");
        let val = res.ok();
        let base_live = ctx.heap.live_objects();
        Self {
            ctx: RefCell::new(ctx),
            val,
            arg_n: OwnedWord::int(n as i64),
            base_live,
        }
    }
}

impl Drop for PrebuiltFixture {
    fn drop(&mut self) {
        if let Some(v) = self.val.take() {
            let mut ctx = self.ctx.borrow_mut();
            let _ = ctx.heap.release(v);
        }
    }
}

fn invoke_prebuilt(
    jit: &JitModule,
    sym: SymId,
    fx: &PrebuiltFixture,
    pass_n: bool,
    min_val: i64,
) -> u64 {
    let mut ctx = fx.ctx.borrow_mut();
    assert!(fx.val.is_some(), "missing prebuilt fixture value");
    let Some(ref prebuilt) = fx.val else {
        return u64::MAX;
    };
    let res = if pass_n {
        let refs = [prebuilt, &fx.arg_n];
        jit.call_by_name_owned(sym, &mut ctx, &refs)
    } else {
        let refs = [prebuilt];
        jit.call_by_name_owned(sym, &mut ctx, &refs)
    };
    assert!(res.is_ok(), "JIT prebuilt bench call failed");
    if let Ok(out) = res {
        let val = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|w| w.as_word().as_int())
            .unwrap_or(i64::MIN);
        assert!(
            val >= min_val,
            "unexpected benchmark return {val} < {min_val}"
        );
        let rel = ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        let live = ctx.heap.live_objects();
        assert_eq!(live, fx.base_live, "heap leak during PMU scaling");
        black_box(val as u64 ^ live)
    } else {
        u64::MAX
    }
}

#[test]
fn r9_pure_zed_be_x64_full_pmu_scaling_and_negative_controls() -> TestRes {
    let driver = r#"
import inst.{X64Inst};
import ir.{IR_BR_IF, IR_CONST_I64, IR_JMP, IR_PARAM, IR_RET, IrFunc};
import ir_validate.{ir_validate};
import isa_tiers.{TIER_BASELINE_MASK, isa_o1_tier_doit_probe};
import pipeline.{build_scaling_cfg, compile_cfg_to_elf_len};
import samples.{all_opcode_samples, bench_encode_decode_samples};

make_samples() -> [X64Inst] = all_opcode_samples();
run_enc_dec_samples(samples: [X64Inst], n: int) -> int = bench_encode_decode_samples(samples, n);
make_cfg_fixture(n: int) -> IrFunc = build_scaling_cfg(n);
run_compile_cfg_elf(fn: IrFunc) -> int = compile_cfg_to_elf_len(fn);
run_o1_tier(n: int) -> int = isa_o1_tier_doit_probe(n);

// Valid acyclic 2-arm parallel diamond ladder (B = 3*m + 3; previously Theta(B^2) = 42.30x under CHK).
make_diamond_ladder_cfg(m: int) -> IrFunc {
  nb = 3 * m + 3;
  // Block layout (strictly RPO): 0 -> (1, 2); for k in 0..<m:
  // a_k = 1 + 3*k -> (a_{k+1}, u_k), b_k = 2 + 3*k -> (b_{k+1}, u_k), u_k = 3 + 3*k -> ret
  // Final leaves: a_m = 1 + 3*m -> ret, b_m = 2 + 3*m -> ret
  st = loop b {
    initial .bs: [int] = [];
    initial .bl: [int] = [];
    initial .ops: [int] = [];
    initial .tys: [int] = [];
    initial .a0: [int] = [];
    initial .a1: [int] = [];
    initial .a2: [int] = [];
    initial .im: [int] = [];
    initial .sec: [int] = [];
    while b < nb;
    if b == 0 {
      bs' = bs.push(0); bl' = bl.push(2);
      ops' = ops.push(IR_PARAM).push(IR_BR_IF);
      tys' = tys.push(0).push(0);
      a0' = a0.push(0).push(0); a1' = a1.push(0).push(1); a2' = a2.push(0).push(2);
      im' = im.push(0).push(0); sec' = sec.push(0).push(0);
    } else {
      rem = (b - 1) mod 3;
      k = (b - 1) div 3;
      bs' = bs.push(ops.len); bl' = bl.push(1);
      tys' = tys.push(0); im' = im.push(0); sec' = sec.push(0);
      if k < m && (rem == 0 || rem == 1) {
        ops' = ops.push(IR_BR_IF);
        a0' = a0.push(0);
        a1' = a1.push(b + 3);
        a2' = a2.push(3 + 3 * k);
      } else {
        ops' = ops.push(IR_RET);
        a0' = a0.push(0); a1' = a1.push(0); a2' = a2.push(0);
      };
    };
  };
  IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: nb,
    block_start: st.bs, block_len: st.bl, ops: st.ops, types: st.tys,
    a0: st.a0, a1: st.a1, a2: st.a2, imm: st.im, secret: st.sec,
    call_args: [], phi_dsts: [], phi_srcs: [],
  )
}

// Valid deg<=2 shifted comb DAG (B = 2*m + 2; previously Theta(B^2) = 38.54x under CHK).
make_comb_dag_cfg(m: int) -> IrFunc {
  nb = 2 * m + 2;
  // RPO layout: 0 -> (1, m+1); Spine A: i in 1..<m -> (i+1, m+i), m -> 2*m+1; Spine B: m+1..2*m -> +1, 2*m+1 -> ret
  st = loop b {
    initial .bs: [int] = [];
    initial .bl: [int] = [];
    initial .ops: [int] = [];
    initial .tys: [int] = [];
    initial .a0: [int] = [];
    initial .a1: [int] = [];
    initial .a2: [int] = [];
    initial .im: [int] = [];
    initial .sec: [int] = [];
    while b < nb;
    if b == 0 {
      bs' = bs.push(0); bl' = bl.push(2);
      ops' = ops.push(IR_PARAM).push(IR_BR_IF);
      tys' = tys.push(0).push(0);
      a0' = a0.push(0).push(0); a1' = a1.push(0).push(1); a2' = a2.push(0).push(m + 1);
      im' = im.push(0).push(0); sec' = sec.push(0).push(0);
    } else if b < m {
      bs' = bs.push(ops.len); bl' = bl.push(1);
      ops' = ops.push(IR_BR_IF); tys' = tys.push(0);
      a0' = a0.push(0); a1' = a1.push(b + 1); a2' = a2.push(m + b);
      im' = im.push(0); sec' = sec.push(0);
    } else if b == m {
      bs' = bs.push(ops.len); bl' = bl.push(1);
      ops' = ops.push(IR_JMP); tys' = tys.push(0);
      a0' = a0.push(nb - 1); a1' = a1.push(0); a2' = a2.push(0);
      im' = im.push(0); sec' = sec.push(0);
    } else if b + 1 < nb {
      bs' = bs.push(ops.len); bl' = bl.push(1);
      ops' = ops.push(IR_JMP); tys' = tys.push(0);
      a0' = a0.push(b + 1); a1' = a1.push(0); a2' = a2.push(0);
      im' = im.push(0); sec' = sec.push(0);
    } else {
      bs' = bs.push(ops.len); bl' = bl.push(2);
      ops' = ops.push(IR_CONST_I64).push(IR_RET);
      tys' = tys.push(0).push(0);
      a0' = a0.push(0).push(ops.len); a1' = a1.push(0).push(0); a2' = a2.push(0).push(0);
      im' = im.push(1).push(0); sec' = sec.push(0).push(0);
    };
  };
  IrFunc(
    cryptosafe: false, host_features: TIER_BASELINE_MASK, num_blocks: nb,
    block_start: st.bs, block_len: st.bl, ops: st.ops, types: st.tys,
    a0: st.a0, a1: st.a1, a2: st.a2, imm: st.im, secret: st.sec,
    call_args: [], phi_dsts: [], phi_srcs: [],
  )
}

run_validate_dag(fn: IrFunc) -> int = match ir_validate(fn) {
  #invalidIr -> -1,
  #cryptoViolation -> -2,
  vblk -> vblk.len,
};

main() -> int = run_enc_dec_samples(make_samples(), 16)
  + run_compile_cfg_elf(make_cfg_fixture(8))
  + run_validate_dag(make_diamond_ladder_cfg(4))
  + run_validate_dag(make_comb_dag_cfg(4))
  + run_o1_tier(3);
"#;
    let be = CompiledBackendJit::build(driver)?;

    // (a) Computed x86-64 encode + canonical shortest decode `1x -> 8x` (`256 -> 2048` insts),
    // with `all_opcode_samples()` pre-built outside the measured closure.
    let sym_make_samples = be.sym("make_samples")?;
    let sym_enc_dec = be.sym("run_enc_dec_samples")?;
    let r_enc_dec = check_scaling(
        "x64_full_encode_decode_256_to_2048",
        256,
        3,
        |n| PrebuiltFixture::build(&be.jit, sym_make_samples, &[], n),
        |fx| invoke_prebuilt(&be.jit, sym_enc_dec, fx, true, 256),
    )?;
    r_enc_dec.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_enc_dec,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // (b) CFG linear-scan regalloc + lowering + `mop_verify` + ELF64 `.o` emission (`32 -> 256` blocks),
    // with `build_scaling_cfg(n)` pre-built OUTSIDE the measured closure.
    let sym_make_cfg = be.sym("make_cfg_fixture")?;
    let sym_cfg_elf = be.sym("run_compile_cfg_elf")?;
    let r_cfg_elf = check_scaling(
        "x64_full_cfg_regalloc_lower_verify_elf64_32_to_256",
        32,
        3,
        |n| PrebuiltFixture::build(&be.jit, sym_make_cfg, &[OwnedWord::int(n as i64)], n),
        |fx| invoke_prebuilt(&be.jit, sym_cfg_elf, fx, false, 256),
    )?;
    r_cfg_elf.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_cfg_elf,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // (b2) R5-B3 Lengauer-Tarjan worst-case O(B log B) DAG benchmarks (previously Theta(B^2) = 38-47x!):
    let sym_make_dia = be.sym("make_diamond_ladder_cfg")?;
    let sym_make_comb = be.sym("make_comb_dag_cfg")?;
    let sym_val_dag = be.sym("run_validate_dag")?;
    let r_dia = check_scaling(
        "x64_full_ir_dom_diamond_ladder_64_to_512",
        64,
        3,
        |n| PrebuiltFixture::build(&be.jit, sym_make_dia, &[OwnedWord::int(n as i64)], n),
        |fx| invoke_prebuilt(&be.jit, sym_val_dag, fx, false, 100),
    )?;
    r_dia.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_dia,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    let r_comb = check_scaling(
        "x64_full_ir_dom_comb_dag_64_to_512",
        64,
        3,
        |n| PrebuiltFixture::build(&be.jit, sym_make_comb, &[OwnedWord::int(n as i64)], n),
        |fx| invoke_prebuilt(&be.jit, sym_val_dag, fx, false, 100),
    )?;
    r_comb.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_comb,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    // (c) O(1) zero-allocation Lemire ISA tier + DOIT lookup (`1050 -> 8400`, 256 calls/sample).
    let sym_o1 = be.sym("run_o1_tier")?;
    let r_o1 = check_scaling(
        "x64_full_o1_isa_tier_doit_1050_to_8400",
        1_050,
        3,
        BenchFixture::new,
        |fx| {
            let mut acc = 0u64;
            for _ in 0..256 {
                acc = acc.wrapping_add(invoke_int(&be.jit, sym_o1, fx, 0));
            }
            black_box(acc)
        },
    )?;
    assert_report(&r_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // (d) Negative controls: prove quadratic work and unexpected allocations are caught.
    let quad_err = check_scaling(
        "x64_full_neg_ctrl_quadratic",
        96,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(black_box(a).wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad_err {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(
                ratio >= HARD_LIMIT_RATIO,
                "expected >= {HARD_LIMIT_RATIO}x, got {ratio:.2}x"
            );
            eprintln!(
                "[r9_pure_zed_be_x64_full_scaling] negative_control_quadratic rejected: {ratio:.2}x"
            );
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    assert!(
        matches!(
            r_enc_dec.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating encode/decode workload must fail ExpectZero"
    );
    assert!(
        matches!(
            r_cfg_elf.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating CFG/ELF64 compile workload must fail ExpectZero"
    );
    Ok(())
}
