//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for the Pure-Zed x86-64 and
//! ARM64 native backends (`R9-02c/pure-zed-be`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, SyntaxMode, compile_source_with_mode};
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

struct CompiledUnitJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledUnitJit {
    fn compile_src(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit =
            compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
        assert!(!unit.has_errors(), "compile errors in `{name}`");
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let cfg = JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
        Ok(Self { unit, jit })
    }

    fn sym(&self, fn_name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing symbol `{fn_name}`").into())
    }
}

fn read_stripped(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    let src = fs::read_to_string(path)?;
    Ok(src
        .lines()
        .filter(|l| !l.trim_start().starts_with("main()"))
        .collect::<Vec<_>>()
        .join("\n"))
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

fn invoke_and_release(jit: &JitModule, sym: SymId, fx: &BenchFixture) -> u64 {
    let mut ctx = fx.ctx.borrow_mut();
    let refs = [&fx.arg];
    let res = jit.call_by_name_owned(sym, &mut ctx, &refs);
    assert!(res.is_ok(), "JIT bench call failed");
    if let Ok(out) = res {
        let tag = out.as_ref(&ctx.heap).map_or(u64::MAX, |w| w.tag());
        let rel = ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        let live = ctx.heap.live_objects();
        assert_eq!(live, 0, "heap leak during PMU scaling");
        black_box(tag ^ live)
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
        "[r9_pure_zed_be_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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

#[test]
fn r9_pure_zed_be_pmu_scaling_and_negative_controls() -> TestRes {
    let common = read_stripped("zed/backend/lowzir_common.zed")?;
    let x64_src = format!(
        "{common}\n\n{}\n\n{}\n\n{}\n",
        read_stripped("zed/backend/native_x64.zed")?,
        read_stripped("zed/backend/x64/elf64.zed")?,
        r#"
x64_bench_full_elf(n: int) -> int {
    count = if n < 4 then 4 else n;
    ir = loop i {
        while i < count;
        initial .ops: Vec(int) = [];
        initial .a0: Vec(int) = [];
        initial .a1: Vec(int) = [];
        initial .imm: Vec(int) = [];
        initial .sec: Vec(int) = [];
        if i == 0 {
            ops' = ops.push(1); a0' = a0.push(0); a1' = a1.push(0); imm' = imm.push(0); sec' = sec.push(0);
        } else if i == 1 {
            ops' = ops.push(1); a0' = a0.push(0); a1' = a1.push(0); imm' = imm.push(1); sec' = sec.push(0);
        } else if i + 1 == count {
            ops' = ops.push(10); a0' = a0.push(i - 1); a1' = a1.push(0); imm' = imm.push(0); sec' = sec.push(0);
        } else {
            op = 2 + (i mod 3);
            ops' = ops.push(op); a0' = a0.push(i - 1); a1' = a1.push(i mod 2); imm' = imm.push(0); sec' = sec.push(0);
        };
    };
    img = x64_compile_fn(ir.ops, ir.a0, ir.a1, ir.imm, ir.sec, false, 5);
    elf = x64_emit_elf64(img.code, [0], [img.code.len], img.reloc_offs, false);
    elf.len
}
main() -> int = x64_bench_full_elf(8);
"#
    );

    let arm64_src = format!(
        "{common}\n\n{}\n\n{}\n\n{}\n",
        read_stripped("zed/backend/native_arm64.zed")?,
        read_stripped("zed/backend/arm64/macho64.zed")?,
        r#"
arm64_bench_full_macho(n: int) -> int {
    count = if n < 4 then 4 else n;
    ir = loop i {
        while i < count;
        initial .ops: Vec(int) = [];
        initial .a0: Vec(int) = [];
        initial .a1: Vec(int) = [];
        initial .imm: Vec(int) = [];
        initial .sec: Vec(int) = [];
        if i == 0 {
            ops' = ops.push(1); a0' = a0.push(0); a1' = a1.push(0); imm' = imm.push(0); sec' = sec.push(0);
        } else if i == 1 {
            ops' = ops.push(1); a0' = a0.push(0); a1' = a1.push(0); imm' = imm.push(1); sec' = sec.push(0);
        } else if i + 1 == count {
            ops' = ops.push(10); a0' = a0.push(i - 1); a1' = a1.push(0); imm' = imm.push(0); sec' = sec.push(0);
        } else {
            op = 2 + (i mod 3);
            ops' = ops.push(op); a0' = a0.push(i - 1); a1' = a1.push(i mod 2); imm' = imm.push(0); sec' = sec.push(0);
        };
    };
    img = arm64_compile_fn(ir.ops, ir.a0, ir.a1, ir.imm, ir.sec, false, 8);
    mo = arm64_emit_macho64(img.code, [0], img.reloc_offs, false);
    mo.len
}
main() -> int = arm64_bench_full_macho(8);
"#
    );

    let x64_jit = CompiledUnitJit::compile_src("r9_x64_scaling.zed", &x64_src)?;
    let arm64_jit = CompiledUnitJit::compile_src("r9_arm64_scaling.zed", &arm64_src)?;

    // 1. x86-64 end-to-end isel + linear-scan regalloc + binary ELF64 `.o` emission (`MustAllocate`).
    let sym_x64_full = x64_jit.sym("x64_bench_full_elf")?;
    let r_x64 = check_scaling(
        "r9_x64_isel_regalloc_elf64_64_to_512",
        64,
        3,
        BenchFixture::new,
        |fx| invoke_and_release(&x64_jit.jit, sym_x64_full, fx),
    )?;
    r_x64.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_x64,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // 2. ARM64 end-to-end isel + linear-scan regalloc + binary Mach-O 64-bit `.o` emission (`MustAllocate`).
    let sym_arm64_full = arm64_jit.sym("arm64_bench_full_macho")?;
    let r_arm64 = check_scaling(
        "r9_arm64_isel_regalloc_macho64_64_to_512",
        64,
        3,
        BenchFixture::new,
        |fx| invoke_and_release(&arm64_jit.jit, sym_arm64_full, fx),
    )?;
    r_arm64.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_report(
        &r_arm64,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        PREFERRED_RATIO,
    )?;

    // 3. x86-64 O(1) zero-alloc ABI lookup (`ExpectZero`).
    let sym_x64_o1 = x64_jit.sym("x64_o1_abi_lookup")?;
    let r_x64_o1 = check_scaling(
        "r9_x64_o1_abi_lookup_1020_to_8160",
        1_020,
        3,
        BenchFixture::new,
        |fx| {
            let mut acc = 0u64;
            for _ in 0..256 {
                acc = acc.wrapping_add(invoke_and_release(&x64_jit.jit, sym_x64_o1, fx));
            }
            black_box(acc)
        },
    )?;
    assert_report(&r_x64_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // 4. ARM64 O(1) zero-alloc ABI lookup (`ExpectZero`).
    let sym_arm64_o1 = arm64_jit.sym("arm64_o1_abi_lookup")?;
    let r_arm64_o1 = check_scaling(
        "r9_arm64_o1_abi_lookup_1024_to_8192",
        1_024,
        3,
        BenchFixture::new,
        |fx| {
            let mut acc = 0u64;
            for _ in 0..256 {
                acc = acc.wrapping_add(invoke_and_release(&arm64_jit.jit, sym_arm64_o1, fx));
            }
            black_box(acc)
        },
    )?;
    assert_report(&r_arm64_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // 5. Negative controls: prove quadratic work and unexpected allocation are caught.
    let quad_err = check_scaling(
        "r9_pure_zed_be_neg_ctrl_quadratic",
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
            eprintln!("[r9_pure_zed_be_scaling] negative_control_quadratic rejected: {ratio:.2}x");
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    assert!(
        matches!(
            r_x64.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating x86-64 compile workload must fail ExpectZero"
    );
    assert!(
        matches!(
            r_arm64.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating ARM64 compile workload must fail ExpectZero"
    );
    Ok(())
}
