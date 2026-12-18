//! MLIR C++ runtime audit (`host_str.inc` `heap.size()` fix & bounds safety),
//! real C++ `-Wall -Wextra -Werror` compile+run parity (`z_str_join`, `z_arr_slice`,
//! stripped ELF `< 1 MB`), Cranelift JIT parity (`live_objects() == 0`), and
//! Core-0 Hardware-PMU `1x -> 8x` scaling for `lower_mlir` + negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_codegen::mlir::lower_mlir;
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule,
    ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Result<Self, std::io::Error> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let p =
            std::env::temp_dir().join(format!("zed_mlir_audit_{tag}_{}_{id}", std::process::id()));
        fs::create_dir_all(&p)?;
        Ok(Self(p))
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn find_cpp_compiler() -> Option<&'static str> {
    ["clang++", "g++"].into_iter().find(|&bin| {
        Command::new(bin)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
    })
}

#[expect(
    clippy::expect_used,
    reason = "synthetic ZIR fixture builder for PMU benchmark"
)]
fn build_multi_fn_zir(n: usize) -> ZirModule {
    let mut names = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let mut fids = Vec::with_capacity(n);
    for i in 0..n {
        let (r, ps) = mb
            .create_region(
                RegionKind::Function,
                &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
            )
            .expect("fn region");
        let (_, k) = mb
            .emit_const(
                r,
                ConstVal::Int((i as i64).into()),
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .expect("const");
        let (_, add) = mb
            .emit_prim(
                r,
                PrimOp::Add,
                &[ps[0], k],
                EdgeFact::typed(ZirType::Int),
                sp,
            )
            .expect("add");
        mb.set_region_results(r, &[add]).expect("res");
        let fid = mb
            .add_function(names.intern(&format!("fn_{i}")), r, false, sp)
            .expect("add_fn");
        fids.push(fid);
    }
    let (mr, _) = mb.create_region(RegionKind::Function, &[]).expect("main r");
    let (_, mut acc) = mb
        .emit_const(
            mr,
            ConstVal::Int(1.into()),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("init");
    for &fid in &fids {
        let (_, call_out) = mb
            .emit_apply(
                mr,
                ApplyTarget::Direct(fid),
                &[acc],
                &[EdgeFact::typed(ZirType::Int)],
                sp,
            )
            .expect("call");
        acc = call_out[0];
    }
    mb.set_region_results(mr, &[acc]).expect("main res");
    let main_id = mb
        .add_function(names.intern("main"), mr, true, sp)
        .expect("main fn");
    mb.set_entry(main_id);
    mb.finish()
}

#[test]
fn mlir_cpp_runtime_compiles_cleanly_with_werror_and_str_join_parity() -> TestRes {
    let compiler = find_cpp_compiler().ok_or("neither clang++ nor g++ found")?;
    let mlir_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/mlir");
    let host_str = fs::read_to_string(mlir_dir.join("host_str.inc"))?;
    assert!(
        !host_str.contains("heap.size()"),
        "host_str.inc must not call .size() on raw C array heap[]"
    );

    let mut cpp = String::new();
    cpp.push_str(&fs::read_to_string(mlir_dir.join("native.inc"))?);
    cpp.push_str(
        "#define BOUNDS 1\n#define ZERO 2\n#define INVALID 3\n#define BAD_ENCODING 4\n\
         #define NOT_FINITE 5\n#define TYPE_MISMATCH 6\n#define STDOUT_PORT 7\n\
         #define STDERR_PORT 8\n#define LIT_COUNT 5\n\
         static const char* lit_data[] = {\"\", \", \", \"h\\303\\251llo\", \"\\344\\270\\226\\347\\225\\214\", \"\\360\\237\\232\\200\"};\n\
         static const size_t lit_len[] = {0, 2, 6, 6, 4};\n",
    );
    cpp.push_str(&host_str);
    cpp.push_str(&fs::read_to_string(mlir_dir.join("host_str_ext.inc"))?);
    cpp.push_str(&fs::read_to_string(mlir_dir.join("word.inc"))?);
    cpp.push_str(&fs::read_to_string(mlir_dir.join("low_float.inc"))?);
    cpp.push_str("static const char* atom_name(long long) { return \"atom\"; }\n");
    cpp.push_str(&fs::read_to_string(mlir_dir.join("print.inc"))?);
    cpp.push_str(
        r#"
int main() {
    W sep = word(9, -2); // ", "
    W empty = z_alloc(word(6, 0));
    W r0 = z_str_join(empty, sep);
    const uint8_t *p = nullptr; size_t n = 0;
    if (r0.x != 9 || !slice_view(r0, &p, &n) || n != 0) return 10;
    W a1 = z_alloc(word(6, 1));
    z_store(a1, integer(0), word(9, -3));
    W r1 = z_str_join(a1, sep);
    if (r1.x != 9 || !slice_view(r1, &p, &n) || n != 6 || memcmp(p, "h\xc3\xa9llo", 6) != 0) return 11;
    W a3 = z_alloc(word(6, 3));
    z_store(a3, integer(0), word(9, -3));
    z_store(a3, integer(1), word(9, -4));
    z_store(a3, integer(2), word(9, -5));
    W r3 = z_str_join(a3, sep);
    const char *exp = "h\xc3\xa9llo, \xe4\xb8\x96\xe7\x95\x8c, \xf0\x9f\x9a\x80";
    if (r3.x != 9 || !slice_view(r3, &p, &n) || n != 20 || memcmp(p, exp, 20) != 0) return 12;
    W r_neg = z_str_join(word(6, -1), sep);
    if (r_neg.x != 4 || r_neg.y != BOUNDS) return 13;
    W r_oob = z_str_join(word(6, I(ZED_HEAP_CAP)), sep);
    if (r_oob.x != 4 || r_oob.y != BOUNDS) return 14;
    W a_bad = z_alloc(word(6, 1));
    z_store(a_bad, integer(0), integer(7));
    W r_bad = z_str_join(a_bad, sep);
    if (r_bad.x != 4 || r_bad.y != TYPE_MISMATCH) return 15;
    W sl = z_arr_slice(a3, integer(1), integer(3));
    W r_sl = z_str_join(sl, word(9, -1)); // "" separator
    if (r_sl.x != 9 || !slice_view(r_sl, &p, &n) || n != 10) return 16;
    W num = i_add(i_mul(6, 7).y, 1);
    if (num.x != 0 || num.y != 43) return 17;
    if (!render(r3, heap, 0)) return 18;
    puts("");
    return 0;
}
"#,
    );

    let dir = ScratchDir::new("cpp")?;
    let cpp_path = dir.0.join("runtime.cpp");
    let bin_path = dir.0.join("runtime_bin");
    fs::write(&cpp_path, &cpp)?;

    let out = Command::new(compiler)
        .args(["-std=c++17", "-O2", "-Wall", "-Wextra", "-Werror", "-o"])
        .arg(&bin_path)
        .arg(&cpp_path)
        .arg("-lpthread")
        .output()?;
    assert!(
        out.status.success(),
        "{compiler} failed ({}): {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let _ = Command::new("strip").arg(&bin_path).status();
    let elf_bytes = fs::metadata(&bin_path)?.len();
    assert!(
        elf_bytes > 0 && elf_bytes < 1_048_576,
        "stripped C++ runtime ELF must be < 1 MB, got {elf_bytes}"
    );
    let run = Command::new(&bin_path).output()?;
    assert!(
        run.status.success(),
        "runtime_bin failed ({}): {}",
        run.status,
        String::from_utf8_lossy(&run.stderr)
    );
    let stdout = String::from_utf8(run.stdout)?;
    assert_eq!(stdout.trim(), "\"héllo, 世界, 🚀\"");
    println!(
        "[CPP-RT] compiler={compiler} -Wall -Wextra -Werror PASS; stripped_elf={elf_bytes}B; out={}",
        stdout.trim()
    );
    Ok(())
}

#[test]
fn mlir_jit_parity_and_core0_pmu_scaling_with_negative_controls() -> TestRes {
    // 1. Cranelift JIT == ZIR mathematical parity + live_objects() == 0 + lower_mlir emission
    let zir8 = build_multi_fn_zir(8);
    let rc_plan = plan_module_rc(&zir8)?;
    let jit = JitModule::compile(
        &zir8,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: false,
            atoms: AtomTable::default(),
        },
    )?;
    let mut rt = RtContext::new(256);
    let entry = zir8.entry.ok_or("missing entry")?;
    let word = jit.call_func_owned(entry, &mut rt, &[])?;
    assert_eq!(word.as_int(), Some(1 + 28));
    rt.heap.release(word)?;
    assert_eq!(rt.heap.live_objects(), 0);
    let mlir_text = lower_mlir(&zir8, false)?;
    assert!(mlir_text.contains("func.func @zir"));

    // 2. Core-0 Hardware-PMU 1x -> 8x scaling for lower_mlir (8 -> 64 functions)
    let rep: ScalingReport = check_scaling_allocating(
        "audit_mlir_lower_8_to_64_fns",
        8,
        3,
        build_multi_fn_zir,
        |zir| {
            let text = lower_mlir(zir, false).unwrap_or_default();
            black_box(text.len())
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= 9.0,
        "lower_mlir 1x->8x work ratio must be <= 9.0x, got {:.2}x",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= 9.0,
            "lower_mlir 1x->8x bytes ratio must be <= 9.0x, got {br:.2}x"
        );
    }
    println!(
        "[PMU] lower_mlir (8->64 fns): work={:.2}x bytes={:?}",
        rep.work_ratio, rep.bytes_ratio
    );

    // 3. Fail-closed negative controls: quadratic work + unexpected allocation
    let quad = check_scaling(
        "audit_mlir_negative_control_quadratic",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail closed, got {quad:?}"
    );
    let alloc = check_scaling(
        "audit_mlir_negative_control_expect_zero",
        64,
        3,
        |n| n,
        |&n| black_box(vec![0u64; n].len()),
    )?;
    assert!(
        matches!(
            alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero negative control must fail closed on allocation"
    );
    Ok(())
}

#[test]
fn mlir_coverage_closure_prim_gamma_theta_and_tail_call() -> TestRes {
    let mut names = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let int_p = [ParamSpec::new(int_f.clone())];

    // 1. Self-tail-recursive function + Gamma + Theta + Bool const + all uncovered PrimOps
    let (r_tail, ps) = mb
        .create_region(RegionKind::Function, &int_p)
        .expect("r_tail");
    let (_, b_true) = mb
        .emit_const(
            r_tail,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("b_true");
    let (_, c1) = mb
        .emit_const(r_tail, ConstVal::Int(1.into()), int_f.clone(), sp)
        .expect("c1");
    let (_, c2) = mb
        .emit_const(r_tail, ConstVal::Int(2.into()), int_f.clone(), sp)
        .expect("c2");
    for op in [
        PrimOp::Sub,
        PrimOp::Mul,
        PrimOp::Div,
        PrimOp::CastFloatFormat,
        PrimOp::StrJoin,
    ] {
        let _ = mb
            .emit_prim(r_tail, op, &[ps[0], c2], int_f.clone(), sp)
            .expect("bin prim");
    }
    for op in [
        PrimOp::StrNfc,
        PrimOp::StrNfd,
        PrimOp::StrNfkc,
        PrimOp::StrNfkd,
    ] {
        let _ = mb
            .emit_prim(r_tail, op, &[ps[0]], EdgeFact::typed(ZirType::Str), sp)
            .expect("un prim");
    }
    // Gamma with 2 branches
    let (gb0, gp0) = mb
        .create_region(RegionKind::GammaBranch, &int_p)
        .expect("gb0");
    mb.set_region_results(gb0, &[gp0[0]]).expect("gb0 res");
    let (gb1, gp1) = mb
        .create_region(RegionKind::GammaBranch, &int_p)
        .expect("gb1");
    mb.set_region_results(gb1, &[gp1[0]]).expect("gb1 res");
    let (_, g_out) = mb
        .emit_gamma(
            r_tail,
            b_true,
            &[ps[0]],
            &[gb0, gb1],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("gamma");
    // Theta with (cond, val) results
    let (tb, tp) = mb.create_region(RegionKind::ThetaBody, &int_p).expect("tb");
    let (_, b_false) = mb
        .emit_const(
            tb,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("b_false");
    mb.set_region_results(tb, &[b_false, tp[0]])
        .expect("tb res");
    // Guarded ParFork (covers control.rs ForkMode::Guarded with guard input)
    let (pf0, pfp0) = mb
        .create_region(RegionKind::ParForkBranch, &int_p)
        .expect("pf0");
    mb.set_region_results(pf0, &[pfp0[0]]).expect("pf0 res");
    let (pf1, pfp1) = mb
        .create_region(RegionKind::ParForkBranch, &int_p)
        .expect("pf1");
    mb.set_region_results(pf1, &[pfp1[0]]).expect("pf1 res");
    let (_, pf_out) = mb
        .emit_par_fork(
            r_tail,
            zed_zir::ParForkEmitSpec {
                join_mode: zed_zir::JoinMode::All,
                fork_mode: zed_zir::ForkMode::Guarded,
                spec_arm_mask: 0,
                guard: Some(b_true),
                forwarded_inputs: &[g_out[0]],
                branches: &[pf0, pf1],
                branch_quanta: vec![
                    zed_zir::WorkQuantum::default(),
                    zed_zir::WorkQuantum::default(),
                ],
                out_facts: &[int_f.clone(), int_f.clone()],
                spec_mem_headroom_pct: 0,
                cryptosafe: false,
            },
            sp,
        )
        .expect("par_fork guarded");
    let _ = pf_out[0];
    let (_, t_out) = mb
        .emit_theta(r_tail, tb, &[g_out[0]], std::slice::from_ref(&int_f), sp)
        .expect("theta");
    // Reserve self FuncId(0) by finishing r_tail with a direct tail call to FuncId(0)
    let (_, next_arg) = mb
        .emit_prim(r_tail, PrimOp::Sub, &[t_out[0], c1], int_f.clone(), sp)
        .expect("dec");
    let (_, tail_res) = mb
        .emit_apply(
            r_tail,
            ApplyTarget::Direct(zed_zir::FuncId(0)),
            &[next_arg],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("tail apply");
    mb.set_region_results(r_tail, &[tail_res[0]])
        .expect("r_tail res");
    let fid = mb
        .add_function(names.intern("tail_cov"), r_tail, false, sp)
        .expect("add tail_cov");
    let (mr, _) = mb.create_region(RegionKind::Function, &[]).expect("mr");
    let (_, a0) = mb
        .emit_const(mr, ConstVal::Int(3.into()), int_f.clone(), sp)
        .expect("a0");
    let (_, m_out) = mb
        .emit_apply(
            mr,
            ApplyTarget::Direct(fid),
            &[a0],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("call tail_cov");
    mb.set_region_results(mr, &[m_out[0]]).expect("mr res");
    let main_id = mb
        .add_function(names.intern("main"), mr, true, sp)
        .expect("main");
    mb.set_entry(main_id);
    let z = mb.finish();

    let mlir_text = lower_mlir(&z, false)?;
    assert!(mlir_text.contains("z_str_join"));
    assert!(mlir_text.contains("z_cast_float_fmt"));
    assert!(mlir_text.contains("z_str_nfc"));
    assert!(mlir_text.contains("z_isatom"));
    Ok(())
}
