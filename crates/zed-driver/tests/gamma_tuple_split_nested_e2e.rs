//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`), `0` remaining `TupleMake`/`TupleGet` in optimized ZIR,
//! `0 B/op` heap allocation (`BytesExpectation::ExpectZero`), `live_objects() == 0`,
//! and Core-0 hardware-PMU `1x -> 8x` scaling + Pre-PE vs Post-PE speedup for nested
//! `if / else if / else` tuple-returning loops (`Wave P1`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, WorkExpectation,
    black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{NodeKind, PrimOp, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res = Result<(), Box<dyn Error>>;

const NESTED_23_VAR_SRC: &str = r#"
dec_nested_23(n: int) -> int {
  loop step {
    initial pos = 0;
    initial v1 = 0;
    initial v2 = 0;
    initial v3 = 0;
    initial v4 = 0;
    initial v5 = 0;
    initial v6 = 0;
    initial v7 = 0;
    initial v8 = 0;
    initial v9 = 0;
    initial v10 = 0;
    initial v11 = 0;
    initial v12 = 0;
    initial v13 = 0;
    initial v14 = 0;
    initial v15 = 0;
    initial v16 = 0;
    initial v17 = 0;
    initial v18 = 0;
    initial v19 = 0;
    initial v20 = 0;
    initial v21 = 0;
    initial v22 = 0;
    while pos < n;
    fnum = (pos mod 18) + 1;
    (
      pos', v1', v2', v3', v4', v5', v6', v7', v8', v9', v10', v11',
      v12', v13', v14', v15', v16', v17', v18', v19', v20', v21', v22'
    ) = if fnum == 1 {
      (pos + 1, v1 + 1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11,
        v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22)
    } else if fnum == 2 {
      (pos + 1, v1, v2 + 2, v3, v4, v5, v6, v7, v8, v9, v10, v11,
        v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22)
    } else if fnum == 3 {
      (pos + 1, v1, v2, v3 + 3, v4, v5, v6, v7, v8, v9, v10, v11,
        v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22)
    } else if fnum == 4 {
      (pos + 1, v1, v2, v3, v4 + 4, v5, v6, v7, v8, v9, v10, v11,
        v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22)
    } else if fnum == 5 {
      (pos + 1, v1, v2, v3, v4, v5 + 5, v6, v7, v8, v9, v10, v11,
        v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22)
    } else if fnum == 6 {
      (pos + 1, v1, v2, v3, v4, v5, v6 + 6, v7, v8, v9, v10, v11,
        v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22)
    } else if fnum == 7 {
      (pos + 1, v1, v2, v3, v4, v5, v6, v7 + 7, v8, v9, v10, v11,
        v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22)
    } else if fnum == 8 {
      (pos + 1, v1, v2, v3, v4, v5, v6, v7, v8 + 8, v9, v10, v11,
        v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22)
    } else if fnum == 9 {
      (pos + 1, v1, v2, v3, v4, v5, v6, v7, v8, v9 + 9, v10, v11,
        v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22)
    } else if fnum == 10 {
      (pos + 1, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10 + 10, v11,
        v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22)
    } else if fnum == 11 {
      (pos + 1, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11 + 11,
        v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22)
    } else if fnum == 12 {
      (pos + 1, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11,
        v12 + 12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22)
    } else if fnum == 13 {
      (pos + 1, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11,
        v12, v13 + 13, v14, v15, v16, v17, v18, v19, v20, v21, v22)
    } else if fnum == 14 {
      (pos + 1, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11,
        v12, v13, v14 + 14, v15, v16, v17, v18, v19, v20, v21, v22)
    } else if fnum == 15 {
      (pos + 1, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11,
        v12, v13, v14, v15 + 15, v16, v17, v18, v19, v20, v21, v22)
    } else if fnum == 16 {
      (pos + 1, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11,
        v12, v13, v14, v15, v16 + 16, v17, v18, v19, v20, v21, v22)
    } else if fnum == 17 {
      (pos + 1, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11,
        v12, v13, v14, v15, v16, v17 + 17, v18, v19, v20, v21, v22)
    } else {
      (pos + 1, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11,
        v12, v13, v14, v15, v16, v17, v18 + 1, v19 + 1, v20 + 1, v21 + 1, v22 + 1)
    };
    v1' + v2' + v3' + v4' + v5' + v6' + v7' + v8' + v9' + v10' + v11'
      + v12' + v13' + v14' + v15' + v16' + v17' + v18' + v19' + v20' + v21' + v22'
  }
}

main() -> int = dec_nested_23(36);
"#;

const NESTED_4_VAR_SRC: &str = r#"
dec_nested_4(n: int) -> int {
  loop step {
    initial pos = 0;
    initial rid = 0;
    initial prio = 0;
    initial msum = 0;
    while pos < n;
    fnum = pos mod 5;
    (pos', rid', prio', msum') = if fnum == 0 {
      (pos + 1, rid + pos + 1, prio, msum)
    } else if fnum == 1 {
      (pos + 1, rid, prio + 7, msum)
    } else if fnum == 2 {
      (pos + 1, rid, prio, msum + pos * 3)
    } else if fnum == 3 {
      (pos + 1, rid + 1, prio + 2, msum + 5)
    } else {
      (pos + 1, rid, prio, msum)
    };
    rid' + prio' + msum'
  }
}

main() -> int = dec_nested_4(50);
"#;

fn count_tuple_ops(m: &ZirModule) -> (usize, usize) {
    let mut makes = 0usize;
    let mut gets = 0usize;
    for (_, n) in m.nodes.iter_enumerated() {
        match n.kind {
            NodeKind::Prim(PrimOp::TupleMake) => makes += 1,
            NodeKind::Prim(PrimOp::TupleGet(_)) => gets += 1,
            _ => {}
        }
    }
    (makes, gets)
}

fn unique_tmp_path(tag: &str) -> PathBuf {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("zed_gts_nested_{tag}_{}_{n}", std::process::id()))
}

fn verify_4way_and_zero_tuples(name: &str, src: &str, expected: &str) -> Res {
    let canon = format!("int:{expected}");
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    assert_eq!(
        count_tuple_ops(&res.residual_module),
        (0, 0),
        "{name}: TupleMake/TupleGet remained in residual ZIR"
    );

    let oracle = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(oracle.kernel_canonical, canon);
    assert_eq!(oracle.jit_pre_pe_canonical, canon);
    assert_eq!(oracle.jit_post_pe_canonical, canon);
    assert_eq!(oracle.aot_canonical, canon);
    assert!(oracle.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, canon);
    assert_eq!(jit_out.live_objects, 0, "{name}: live_objects != 0");

    let exe = unique_tmp_path(name);
    let mut build_cfg = BuildConfig::new(exe.clone());
    build_cfg.strip = true;
    let _ = build_aot(&unit, &build_cfg)?;
    let elf_bytes = fs::read(&exe)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());

    let out = Command::new(&exe)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    let _ = fs::remove_file(&exe);
    assert!(out.status.success(), "{name}: AOT failed: {out:?}");
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), canon);
    eprintln!(
        "[4way] {name}: canonical={expected} stripped_elf={} B debug=0 rpaths=0 live_objects=0 tuples=(0,0)",
        audit.total_bytes
    );
    Ok(())
}

fn compile_pair(src: &str, fn_name: &str) -> Result<(JitModule, JitModule, SymId), Box<dyn Error>> {
    let unit = compile_source_with_mode(fn_name, src, CompileConfig::default(), DotAssign)?;
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing `{fn_name}`"))?;
    let jit_pre = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: false,
            atoms: unit.atoms,
        },
    )?;
    let jit_post = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok((jit_pre, jit_post, sym))
}

fn run_pmu_check(
    name: &str,
    jit: &JitModule,
    sym: SymId,
    small_n: usize,
    expect_bytes: Option<BytesExpectation>,
) -> Result<ScalingReport, Box<dyn Error>> {
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let rep = check_scaling(
        name,
        small_n,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out = jit.call_by_name_owned(sym, &mut ctx.borrow_mut(), &[arg]);
            assert!(out.is_ok(), "{name} failed: {:?}", out.err());
            if let Ok(w) = out {
                black_box(&w);
                let rel = ctx.borrow_mut().heap.release(w);
                assert!(rel.is_ok());
            }
        },
    )?;
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    if let Some(exp) = expect_bytes {
        rep.assert_bytes(exp)?;
    }
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{name} work {:.2}x > {:.2}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    eprintln!(
        "[gamma_tuple_split_nested_e2e] {}: metric={:?} work={:.2}x ({}->{}) bytes=({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large,
    );
    Ok(rep)
}

#[test]
fn e2e_4way_parity_and_zero_alloc_pmu_nested_decoders() -> Res {
    verify_4way_and_zero_tuples("dec_nested_23", NESTED_23_VAR_SRC, "316")?;
    verify_4way_and_zero_tuples("dec_nested_4", NESTED_4_VAR_SRC, "1120")?;

    let (pre23, post23, sym23) = compile_pair(NESTED_23_VAR_SRC, "dec_nested_23")?;
    let rep_pre23 = run_pmu_check("pre_pe_dec_nested_23", &pre23, sym23, 512, None)?;
    let rep_post23 = run_pmu_check(
        "post_pe_dec_nested_23",
        &post23,
        sym23,
        512,
        Some(BytesExpectation::ExpectZero),
    )?;
    eprintln!(
        concat!(
            "[speedup dec_nested_23 N=4096] Pre-PE: {} insns, {} B -> ",
            "Post-PE: {} insns, {} B ({:.2}x fewer insns)",
        ),
        rep_pre23.work_large,
        rep_pre23.bytes_large,
        rep_post23.work_large,
        rep_post23.bytes_large,
        (rep_pre23.work_large as f64) / (rep_post23.work_large.max(1) as f64),
    );

    let (pre4, post4, sym4) = compile_pair(NESTED_4_VAR_SRC, "dec_nested_4")?;
    let rep_pre4 = run_pmu_check("pre_pe_dec_nested_4", &pre4, sym4, 512, None)?;
    let rep_post4 = run_pmu_check(
        "post_pe_dec_nested_4",
        &post4,
        sym4,
        512,
        Some(BytesExpectation::ExpectZero),
    )?;
    eprintln!(
        concat!(
            "[speedup dec_nested_4 N=4096] Pre-PE: {} insns, {} B -> ",
            "Post-PE: {} insns, {} B ({:.2}x fewer insns)",
        ),
        rep_pre4.work_large,
        rep_pre4.bytes_large,
        rep_post4.work_large,
        rep_post4.bytes_large,
        (rep_pre4.work_large as f64) / (rep_post4.work_large.max(1) as f64),
    );
    Ok(())
}
