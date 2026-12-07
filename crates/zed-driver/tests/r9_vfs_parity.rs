//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//! JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols defined & undefined,
//! `0` host rpaths, `live_objects() == 0`) verifying `R9-02c/vfs-core` cost
//! policy & zero-copy window invariants alongside real `zed_rt::vfs` execution.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{AotOutputMode, COMPILER_SYMBOL_DENYLIST, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source,
    emit_aot_object, inspect_elf64, link_aot_object, run_zir_jit, verify_compiled_trace_order,
    verify_differential,
};
use zed_rt::vfs::{
    AccessHint, InflationBudgetConfig, MaterializationPlan, TempDirCap, VfsCachePolicy, VfsSlice,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed-r9-vfs-parity-{tag}-{}-{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn r9_vfs_policy_and_zero_copy_slice_4way_differential_parity() -> TestRes {
    // 1. Cross-check Zed decision model against live `zed_rt::vfs::VfsCachePolicy` & `VfsSlice`.
    let tmp = TempDirGuard::new("cap")?;
    let policy = VfsCachePolicy {
        mem_cache_threshold: 32_768,
        max_mem_cache_bytes: 1_048_576,
        max_spill_bytes: 4_194_304,
        temp_dir_cap: Some(TempDirCap::from_dir(&tmp.0)?),
    };
    let plan_code = |p: MaterializationPlan| match p {
        MaterializationPlan::ZeroCopySlice => 0,
        MaterializationPlan::StreamDirect => 1,
        MaterializationPlan::TransientMemCache => 2,
        MaterializationPlan::SpillTempFile => 3,
    };
    let p_stored =
        plan_code(policy.decide_materialization("a", true, 500_000, AccessHint::RandomAccess)?);
    let p_seq = plan_code(policy.decide_materialization(
        "b",
        false,
        16_384,
        AccessHint::SingleSequential,
    )?);
    let p_mem = plan_code(policy.decide_materialization(
        "c",
        false,
        16_384,
        AccessHint::RepeatedReads { expected_reads: 4 },
    )?);
    let p_spill = plan_code(policy.decide_materialization(
        "d",
        false,
        65_536,
        AccessHint::NestedContainer,
    )?);
    assert_eq!((p_stored, p_seq, p_mem, p_spill), (0, 1, 2, 3));

    let root_slice = VfsSlice::from_bytes(vec![7u8; 4096]);
    let child_slice = root_slice.subslice(100, 1024)?.subslice(24, 256)?;
    assert_eq!((child_slice.offset(), child_slice.len()), (124, 256));
    let _budget = InflationBudgetConfig::default();

    // 2. Execute the exact VFS materialization & zero-copy sub-slice algebra across all 4 tiers!
    let src = r#"
// Plan tags: 0=ZeroCopySlice, 1=StreamDirect, 2=TransientMemCache, 3=SpillTempFile
decide_vfs_plan(is_stored: bool, wants_reuse: bool, uncomp_len: int, threshold: int) -> int =
    if is_stored {
        0
    } else if !wants_reuse {
        1
    } else if uncomp_len <= threshold {
        2
    } else {
        3
    };

nested_subslice_offset(base_off: int, base_len: int, rel_off: int, sub_len: int) -> int =
    if rel_off >= 0 && sub_len >= 0 && rel_off + sub_len <= base_len {
        base_off + rel_off
    } else {
        -1
    };

main() -> (int, int, int, int, int) = {
    local p0 = decide_vfs_plan(true, true, 500000, 32768);
    local p1 = decide_vfs_plan(false, false, 16384, 32768);
    local p2 = decide_vfs_plan(false, true, 16384, 32768);
    local p3 = decide_vfs_plan(false, true, 65536, 32768);
    local off1 = nested_subslice_offset(0, 4096, 100, 1024);
    local off2 = nested_subslice_offset(off1, 1024, 24, 256);
    (p0, p1, p2, p3, off2)
};
"#;
    let expected = "tuple:(int:0,int:1,int:2,int:3,int:124)";

    let unit = compile_source("r9_vfs_parity.zed", src, CompileConfig::default())?;
    assert!(!unit.has_errors(), "compile errors: {:?}", unit.diagnostics);
    for use_res in [false, true] {
        let tr = verify_compiled_trace_order(&unit, use_res)?;
        assert!(tr.tier1_count + tr.tier2_count + tr.tier3_count > 0);
    }

    let rep = verify_differential("r9_vfs_parity", src, &OracleConfig::default())?;
    assert!(rep.max_check_executions <= 1);
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.jit_pre_pe_canonical, expected);
    assert_eq!(rep.jit_post_pe_canonical, expected);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let pre = run_zir_jit(
        &elab.module,
        &elab.rc_plan,
        unit.atoms,
        &unit.interner,
        &RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: false,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!((pre.live_objects, pre.canonical.as_str()), (0, expected));
    let res = unit.residual().ok_or("missing residual")?;
    let post = run_zir_jit(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        &unit.interner,
        &RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: true,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!((post.live_objects, post.canonical.as_str()), (0, expected));

    // Explicit stripped standalone AOT ELF check (< 1 MB, 0 compiler syms defined & undefined, 0 rpaths).
    let elf_tmp = TempDirGuard::new("elf")?;
    let exe_path = elf_tmp.0.join("r9_vfs_parity");
    let build_cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe_path)
    };
    let obj = emit_aot_object(&unit, &build_cfg)?;
    let linked = link_aot_object(&obj, &build_cfg)?;
    assert!(
        linked.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped ELF {} B >= {MAX_STANDALONE_AOT_BYTES}",
        linked.binary.size_bytes
    );
    let elf_bytes = fs::read(&linked.binary.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let lower = name.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !lower.contains(bad),
                "compiler symbol `{name}` matched denylist `{bad}`"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.binary.path).output()?;
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout)?.trim(), expected);
    eprintln!(
        "r9_vfs_parity: canonical={expected} aot_bytes={} syms_def={} syms_undef={} rpaths=0",
        linked.binary.size_bytes,
        info.defined.len(),
        info.undefined.len(),
    );
    Ok(())
}
