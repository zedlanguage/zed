//! ELF64 bounds/dedup, restitution size classification, toolchain `cc` check,
//! production AOT hygiene, oracle return-value/typed-canonical/range-step
//! checks, and method/multi-unit test-runner regression tests.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{AtomTable, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PortCaps, RunConfig,
    TargetBlockerStage, ToolchainReadiness, build_aot, compile_source, format_word_surface,
    inspect_elf64, run_tests_file, run_tests_source, size_source, validate_target_with_toolchain,
    verify_differential, verify_port_replay_parity, word_to_kernel,
};
use zed_intern::Interner;
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, PortOp, ZirType, plan_module_rc};

type TestRes = Result<(), Box<dyn Error>>;
static ELF_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempPkg(PathBuf);

impl TempPkg {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = ELF_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-elf-reg-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn write(&self, rel: &str, content: &str) -> Result<PathBuf, Box<dyn Error>> {
        let full = self.0.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&full, content)?;
        Ok(full)
    }
}

impl Drop for TempPkg {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn push_shdr(buf: &mut Vec<u8>, hdr: (u32, u32, u64), span: (u64, u64, u32, u64)) {
    let (name_off, sh_type, flags) = hdr;
    let (offset, size, link, entsize) = span;
    buf.extend_from_slice(&name_off.to_le_bytes());
    buf.extend_from_slice(&sh_type.to_le_bytes());
    buf.extend_from_slice(&flags.to_le_bytes());
    buf.extend_from_slice(&0u64.to_le_bytes());
    buf.extend_from_slice(&offset.to_le_bytes());
    buf.extend_from_slice(&size.to_le_bytes());
    buf.extend_from_slice(&link.to_le_bytes());
    buf.extend_from_slice(&0u32.to_le_bytes());
    buf.extend_from_slice(&1u64.to_le_bytes());
    buf.extend_from_slice(&entsize.to_le_bytes());
}

fn elf64_header(shoff: u64, shnum: u16, shstrndx: u16) -> Vec<u8> {
    let mut img = vec![0u8; 64];
    img[0..4].copy_from_slice(b"\x7fELF");
    img[4] = 2;
    img[5] = 1;
    img[6] = 1;
    img[40..48].copy_from_slice(&shoff.to_le_bytes());
    img[58..60].copy_from_slice(&64u16.to_le_bytes());
    img[60..62].copy_from_slice(&shnum.to_le_bytes());
    img[62..64].copy_from_slice(&shstrndx.to_le_bytes());
    img
}

#[test]
fn elf64_rejects_oob_sections_bad_symtabs_and_deduplicates_dynsym_symtab() -> TestRes {
    // 1. Section with offset + size > file len must fail closed (never inflate reported bytes).
    let mut bad_sec = elf64_header(64, 2, 0);
    push_shdr(&mut bad_sec, (0, 0, 0), (0, 0, 0, 0));
    push_shdr(&mut bad_sec, (0, 1, 0x6), (64, 10_000_000, 0, 0));
    assert!(inspect_elf64(&bad_sec).is_err());

    // 2. Truncated/misaligned SHT_SYMTAB (entsize < 24 or non-multiple size) must fail closed.
    let mut bad_sym = elf64_header(64, 3, 1);
    push_shdr(&mut bad_sym, (0, 0, 0), (0, 0, 0, 0));
    push_shdr(&mut bad_sym, (0, 3, 0), (64, 4, 0, 0));
    push_shdr(&mut bad_sym, (0, 2, 0), (64, 24, 1, 8));
    assert!(inspect_elf64(&bad_sym).is_err());

    // 3. Duplicate symbol across .symtab and .dynsym deduplicates to one entry.
    let strtab = b"\0.text\0.strtab\0.symtab\0.dynsym\0main\0";
    let str_off = 64u64;
    let sym_off = str_off + strtab.len() as u64;
    let mut sym_ent = [0u8; 24];
    // Name "main" starts at offset 31 in `strtab`.
    sym_ent[0..4].copy_from_slice(&31u32.to_le_bytes());
    sym_ent[4] = 0x12; // GLOBAL | STT_FUNC
    sym_ent[6..8].copy_from_slice(&2u16.to_le_bytes()); // section #2 (.text)
    sym_ent[16..24].copy_from_slice(&48u64.to_le_bytes());

    let shoff = sym_off + 24;
    let mut img = elf64_header(shoff, 5, 1);
    img.extend_from_slice(strtab);
    img.extend_from_slice(&sym_ent);
    push_shdr(&mut img, (0, 0, 0), (0, 0, 0, 0));
    push_shdr(&mut img, (7, 3, 0), (str_off, strtab.len() as u64, 0, 0));
    push_shdr(&mut img, (1, 1, 0x6), (str_off, 16, 0, 0));
    push_shdr(&mut img, (15, 2, 0), (sym_off, 24, 1, 24));
    push_shdr(&mut img, (23, 11, 0), (sym_off, 24, 1, 24));

    let parsed = inspect_elf64(&img)?;
    let main_entries: Vec<_> = parsed.defined.iter().filter(|s| s.name == "main").collect();
    assert_eq!(
        main_entries.len(),
        1,
        "expected deduplicated main symbol: {main_entries:?}"
    );
    assert_eq!(main_entries[0].size, 48);
    Ok(())
}

#[test]
fn size_classifies_restitute_companions_and_targets_requires_cc() -> TestRes {
    // Module with fallible function taking owned heap array generates `zed_fn_*_rest`.
    let src = "\
check_head(xs: [int], flag: bool) -> int | #bad =
    if flag { len(xs) } else { #bad };
main() -> int = {
    local a = [1, 2, 3];
    (check_head(a, false) else #bad -> len(a))
};
";
    let rep = size_source("rest_size.zed", src)?;
    let rest_items: Vec<_> = rep
        .items
        .iter()
        .filter(|i| i.symbol.ends_with("_rest"))
        .collect();
    for item in &rest_items {
        assert_ne!(
            item.category, "other",
            "restitution companion misclassified as other: {item:?}"
        );
        assert!(item.display_name.contains("(restitute)"), "{item:?}");
    }

    // Toolchain readiness must require `cc` (even if `ld.lld` is present).
    let lld_only = ToolchainReadiness {
        host_arch: "x86_64",
        host_os: "linux",
        active_linker: "ld.lld",
        lld: true,
        mold: false,
        cc: false,
        wasm_ld: false,
        mlir_opt: false,
        verilator: false,
    };
    let err = validate_target_with_toolchain("cpu", Some("cranelift"), &lld_only);
    match err {
        Err(blocker) => assert_eq!(blocker.stage, TargetBlockerStage::Toolchain),
        Ok(spec) => {
            return Err(format!("expected Toolchain blocker without cc, got {spec:?}").into());
        }
    }
    Ok(())
}

#[test]
fn production_aot_hygiene_oracle_return_parity_and_stepped_range_rejection() -> TestRes {
    let pkg = TempPkg::new("aot_hygiene")?;
    let unit = compile_source("ok.zed", "main() -> int = 42;\n", CompileConfig::default())?;
    let out_bin = pkg.0.join("ok_bin");
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    assert!(built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    // Strict < 1_000_000 boundary check.
    let bin_bytes = fs::read(&out_bin)?;
    assert!(
        check_standalone_elf(
            &bin_bytes,
            &[],
            Some(MAX_STANDALONE_AOT_BYTES.saturating_sub(1))
        )
        .is_ok()
    );

    // Path-traversal tag in differential oracle is safely sanitized.
    let rep_set = verify_differential(
        "../weird/set_tag",
        "main() -> Set(int) = Set(1, 2);\n",
        &OracleConfig::default(),
    )?;
    assert_eq!(rep_set.kernel_canonical, "set:{int:1,int:2}");
    assert_eq!(rep_set.kernel_canonical, rep_set.jit_post_pe_canonical);
    assert_eq!(rep_set.kernel_canonical, rep_set.aot_canonical);

    let rep_arr = verify_differential(
        "arr_typed",
        "main() -> [int] = [1, 2, 3];\n",
        &OracleConfig::default(),
    )?;
    assert_eq!(rep_arr.kernel_canonical, "array:[int:1,int:2,int:3]");
    assert_eq!(rep_arr.kernel_canonical, rep_arr.aot_canonical);

    // Stepped runtime range (`step != 1`) fails closed in `word_to_kernel` and formats step.
    let mut rt = RtContext::default();
    let interner = Interner::new();
    let stepped = rt.heap.alloc_range_owned(0, 10, 2, false)?;
    let stepped_r = stepped.as_ref(&rt.heap)?;
    assert!(word_to_kernel(&rt, stepped_r).is_err());
    assert_eq!(
        format_word_surface(&rt, stepped_r, &interner),
        "0..<10 by 2"
    );
    rt.heap.release(stepped)?;
    assert_eq!(rt.heap.live_objects(), 0);

    // Multi-payload atom `#pair(1, 2)` stays distinct from single-tuple `#pair((1, 2))`.
    let mut atom_int = Interner::new();
    let pair_sym = atom_int.intern("pair");
    let multi = zed_kernel::Value::Atom {
        name: pair_sym,
        payload: vec![
            zed_kernel::Value::Int(zed_num::Int::from(1)),
            zed_kernel::Value::Int(zed_num::Int::from(2)),
        ],
    };
    let single_tup = zed_kernel::Value::Atom {
        name: pair_sym,
        payload: vec![zed_kernel::Value::Tuple(vec![
            zed_kernel::Value::Int(zed_num::Int::from(1)),
            zed_kernel::Value::Int(zed_num::Int::from(2)),
        ])],
    };
    let w_multi = zed_driver::kernel_to_word(&mut rt, &multi)?;
    let w_tup = zed_driver::kernel_to_word(&mut rt, &single_tup)?;
    let r_multi = w_multi.as_ref(&rt.heap)?;
    let r_tup = w_tup.as_ref(&rt.heap)?;
    assert_ne!(
        zed_driver::format_word_canonical(&rt, r_multi),
        zed_driver::format_word_canonical(&rt, r_tup)
    );
    assert_eq!(format_word_surface(&rt, r_multi, &atom_int), "#pair(1, 2)");
    assert_eq!(format_word_surface(&rt, r_tup, &atom_int), "#pair((1, 2))");
    assert_eq!(word_to_kernel(&rt, r_multi)?, multi);
    assert_eq!(word_to_kernel(&rt, r_tup)?, single_tup);
    rt.heap.release(w_multi)?;
    rt.heap.release(w_tup)?;
    assert_eq!(rt.heap.live_objects(), 0);

    // Deterministic port replay parity verifies exact AOT return value (`int:42`).
    let mut p_int = Interner::new();
    let atoms = AtomTable::from_interner(&mut p_int);
    let stdout_sym = p_int.intern("stdout");
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, rid, _) = b.begin_function(p_int.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, tok) = b.emit_const(rid, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, msg) = b.emit_const(
        rid,
        ConstVal::Str("hello-port\n".to_owned()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (_, _s1) = b.emit_port_call(
        rid,
        stdout_sym,
        PortOp::Push,
        &[tok, msg],
        &[EdgeFact::typed(ZirType::State(stdout_sym))],
        sp,
    )?;
    let (_, ans) = b.emit_const(
        rid,
        ConstVal::Int(zed_num::Int::from(42)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(rid, &[ans])?;
    let module = b.finish();
    let rc_plan = plan_module_rc(&module)?;
    let caps = PortCaps {
        stdout: true,
        ..PortCaps::default()
    };
    let port_rep =
        verify_port_replay_parity("det_port_ret", &module, &rc_plan, atoms, &p_int, caps)?;
    assert_eq!(port_rep.stdout, b"hello-port\n");
    assert_eq!(port_rep.events_verified, 1);
    Ok(())
}

#[test]
fn test_runner_executes_method_test_tables_and_multi_unit_files() -> TestRes {
    let src = "\
struct Pt { x: int }
Pt.get() -> int = this.x
test { Pt(x: 7) -> 7, Pt(x: 3) -> 99 }
Pt.add(k: int) -> int = this.x + k
test { (Pt(x: 5), 4) -> 9 }
";
    let rep = run_tests_source("methods.zed", src, &RunConfig::default())?;
    assert_eq!(rep.cases.len(), 3);
    assert_eq!((rep.passed, rep.failed), (2, 1));
    assert!(rep.cases.iter().any(|c| c.name == "Pt.get[0]" && c.passed));
    assert!(rep.cases.iter().any(|c| c.name == "Pt.get[1]" && !c.passed));
    assert!(rep.cases.iter().any(|c| c.name == "Pt.add[0]" && c.passed));

    // Multi-unit test file importing helper unit.
    let pkg = TempPkg::new("multi_unit_test")?;
    pkg.write("zed.manifest", "version = \"0.1.0\";\n")?;
    pkg.write("math.zed", "triple(x: int) -> int = x * 3;\n")?;
    let main_p = pkg.write(
        "main.zed",
        "\
import math.{triple};
struct Box { v: int }
Box.scaled(k: int) -> int = triple(this.v) + k
test { (Box(v: 4), 1) -> 13 }
test_triple() -> bool = triple(7) == 21;
",
    )?;
    let ws_rep = run_tests_file(&main_p, &RunConfig::default())?;
    assert_eq!((ws_rep.passed, ws_rep.failed), (2, 0));
    Ok(())
}
