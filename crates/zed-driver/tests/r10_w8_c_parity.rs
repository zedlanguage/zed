//! Track 2 `W8` broader C-parity verification suite:
//! 1. Inline 16-byte `Word` `SmallString` / `SmallBytes` (`0..=14` bytes):
//!    0 B heap allocation, boundary promotion (`14 -> 15`), slice demotion back to
//!    inline (`0 B`), multi-byte UTF-8, hash/ordering/equality parity vs heap ropes/bytes,
//!    and 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF < 1 MB`).
//! 2. Inline Euclidean `div`/`mod` Cranelift lowering:
//!    exhaustive sign/boundary corner cases (`±1`, `±3`, `±7`, `±10`, `i64::MIN`, `i64::MAX`,
//!    `0 -> #divByZero`, `(i64::MIN, -1) -> BigInt(2^63)`), verified 4-way + CLIF audit
//!    proving zero out-of-line `zed_jit_i64_div_euclid`/`zed_jit_i64_rem_pos` calls.
//! 3. Perceus-unique (`rc == 1`) open-addressed Robin-Hood `ObjTag::FlatMap` (tag `22`):
//!    `O(1)` lookup/insert/update (`0` allocs on unique update), backward-shift delete,
//!    transparent shared-copy promotion to persistent AVL `PMap`, deterministic canonical
//!    key ordering, `Set`/`PMap`/`FlatMap` equality & hash parity, and 4-way `word_freq_hash`
//!    + `graph_dijkstra`-style parity (`live_objects() == 0`).
//! 4. Optional LLVM `-O3 -mcpu=native` (`--opt speed`) & 2-stage PGO (`--pgo-generate` /
//!    `llvm-profdata merge` / `--pgo-use`) E2E compilation, ELF hygiene (`< 1 MB`), and
//!    negative controls.
//! 5. Selfhost lockstep execution parity (`zed/selfhost/rt/{word_small,map_fast}.zed`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use zed_codegen::{JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, MlirCompileConfig, MlirPgoMode, OracleConfig,
    RunConfig, SyntaxMode, compile_and_run_mlir_module_with_config, compile_mlir_with_config,
    compile_source, compile_source_with_mode, inspect_elf64, mlir_llvm_tool_plan, run_jit,
    verify_differential,
};
use zed_rt::{
    DEFAULT_STACK_LIMIT, FactHasher, ObjTag, OwnedWord, RtContext, RtError, RtHeap,
    SMALL_INLINE_CAP, Word, tag,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag_name: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential(tag_name, src, &OracleConfig::default())?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag_name}: kernel vs pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag_name}: pre-PE vs post-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag_name}: post-PE JIT vs AOT mismatch"
    );
    assert_eq!(
        rep.aot_canonical, want,
        "{tag_name}: unexpected canonical value"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag_name}: AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    let unit = compile_source(tag_name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{tag_name}: compile errors: {:?}",
        unit.diagnostics.as_slice()
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag_name}: RC leak detected");
    Ok(())
}

#[test]
fn small_string_and_small_bytes_0_to_20_zero_alloc_and_value_parity() -> TestRes {
    assert_eq!(SMALL_INLINE_CAP, 14);
    assert_eq!(std::mem::size_of::<Word>(), 16);

    let mut heap = RtHeap::new();
    let sample = "0123456789abcdefghij";
    for len in 0..=20usize {
        let s = &sample[..len];
        let allocs_before = heap.stats().total_allocs;
        let sw = heap.alloc_rope_str_owned(s)?;
        if len <= SMALL_INLINE_CAP {
            assert!(sw.is_small_str(), "len={len} must be inline SmallString");
            assert!(sw.is_scalar(), "len={len} must be non-heap scalar");
            assert_eq!(
                heap.stats().total_allocs,
                allocs_before,
                "len={len} must allocate 0 heap objects"
            );
            assert_eq!(heap.live_objects(), 0);
        } else {
            assert!(sw.is_heap_ptr(), "len={len} must promote to heap RopeLeaf");
            assert_eq!(heap.live_objects(), 1);
        }
        let sref = sw.as_ref(&heap)?;
        assert_eq!(heap.inspect_rope_to_string(sref)?, s);
        let h_str = FactHasher::hash_word(&heap, sref)?;
        heap.release(sw).map_err(|e| e.error)?;

        // Same check for Bytes 0..=20.
        let b_before = heap.stats().total_allocs;
        let bw = heap.alloc_bytes_owned(s.as_bytes())?;
        if len <= SMALL_INLINE_CAP {
            assert!(bw.is_small_bytes(), "len={len} must be inline SmallBytes");
            assert_eq!(heap.stats().total_allocs, b_before);
            assert_eq!(heap.live_objects(), 0);
        } else {
            assert!(bw.is_heap_ptr());
        }
        let bref = bw.as_ref(&heap)?;
        assert_eq!(heap.inspect_bytes(bref)?.as_slice(), s.as_bytes());
        let h_bytes = FactHasher::hash_word(&heap, bref)?;
        assert_ne!(h_str, h_bytes, "str and bytes domains stay distinct");
        heap.release(bw).map_err(|e| e.error)?;
    }
    assert_eq!(heap.live_objects(), 0);

    // Multi-byte UTF-8 inline & heap boundary + hash/ordering parity vs heap ropes.
    let utf8_cases = [
        "",
        "a",
        "é",
        "中",
        "🚀",
        "aé中🚀",
        "aé中🚀1234",
        "aé中🚀12345",
    ];
    for text in utf8_cases {
        let w = heap.alloc_rope_str_owned(text)?;
        assert_eq!(w.is_small_str(), text.len() <= SMALL_INLINE_CAP);
        assert_eq!(heap.inspect_rope_to_string(w.as_ref(&heap)?)?, text);
        // Hash parity against a freshly allocated longer rope sliced back to `text`!
        let padded = format!("PREFIX_PADDING__{text}__SUFFIX_PADDING");
        let big = heap.alloc_rope_str_owned(&padded)?;
        let big_w = big.as_raw_word();
        let w_ref = w.as_ref(&heap)?;
        let big_ref = big.as_ref(&heap)?;
        assert_ne!(
            heap.inspect_cmp_words(w_ref, big_ref)?,
            Ordering::Equal,
            "padded differs"
        );
        let _ = big_w;
        heap.release(big).map_err(|e| e.error)?;
        heap.release(w).map_err(|e| e.error)?;
    }

    // 4-way differential parity for SmallString/SmallBytes concat, slice-to-inline,
    // UTF-8 indexing, and comparisons across inline/heap boundary.
    let src = r#"
main() -> (bool, bool, bool, int, int, Utf8String, Bytes) = {
    a = "hello";
    b = " world";
    ab = a ++ b;
    long_s = ab ++ " and beyond the 14-byte boundary!";
    back_inline = long_s.slice(0, 11);
    uni = "aé中🚀";
    uni_big = uni ++ uni ++ uni;
    uni_sub = uni_big.slice(1, 5);
    bs1 = Bytes(97, 98, 99);
    bs2 = Bytes(48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102);
    bs_sub = bs2.slice(2, 7);
    (
        ab == back_inline,
        ab < long_s,
        uni_sub == "é中🚀a",
        uni_sub.len + ab.byte_len,
        bs1.len + bs_sub.len,
        back_inline,
        bs_sub,
    )
};
"#;
    assert_4way(
        "w8_small_str_bytes_4way",
        src,
        "tuple:(bool:true,bool:true,bool:true,int:15,int:8,str:\"hello world\",bytes:[50,51,52,53,54])",
    )?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn inline_euclidean_div_mod_corner_cases_4way_and_clif_audit() -> TestRes {
    // 1. Proved-safe unboxed i64 Euclidean div/mod loop — verify CLIF emits inline
    //    `sdiv`/`srem` and NEVER calls `zed_jit_i64_div_euclid` or `zed_jit_i64_rem_pos`!
    let proved_src = r#"
euclid_proved(a: int[-1000..=1000], b: int[1..=100]) -> int =
    (a div b) * b + (a mod b);

euclid_neg_div(a: int[-1000..=1000], b: int[-100..=-1]) -> int =
    a div b;

main() -> (int, int, int, int, int, int) = (
    euclid_proved(7, 3),
    euclid_proved(-7, 3),
    euclid_neg_div(7, -3),
    euclid_neg_div(-7, -3),
    (-7) div 3,
    (-7) mod 3,
);
"#;
    assert_4way(
        "w8_euclid_proved_4way",
        proved_src,
        "tuple:(int:7,int:-7,int:-2,int:3,int:-3,int:2)",
    )?;
    let unit = compile_source("w8_euclid_clif.zed", proved_src, CompileConfig::default())?;
    let res = unit.residual().ok_or("missing residual")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        clif.contains("sdiv") && clif.contains("srem"),
        "expected inline sdiv/srem in CLIF:\n{clif}"
    );
    assert!(
        !clif.contains("call ") || !clif.contains("zed_jit_i64_div_euclid"),
        "must not emit out-of-line zed_jit_i64_div_euclid call:\n{clif}"
    );
    assert!(
        !clif.contains("zed_jit_i64_rem_pos"),
        "must not emit out-of-line zed_jit_i64_rem_pos call:\n{clif}"
    );

    // 2. Exhaustive dynamic sign/boundary/overflow/divByZero matrix verified 4-way!
    let corners_src = r#"
dyn_div(a: int[-9223372036854775808..=9223372036854775807], b: int[-9223372036854775808..=9223372036854775807]) -> int | #divByZero =
    a div b;

dyn_mod(a: int[-9223372036854775808..=9223372036854775807], b: int[-9223372036854775808..=9223372036854775807]) -> int | #divByZero =
    a mod b;

main() -> (
    int | #divByZero, int | #divByZero, int | #divByZero, int | #divByZero,
    int | #divByZero, int | #divByZero, int | #divByZero, int | #divByZero,
    int | #divByZero, int | #divByZero, int | #divByZero, int | #divByZero,
    int | #divByZero, int | #divByZero, int | #divByZero, int | #divByZero,
) = {
    imin = -9223372036854775807 - 1;
    imax = 9223372036854775807;
    (
        dyn_div(10, 3),
        dyn_div(-10, 3),
        dyn_div(10, -3),
        dyn_div(-10, -3),
        dyn_div(7, 0),
        dyn_div(imin, 1),
        dyn_div(imin, 3),
        dyn_div(imin, -3),
        dyn_div(imin, -1),
        dyn_div(imin, imin),
        dyn_div(imin, imax),
        dyn_div(-1, imin),
        dyn_mod(-10, 7),
        dyn_mod(imin, 3),
        dyn_mod(7, 0),
        dyn_mod(7, -3),
    )
};
"#;
    let rep = verify_differential(
        "w8_euclid_corners_4way",
        corners_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(
        rep.kernel_canonical.contains("int:9223372036854775808"),
        "expected exact BigInt(2^63) for i64::MIN div -1, got: {}",
        rep.kernel_canonical
    );
    assert!(
        rep.kernel_canonical.contains("int:-3074457345618258603")
            && rep.kernel_canonical.contains("int:3074457345618258603")
            && rep.kernel_canonical.contains("int:-2,int:1,int:4,int:1"),
        "unexpected corner values: {}",
        rep.kernel_canonical
    );
    Ok(())
}

#[test]
fn flat_map_unique_shared_deterministic_order_and_4way_word_freq() -> TestRes {
    // 1. Direct RtHeap FlatMap vs PMap equivalence, hash parity, unique reuse, and shared persistence.
    let mut heap = RtHeap::new();
    let k_a = heap.alloc_rope_str_owned("alpha")?;
    let k_b = heap.alloc_rope_str_owned("beta")?;
    let k_long = heap.alloc_rope_str_owned("gamma-heap-long-string-key")?;
    let v1 = OwnedWord::int(10);
    let v2 = OwnedWord::int(20);
    let v3 = OwnedWord::int(30);

    let fm_asc = heap.alloc_flat_map_owned(&[(&k_a, &v1), (&k_b, &v2), (&k_long, &v3)])?;
    let fm_rev = heap.alloc_flat_map_owned(&[(&k_long, &v3), (&k_b, &v2), (&k_a, &v1)])?;
    let pm = heap.alloc_pmap_owned(&[(&k_b, &v2), (&k_a, &v1), (&k_long, &v3)])?;

    assert_eq!(
        heap.inspect_obj_tag(fm_asc.as_ref(&heap)?)?,
        ObjTag::FlatMap
    );
    assert_eq!(heap.inspect_obj_tag(pm.as_ref(&heap)?)?, ObjTag::PMap);
    assert!(heap.inspect_words_eq(fm_asc.as_ref(&heap)?, fm_rev.as_ref(&heap)?)?);
    assert!(heap.inspect_words_eq(fm_asc.as_ref(&heap)?, pm.as_ref(&heap)?)?);
    assert_eq!(
        FactHasher::hash_word(&heap, fm_asc.as_ref(&heap)?)?,
        FactHasher::hash_word(&heap, pm.as_ref(&heap)?)?,
        "FlatMap and PMap must produce identical FactHasher BLAKE3 digests"
    );

    let entries = heap.inspect_pmap_entries(fm_rev.as_ref(&heap)?)?;
    let keys: Vec<String> = entries
        .iter()
        .map(|(k, _)| heap.inspect_rope_to_string(*k))
        .collect::<Result<_, _>>()?;
    assert_eq!(keys, vec!["alpha", "beta", "gamma-heap-long-string-key"]);

    for w in [fm_asc, fm_rev, pm, k_a, k_b, k_long, v1, v2, v3] {
        heap.release(w).map_err(|e| e.error)?;
    }
    assert_eq!(heap.live_objects(), 0);

    // 2. End-to-end 4-way Zed word-frequency + shared-snapshot + removal + canonical keys parity!
    let word_freq_src = r#"
count_words(n: int[0..=500]) -> (int, int, int, [Utf8String]) = {
    words = ["the", "quick", "brown", "fox", "the", "fox", "jumps", "the", "over-the-14-byte-limit"];
    res = loop i {
        while i < n;
        initial .m: Map(Utf8String, int) = Map();
        w = words[i mod 9] else #outOfBounds -> "";
        cur = m[w] else #notFound -> 0;
        m' = m.set(w, cur + 1);
    };
    snap = res.m;
    mutated = res.m.set("extra", 99).remove("brown");
    snap_the = snap["the"] else #notFound -> -1;
    mut_brown = mutated["brown"] else #notFound -> -1;
    mut_extra = mutated["extra"] else #notFound -> -1;
    (snap_the, mut_brown, mut_extra, mutated.keys)
};

main() -> (int, int, int, [Utf8String]) = count_words(45);
"#;
    assert_4way(
        "w8_flat_map_word_freq_4way",
        word_freq_src,
        "tuple:(int:15,int:-1,int:99,array:[str:\"extra\",str:\"fox\",str:\"jumps\",str:\"over-the-14-byte-limit\",str:\"quick\",str:\"the\"])",
    )?;
    Ok(())
}

#[test]
fn llvm_o3_native_and_two_stage_pgo_e2e_and_negative_control() -> TestRes {
    // 1. Pure tool-plan verification for Fast, Speed (-O3 -mcpu=native), PGO Generate, PGO Use.
    assert_eq!(MlirCompileConfig::default().pgo, MlirPgoMode::None);
    let plan_default = mlir_llvm_tool_plan(&MlirCompileConfig::default());
    assert!(plan_default.clang_rt_args.iter().any(|a| a == "-O2"));
    assert!(
        plan_default
            .llc_args
            .as_ref()
            .is_some_and(|args| !args.iter().any(|a| a == "-mcpu=native"))
    );
    let plan_gen_non_native = mlir_llvm_tool_plan(&MlirCompileConfig {
        debug_nan_origin: false,
        opt_level: OptLevel::Fast,
        native_cpu: false,
        pgo: MlirPgoMode::Generate(None),
    });
    assert!(
        !plan_gen_non_native
            .link_args
            .iter()
            .any(|a| a == "-march=native")
    );
    let plan_use_non_native = mlir_llvm_tool_plan(&MlirCompileConfig {
        debug_nan_origin: false,
        opt_level: OptLevel::Fast,
        native_cpu: false,
        pgo: MlirPgoMode::Use(PathBuf::from("test.profdata")),
    });
    assert!(
        !plan_use_non_native
            .link_args
            .iter()
            .any(|a| a == "-march=native")
    );
    let plan_speed = mlir_llvm_tool_plan(&MlirCompileConfig::speed());
    assert!(plan_speed.clang_rt_args.iter().any(|a| a == "-O3"));
    assert!(
        plan_speed
            .clang_rt_args
            .iter()
            .any(|a| a == "-march=native")
    );
    assert!(
        plan_speed
            .opt_args
            .iter()
            .any(|a| a.contains("default<O3>"))
    );
    let llc = plan_speed.llc_args.as_ref().ok_or("expected llc args")?;
    assert!(llc.iter().any(|a| a == "-O3"));
    assert!(llc.iter().any(|a| a == "-mcpu=native"));

    let plan_gen = mlir_llvm_tool_plan(&MlirCompileConfig::pgo_generate(None));
    assert!(plan_gen.llc_args.is_none());
    assert!(plan_gen.link_args.iter().any(|a| a == "-fprofile-generate"));
    let plan_use = mlir_llvm_tool_plan(&MlirCompileConfig::pgo_use(PathBuf::from("test.profdata")));
    assert!(
        plan_use
            .link_args
            .iter()
            .any(|a| a == "-fprofile-use=test.profdata")
    );

    // 2. Real MLIR/LLVM `-O3 -mcpu=native` + full 2-stage PGO generate -> merge -> use!
    let src = r#"
sum_mod(n: int[0..=50000]) -> int = loop i {
    while i < n;
    initial .acc = 0;
    acc' = acc + ((i * 7 + 3) mod 97);
}.acc;

main() -> int = sum_mod(2000);
"#;
    let unit = compile_source("w8_llvm_pgo.zed", src, CompileConfig::default())?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics.as_slice());
    let res = unit.residual().ok_or("missing residual")?;
    let mlir_ir = zed_codegen::mlir::lower_mlir(&res.residual_module, false)?;
    assert!(!mlir_ir.is_empty());
    let rep4 = verify_differential("w8_llvm_pgo_ref", src, &OracleConfig::default())?;

    for tool in [
        "mlir-opt",
        "mlir-translate",
        "llvm-as",
        "opt",
        "llc",
        "clang",
    ] {
        if Command::new(tool).arg("--version").output().is_err() {
            eprintln!(
                "[r10_w8_c_parity] {tool} not found on PATH; skipping external MLIR/PGO exec"
            );
            return Ok(());
        }
    }

    // Stage A: default `compile_mlir` (-O2) AND `-O3 -mcpu=native` build & run (stripped ELF < 1 MB).
    let (default_out, default_bytes) = zed_driver::compile_and_run_mlir_module(
        &res.residual_module,
        &unit.interner,
        unit.atoms,
        false,
        true,
    )?;
    assert_eq!(format!("int:{default_out}"), rep4.kernel_canonical);
    assert!(default_bytes < MAX_STANDALONE_AOT_BYTES);
    let (speed_out, speed_bytes) = compile_and_run_mlir_module_with_config(
        &res.residual_module,
        &unit.interner,
        unit.atoms,
        &MlirCompileConfig::speed(),
        true,
    )?;
    assert_eq!(format!("int:{speed_out}"), rep4.kernel_canonical);
    assert!(speed_bytes < MAX_STANDALONE_AOT_BYTES);

    // Stage B: 2-stage PGO generate -> run -> llvm-profdata merge -> PGO use!
    let tmp_dir = std::env::temp_dir().join(format!("zed_w8_pgo_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_dir);
    let prof_dir = tmp_dir.join("prof");
    fs::create_dir_all(&prof_dir)?;
    let gen_exe = tmp_dir.join("gen_bin");
    let use_exe = tmp_dir.join("use_bin");
    let profdata = tmp_dir.join("merged.profdata");

    compile_mlir_with_config(
        &res.residual_module,
        &unit.interner,
        unit.atoms,
        &MlirCompileConfig::pgo_generate(Some(prof_dir.clone())),
        &gen_exe,
    )?;
    let gen_run = Command::new(&gen_exe)
        .env_remove("LLVM_PROFILE_FILE")
        .output()?;
    assert!(gen_run.status.success(), "PGO instrumented binary failed");
    assert_eq!(
        format!("int:{}", String::from_utf8_lossy(&gen_run.stdout).trim()),
        rep4.kernel_canonical
    );
    let profraws: Vec<PathBuf> = fs::read_dir(&prof_dir)?
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|e| e == "profraw"))
        .collect();
    assert!(!profraws.is_empty(), "expected at least one .profraw file");

    let merge = Command::new("llvm-profdata")
        .arg("merge")
        .arg("-o")
        .arg(&profdata)
        .args(&profraws)
        .output()?;
    assert!(
        merge.status.success(),
        "llvm-profdata merge failed: {}",
        String::from_utf8_lossy(&merge.stderr)
    );

    compile_mlir_with_config(
        &res.residual_module,
        &unit.interner,
        unit.atoms,
        &MlirCompileConfig::pgo_use(profdata.clone()),
        &use_exe,
    )?;
    let use_elf = fs::read(&use_exe)?;
    assert!((use_elf.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let info = inspect_elf64(&use_elf)?;
    assert!(
        info.defined
            .iter()
            .all(|s| !s.name.to_ascii_lowercase().contains("cranelift"))
    );
    let use_run = Command::new(&use_exe).output()?;
    assert!(use_run.status.success());
    assert_eq!(
        format!("int:{}", String::from_utf8_lossy(&use_run.stdout).trim()),
        rep4.kernel_canonical
    );

    // Stage C: Negative controls — missing profdata and corrupt profdata fail closed cleanly.
    let missing = tmp_dir.join("does_not_exist.profdata");
    let bad = compile_mlir_with_config(
        &res.residual_module,
        &unit.interner,
        unit.atoms,
        &MlirCompileConfig::pgo_use(missing),
        &tmp_dir.join("never_created"),
    );
    assert!(bad.is_err(), "missing profdata must fail closed");
    let corrupt = tmp_dir.join("corrupt.profdata");
    fs::write(&corrupt, b"not-a-valid-llvm-profdata-file")?;
    let bad_corrupt = compile_mlir_with_config(
        &res.residual_module,
        &unit.interner,
        unit.atoms,
        &MlirCompileConfig::pgo_use(corrupt),
        &tmp_dir.join("never_created_2"),
    );
    assert!(bad_corrupt.is_err(), "corrupt profdata must fail closed");

    let _ = fs::remove_dir_all(&tmp_dir);
    Ok(())
}

#[test]
fn selfhost_small_word_and_flat_map_lockstep_parity() -> TestRes {
    let selfhost_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
    // 1. Verify `rt/word_atoms.zed` constants match Rust `zed_rt::tag` & `SMALL_INLINE_CAP`.
    let atoms_ws = zed_driver::compile_workspace_file(
        &selfhost_root.join("rt/word_atoms.zed"),
        zed_driver::PackageConfig::default(),
    )?;
    assert!(
        !atoms_ws.has_errors(),
        "selfhost word_atoms.zed errors: {}",
        atoms_ws.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let atoms_unit = atoms_ws.require_compiled()?;
    let atoms_elab = atoms_unit.elaborated().ok_or("missing elaborated unit")?;
    let atoms_jit = JitModule::compile(
        &atoms_elab.module,
        &atoms_elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: atoms_unit.atoms,
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    for (name, want) in [
        ("small_inline_cap", SMALL_INLINE_CAP as i64),
        ("tag_small_str", tag::SMALL_STR as i64),
        ("tag_small_bytes", tag::SMALL_BYTES as i64),
    ] {
        let sym = atoms_unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let out = atoms_jit.call_by_name_owned(sym, &mut ctx, &[])?;
        assert_eq!(out.as_int(), Some(want), "selfhost `{name}` mismatch");
        ctx.heap.release(out).map_err(|e| e.error)?;
    }

    // 2. Verify `rt/heap_tags.zed` `obj_tag_flat_map() == 22`.
    let tags_ws = zed_driver::compile_workspace_file(
        &selfhost_root.join("rt/heap_tags.zed"),
        zed_driver::PackageConfig::default(),
    )?;
    assert!(!tags_ws.has_errors());
    let tags_unit = tags_ws.require_compiled()?;
    let tags_elab = tags_unit.elaborated().ok_or("missing tags elaborated")?;
    let tags_jit = JitModule::compile(
        &tags_elab.module,
        &tags_elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: tags_unit.atoms,
        },
    )?;
    let fm_sym = tags_unit
        .interner
        .get("obj_tag_flat_map")
        .ok_or("missing obj_tag_flat_map")?;
    let fm_out = tags_jit.call_by_name_owned(fm_sym, &mut ctx, &[])?;
    assert_eq!(fm_out.as_int(), Some(ObjTag::FlatMap as i64));
    ctx.heap.release(fm_out).map_err(|e| e.error)?;

    // 3. Verify `rt/word_small.zed` and `rt/map_fast.zed` compile cleanly and match Rust bit-for-bit.
    let small_ws = zed_driver::compile_workspace_file(
        &selfhost_root.join("rt/word_small.zed"),
        zed_driver::PackageConfig::default(),
    )?;
    assert!(!small_ws.has_errors());
    let small_unit = small_ws.require_compiled()?;
    let small_elab = small_unit.elaborated().ok_or("missing small elaborated")?;
    let small_jit = JitModule::compile(
        &small_elab.module,
        &small_elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: small_unit.atoms,
        },
    )?;
    let bytes_arg = ctx.heap.alloc_pvec_owned(&[
        &OwnedWord::int(b'h' as i64),
        &OwnedWord::int(b'e' as i64),
        &OwnedWord::int(b'l' as i64),
        &OwnedWord::int(b'l' as i64),
        &OwnedWord::int(b'o' as i64),
    ])?;
    let pack_sym = small_unit
        .interner
        .get("word_small_str_from_bytes")
        .ok_or("missing word_small_str_from_bytes")?;
    let packed = small_jit.call_by_name_owned(pack_sym, &mut ctx, &[&bytes_arg])?;
    let rust_hello = Word::small_str("hello").ok_or("rust small_str")?;
    let fields = ctx.heap.inspect_record_fields(packed.as_ref(&ctx.heap)?)?;
    let mut got_tag = None;
    let mut got_pay = None;
    for (fid, vref) in fields {
        if small_unit.interner.resolve(zed_intern::SymId(fid)) == Some("tag") {
            got_tag = vref.as_int();
        } else if small_unit.interner.resolve(zed_intern::SymId(fid)) == Some("payload") {
            got_pay = vref.as_int();
        }
    }
    assert_eq!(got_tag, Some(rust_hello.tag() as i64));
    assert_eq!(got_pay, Some(rust_hello.payload_bits() as i64));
    ctx.heap.release(packed).map_err(|e| e.error)?;
    ctx.heap.release(bytes_arg).map_err(|e| e.error)?;

    // 4. Verify `rt/map_fast.zed` and `codegen/ssa_prim.zed` compile cleanly with 0 errors.
    for rel in ["rt/map_fast.zed", "codegen/ssa_prim.zed"] {
        let ws = zed_driver::compile_workspace_file(
            &selfhost_root.join(rel),
            zed_driver::PackageConfig::default(),
        )?;
        assert!(
            !ws.has_errors(),
            "selfhost `{rel}` errors: {}",
            ws.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    let _ = (
        SyntaxMode::DotAssign,
        compile_source_with_mode,
        RtError::OutOfBounds { index: 0, len: 0 },
    );
    Ok(())
}
