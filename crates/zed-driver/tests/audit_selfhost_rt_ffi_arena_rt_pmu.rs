//! 4-way differential parity (`< 1 MB` stripped ELF, zero leaks), Rust `zed-rt` oracle parity,
//! and Core-0 PMU `1x -> 8x` scaling + fail-closed negative controls for `ffi_arena_rt/**`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::ffi_arena::{
    DLDataType, FfiArenaLimits, LentStrDesc, compute_checked_tensor_span, decode_dag_arena,
    encode_dag_arena, validate_lent_str, validate_union_tag,
};
use zed_rt::ffi_runtime_audit::audit_elf64_no_user_ctors;
use zed_rt::ffi_runtime_desc::{
    candidate_library_paths_with, check_ffi_ret_refinement, decode_ffi_desc,
    is_valid_foreign_library_spec,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, RtHeap};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const DLPACK_FILES: &[&str] = &[
    "validate.zed",
    "holder_map.zed",
    "arena_dag.zed",
    "dlpack.zed",
    "dlpack_registry.zed",
];

type TestRes = Result<(), Box<dyn Error>>;
fn lent(b: &[u8], len: usize) -> LentStrDesc<'_> {
    LentStrDesc {
        len,
        is_null: false,
        raw_with_nul: b,
    }
}
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_elf_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "zed_ffi_arena_rt_audit_{tag}_{}_{seq}.elf",
        std::process::id()
    ))
}

fn load_ffi_arena_bundle(
    rel_paths: &[&str],
    with_blake3: bool,
    driver: &str,
) -> Result<String, Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost/rt/ffi_arena_rt");
    let mut all: Vec<PathBuf> = Vec::new();
    if with_blake3 {
        let hdir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost/hash");
        all.push(hdir.join("blake3_compress.zed"));
        all.push(hdir.join("blake3.zed"));
    }
    all.extend(rel_paths.iter().map(|r| root.join(r)));
    let mut body = String::new();
    for p in all {
        let mut in_imp = false;
        for line in fs::read_to_string(p)?.lines() {
            let t = line.trim();
            if in_imp || t.starts_with("import ") {
                in_imp = !t.ends_with(';');
                continue;
            }
            body.push_str(line);
            body.push('\n');
        }
    }
    Ok(format!("{body}{driver}"))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let r =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    for got in [
        &r.kernel_canonical,
        &r.jit_pre_pe_canonical,
        &r.jit_post_pe_canonical,
        &r.aot_canonical,
    ] {
        assert_eq!(got, want);
    }

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors());
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
    }

    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[ffi_arena_rt_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[ffi_arena_rt_pmu] {} ({:?}): work={:.2}x, bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    assert!(rep.assert_bytes(bytes).is_ok(), "bytes failed: {rep:?}");
    assert!(
        rep.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x",
        rep.work_ratio
    );
    assert!(
        rep.bytes_ratio.is_none_or(|br| br <= max_bytes),
        "bytes > {max_bytes:.2}x"
    );
}

#[test]
fn selfhost_rt_ffi_arena_validate_dlpack_4way_and_oracle() -> TestRes {
    assert_eq!(validate_lent_str(0, lent(b"zed\0", 3)), Ok("zed"));
    assert!(validate_lent_str(1, lent(b"zed", 3)).is_err());
    assert!(
        validate_union_tag(0, 2, &[0, 1, 2, 3]).is_ok()
            && validate_union_tag(0, 4, &[0, 1, 2, 3]).is_err()
    );
    let (rs_st, rs_req) = compute_checked_tensor_span(DLDataType::F64, &[2, 3, 4], None, 16)?;
    assert_eq!((rs_st, rs_req), (vec![12, 4, 1], 208));
    assert_eq!(
        compute_checked_tensor_span(DLDataType::F32, &[5, 0, 3], None, 32)?.1,
        32
    );

    let driver = r#"
main() -> int {
  v_ok = match validate_lent_str(0, LentStrDesc(is_null: false, raw_with_nul: [122, 101, 100, 0], len: 3)) { #ok(bs) -> bs.len, _ -> -1 };
  v_bad = match validate_lent_str(1, LentStrDesc(is_null: false, raw_with_nul: [122, 101, 100], len: 3)) { #err(_) -> 1, _ -> 0 };
  tag_ok = match validate_union_tag(0, 2, [0, 1, 2, 3]) { #ok -> 1, _ -> 0 };
  tag_bad = match validate_union_tag(0, 4, [0, 1, 2, 3]) { #err(_) -> 1, _ -> 0 };
  span_req = match compute_checked_tensor_span(dl_dtype_f64(), [2, 3, 4], #none, 16) {
    (st, req) -> req + (st[0] else #outOfBounds -> 0) + (st[1] else #outOfBounds -> 0), _ -> -1,
  };
  zero_req = match compute_checked_tensor_span(dl_dtype_f32(), [5, 0, 3], #none, 32) { (_, req) -> req, _ -> -1 };
  al = arena_heap_alloc(arena_heap_new(1), #bytes([1, 2, 3, 4, 5, 6, 7, 8]));
  reg_ok = match export_tensor_readonly(held_tensor_registry_new(), al.heap, al.id, 7, dl_device_cpu(), dl_dtype_f32(), [2], #none, 0) {
    (reg1, h1, _cap) -> match release_holder(reg1, h1, 7) {
      (reg2, h2, _) -> {
        h3 = arena_heap_release(h2, al.id);
        if held_tensor_live_count(reg2) == 0 && h3.live_objects == 0 { 1 } else { 0 }
      },
      _ -> 0,
    },
    _ -> 0,
  };
  v_ok + v_bad + tag_ok + tag_bad + span_req + zero_req + reg_ok
}
"#;
    let combined = load_ffi_arena_bundle(DLPACK_FILES, false, driver)?;
    audit_4way_and_stripped_elf("ffi_arena_validate_dlpack", &combined, "int:263")
}

#[test]
fn selfhost_rt_ffi_runtime_desc_audit_iso_4way_and_oracle() -> TestRes {
    let mut w: Vec<u8> = b"ZFFI".to_vec();
    w.extend_from_slice(&[8, 8, 0, 0]);
    for v in [1u32, 0, 0, 0] {
        w.extend_from_slice(&v.to_le_bytes());
    }
    for s in [b"libm".as_slice(), b"sin".as_slice(), b"".as_slice()] {
        w.extend_from_slice(&(s.len() as u16).to_le_bytes());
        w.extend_from_slice(s);
    }
    w.push(3);
    w.extend_from_slice(&1i64.to_le_bytes());
    w.extend_from_slice(&10i64.to_le_bytes());
    w.extend_from_slice(&42u32.to_le_bytes());

    let rs_desc = decode_ffi_desc(&w).ok_or("rust decode_ffi_desc failed")?;
    assert_eq!(
        (rs_desc.library.as_str(), rs_desc.symbol.as_str()),
        ("libm", "sin")
    );
    assert_eq!(check_ffi_ret_refinement(&rs_desc, 0), Some(42));
    assert_eq!(check_ffi_ret_refinement(&rs_desc, 9), None);
    assert!(
        is_valid_foreign_library_spec("libm.so.6") && !is_valid_foreign_library_spec("../evil.so")
    );
    assert!(!candidate_library_paths_with("demo", Some("/opt/zed")).is_empty());
    assert!(!audit_elf64_no_user_ctors(&[0, 1, 2]));

    let wl = w.iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
    let driver = format!(
        r#"
main() -> int {{
  d_ok = match decode_ffi_desc([{wl}]) {{
    (d is DecodedFfiDesc) -> {{
      r0 = match check_ffi_ret_refinement(d, 0) {{ (a is int) -> a, #none -> -1 }};
      r9 = match check_ffi_ret_refinement(d, 9) {{ #none -> 1, _ -> 0 }};
      r0 + r9 + d.library.len + d.symbol.len
    }},
    #none -> -1,
  }};
  lib_ok = if is_valid_foreign_library_spec([108, 105, 98, 109, 46, 115, 111, 46, 54]) {{ 1 }} else {{ 0 }};
  lib_bad = if !is_valid_foreign_library_spec([46, 46, 47, 101, 118, 105, 108, 46, 115, 111]) {{ 1 }} else {{ 0 }};
  elf_bad = if !audit_elf64_no_user_ctors([0, 1, 2]) {{ 1 }} else {{ 0 }};
  h_ok = match register_ffi_handle(ffi_handle_registry_new(), 7, 55, true, true) {{
    (reg1, hid) -> match validate_and_translate_isolated_params(reg1, 7, [hid], [true]) {{
      (reg2, ts) -> if reg2.live_count == 0 {{ ts[0] else #outOfBounds -> 0 }} else {{ -1 }},
      _ -> -2,
    }},
    _ -> -3,
  }};
  d_ok + lib_ok + lib_bad + elf_bad + h_ok
}}
"#
    );
    let combined = load_ffi_arena_bundle(
        &[
            "validate.zed",
            "codec.zed",
            "runtime_desc.zed",
            "runtime_audit.zed",
            "runtime_dl.zed",
            "runtime_iso.zed",
            "runtime_state.zed",
        ],
        true,
        &driver,
    )?;
    audit_4way_and_stripped_elf("ffi_runtime_desc_audit_iso", &combined, "int:108")
}

#[test]
fn selfhost_rt_ffi_arena_codec_4way_and_rust_oracle() -> TestRes {
    let mut rs_heap = RtHeap::new();
    let s_hi = rs_heap.alloc_rope_str_owned("hi")?;
    let i42 = OwnedWord::int(42);
    let tup = rs_heap.alloc_tuple_owned(&[&i42, &s_hi, &i42])?;
    rs_heap.release(s_hi)?;
    let rs_buf = encode_dag_arena(&rs_heap, tup.as_ref(&rs_heap)?, &FfiArenaLimits::DEFAULT)?;
    let rs_dec = decode_dag_arena(&mut rs_heap, rs_buf.as_bytes(), &FfiArenaLimits::DEFAULT)?;
    let want_val = (rs_buf.as_bytes().len() as i64) * 1000 + i64::from(rs_buf.as_bytes()[32]);
    rs_heap.release(rs_dec)?;
    rs_heap.release(tup)?;
    assert_eq!(rs_heap.live_objects(), 0);

    let driver = r#"
main() -> int {
  a1 = arena_heap_alloc(arena_heap_new(1), #int(42));
  a2 = arena_heap_alloc(a1.heap, #str([104, 105]));
  a3 = arena_heap_alloc(a2.heap, #tuple([a1.id, a2.id, a1.id]));
  match encode_dag_arena(a3.heap, a3.id, ffi_arena_limits_default()) {
    FfiArenaBuf(bytes:, stats: _) -> match decode_dag_arena(a3.heap, bytes, ffi_arena_limits_default()) {
      #ok(h4, dec_root) -> {
        eq = arena_val_cmp(h4, a3.id, dec_root).ord == 0;
        h5 = arena_heap_release_all(h4, [dec_root, a3.id, a2.id]);
        if eq && h5.live_objects == 0 { bytes.len * 1000 + (bytes[32] else #outOfBounds -> 0) } else { -1 }
      },
      _ -> -2,
    },
    _ -> -3,
  }
}
"#;
    let combined = load_ffi_arena_bundle(
        &[
            "validate.zed",
            "codec.zed",
            "arena_dag.zed",
            "encode_payload.zed",
            "encode.zed",
            "decode_keyed.zed",
            "decode.zed",
        ],
        true,
        driver,
    )?;
    audit_4way_and_stripped_elf(
        "ffi_arena_codec_roundtrip",
        &combined,
        &format!("int:{want_val}"),
    )
}

fn check_jit_scaling_1x8x(
    name: &str,
    jit: &JitModule,
    sym: zed_intern::SymId,
    small: usize,
) -> TestRes {
    let rep = check_scaling_fresh(
        name,
        small,
        5,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            if let Ok(out) = jit.call_by_name_owned(sym, &mut ctx, &[&arg]) {
                let clean = ctx.heap.release(out).is_ok()
                    && ctx.heap.live_objects() == 0
                    && ctx.heap.unique_poison_trips() == 0;
                assert!(clean);
                keep(&clean);
            }
        },
    )?;
    assert_scaling(&rep, BytesExpectation::MustAllocate, PREFERRED_RATIO, 10.5);
    Ok(())
}

#[test]
fn pmu_selfhost_rt_ffi_arena_rt_1x_to_8x_and_negative_controls() -> TestRes {
    let bench_driver = r#"
bench_holder_map(n: int) -> int {
  m1 = loop i {
    initial .m = holder_map_new();
    while i < n;
    m' = holder_map_insert(m, i + 1, HolderEntry(head: i, count: 1));
  }.m;
  loop i {
    initial .acc = 0;
    while i < n;
    acc' = match holder_map_get(m1, i + 1) { #none -> acc, _ -> acc + 1 };
  }.acc
}
bench_dlpack_registry(n: int) -> int {
  al = arena_heap_alloc(arena_heap_new(1), #bytes([1, 2, 3, 4, 5, 6, 7, 8]));
  st = loop i {
    initial .reg = held_tensor_registry_new();
    initial .h = al.heap;
    while i < n;
    match export_tensor_readonly(reg, h, al.id, i + 1, dl_device_cpu(), dl_dtype_f32(), [2], #none, 0) {
      (reg1, h1, _cap) -> { reg' = reg1; h' = h1; }, _ -> { reg' = reg; h' = h; },
    }
  };
  st2 = loop i {
    initial .reg = st.reg;
    initial .h = st.h;
    while i < n;
    match release_holder(reg, h, i + 1) {
      (reg1, h1, _) -> { reg' = reg1; h' = h1; }, _ -> { reg' = reg; h' = h; },
    }
  };
  h_end = arena_heap_release(st2.h, al.id);
  if held_tensor_live_count(st2.reg) == 0 && h_end.live_objects == 0 { n } else { -1 }
}
main() -> int = bench_holder_map(16) + bench_dlpack_registry(8);
"#;
    let bench_src = load_ffi_arena_bundle(DLPACK_FILES, false, bench_driver)?;
    let unit = compile_source_with_mode(
        "ffi_arena_rt_pmu",
        &bench_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let hm_sym = unit.interner.get("bench_holder_map").ok_or("missing sym")?;
    let dl_sym = unit
        .interner
        .get("bench_dlpack_registry")
        .ok_or("missing sym")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    check_jit_scaling_1x8x("ffi_arena_rt_holder_map_128_to_1024", &jit, hm_sym, 128)?;
    check_jit_scaling_1x8x("ffi_arena_rt_dlpack_registry_64_to_512", &jit, dl_sym, 64)?;

    let rep_o1 = check_scaling(
        "ffi_arena_rt_validate_o1_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..256usize {
                if validate_union_tag(0, ((n + i) & 3) as i128, &[0, 1, 2, 3]).is_ok()
                    && is_valid_foreign_library_spec("libm.so.6")
                {
                    acc = acc.wrapping_add(1);
                }
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.5);

    let quad = check_scaling(
        "ffi_arena_rt_neg_quadratic_trap",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5));

    let alloc_v = check_scaling_allocating(
        "ffi_arena_rt_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| keep(&vec![1u64; n].len()),
    )?;
    assert!(matches!(
        alloc_v.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "ffi_arena_rt_neg_sublinear_lcg_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
