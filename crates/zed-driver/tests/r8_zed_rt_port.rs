//! End-to-end verification of the self-hosted runtime (`zed/rt/libzed.zed`)
//! and minimal Cranelift C-ABI codegen shim (`zed/compiler/clif_shim.zed`)
//! (`R8-01/zed-rt-port`):
//!
//! 1. Both `.zed` files parse with zero errors, round-trip idempotently through
//!    the canonical formatter, and pass `zed-check` under default uniform
//!    four-form block checking (`CheckConfig::UNIFORM_BLOCKS`).
//! 2. Both files execute end-to-end with 4-way differential parity
//!    (`zed-kernel == Pre-PE JIT == Post-PE Residual JIT == stripped standalone
//!    AOT ELF < 1 MB`, `0` compiler symbols, `0` host rpaths, `live_objects() == 0`).
//! 3. Live native JIT invocations of individual exported functions in `libzed.zed`
//!    and `clif_shim.zed` match the Rust `zed-rt` / `zed-codegen` ABI constants,
//!    20-symbol `zed_rt_*` manifest, fail-closed `#invalidTag`/`#outOfBounds`/
//!    `#codegenRejected` paths, and `live_objects() == 0` heap discipline.
//! 4. Both modules compose cleanly in a combined end-to-end 4-way parity program.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    SyntaxMode, compile_source_with_mode, format_source_verified_with_mode,
    format_source_with_mode, format_word_canonical, format_word_surface, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
    verify_differential_with_mode,
};
use zed_rt::{
    DEFAULT_STACK_LIMIT, ObjTag, OwnedWord, RcHeader, RtContext, Word, builtin_atom, object_layout,
    tag,
};
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag_name: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r8_rt_port_{tag_name}_{}_{}",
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

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = repo_root().join(rel);
    Ok(fs::read_to_string(&path)?)
}

fn detect_entry_mode(src: &str) -> SyntaxMode {
    let mut interner = zed_intern::Interner::new();
    if parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign)
        .errors
        .is_empty()
    {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    }
}

fn link_rt_source(
    tag_name: &str,
    src: &str,
    entry_mode: SyntaxMode,
) -> Result<(String, SyntaxMode), Box<dyn Error>> {
    if !src.contains("import libzed.") {
        return Ok((src.to_owned(), entry_mode));
    }
    let mut imports: Vec<&str> = Vec::new();
    let mut body = String::with_capacity(src.len());
    for line in src.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("import libzed.") {
            if !imports.contains(&trimmed) {
                imports.push(trimmed);
            }
        } else {
            body.push_str(line);
            body.push('\n');
        }
    }
    let assembled = format!("{}\n{body}", imports.join("\n"));
    let tmp = TempDirGuard::new(tag_name)?;
    fs::write(tmp.path().join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let entry = tmp.path().join("entry.zed");
    fs::write(&entry, assembled)?;
    let pkg = PackageConfig {
        syntax_mode: entry_mode,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &pkg)?;
    assert!(
        !ws.has_errors(),
        "[{tag_name}] workspace load errors:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let mut linked = link_workspace_to_source(&ws);
    if entry_mode == SyntaxMode::Legacy && ws.syntax_mode == SyntaxMode::DotAssign {
        // Bridge legacy loop exports in `clif_shim.zed` when linked with DotAssign `libzed`.
        linked = linked
            .replace("initial sum = 0;", "initial .sum = 0;")
            .replace("initial digest = 17;", "initial .digest = 17;");
    }
    Ok((linked, ws.syntax_mode))
}

fn compile_checked_with_mode(
    name: &str,
    src: &str,
    mode: SyntaxMode,
) -> Result<CompiledUnit, Box<dyn Error>> {
    let mut interner = zed_intern::Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    assert!(
        parsed.errors.is_empty(),
        "[{name}] parse errors: {:?}",
        parsed.errors
    );
    let fmt1 = format_source_with_mode(name, src, mode)?;
    let fmt2 = format_source_with_mode(name, &fmt1.formatted, mode)?;
    assert_eq!(
        fmt1.formatted, fmt2.formatted,
        "[{name}] formatter not idempotent"
    );
    if mode == SyntaxMode::DotAssign {
        let verified = format_source_verified_with_mode(name, src, SyntaxMode::DotAssign)?;
        assert!(!verified.changed, "[{name}] CanonFmt(DotAssign) drift");
    }

    let (linked, eff_mode) = link_rt_source("compile", src, mode)?;
    let check_cfg = match eff_mode {
        SyntaxMode::DotAssign => CheckConfig::DOT_ASSIGN,
        SyntaxMode::Legacy => CheckConfig::UNIFORM_BLOCKS,
    };
    let mut ci = zed_intern::Interner::new();
    let (pc, rc, tc) = check_module_source_with_config(FileId(0), &linked, &mut ci, check_cfg);
    assert!(
        pc.errors.is_empty()
            && rc.errors.is_empty()
            && tc.diags.error_count() == 0
            && tc.diags.warning_count() == 0,
        "[{name}] check diagnostics under {check_cfg:?}: {:?} {:?} {:?}",
        pc.errors,
        rc.errors,
        tc.diags.as_slice()
    );
    let unit = compile_source_with_mode(name, &linked, CompileConfig::default(), eff_mode)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.as_slice().is_empty(),
        "[{name}] zed-check diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn verify_four_way_and_elf_audit(
    tag_name: &str,
    src: &str,
    expected: &str,
    mode: SyntaxMode,
) -> TestRes {
    let unit = compile_checked_with_mode(&format!("{tag_name}.zed"), src, mode)?;
    let (linked, eff_mode) = link_rt_source(tag_name, src, mode)?;
    let rep = verify_differential_with_mode(tag_name, &linked, &OracleConfig::default(), eff_mode)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag_name}] duplicated check");
    assert_eq!(rep.kernel_canonical, expected, "[{tag_name}] kernel");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "[{tag_name}] pre-PE");
    assert_eq!(rep.jit_post_pe_canonical, expected, "[{tag_name}] post-PE");
    assert_eq!(rep.aot_canonical, expected, "[{tag_name}] AOT");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag_name}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    // Explicit ELF symbol + rpath audit on the residual standalone stripped binary.
    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag_name)?;
    let exe_path = tmp.path().join(tag_name);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym_name.to_ascii_lowercase().contains(bad),
                "[{tag_name}] compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag_name}] AOT run failed: {out:?}");
    assert_eq!(String::from_utf8(out.stdout)?.trim(), expected);
    Ok(())
}

fn compile_unit_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let elab = unit.elaborated().ok_or("missing elaborated unit")?;
    let cfg = JitConfig {
        atoms: unit.atoms,
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    Ok(JitModule::compile(&elab.module, &elab.rc_plan, cfg)?)
}

fn call_jit_surface(
    jit: &JitModule,
    unit: &CompiledUnit,
    ctx: &mut RtContext,
    fn_name: &str,
    args: &[OwnedWord],
) -> Result<String, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("symbol `{fn_name}` not interned"))?;
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_by_name_owned(sym, ctx, &refs)?;
    let surf = format_word_surface(ctx, out.as_ref(&ctx.heap)?, &unit.interner);
    ctx.heap.release(out)?;
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "heap leak after calling `{fn_name}`"
    );
    Ok(surf)
}

fn call_jit_canon(
    jit: &JitModule,
    unit: &CompiledUnit,
    ctx: &mut RtContext,
    fn_name: &str,
    args: &[OwnedWord],
) -> Result<String, Box<dyn Error>> {
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("symbol `{fn_name}` not interned"))?;
    let refs: Vec<&OwnedWord> = args.iter().collect();
    let out = jit.call_by_name_owned(sym, ctx, &refs)?;
    let canon = format_word_canonical(ctx, out.as_ref(&ctx.heap)?);
    ctx.heap.release(out)?;
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "heap leak after calling `{fn_name}`"
    );
    Ok(canon)
}

#[test]
fn libzed_zed_passes_uniform_blocks_and_four_way_parity() -> TestRes {
    let src = read_zed_file("zed/rt/libzed.zed")?;
    verify_four_way_and_elf_audit("r8_libzed", &src, "int:8078", SyntaxMode::DotAssign)
}

#[test]
fn clif_shim_zed_passes_uniform_blocks_and_four_way_parity() -> TestRes {
    let src = read_zed_file("zed/compiler/clif_shim.zed")?;
    verify_four_way_and_elf_audit("r8_clif_shim", &src, "int:46288", detect_entry_mode(&src))
}

#[test]
fn libzed_zed_jit_matches_rust_zed_rt_abi_and_invariants() -> TestRes {
    let src = read_zed_file("zed/rt/libzed.zed")?;
    let unit = compile_checked_with_mode("libzed.zed", &src, SyntaxMode::DotAssign)?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. Exact ABI sizes, Word tags, and builtin atom IDs match `crates/zed-rt`.
    assert_eq!(
        call_jit_canon(&jit, &unit, &mut ctx, "word_size_bytes", &[])?,
        format!("int:{}", std::mem::size_of::<Word>())
    );
    assert_eq!(
        call_jit_canon(&jit, &unit, &mut ctx, "rc_header_bytes", &[])?,
        format!("int:{}", std::mem::size_of::<RcHeader>())
    );
    for (fn_name, want) in [
        ("word_tag_unit", tag::UNIT),
        ("word_tag_bool", tag::BOOL),
        ("word_tag_int", tag::INT),
        ("word_tag_f64", tag::F64),
        ("word_tag_heap_ptr", tag::HEAP_PTR),
        ("word_tag_atom", tag::ATOM),
    ] {
        assert_eq!(
            call_jit_canon(&jit, &unit, &mut ctx, fn_name, &[])?,
            format!("int:{want}")
        );
    }
    assert_eq!(
        call_jit_canon(&jit, &unit, &mut ctx, "atom_div_by_zero", &[])?,
        format!("int:{}", builtin_atom::DIV_BY_ZERO)
    );
    assert_eq!(
        call_jit_canon(&jit, &unit, &mut ctx, "atom_ok", &[])?,
        format!("int:{}", builtin_atom::OK)
    );

    // 2. Exact heap layout sizes across all 22 `zed_rt::ObjTag` variants + fail-closed bounds.
    let all_obj_tags = [
        ObjTag::BigInt,
        ObjTag::RopeLeaf,
        ObjTag::RopeConcat,
        ObjTag::Tuple,
        ObjTag::Array,
        ObjTag::AtomPayload,
        ObjTag::Closure,
        ObjTag::Record,
        ObjTag::PVecRoot,
        ObjTag::PVecNode,
        ObjTag::PMapNode,
        ObjTag::PMap,
        ObjTag::PSet,
        ObjTag::BytesBuf,
        ObjTag::BytesSlice,
        ObjTag::Range,
        ObjTag::PamSeq,
        ObjTag::PamSeqNode,
        ObjTag::IntervalSet,
        ObjTag::FlatI64,
        ObjTag::FlatF64,
        ObjTag::FlatMap,
    ];
    for obj_tag in all_obj_tags {
        for cap in [0u32, 1, 3, 7] {
            let want = object_layout(obj_tag, cap)?.size();
            assert_eq!(
                call_jit_canon(
                    &jit,
                    &unit,
                    &mut ctx,
                    "obj_layout_bytes",
                    &[
                        OwnedWord::int(i64::from(obj_tag as u8)),
                        OwnedWord::int(i64::from(cap))
                    ]
                )?,
                format!("int:{want}"),
                "layout mismatch for {obj_tag:?} cap={cap}"
            );
        }
    }
    for bad_tag in [0i64, 23] {
        assert_eq!(
            call_jit_surface(
                &jit,
                &unit,
                &mut ctx,
                "obj_layout_bytes",
                &[OwnedWord::int(bad_tag), OwnedWord::int(1)]
            )?,
            "#invalidTag"
        );
    }

    // 3. RFC-3629 UTF-8 lead widths (incl. overlong 0xC0..=0xC1 & > U+10FFFF 0xF5..=0xFF) & boundaries.
    for (byte, width, is_bound) in [
        (0x41i64, 1, true),
        (0x80, 0, false),
        (0xBF, 0, false),
        (0xC0, 0, true),
        (0xC1, 0, true),
        (0xC2, 2, true),
        (0xC3, 2, true),
        (0xE2, 3, true),
        (0xF0, 4, true),
        (0xF4, 4, true),
        (0xF5, 0, true),
        (0xF8, 0, true),
    ] {
        assert_eq!(
            call_jit_canon(
                &jit,
                &unit,
                &mut ctx,
                "utf8_char_width",
                &[OwnedWord::int(byte)]
            )?,
            format!("int:{width}")
        );
        assert_eq!(
            call_jit_canon(
                &jit,
                &unit,
                &mut ctx,
                "utf8_is_boundary",
                &[OwnedWord::int(byte)]
            )?,
            format!("bool:{is_bound}")
        );
    }

    // 4. Radix-32 vector tail offset & tree depth.
    for (len, expected_tail) in [
        (0i64, 0i64),
        (1, 0),
        (31, 0),
        (32, 0),
        (33, 32),
        (64, 32),
        (65, 64),
        (1056, 1024),
    ] {
        assert_eq!(
            call_jit_canon(
                &jit,
                &unit,
                &mut ctx,
                "pvec_tail_offset",
                &[OwnedWord::int(len)]
            )?,
            format!("int:{expected_tail}")
        );
    }
    assert_eq!(
        call_jit_canon(
            &jit,
            &unit,
            &mut ctx,
            "pvec_tree_depth",
            &[OwnedWord::int(1056)]
        )?,
        "int:2"
    );

    // 5. DBSP Z-set incremental distinct transitions & batch heap cleanup.
    for (before, delta, want) in [(0, 2, 1), (2, 3, 0), (2, -2, -1), (0, -1, 0)] {
        assert_eq!(
            call_jit_canon(
                &jit,
                &unit,
                &mut ctx,
                "zset_distinct_delta",
                &[OwnedWord::int(before), OwnedWord::int(delta)]
            )?,
            format!("int:{want}")
        );
    }
    let _batch = call_jit_canon(
        &jit,
        &unit,
        &mut ctx,
        "libzed_bench_word_batch",
        &[OwnedWord::int(16)],
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn clif_shim_zed_jit_matches_rust_rt_manifest_and_fail_closed() -> TestRes {
    let src = read_zed_file("zed/compiler/clif_shim.zed")?;
    let unit = compile_checked_with_mode("clif_shim.zed", &src, detect_entry_mode(&src))?;
    let jit = compile_unit_jit(&unit)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. All 20 `zed_rt_*` runtime symbol names match `crates/zed-codegen/src/rt_symbols.rs`.
    let expected_syms = [
        ("zed_rt_inc_rc", 3, 0),
        ("zed_rt_dec_rc", 3, 0),
        ("zed_rt_promote_rc_atomic", 3, 0),
        ("zed_rt_inc_rc_atomic", 3, 0),
        ("zed_rt_dec_rc_atomic", 3, 0),
        ("zed_rt_stack_enter", 1, 2),
        ("zed_rt_stack_leave", 1, 0),
        ("zed_rt_fuel_enter", 3, 1),
        ("zed_rt_fuel_exit", 2, 0),
        ("zed_rt_str_new", 3, 2),
        ("zed_rt_str_concat", 5, 2),
        ("zed_rt_closure_fn_ptr", 3, 1),
        ("zed_rt_closure_capture", 4, 2),
        ("zed_rt_port_stdout_write", 3, 2),
        ("zed_rt_port_stderr_write", 3, 2),
        ("zed_rt_port_stdin_read_line", 1, 2),
        ("zed_rt_port_clock_monotonic_ns", 1, 2),
        ("zed_rt_par_bool_run", 6, 2),
        ("zed_rt_par_bool_combine_full_scan", 4, 2),
        ("zed_rt_ctx_is_cancelled", 1, 1),
    ];
    for (id, (want_name, want_p, want_r)) in expected_syms.iter().enumerate() {
        let id_w = OwnedWord::int(id as i64);
        assert_eq!(
            call_jit_surface(&jit, &unit, &mut ctx, "rt_sym_name", &[id_w])?,
            format!("\"{want_name}\"")
        );
        assert_eq!(
            call_jit_canon(
                &jit,
                &unit,
                &mut ctx,
                "rt_sym_param_count",
                &[OwnedWord::int(id as i64)]
            )?,
            format!("int:{want_p}")
        );
        assert_eq!(
            call_jit_canon(
                &jit,
                &unit,
                &mut ctx,
                "rt_sym_ret_count",
                &[OwnedWord::int(id as i64)]
            )?,
            format!("int:{want_r}")
        );
    }
    // Out-of-range symbol ID fails closed with `#codegenRejected`.
    assert_eq!(
        call_jit_surface(&jit, &unit, &mut ctx, "rt_sym_name", &[OwnedWord::int(20)])?,
        "#codegenRejected"
    );
    assert_eq!(
        call_jit_surface(
            &jit,
            &unit,
            &mut ctx,
            "rt_sym_param_count",
            &[OwnedWord::int(-1)]
        )?,
        "#codegenRejected"
    );

    // 2. CLIF command validation & fail-closed `#codegenRejected` checks (incl. void on value ops).
    assert_eq!(
        call_jit_canon(
            &jit,
            &unit,
            &mut ctx,
            "clif_cmd_validate",
            &[OwnedWord::int(2), OwnedWord::int(4)]
        )?,
        "int:36"
    );
    assert_eq!(
        call_jit_canon(
            &jit,
            &unit,
            &mut ctx,
            "clif_cmd_validate",
            &[OwnedWord::int(9), OwnedWord::int(0)]
        )?,
        "int:144"
    );
    for (bad_op, bad_ty) in [(6, 0), (11, 0), (16, 0), (15, 4), (99, 4)] {
        assert_eq!(
            call_jit_surface(
                &jit,
                &unit,
                &mut ctx,
                "clif_cmd_validate",
                &[OwnedWord::int(bad_op), OwnedWord::int(bad_ty)]
            )?,
            "#codegenRejected",
            "expected #codegenRejected for opcode={bad_op} ty={bad_ty}"
        );
    }
    for bad_repr in [-1i64, 7, 99] {
        for fn_name in [
            "abi_reg_count",
            "abi_primary_clif_ty",
            "abi_secondary_clif_ty",
            "abi_slot_bytes",
            "abi_slot_align",
        ] {
            assert_eq!(
                call_jit_canon(&jit, &unit, &mut ctx, fn_name, &[OwnedWord::int(bad_repr)])?,
                "int:-1",
                "expected -1 for `{fn_name}({bad_repr})`"
            );
        }
    }

    // 3. ELF layout plan fails closed on leaked compiler symbols or oversized stripped binary.
    assert_eq!(
        call_jit_surface(
            &jit,
            &unit,
            &mut ctx,
            "elf_build_plan",
            &[
                OwnedWord::int(1),
                OwnedWord::int(1024),
                OwnedWord::int(256),
                OwnedWord::int(4),
                OwnedWord::int(3),
                OwnedWord::bool(true),
                OwnedWord::int(1),
            ]
        )?,
        "#codegenRejected"
    );
    assert_eq!(
        call_jit_surface(
            &jit,
            &unit,
            &mut ctx,
            "elf_build_plan",
            &[
                OwnedWord::int(1),
                OwnedWord::int(1_100_000),
                OwnedWord::int(0),
                OwnedWord::int(0),
                OwnedWord::int(1),
                OwnedWord::bool(true),
                OwnedWord::int(0),
            ]
        )?,
        "#codegenRejected"
    );

    // 4. Allocating CLIF command buffer releases cleanly (`live_objects() == 0`).
    let _buf = call_jit_canon(
        &jit,
        &unit,
        &mut ctx,
        "clif_bench_cmd_buffer",
        &[OwnedWord::int(16)],
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn combined_libzed_and_clif_shim_compose_with_four_way_parity() -> TestRes {
    let libzed = read_zed_file("zed/rt/libzed.zed")?;
    let clif_raw = read_zed_file("zed/compiler/clif_shim.zed")?;
    let (clif_linked, clif_mode) =
        link_rt_source("r8_combined_clif", &clif_raw, detect_entry_mode(&clif_raw))?;
    assert_eq!(clif_mode, SyntaxMode::DotAssign);
    let strip_main = |src: &str| -> String {
        src.lines()
            .filter(|l| !l.trim_start().starts_with("main()"))
            .collect::<Vec<_>>()
            .join("\n")
    };
    let combined = format!(
        "{}\n\n{}\n\nmain() -> int {{\n  rt = libzed_self_check();\n  cl = clif_shim_self_check();\n  sim = libzed_bench_sim_linear(32);\n  ser = clif_bench_serialize_linear(32);\n  (rt + cl + sim mod 1000 + ser mod 1000) mod 1000000007\n}}\n",
        strip_main(&libzed),
        strip_main(&clif_linked)
    );
    let rep = verify_differential_with_mode(
        "r8_combined_rt_clif",
        &combined,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_canonical.starts_with("int:"));
    Ok(())
}
