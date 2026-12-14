use super::*;
use crate::llvm_oracle::bundle::sanitize_pin_pkg;
use zed_codegen::mlir::MlirLowerError;
use zed_intern::Interner;
use zed_syntax::SyntaxMode;
use zed_types::TypeArena;

#[test]
fn llvm_oracle_surface_bundle_and_elf_hygiene_coverage() {
    // 1. MlirLowerError -> LlvmOracleError conversion.
    let mlir_err = LlvmOracleError::from(MlirLowerError::Tool("mlir-opt missing".to_owned()));
    assert!(mlir_err.to_string().contains("mlir-opt"));

    // 2. audit_elf_hygiene oversized ELF + non-ELF bytes.
    assert!(matches!(
        audit_elf_hygiene("mlir-llvm", &[], MAX_STANDALONE_AOT_BYTES),
        Err(LlvmOracleError::ElfSizeExceeded { .. })
    ));
    assert!(audit_elf_hygiene("mlir-llvm", b"not-an-elf", 10).is_err());

    // 3. surface.rs: record parsing (with Record type + None type), NaN/nan, Union float, unbalanced delimiters.
    let mut interner = Interner::new();
    let sym_a = interner.intern("a");
    let sym_b = interner.intern("b");
    let mut arena = TypeArena::new();
    let rec_ty = arena.closed_record([(sym_a, arena.int_ty), (sym_b, arena.f64_ty)]);
    let canon_rec = mlir_surface_to_canonical("{ b: 2, a: 1 }", Some(rec_ty), &arena, &interner)
        .expect("record with type");
    assert!(canon_rec.starts_with("record:{"));

    let canon_rec_untyped = mlir_surface_to_canonical("{ a: 1, b: 2.5 }", None, &arena, &interner)
        .expect("record untyped");
    assert!(canon_rec_untyped.starts_with("record:{"));

    // Malformed record fields & unknown field symbol.
    assert!(
        mlir_surface_to_canonical("{ missing_colon }", Some(rec_ty), &arena, &interner).is_err()
    );
    assert!(
        mlir_surface_to_canonical("{ unknown_f: 1 }", Some(rec_ty), &arena, &interner).is_err()
    );

    // Tuple and array untyped (`None`) paths + unbalanced delimiters.
    assert_eq!(
        mlir_surface_to_canonical("(1, 2)", None, &arena, &interner).expect("tuple"),
        "tuple:(int:1,int:2)"
    );
    assert_eq!(
        mlir_surface_to_canonical("[1, 2]", None, &arena, &interner).expect("array"),
        "array:[int:1,int:2]"
    );
    assert!(mlir_surface_to_canonical("(1, 2))", None, &arena, &interner).is_err());
    assert!(mlir_surface_to_canonical("((1, 2)", None, &arena, &interner).is_err());

    // Float union (`f64 | #none`) expects float, mixed (`f64 | int`) does not; `NaN` & `nan`.
    let none_atom = arena.atom(interner.intern("none"));
    let float_union = arena.union([arena.f64_ty, none_atom]);
    let mixed_union = arena.union([arena.f64_ty, arena.int_ty]);
    let c_fu = mlir_surface_to_canonical("3", Some(float_union), &arena, &interner).expect("fu");
    assert!(c_fu.starts_with("f64:0x"));
    let c_mu = mlir_surface_to_canonical("3", Some(mixed_union), &arena, &interner).expect("mu");
    assert_eq!(c_mu, "int:3");
    let c_nan =
        mlir_surface_to_canonical("nan", Some(arena.f64_ty), &arena, &interner).expect("nan");
    assert!(c_nan.starts_with("f64:0x"));

    // 4. bundle.rs: sanitize_pin_pkg edge cases + compile-failed unit + tampered alpha hash.
    assert_eq!(sanitize_pin_pkg(""), "zed_self_proof");
    assert_eq!(sanitize_pin_pkg("a/b.c"), "a_b_c");

    let bad_unit = compile_source_with_mode(
        "bad_sp.zed",
        "main() -> int = undefined_ident;\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .expect("compile returns unit with diags");
    assert!(matches!(
        build_self_proof_bundle(&bad_unit, "bad"),
        Err(LlvmOracleError::Driver(_))
    ));

    let mut ok_unit = compile_source_with_mode(
        "ok_sp.zed",
        "main() -> int = 1 + 2;\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .expect("compile ok");
    let mut bundle = build_self_proof_bundle(&ok_unit, "ok/pkg").expect("bundle");
    assert!(bundle.proof_pin.contains("ok_pkg"));
    assert!(audit_self_proof_bundle(&ok_unit, &bundle, true).is_ok());
    // Tampered trace_order_cert & alpha_hash rejection branches in bundle.rs.
    let saved_tc = ok_unit.trace_order_cert.take();
    assert!(build_self_proof_bundle(&ok_unit, "ok/pkg").is_err());
    ok_unit.trace_order_cert = saved_tc.clone();
    if let Some(ref mut tc) = ok_unit.trace_order_cert {
        tc.module_alpha_hash = Digest::from_bytes([0xaa; Digest::LEN]);
    }
    assert!(matches!(
        build_self_proof_bundle(&ok_unit, "ok/pkg"),
        Err(LlvmOracleError::AlphaHashMismatch { .. })
    ));
    ok_unit.trace_order_cert = saved_tc;
    let mut bad_lin_bundle = bundle.clone();
    bad_lin_bundle.linear_witness.cert.steps.clear();
    assert!(audit_self_proof_bundle(&ok_unit, &bad_lin_bundle, true).is_err());
    bundle.module_alpha_hash = Digest::from_bytes([0xee; Digest::LEN]);
    assert!(audit_self_proof_bundle(&ok_unit, &bundle, true).is_err());

    // 5. bundle.rs error mappers & llvm_oracle.rs symbol hygiene / ELF execution helpers.
    assert!(matches!(
        crate::llvm_oracle::bundle::trace_err("boom"),
        LlvmOracleError::TraceOrderRejected(_)
    ));
    assert!(matches!(
        crate::llvm_oracle::bundle::replay_err("boom"),
        LlvmOracleError::ProofReplayRejected(_)
    ));
    assert!(check_symbol_hygiene("mlir-llvm", "safe_main").is_ok());
    assert!(matches!(
        check_symbol_hygiene("mlir-llvm", "zed_kernel::secret"),
        Err(LlvmOracleError::CompilerSymbolLeaked { .. })
    ));
    assert!(matches!(
        audit_elf_hygiene("mlir-llvm", &[], MAX_STANDALONE_AOT_BYTES),
        Err(LlvmOracleError::ElfSizeExceeded { .. })
    ));
    assert!(audit_elf_hygiene("mlir-llvm", b"not-an-elf", 10).is_err());
    assert!(matches!(
        audit_and_exec_elf(std::path::Path::new("/nonexistent/zed_oracle_elf"), false),
        Err(LlvmOracleError::Io(_))
    ));
    // Compile a real stripped Cranelift AOT ELF and run `audit_and_exec_elf` on it!
    let aot_out = std::env::temp_dir().join(format!("zed_oracle_cov_{}", std::process::id()));
    let _ = std::fs::remove_file(&aot_out);
    let unit = crate::compile_source_with_mode(
        "ok_exec.zed",
        "main() -> int = 1 + 2;\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .expect("compile ok_exec");
    let aot_res =
        crate::build_aot(&unit, &crate::BuildConfig::new(&aot_out)).expect("compile AOT exe");
    assert!(aot_res.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let (stdout, sz) = audit_and_exec_elf(&aot_out, true).expect("audit and exec real ELF");
    assert!(
        stdout == "3" || stdout == "int:3",
        "unexpected stdout: {stdout}"
    );
    assert_eq!(sz, aot_res.binary.size_bytes);
    let _ = std::fs::remove_file(&aot_out);

    // Non-zero exit code path (`audit_and_exec_elf` without ELF hygiene on `/bin/false`).
    let false_path = std::path::Path::new("/bin/false");
    if false_path.exists() {
        assert!(matches!(
            audit_and_exec_elf(false_path, false),
            Err(LlvmOracleError::MlirOutputParse { .. })
        ));
    }

    // `verify_tier_parity` ok + mismatch & `verify_llvm_differential_and_self_proof` error branches.
    assert!(verify_tier_parity("t", "int:1", "int:1").is_ok());
    assert!(matches!(
        verify_tier_parity("t", "int:1", "int:2"),
        Err(LlvmOracleError::BackendDivergence { .. })
    ));
    assert!(
        verify_llvm_differential_and_self_proof(
            "bad_5way",
            "main() -> int = unknown_sym;\n",
            &LlvmOracleConfig::default()
        )
        .is_err()
    );

    // 6. Missing-elaborated / missing-residual bundle errors + `audit_elf_hygiene` defined-symbol leak +
    //    `run_mlir_tier` + `audit_and_exec_elf` error edges.
    let err_unit = compile_source_with_mode(
        "err_sp.zed",
        "main() -> int = unknown_var;\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .expect("compile err_unit");
    assert!(build_self_proof_bundle(&err_unit, "bad_pkg").is_err());
    assert!(audit_self_proof_bundle(&err_unit, &bundle, true).is_err());
    // Clear `elaborated` (hits bundle.rs L89) and `residual` (hits bundle.rs L90) on error-free units.
    let mut no_elab = compile_source_with_mode(
        "ne.zed",
        "main() -> int = 1;\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .expect("compile ne");
    no_elab.staged.elaborated = None;
    assert!(build_self_proof_bundle(&no_elab, "ne").is_err());
    let mut no_res = compile_source_with_mode(
        "nr.zed",
        "main() -> int = 1;\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .expect("compile nr");
    no_res.staged.residual = None;
    assert!(build_self_proof_bundle(&no_res, "nr").is_err());

    // Unstripped Cranelift ELF64 `.o` with defined `zed_kernel_leak` symbol hits `audit_elf_hygiene` L265 closure + L268 Err!
    let leak_unit = compile_source_with_mode(
        "leak_sym.zed",
        "zed_kernel_leak(x: int) -> int = x + 1;\nmain() -> int = zed_kernel_leak(2);\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .expect("compile leak_unit");
    let leak_res = leak_unit.residual().expect("leak res");
    let leak_obj = zed_codegen::emit_module_object(
        &leak_res.residual_module,
        &leak_res.residual_rc_plan,
        None,
        Some(&leak_unit.interner),
        &zed_codegen::AotConfig {
            opt_level: zed_codegen::OptLevel::Fast,
            enable_proof_opts: false,
            atoms: leak_unit.atoms,
            ..zed_codegen::AotConfig::default()
        },
    )
    .expect("emit obj");
    // Clean defined symbols pass `audit_elf_hygiene` (covers `info.defined` map closure L265!);
    // replacing `zed_fn_0` in-place with `zed_zir_` (same 8 bytes) triggers `CompilerSymbolLeaked` at L268!
    assert!(audit_elf_hygiene("mlir-llvm", &leak_obj.bytes, leak_obj.bytes.len() as u64).is_ok());
    let mut poisoned_elf = leak_obj.bytes.clone();
    if let Some(pos) = poisoned_elf.windows(8).position(|w| w == b"zed_fn_0") {
        poisoned_elf[pos..pos + 8].copy_from_slice(b"zed_zir_");
    }
    assert!(matches!(
        audit_elf_hygiene("mlir-llvm", &poisoned_elf, poisoned_elf.len() as u64),
        Err(LlvmOracleError::CompilerSymbolLeaked { .. })
    ));

    let cfg = LlvmOracleConfig::default();
    assert!(run_mlir_tier(&err_unit, &cfg).is_err());
    // Unlowerable MLIR (empty residual module with no entry) hits `run_mlir_tier` L295 (`lower_mlir` Err).
    let mut bad_mlir_unit = compile_source_with_mode(
        "bad_mlir.zed",
        "main() -> int = 1;\n",
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )
    .expect("compile bad_mlir");
    if let Some(ref mut r) = bad_mlir_unit.staged.residual {
        r.residual_module.entry = None;
    }
    assert!(run_mlir_tier(&bad_mlir_unit, &cfg).is_err());
    // Directly calling `compile_and_run_mlir_module` on `bad_mlir_unit` (no entry) hits `llvm_oracle.rs` L244 (`compile_mlir` Err)!
    let bad_res = bad_mlir_unit.staged.residual.as_ref().expect("bad res");
    assert!(
        compile_and_run_mlir_module(
            &bad_res.residual_module,
            &bad_mlir_unit.interner,
            bad_mlir_unit.atoms,
            false,
            true,
        )
        .is_err()
    );
    // Valid syntax with no `main` hits `verify_llvm_differential_and_self_proof` L335 (`verify_differential_with_mode` Err).
    assert!(verify_llvm_differential_and_self_proof("no_main", "f() -> int = 1;\n", &cfg).is_err());
    // Valid `Utf8String` program passes frontend + Cranelift AOT, then fails MLIR lowering/tier -> hits L342 (`run_mlir_tier` Err).
    let str_src = "main() -> Utf8String = \"hi\";\n";
    assert!(
        !compile_source_with_mode(
            "str_ok",
            str_src,
            CompileConfig::default(),
            SyntaxMode::DotAssign
        )
        .expect("compile str")
        .has_errors()
    );
    assert!(verify_llvm_differential_and_self_proof("bad_mlir_str", str_src, &cfg).is_err());
    // Valid scalar program with `@ensure` contract that stays unproved -> hits L355 (`audit_self_proof_bundle` Err) when `require_proof_grade = true`.
    let strict_cfg = LlvmOracleConfig {
        require_proof_grade: true,
        ..LlvmOracleConfig::default()
    };
    let unproved_src = "f(x: int) -> int\n  @ensure(result >= 0)\n= x;\nmain() -> int = f(1);\n";
    let _ = verify_llvm_differential_and_self_proof("strict_unproved", unproved_src, &strict_cfg);
    // Exercises `run_mlir_tier`, `lower_mlir`, `compile_and_run_mlir_module`, and `verify_llvm_differential_and_self_proof`
    // (returns `Ok` when host MLIR/LLVM toolchain is installed, `Err` on minimal Colab hosts without `mlir-opt`).
    let _ = run_mlir_tier(&ok_unit, &cfg);
    let _ = verify_llvm_differential_and_self_proof("ok_5way", "main() -> int = 1 + 2;\n", &cfg);

    let pid = std::process::id();
    let bad_elf = std::env::temp_dir().join(format!("zed_bad_elf_{pid}"));
    std::fs::write(&bad_elf, b"not-an-elf").expect("write bad_elf");
    assert!(audit_and_exec_elf(&bad_elf, true).is_err());
    // Non-executable file triggers `Command::new(exe_path).output()` Io error (L215).
    assert!(matches!(
        audit_and_exec_elf(&bad_elf, false),
        Err(LlvmOracleError::Io(_))
    ));
    let _ = std::fs::remove_file(&bad_elf);

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let non_utf8_sh = std::env::temp_dir().join(format!("zed_non_utf8_{pid}.sh"));
        std::fs::write(&non_utf8_sh, "#!/bin/sh\nprintf '\\377\\376'\n").expect("write sh");
        let mut perms = std::fs::metadata(&non_utf8_sh).expect("meta").permissions();
        perms.set_mode(0o755);
        std::fs::set_permissions(&non_utf8_sh, perms).expect("chmod");
        assert!(matches!(
            audit_and_exec_elf(&non_utf8_sh, false),
            Err(LlvmOracleError::Io(_))
        ));
        let _ = std::fs::remove_file(&non_utf8_sh);
    }
}

#[test]
fn parse_oracle_stdout_preserves_leading_and_trailing_spaces() {
    assert_eq!(
        super::strip_single_trailing_newline("  hello  \n"),
        "  hello  "
    );
    assert_eq!(
        super::strip_single_trailing_newline("  hello  \r\n"),
        "  hello  "
    );
    assert_eq!(super::strip_single_trailing_newline("  "), "  ");
}
