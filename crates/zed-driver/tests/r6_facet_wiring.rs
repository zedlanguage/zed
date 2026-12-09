//! `R6-01b` end-to-end facet checking through `compile_source`:
//! - Every negative control across all 14 facet families (units, taint,
//!   `@cryptosafe`, tensor shapes, `order`, `inexact`/`precision`, `@approx`,
//!   `Fixed`, `Quant`, `::facet` introspection, division `algebras`, `layout`,
//!   `linalg`, and user-declared `Facet(E, V)`) fails closed with structured
//!   diagnostics in both `Legacy` and `DotAssign` parse modes.
//! - Every positive control compiles cleanly and passes 4-way differential
//!   parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `0` compiler symbols, `live_objects() == 0`, `max_check_executions == 1`).
//!
//! Every fixture lives on disk in `tests/facets/*.zed`, and the inventory test
//! enforces zero untested orphan fixtures.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_check::{CheckConfig, check_module_source_with_config, elab};
use zed_codegen::{AotOutputMode, COMPILER_SYMBOL_DENYLIST};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    compile_source, compile_source_with_mode, emit_aot_object, inspect_elf64, link_aot_object,
    run_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;

const BOTH: &[SyntaxMode] = &[SyntaxMode::Legacy, SyntaxMode::DotAssign];
const LEGACY: &[SyntaxMode] = &[SyntaxMode::Legacy];
const DOT: &[SyntaxMode] = &[SyntaxMode::DotAssign];

const NEGATIVE_CORE: &[(&str, &[SyntaxMode], &str, &str)] = &[
    (
        "taint_implicit_stdin_sql.zed",
        BOTH,
        "E_TAINT_SINK_VIOLATION",
        "received `taint(#untrusted)`",
    ),
    (
        "taint_unsanitized.zed",
        BOTH,
        "E_TAINT_RETURN_VIOLATION",
        "#untrusted",
    ),
    (
        "units_rescale_lossy.zed",
        BOTH,
        "E_UNIT_RESCALE_REJECTED",
        "`bit` -> `B` is lossy",
    ),
    (
        "units_add_mismatch.zed",
        BOTH,
        "E_UNIT_MISMATCH",
        "`m` vs `s`",
    ),
    (
        "units_param_mismatch.zed",
        BOTH,
        "E_UNIT_MISMATCH",
        "`m` vs `s`",
    ),
    (
        "units_call_mismatch.zed",
        BOTH,
        "E_UNIT_RESCALE_REJECTED",
        "units_call_mismatch.zed:2",
    ),
    (
        "units_partial_if_bad.zed",
        BOTH,
        "E_UNIT_MISMATCH",
        "`m` vs `s`",
    ),
    (
        "units_assumed_ret_bad.zed",
        BOTH,
        "E_UNIT_MISMATCH",
        "expected `assumedUnits(\"s\")`, found `units(\"m\")`",
    ),
    (
        "crypto_secret_index.zed",
        BOTH,
        "E_CRYPTOSAFE_SECRET_INDEX",
        "04-04",
    ),
    (
        "crypto_secret_loop.zed",
        LEGACY,
        "E_CRYPTOSAFE_SECRET_LOOP",
        "loop trip count",
    ),
    (
        "crypto_secret_loop_dot.zed",
        DOT,
        "E_CRYPTOSAFE_SECRET_LOOP",
        "loop trip count",
    ),
    (
        "shape_mismatch.zed",
        BOTH,
        "E_TENSOR_SHAPE_MISMATCH",
        "expects shape [2, 3], but the argument has shape [3, 2]",
    ),
    (
        "shape_mismatch.zed",
        BOTH,
        "E_TENSOR_SHAPE_MISMATCH",
        "axis 0 dimension mismatch",
    ),
    (
        "shape_shared_dim_mismatch.zed",
        BOTH,
        "E_TENSOR_SHAPE_MISMATCH",
        "m",
    ),
];

const NEGATIVE_FAMILIES: &[(&str, &[SyntaxMode], &str, &str)] = &[
    ("order_bogus.zed", BOTH, "E_FACET_ARG_INVALID", "order"),
    (
        "order_join_conflict.zed",
        BOTH,
        "E_ORDER_JOIN_CONFLICT",
        "order",
    ),
    (
        "inexact_bad.zed",
        BOTH,
        "E_PRECISION_LEAK",
        "precision leak",
    ),
    (
        "approx_bad_budget.zed",
        BOTH,
        "E_APPROX_NEGATIVE_TOLERANCE",
        "absErr",
    ),
    (
        "approx_strict_conflict.zed",
        BOTH,
        "E_APPROX_STRICT_CONFLICT",
        "approx",
    ),
    ("fixed_malformed.zed", BOTH, "E_QUANT_INVALID_SPEC", "Fixed"),
    ("fixed_overflow.zed", BOTH, "E_FIXED_OVERFLOW", "Fixed"),
    ("quant_storage_only.zed", BOTH, "E_QUANT_STORAGE_ONLY", "i4"),
    (
        "quant_fnuz_mismatch.zed",
        BOTH,
        "E_QUANT_FORMAT_MISMATCH",
        "fnuz",
    ),
    ("quant_malformed.zed", BOTH, "E_QUANT_INVALID_SPEC", "bogus"),
    (
        "intro_units_unknown_bad.zed",
        BOTH,
        "E_UNIT_CONVERSION_REJECTED",
        "units",
    ),
    (
        "intro_unknown_bad.zed",
        BOTH,
        "E_FACET_UNKNOWN",
        "imaginary",
    ),
    (
        "algebras_unit_mismatch.zed",
        BOTH,
        "E_ALG_UNIT_MISMATCH",
        "complex",
    ),
    (
        "layout_dup_axis.zed",
        BOTH,
        "E_LAYOUT_INVALID_AXIS",
        "duplicate axis",
    ),
    (
        "linalg_matmul_mismatch.zed",
        BOTH,
        "E_TENSOR_SHAPE_MISMATCH",
        "axis 1 dimension mismatch: `3` != `2`",
    ),
    (
        "user_facet_parity_bad.zed",
        BOTH,
        "E_OBLIGATION_REFUTED",
        "parity(#odd)",
    ),
    (
        "user_facet_parity_ret_bad.zed",
        BOTH,
        "E_OBLIGATION_UNPROVED",
        "parity(#even)",
    ),
    (
        "user_facet_unknown_bad.zed",
        BOTH,
        "E_FACET_UNKNOWN",
        "imaginary",
    ),
];

const POSITIVE_CORE: &[(&str, &[SyntaxMode], &str)] = &[
    ("units_div_ok.zed", BOTH, "f64:0x4000000000000000"),
    ("units_assumed_ok.zed", BOTH, "f64:0x4008000000000000"),
    ("taint_sanitized.zed", BOTH, "str:\"x\""),
    ("taint_implicit_stdin_sanitized.zed", BOTH, "int:3"),
    ("crypto_const_time.zed", BOTH, "int:7"),
    ("crypto_dead_index_ok.zed", BOTH, "int:0"),
    ("crypto_dead_loop_ok.zed", BOTH, "int:0"),
    ("shape_ok.zed", BOTH, "int:0"),
    ("shape_exec_ok.zed", LEGACY, "f64:0x4018000000000000"),
];

const POSITIVE_UNIT_CONVERT: &[(&str, &[SyntaxMode], &str)] = &[
    ("units_rescale_bit_to_byte.zed", BOTH, "int:2"),
    ("units_neg_rescale_ok.zed", BOTH, "int:-2"),
    ("units_rescale_kib_int.zed", BOTH, "int:1024"),
    ("units_rescale_kib_f64.zed", BOTH, "f64:0x4090000000000000"),
    ("units_cmp_cross_unit.zed", BOTH, "bool:true"),
    ("units_runtime_convert.zed", BOTH, "int:2402"),
];

const POSITIVE_FAMILIES: &[(&str, &[SyntaxMode], &str)] = &[
    ("order_join_ok.zed", BOTH, "int:2"),
    ("inexact_ok.zed", BOTH, "f64:0x3fe0000000000000"),
    ("approx_ok.zed", BOTH, "f64:0x4008000000000000"),
    ("fixed_ok.zed", BOTH, "int:0"),
    ("quant_ok.zed", BOTH, "int:0"),
    ("intro_units_ok.zed", BOTH, "str:\"km/h\""),
    ("intro_inexact_ok.zed", BOTH, "bool:true"),
    ("intro_user_facet_ok.zed", BOTH, "bool:true"),
    ("algebras_ok.zed", BOTH, "f64:0x3ff0000000000000"),
    ("layout_ok.zed", BOTH, "int:0"),
    ("linalg_matmul_ok.zed", BOTH, "f64:0x4036000000000000"),
    (
        "linalg_matmul_shaped_ok.zed",
        LEGACY,
        "f64:0x4036000000000000",
    ),
    ("user_facet_parity_ok.zed", BOTH, "int:18"),
];

fn fixture_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/facets")
}

fn read_fixture(name: &str) -> Result<String, Box<dyn Error>> {
    Ok(std::fs::read_to_string(fixture_dir().join(name))?)
}

/// Compiles `name` in `mode` and returns `(codes, rendered plain diagnostics)`.
fn compile_codes(name: &str, mode: SyntaxMode) -> Result<(Vec<String>, String), Box<dyn Error>> {
    let src = read_fixture(name)?;
    let unit = compile_source_with_mode(name, &src, CompileConfig::default(), mode)?;
    let codes = unit
        .diagnostics
        .as_slice()
        .iter()
        .map(|d| d.code.as_str().to_owned())
        .collect();
    Ok((
        codes,
        unit.render_diagnostics(zed_driver::DiagFormat::Plain),
    ))
}

fn check_negative(cases: &[(&str, &[SyntaxMode], &str, &str)]) -> TestRes {
    for &(name, modes, code, text) in cases {
        for &mode in modes {
            let (codes, rendered) = compile_codes(name, mode)?;
            assert!(
                codes.iter().any(|c| c == code),
                "{name} ({mode:?}): expected {code}, got {codes:?}\n{rendered}"
            );
            assert!(
                rendered.contains(text),
                "{name} ({mode:?}): rendered diagnostics lack `{text}`:\n{rendered}"
            );
        }
    }
    Ok(())
}

/// Each fixture compiles clean in its modes and prints `expected` on the
/// kernel, both JIT paths, and a stripped AOT ELF.
fn check_positive(cases: &[(&str, &[SyntaxMode], &str)]) -> TestRes {
    for &(name, modes, expected) in cases {
        let src = read_fixture(name)?;
        for &mode in modes {
            let (codes, rendered) = compile_codes(name, mode)?;
            assert!(
                codes.is_empty(),
                "{name} ({mode:?}) must compile clean:\n{rendered}"
            );
            let tag = format!("r6_facet_{}", name.trim_end_matches(".zed"));
            let rep = verify_differential_with_mode(&tag, &src, &OracleConfig::default(), mode)?;
            assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
            assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical, "{name}");
            assert_eq!(
                rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
                "{name}"
            );
            assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical, "{name}");
            assert_eq!(rep.aot_canonical, expected, "{name} ({mode:?})");
            assert_eq!(rep.max_check_executions, 1, "{name}: duplicate check");
            let unit = compile_source_with_mode(name, &src, CompileConfig::default(), mode)?;
            let jit = run_jit(&unit, &RunConfig::default(), None)?;
            assert_eq!((jit.canonical.as_str(), jit.live_objects), (expected, 0));
            audit_stripped_elf(&tag, &unit, expected)?;
        }
    }
    Ok(())
}

/// Links `unit` into a stripped AOT ELF, rejects any compiler symbol in it,
/// and checks the ELF prints `expected`.
fn audit_stripped_elf(tag: &str, unit: &CompiledUnit, expected: &str) -> TestRes {
    let dir = std::env::temp_dir().join(format!("zed-r6-facet-elf-{}-{tag}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let cfg = BuildConfig::new(dir.join(tag));
    assert!(cfg.strip && cfg.output_mode == AotOutputMode::PrintResult);
    let linked = link_aot_object(&emit_aot_object(unit, &cfg)?, &cfg)?;
    assert!(linked.binary.size_bytes < MAX_STANDALONE_AOT_BYTES, "{tag}");
    eprintln!("[{tag}] stripped ELF {} bytes", linked.binary.size_bytes);
    let elf = inspect_elf64(&std::fs::read(&linked.binary.path)?)?;
    let names = elf.defined.iter().map(|s| s.name.as_str());
    for sym in names.chain(elf.undefined.iter().map(String::as_str)) {
        assert!(
            !COMPILER_SYMBOL_DENYLIST.iter().any(|f| sym.contains(f)),
            "[{tag}] compiler symbol `{sym}` in stripped ELF"
        );
    }
    let out = Command::new(&linked.binary.path).output()?;
    let _ = std::fs::remove_dir_all(&dir);
    assert!(out.status.success(), "[{tag}] ELF run failed");
    assert_eq!(String::from_utf8(out.stdout)?.trim_end(), expected, "{tag}");
    Ok(())
}

#[test]
fn r6_facet_negative_controls_fail_closed_in_both_modes() -> TestRes {
    check_negative(NEGATIVE_CORE)?;
    check_negative(NEGATIVE_FAMILIES)
}

#[test]
fn r6_facet_positive_controls_compile_clean_and_pass_4way_parity() -> TestRes {
    check_positive(POSITIVE_CORE)
}

/// Unit conversions, rescales, and cross-unit comparisons execute on all four
/// paths: `16 bit -> B` is 2, `(-16) bit -> B` is -2, `1 KiB -> B` is 1024,
/// `7 bit < 1 B` holds, and runtime rescales and `.to` calls agree.
#[test]
fn r6_facet_unit_conversions_execute_with_4way_parity() -> TestRes {
    check_positive(POSITIVE_UNIT_CONVERT)
}

#[test]
fn r6_facet_all_families_pass_4way_parity() -> TestRes {
    check_positive(POSITIVE_FAMILIES)
}

#[test]
fn r6_facet_disk_fixtures_have_zero_orphans() -> TestRes {
    let mut covered: BTreeSet<String> = BTreeSet::new();
    for &(name, ..) in NEGATIVE_CORE.iter().chain(NEGATIVE_FAMILIES) {
        covered.insert(name.to_owned());
    }
    for &(name, ..) in POSITIVE_CORE
        .iter()
        .chain(POSITIVE_UNIT_CONVERT)
        .chain(POSITIVE_FAMILIES)
    {
        covered.insert(name.to_owned());
    }
    let mut on_disk: BTreeSet<String> = BTreeSet::new();
    for entry in std::fs::read_dir(fixture_dir())? {
        let name = entry?.file_name().to_string_lossy().into_owned();
        if name.ends_with(".zed") {
            on_disk.insert(name);
        }
    }
    assert_eq!(on_disk, covered, "every disk fixture must be tested");
    Ok(())
}

#[test]
fn r6_facet_inline_variants_cover_default_entry_point() -> TestRes {
    let bad = [
        (
            "main() -> f64 = (1.0 with units(\"kg\")) - (2.0 with units(\"m\"));\n",
            "E_UNIT_MISMATCH",
        ),
        (
            "f(x: f64 with units(\"m\")) -> f64 with units(\"s\") = x;\nmain() -> f64 = 0.0;\n",
            "E_UNIT_MISMATCH",
        ),
        (
            "same(a: [f64; 4]) -> [f64; 4] = a;\nf(b: [f64; 5]) -> [f64; 4] = same(b);\nmain() -> int = 0;\n",
            "E_TENSOR_SHAPE_MISMATCH",
        ),
    ];
    for (src, code) in bad {
        let unit = compile_source("inline_bad.zed", src, CompileConfig::default())?;
        assert!(
            unit.diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code.as_str() == code),
            "expected {code}:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
    }
    let ok = [
        "twice(x: f64) -> f64 = x + x;\nmain() -> f64 = twice(1.5 with units(\"m\"));\n",
        "scale(x: f64) -> f64 = x * 2.0;\nmain() -> f64 = scale(3.0 with units(\"m\")) without units(\"m\");\n",
        "main() -> f64 = ((6.0 with units(\"m\")) / (2.0 with units(\"s\"))) without units(\"m/s\");\n",
    ];
    for src in ok {
        let unit = compile_source("inline_ok.zed", src, CompileConfig::default())?;
        assert!(
            !unit.has_errors(),
            "{src}\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
    }
    // Cover `Rat`, `F32`, `RwOp::Add` (`degC -> K`), and `Le`/`Eq`/`Ne` across ZIR + kernel.
    let all_ops = "\
t_rat(x: rat with units(\"km\")) -> rat with units(\"m\") = x.to(\"m\");
t_f32(x: f32 with units(\"km\")) -> f32 with units(\"m\") = x.to(\"m\");
t_add(x: f64 with units(\"degC\")) -> f64 with units(\"K\") = x.to(\"K\");
t_cmp(a: int with units(\"bit\"), b: int with units(\"B\")) -> bool =
  a <= b && (8 with units(\"bit\")) == b && a != b && b > a && b >= a;
main() -> bool =
  t_rat(0.5r with units(\"km\")) == (500r with units(\"m\"))
    && t_f32(1.0f32 with units(\"km\")) > (999.0f32 with units(\"m\"))
    && t_add(0.0 with units(\"degC\")) > (273.0 with units(\"K\"))
    && t_cmp(7 with units(\"bit\"), 1 with units(\"B\"));
";
    let rep = verify_differential_with_mode(
        "r6_facet_unit_rw_all_ops",
        all_ops,
        &OracleConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert_eq!(rep.kernel_canonical, "bool:true");
    assert_eq!(rep.aot_canonical, "bool:true");
    Ok(())
}

#[test]
fn r6_facet_kernel_elab_refuses_unchecked_to_and_unknown_with() {
    for src in [
        "main(x: f64) -> f64 = x.to(\"m\");",
        "main() -> int = 1 with brand(#tag);",
    ] {
        let mut interner = Interner::new();
        let (parsed, resolved, typed) =
            check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
        assert!(
            elab::lower_unit_to_kernel(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            )
            .is_err(),
            "expected kernel elab error for `{src}`"
        );
    }
}
