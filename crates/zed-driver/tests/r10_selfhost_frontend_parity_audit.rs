//! Pre-v0.0.1 adversarial Rust-vs-Selfhost frontend & Stage1 parity audit suite.
//!
//! Covers confirmed Rust-vs-Selfhost divergences in `zed/selfhost/{domains,check}/`:
//! 1. Extended 15-float literal parsing (`tf32`, `e8m0`, `f8*`, `f6*`, `f4e2m1`, `f128`) and
//!    single-step exact RNE rounding (`4ba8dc65`) across `domains/low_float_round.zed`,
//!    `check/numeric_family.zed`, `check/lit.zed`, and `check/s4_core/util.zed`.
//! 2. Extended float literal type inference (`check/infer_lit.zed`) carrier parity (`f32` for
//!    low-precision formats, `f64` for `f128`).
//! 3. Fallible discard-guard ZIR lowering (`check/elab/lower_discard.zed`) emitting `IsAnyAtom`
//!    `Gamma` guards with linear `port_states` threading (`f5e7b147`, `design/06-04` Inv. 18).
//! 4. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!    < 1 MB`, `0` compiler symbols, `0` RPATH, `live_objects() == 0`).
//! 5. Hardware-PMU `1x -> 8x` linear scaling (`zed-benchkit`) + negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
};
use zed_check::elab::lower_unit_to_zir;
use zed_check::lit::parse_float_lexeme;
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig,
    SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, run_jit, run_workspace_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_types::FloatKind;
use zed_zir::{NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static SEQ: AtomicU64 = AtomicU64::new(0);
const PREFERRED_CAP: f64 = 9.0;

const PKGS: [&str; 13] = [
    "check", "zir", "kernel", "resolve", "types", "syntax", "domains", "span", "hash", "ds",
    "intern", "num", "diag",
];

fn selfhost_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost")
}

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), Box<dyn Error>> {
    for ent in fs::read_dir(dir)? {
        let p = ent?.path();
        if p.is_dir() {
            collect_zed_files(&p, out)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(p);
        }
    }
    Ok(())
}

struct StagedSelfhost {
    root: PathBuf,
    entry: PathBuf,
}

impl StagedSelfhost {
    fn new(tag: &str, pkgs: &[&str], probe_src: &str) -> Result<Self, Box<dyn Error>> {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let root =
            std::env::temp_dir().join(format!("zed-fe-par-{tag}-{}-{id}", std::process::id()));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let sh = selfhost_dir();
        for pkg in pkgs {
            let mut files = Vec::new();
            collect_zed_files(&sh.join(pkg), &mut files)?;
            for p in files {
                let dst = root.join(p.strip_prefix(&sh)?);
                if let Some(parent) = dst.parent() {
                    fs::create_dir_all(parent)?;
                }
                fs::copy(&p, &dst)?;
            }
        }
        let entry = root.join("probe.zed");
        fs::write(&entry, probe_src)?;
        Ok(Self { root, entry })
    }
}

impl Drop for StagedSelfhost {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn kind_code(k: FloatKind) -> i64 {
    match k {
        FloatKind::F64 => 64,
        FloatKind::F32 => 32,
        FloatKind::F16 => 16,
        FloatKind::Bf16 => 116,
    }
}

fn rust_expected_float_row(raw: &str, neg: bool) -> String {
    match parse_float_lexeme(raw, neg) {
        None => "none".to_string(),
        Some((v, k)) => {
            let bits = if v.is_nan() {
                0x7ff8_0000_0000_0000u64
            } else {
                v.to_bits()
            };
            format!("{bits}:{}", kind_code(k))
        }
    }
}

#[test]
fn diff_extended_float_literal_single_step_rne_parity() -> TestRes {
    let cases: [(&str, bool); 15] = [
        ("2049.00000000000000000001tf32", false),
        ("3.00000000000000000001e8m0", false),
        ("2.5f4e2m1", false),
        ("4.0e8m0", false),
        ("1.5f128", true),
        ("1e2f8e4m3fn", false),
        ("0.0tf32", false),
        ("0.0tf32", true),
        ("1e6000tf32", false),
        ("1e6000tf32", true),
        ("1e-6000tf32", false),
        ("1e-6000tf32", true),
        ("1e-6000e8m0", false),
        ("1e-6000e8m0", true),
        ("1.2.3tf32", false),
    ];
    let rust_expected: Vec<String> = cases
        .iter()
        .map(|(raw, neg)| rust_expected_float_row(raw, *neg))
        .collect();

    let mut body = String::from(
        "import check.lit.{parse_float_lexeme_bits};\n\
         import check.s4_core.util.{parse_float_lexeme};\n\
         import domains.core_float_bits.{FloatKind};\n\
         kcode(k: FloatKind) -> int = match k { #f64 -> 64, #f32 -> 32, #f16 -> 16, #bf16 -> 116 };\n\
         fmt_lit(raw: Utf8String, neg: bool) -> Utf8String {\n\
           a = match parse_float_lexeme_bits(raw, neg) {\n\
             #none -> \"none\",\n\
             (b, k) -> \"${b}:${kcode(k)}\",\n\
           };\n\
           b = match parse_float_lexeme(raw, neg) {\n\
             #none -> \"none\",\n\
             (cf, ko) -> {\n\
               kk: FloatKind = match ko { #none -> #f64, x -> x };\n\
               \"${cf.bits}:${kcode(kk)}\"\n\
             },\n\
           };\n\
           if a == b then a else \"MISMATCH(${a}!=${b})\"\n\
         }\n\
         main() -> Utf8String {\n\
           rows = [\n",
    );
    for (raw, neg) in &cases {
        body.push_str(&format!("    fmt_lit(\"{raw}\", {neg}),\n"));
    }
    body.push_str(
        "  ];\n         loop i { initial .out = \"\"; while i < rows.len; r = rows[i] else #outOfBounds -> \"\";          out' = if i == 0 then r else out ++ \",\" ++ r; }.out\n         }\n",
    );

    let ws = StagedSelfhost::new("ext-float", &PKGS, &body)?;
    let out = run_workspace_jit(&ws.entry, dot_pkg_config(), &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "Perceus RC leak on ext-float probe");
    let want = format!("\"{}\"", rust_expected.join(","));
    assert_eq!(
        out.surface, want,
        "selfhost parse_float_lexeme_bits / parse_float_lexeme diverged from Rust"
    );
    Ok(())
}

#[test]
fn diff_extended_float_infer_lit_carrier_parity() -> TestRes {
    let probe = r#"
import check.infer_lit.{check_float_lit};
import check.s5a_core.env_ops.{type_env_new};
import check.s5a_core.types.{CheckInputs};
import check.s5a_core.types_ops.{resolved_view_empty};
import intern.interner.{interner_intern, interner_new};
import syntax.ast.{arena_new};
import types.subtype.{arena_is_subtype};
check_one(raw: Utf8String) -> int {
  (it0, sym) = interner_intern(interner_new(), raw);
  res = resolved_view_empty();
  (env, it1) = type_env_new(res, it0);
  inputs = CheckInputs(ast: arena_new(), resolved: res, interner: it1, source: "");
  (env1, ty) = check_float_lit(env, inputs, sym, #synth);
  if arena_is_subtype(env1.arena, ty.raw, env1.arena.f32_ty.raw) { 32 } else if arena_is_subtype(env1.arena, ty.raw, env1.arena.f64_ty.raw) { 64 } else { 0 }
}
main() -> [int] = [check_one("2.5f4e2m1"), check_one("4.0e8m0"), check_one("2049.0tf32"), check_one("1e2f8e4m3fn"), check_one("1.5f128")];
"#;
    let ws = StagedSelfhost::new("infer-ext-float", &PKGS, probe)?;
    let out = run_workspace_jit(&ws.entry, dot_pkg_config(), &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "Perceus RC leak on infer-ext-float");
    assert_eq!(
        out.surface, "[32, 32, 32, 32, 64]",
        "selfhost check_float_lit must infer f32 for low-float suffixes and f64 for f128"
    );
    Ok(())
}

#[test]
fn diff_discard_guard_zir_is_any_atom_gamma_parity() -> TestRes {
    let sample_src = "\
fail_fn(flag: bool) -> int | #boom = if flag then #boom else 7;
caller(flag: bool) -> int | #boom {
  _ = fail_fn(flag);
  42
}
";
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source_with_config(
        FileId(0),
        sample_src,
        &mut interner,
        CheckConfig::default(),
    );
    assert!(
        !resolved.has_errors() && !typed.has_errors(),
        "rust check failed"
    );
    let (rust_zir, _) = lower_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let rust_has_is_any_atom = rust_zir
        .nodes
        .values()
        .any(|n| matches!(n.kind, NodeKind::Prim(PrimOp::IsAnyAtom)));
    assert!(
        rust_has_is_any_atom,
        "Rust ZIR must emit PrimOp::IsAnyAtom for fallible `_ = fail_fn(flag);`"
    );

    let probe = r#"
import check.elab.lower_expr_with.{lower_unit_to_zir};
import check.s4_core.typed_unit.{typed_unit_new};
import intern.interner.{interner_intern, interner_new};
import resolve.lookup.{ResolvedUnit};
import resolve.model.{DefId, DefInfo, ScopeId, UnitId};
import resolve.overload_arena.{OverloadArena};
import resolve.unit_exports.{unit_exports_new};
import resolve.walk_tables.{ResolutionTables};
import span.types.{BytePos, FileId, span_new};
import syntax.ast.{arena_alloc_decl, arena_alloc_expr, arena_alloc_stmt, arena_new};
import syntax.ast.decl.{StmtBind};
import syntax.ast.decl_item.{DeclFunction};
import syntax.ast.expr.{ExprBlock};
import types.arena_intern as tai;
import types.arena_ops.{ty_union};

main() -> (bool, bool) {
  f0 = FileId(raw: 0);
  sp0 = span_new(f0, BytePos(raw: 0), BytePos(raw: 1));
  sp1 = span_new(f0, BytePos(raw: 2), BytePos(raw: 3));
  sp2 = span_new(f0, BytePos(raw: 4), BytePos(raw: 5));
  (it0, sym_main) = interner_intern(interner_new(), "main");
  (it1, sym_boom) = interner_intern(it0, "boom");
  (it2, sym_42) = interner_intern(it1, "42");
  ta0 = tai.arena_new();
  ur = ty_union(ta0, [ta0.int_ty, ta0.any_atom]);
  ta2 = ur.arena;
  fallible_ty = ur.id;
  (a1, e_boom) = arena_alloc_expr(arena_new(), #atom(sym_boom), sp1);
  (a2, e_42) = arena_alloc_expr(a1, #int(sym_42), sp2);
  (a3, s_disc) = arena_alloc_stmt(a2, #bind(StmtBind(is_local: false, targets: [#wild], ty: #none, value: e_boom)), sp1);
  (a4, e_blk) = arena_alloc_expr(a3, #block(ExprBlock(stmts: [s_disc], tail: e_42)), sp0);
  m_decl = DeclFunction(is_local: false, name: sym_main, params: [], ret_ty: #none, body: e_blk, tests: []);
  (a5, did_m) = arena_alloc_decl(a4, #function(m_decl), sp0);
  main_def = DefId(raw: 0);
  d_main = DefInfo(name: sym_main, kind: #dkFunc, visibility: #visPublic, unit: UnitId(raw: 0), scope: ScopeId(raw: 0), span: sp0, is_top: true);
  tables = ResolutionTables(expr_res: Map(), type_res: Map(), pat_res: Map(), decl_defs: Map().set(did_m, main_def), decl_all_defs: Map(), call_arg_pun_res: Map(), record_field_pun_res: Map(), struct_import_res: Map());
  resolved = ResolvedUnit(unit: UnitId(raw: 0), root_scope: ScopeId(raw: 0), defs: [d_main], scopes: [], overloads: OverloadArena(chains: [], entries: []), exports: unit_exports_new(), tables:, errors: []);
  tu = typed_unit_new(ta2) with { expr_types = Map().set(e_boom, fallible_ty).set(e_42, ta2.int_ty).set(e_blk, fallible_ty), def_types = Map().set(main_def.raw, fallible_ty) };
  match lower_unit_to_zir(a5, [did_m], resolved, tu, it2) {
    #err(_) -> (false, false),
    #ok((m, _)) -> {
      st = loop i {
        initial .has_is_atom = false;
        initial .has_gamma = false;
        while i < m.nodes.len;
        nd_is_atom = match m.nodes[i] { #outOfBounds -> false, nd -> match nd.kind { #prim(p) -> p is #isAnyAtom, _ -> false } };
        nd_is_gamma = match m.nodes[i] { #outOfBounds -> false, nd -> nd.kind is #gamma(_) };
        has_is_atom' = has_is_atom || nd_is_atom;
        has_gamma' = has_gamma || nd_is_gamma;
      };
      (st.has_is_atom, st.has_gamma)
    },
  }
}
"#;
    let ws = StagedSelfhost::new("discard-guard", &PKGS, probe)?;
    let out = run_workspace_jit(&ws.entry, dot_pkg_config(), &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "Perceus RC leak on discard-guard");
    assert_eq!(
        out.surface, "(true, true)",
        "selfhost lower_discard must emit IsAnyAtom + Gamma for fallible `_ = e;`"
    );
    Ok(())
}

#[test]
fn four_way_and_stripped_aot_elf_parity() -> TestRes {
    let probe = r#"
import check.numeric_family.{parse_extended_float_lexeme_bits};

fail_fn(flag: bool) -> int | #boom = if flag then #boom else 7;

run_discard(flag: bool) -> int | #boom {
  _ = fail_fn(flag);
  42
}

main() -> int {
  a = match parse_extended_float_lexeme_bits("2049.00000000000000000001tf32", false) { #none -> 0, (b, _) -> b };
  b = match parse_extended_float_lexeme_bits("3.00000000000000000001e8m0", false) { #none -> 0, (x, _) -> x };
  c = run_discard(true) else #boom -> 99;
  d = run_discard(false) else #boom -> 0;
  if a == 4656726412747603968 && b == 4616189618054758400 && c == 99 && d == 42 { 1 } else { 0 }
}
"#;
    let ws = StagedSelfhost::new(
        "four-way",
        &[
            "check", "types", "domains", "span", "intern", "num", "hash", "ds",
        ],
        probe,
    )?;
    let loaded = load_workspace_from_file(&ws.entry, &dot_pkg_config())?;
    let linked = link_workspace_to_source(&loaded);
    let report = verify_differential_with_mode(
        "fe_parity_4way.zed",
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(report.kernel_canonical, "int:1");
    assert_eq!(report.jit_pre_pe_canonical, "int:1");
    assert_eq!(report.jit_post_pe_canonical, "int:1");
    assert_eq!(report.aot_canonical, "int:1");

    let unit = compile_source_with_mode(
        "fe_parity_4way.zed",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "Perceus RC leak in 4-way probe");

    let elf_path = std::env::temp_dir().join(format!(
        "zed_fe_parity_4way_{}_{}.elf",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let mut build_cfg = BuildConfig::new(&elf_path);
    build_cfg.strip = true;
    build_aot(&unit, &build_cfg)?;
    let elf_bytes = fs::read(&elf_path)?;
    let _ = fs::remove_file(&elf_path);
    let max_bytes = usize::try_from(MAX_STANDALONE_AOT_BYTES)?;
    assert!(
        elf_bytes.len() <= max_bytes,
        "stripped AOT ELF exceeded 1 MB: {} bytes",
        elf_bytes.len()
    );
    let info = inspect_elf64(&elf_bytes)?;
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "AOT ELF must have 0 RPATH entries"
    );
    assert!(info.total_bytes <= MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn pmu_scaling_1x_to_8x_with_negative_controls() -> TestRes {
    let inputs: [&str; 8] = [
        "2049.00000000000000000001tf32",
        "3.00000000000000000001e8m0",
        "2.5f4e2m1",
        "4.0e8m0",
        "1.5f128",
        "1e2f8e4m3fn",
        "1e6000tf32",
        "1e-6000e8m0",
    ];
    let rep = check_scaling(
        "parse_extended_float_lexeme_1x_8x",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                let s = inputs[i % inputs.len()];
                if let Some((v, _)) = parse_float_lexeme(s, (i & 1) == 1) {
                    acc = acc.wrapping_add(v.to_bits());
                }
            }
            black_box(acc)
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio < PREFERRED_CAP,
        "expected linear work ratio < {PREFERRED_CAP}x, got {:.2}x",
        rep.work_ratio
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if let Some(b) = rep.bytes_ratio {
        assert!(
            b < PREFERRED_CAP,
            "expected linear heap ratio < {PREFERRED_CAP}x, got {b:.2}x"
        );
    }

    // Negative control 1: O(n^2) superlinear workload must fail WorkExpectation::Linear.
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i as u64).wrapping_mul(j as u64));
                }
            }
            black_box(acc)
        },
    )?;
    assert!(
        quad.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err(),
        "negative control 1 must reject O(n^2) workload, got {:.2}x",
        quad.work_ratio
    );

    // Negative control 2: allocating workload must fail BytesExpectation::ExpectZero.
    let alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "negative control 2 must reject unexpected allocation"
    );
    Ok(())
}
