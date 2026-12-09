#![forbid(unsafe_code)]
//! Self-hosted pure-Zed Extended Domains (`injective`, `shapes`, `units`, `units_affine`)
//! verification suite (`42` Rust files -> `87` pure `DotAssign` `.zed` modules):
//! 1. Hygiene (`<= 500` LOC, `<= 80` fn LOC, `<= 110` cols, `0` placeholder markers/host paths, AST-verified
//!    `SyntaxMode::DotAssign` `CanonFmt` 0-drift) and 0-warning multi-unit workspace compile.
//! 2. Real Rust-vs-Zed differential parity against `zed_domains::{shapes,injective,units,
//!    units_affine}`.
//! 3. Full 4-way parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!    `0` compiler symbols, `0` debug bytes, `0` RPATH, `live_objects() == 0`).

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_domains::injective::{
    CatalogEntry, FacetProofGrade, InjectivityOutcome, KeyDomain, KeyExpr, PieceBranch,
    apply_gf2_masks, check_injective, eval_bit_swizzle_int, invert_bit_swizzle_int,
    solve_gf2_stack, swizzle_basis_masks,
};
use zed_domains::shapes::{
    ShapeUnifier, SizeExpr, TensorShape, check_cross_shapes, check_dot_shapes,
    check_entrywise_shapes, check_inv_shape, check_matmul_shapes, check_norm_shape,
    check_solve_shapes,
};
use zed_domains::units::{
    LogBase, PRELUDE_TOTAL_SPELLING_COUNT, Unit, UnitDef, UnitInferSolver, UnitOp, UnitTerm,
    build_prelude_registry, check_unit_cmp, check_unit_op, lookup_prefix, parse_unit_text,
};
use zed_domains::units_affine::{
    AffinePointOp, CmpKind, ConstNumericVal, LogUnitOp, NumericKind, ShortestUnitIndex,
    apply_conversion, check_log_op, check_point_op, cmp_float_scaled_f64, eval_cross_unit_cmp,
    format_diagnostic_bytes, format_diagnostic_unit, format_interpolated_unit, plan_cross_unit_cmp,
    plan_explicit_conversion, plan_implicit_rescale, rat_to_f32_exact, rat_to_f64_exact,
};
use zed_domains::{Congruence, IntDomain, Interval};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, compile_workspace_file,
    inspect_elf64, link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::FileId;
use zed_syntax::ast_eq::check_modules_structurally_equal_with_mode;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r8_dom_ext_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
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
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn copy_dir_recursive(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for entry in fs::read_dir(src)? {
        let entry = entry?;
        let dst_path = dst.join(entry.file_name());
        if entry.file_type()?.is_dir() {
            copy_dir_recursive(&entry.path(), &dst_path)?;
        } else {
            fs::copy(entry.path(), &dst_path)?;
        }
    }
    Ok(())
}

fn collect_zed_files_under(rel_dir: &str, out: &mut Vec<String>) -> TestRes {
    let mut entries: Vec<PathBuf> = fs::read_dir(repo_root().join(rel_dir))?
        .filter_map(Result::ok)
        .map(|e| e.path())
        .collect();
    entries.sort();
    for p in entries {
        let rel = p
            .strip_prefix(repo_root())?
            .to_string_lossy()
            .replace('\\', "/");
        if p.is_dir() {
            collect_zed_files_under(&rel, out)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(rel);
        }
    }
    Ok(())
}

fn stage_domains_workspace(label: &str) -> Result<TempDirGuard, Box<dyn Error>> {
    let tmp = TempDirGuard::new(label)?;
    fs::write(tmp.path().join("zed.manifest"), "version = \"0.1.0\";\n")?;
    copy_dir_recursive(
        &repo_root().join("zed/selfhost/domains"),
        &tmp.path().join("domains"),
    )?;
    Ok(tmp)
}

fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn link_driver_source(label: &str, driver_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = stage_domains_workspace(label)?;
    let entry = tmp.path().join("driver.zed");
    fs::write(&entry, driver_src)?;
    let ws = load_workspace_from_file(&entry, &dot_pkg_cfg())?;
    assert!(
        !ws.has_errors(),
        "[{label}] workspace load failed:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    Ok(link_workspace_to_source(&ws))
}

fn run_driver_jit(label: &str, driver_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = stage_domains_workspace(label)?;
    let entry = tmp.path().join("driver.zed");
    fs::write(&entry, driver_src)?;
    let cw = compile_workspace_file(&entry, dot_pkg_cfg())?;
    assert!(
        !cw.has_errors() && cw.diagnostics.warning_count() == 0,
        "[{label}] compile errors/warnings:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let out = run_jit(cw.require_compiled()?, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "[{label}] JIT leaked RC objects");
    Ok(out.canonical)
}

fn check_max_fn_loc(rel: &str, src: &str) -> TestRes {
    let lines: Vec<&str> = src.lines().collect();
    let mut i = 0usize;
    while i < lines.len() {
        let line = lines[i];
        let starts_fn = !line.starts_with([' ', '\t'])
            && !line.starts_with("//")
            && !line.starts_with("import ")
            && !line.starts_with("struct ")
            && !line.starts_with("type ")
            && (line.contains(") -> ") || line.starts_with("local "));
        if starts_fn && line.contains('(') {
            let (start, mut depth, mut saw_brace, mut end) = (i, 0i32, false, i);
            while end < lines.len() {
                for ch in lines[end].chars() {
                    if ch == '{' {
                        depth += 1;
                        saw_brace = true;
                    } else if ch == '}' {
                        depth -= 1;
                    }
                }
                if (!saw_brace && lines[end].trim_end().ends_with(';')) || (saw_brace && depth <= 0)
                {
                    break;
                }
                end += 1;
            }
            let fn_loc = end.saturating_sub(start) + 1;
            assert!(
                fn_loc <= 80,
                "{rel}:{} function exceeds 80 LOC ({fn_loc}): {}",
                start + 1,
                lines[start]
            );
            i = end + 1;
        } else {
            i += 1;
        }
    }
    Ok(())
}

fn verify_zed_file_hygiene(rel: &str) -> TestRes {
    let abs = repo_root().join(rel);
    let src = fs::read_to_string(&abs)?;
    let mut i1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, SyntaxMode::DotAssign);
    assert!(p1.errors.is_empty(), "{rel} parse errors: {:?}", p1.errors);
    let fmt1 = format_source_canonical_with_mode(FileId(0), &src, SyntaxMode::DotAssign)?;
    let fmt2 =
        format_source_canonical_with_mode(FileId(1), &fmt1.formatted, SyntaxMode::DotAssign)?;
    assert_eq!(fmt1.formatted, fmt2.formatted, "{rel} non-idempotent fmt");
    if fmt1.formatted != src {
        for (idx, (a, b)) in src.lines().zip(fmt1.formatted.lines()).enumerate() {
            if a != b {
                return Err(format!(
                    "{rel}:{} CanonFmt drift:\n  file: {a}\n  want: {b}",
                    idx + 1
                )
                .into());
            }
        }
        return Err(format!("{rel} CanonFmt line count drift").into());
    }
    let loc = src.lines().count();
    assert!(loc <= 500, "{rel} exceeds 500 LOC ceiling ({loc})");
    for (idx, line) in src.lines().enumerate() {
        let cols = line.chars().count();
        assert!(cols <= 110, "{rel}:{} exceeds 110 cols ({cols})", idx + 1);
        assert!(
            !line.contains(concat!("/", "home/")),
            "{rel}:{} host path",
            idx + 1
        );
        assert!(
            !line.contains(concat!("TO", "DO")) && !line.contains(concat!("FIX", "ME")),
            "{rel}:{} placeholder marker",
            idx + 1
        );
    }
    check_max_fn_loc(rel, &src)?;
    let mut i2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(2), &fmt1.formatted, &mut i2, SyntaxMode::DotAssign);
    assert!(p2.errors.is_empty(), "{rel} reparse errors");
    assert!(
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
            SyntaxMode::DotAssign
        )
        .is_ok(),
        "{rel} CanonFmt altered AST"
    );
    Ok(())
}

fn audit_stripped_elf_strict(tag: &str, elf_bytes: &[u8]) -> TestRes {
    let audit = check_standalone_elf(
        elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(elf_bytes)?.is_empty());
    let info = inspect_elf64(elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.to_ascii_lowercase().contains(&bad.to_ascii_lowercase()),
                "[{tag}] disallowed symbol `{sym}`"
            );
        }
    }
    Ok(())
}

fn assert_4way_dot_assign_and_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected, "[{tag}] output mismatch");
    assert!(rep.max_check_executions <= 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected);
    assert_eq!(jit_out.live_objects, 0, "[{tag}] JIT leaked RC objects");
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join("aot_bin")))?;
    audit_stripped_elf_strict(tag, &fs::read(&built.binary.path)?)
}

fn outcome_code(out: &InjectivityOutcome) -> i64 {
    match out {
        InjectivityOutcome::Proven(w) => match w.entry {
            CatalogEntry::Identity => 1,
            CatalogEntry::TuplePermute => 2,
            CatalogEntry::ComponentProduct => 3,
            CatalogEntry::WideningResidue => 4,
            CatalogEntry::StrictMonotone => 5,
            CatalogEntry::ContiguousMod => 6,
            CatalogEntry::EuclideanPackUnpack => 7,
            CatalogEntry::FullColumnRankAffine => 8,
            CatalogEntry::VerifiedFacet => 9,
            CatalogEntry::BitSwizzleAffine => 10,
        },
        InjectivityOutcome::Collision(_) => 20,
        InjectivityOutcome::Refused(_) => 30,
    }
}

#[test]
fn test_01_all_87_files_hygiene_canonfmt_and_workspace_compile() -> TestRes {
    let mut files = Vec::new();
    collect_zed_files_under("zed/selfhost/domains", &mut files)?;
    files.sort();
    assert!(
        files.len() >= 87,
        "expected at least 87 extended-domain .zed files, found {}",
        files.len()
    );
    for rel in &files {
        verify_zed_file_hygiene(rel)?;
    }
    let tmp = stage_domains_workspace("hygiene_all_87")?;
    for rel in [
        "domains/shapes.zed",
        "domains/injective.zed",
        "domains/units.zed",
        "domains/units_affine.zed",
    ] {
        let cw = compile_workspace_file(&tmp.path().join(rel), dot_pkg_cfg())?;
        assert!(
            !cw.has_errors() && cw.diagnostics.warning_count() == 0,
            "{rel} errors/warnings:\n{}",
            cw.render_diagnostics(DiagFormat::Plain)
        );
    }
    Ok(())
}

#[test]
fn test_02_shapes_differential_parity_vs_rust() -> TestRes {
    let mut u = ShapeUnifier::new();
    let (n, m) = (u.fresh_var(), u.fresh_var());
    let (mm_out, _) = check_matmul_shapes(
        &mut u,
        &TensorShape::matrix(SizeExpr::var(n), SizeExpr::from_usize(4)),
        &TensorShape::matrix(SizeExpr::var(m), SizeExpr::from_usize(6)),
    )?;
    let rust_m = u
        .solve()?
        .resolved_const(&SizeExpr::var(m))
        .and_then(|v| v.to_i64())
        .unwrap_or(-1);
    let rust_mm_rank = i64::try_from(mm_out.rank())?;
    let mut u2 = ShapeUnifier::new();
    let v3 = TensorShape::vector(SizeExpr::from_usize(3));
    let v4 = TensorShape::vector(SizeExpr::from_usize(4));
    let v5 = TensorShape::vector(SizeExpr::from_usize(5));
    let v6 = TensorShape::vector(SizeExpr::from_usize(6));
    let v7 = TensorShape::vector(SizeExpr::from_usize(7));
    let m44 = TensorShape::matrix(SizeExpr::from_usize(4), SizeExpr::from_usize(4));
    let m45 = TensorShape::matrix(SizeExpr::from_usize(4), SizeExpr::from_usize(5));
    let flags = i64::from(check_entrywise_shapes(&mut u2, &v5, &v5).is_ok())
        + i64::from(check_entrywise_shapes(&mut u2, &v5, &v6).is_err())
        + i64::from(check_cross_shapes(&mut u2, &v3, &v3).is_ok())
        + i64::from(check_cross_shapes(&mut u2, &v7, &v7).is_ok())
        + i64::from(check_cross_shapes(&mut u2, &v4, &v4).is_err())
        + i64::from(check_inv_shape(&mut u2, &m44).is_ok())
        + i64::from(check_inv_shape(&mut u2, &m45).is_err());
    let ranks = i64::try_from(check_dot_shapes(&mut u2, &v3, &v3)?.rank())?
        + i64::try_from(check_norm_shape(&v3)?.rank())?
        + i64::try_from(check_solve_shapes(&mut u2, &m44, &v4)?.rank())?;
    let mut uc = ShapeUnifier::new();
    let (vx, vy) = (uc.fresh_var(), uc.fresh_var());
    uc.unify_size(
        0,
        &SizeExpr::from_usize(2)
            .mul_expr(&SizeExpr::var(vx))
            .add_expr(&SizeExpr::from_usize(3).mul_expr(&SizeExpr::var(vy))),
        &SizeExpr::from_usize(12),
    )?;
    uc.unify_size(
        1,
        &SizeExpr::from_usize(3)
            .mul_expr(&SizeExpr::var(vx))
            .add_expr(&SizeExpr::from_usize(2).mul_expr(&SizeExpr::var(vy))),
        &SizeExpr::from_usize(13),
    )?;
    let cyc_err = i64::from(uc.solve().is_err());
    let mut uo = ShapeUnifier::new();
    let (vn, vk) = (uo.fresh_var(), uo.fresh_var());
    uo.unify_size(
        0,
        &SizeExpr::var(vk),
        &SizeExpr::var(vn).add_expr(&SizeExpr::from_usize(2)),
    )?;
    uo.unify_size(1, &SizeExpr::var(vn), &SizeExpr::from_usize(7))?;
    let rust_k = uo
        .solve()?
        .resolved_const(&SizeExpr::var(vk))
        .and_then(|v| v.to_i64())
        .unwrap_or(-1);
    let rust_tr0 = TensorShape::matrix(SizeExpr::from_usize(2), SizeExpr::from_usize(5))
        .transpose_2m()?
        .static_dims()
        .unwrap_or_default()
        .first()
        .and_then(Int::to_i64)
        .unwrap_or(-1);
    let rust_score = rust_m * 100000
        + rust_mm_rank * 10000
        + (flags + cyc_err) * 1000
        + ranks * 100
        + rust_k * 10
        + rust_tr0;

    let zed_driver = r#"
import domains.shapes.{shapes_module_ready};
import domains.shapes.ops.{check_cross_shapes, check_dot_shapes, check_entrywise_shapes, check_inv_shape, check_matmul_shapes, check_norm_shape, check_solve_shapes};
import domains.shapes.shape_type.{shape_matrix, shape_rank, shape_static_dims, shape_transpose_2m, shape_vector};
import domains.shapes.size_expr.{size_add, size_from_int, size_mul, size_var};
import domains.shapes.unify.{sol_resolved_const, unifier_fresh_var, unifier_new, unifier_solve, unifier_unify_size};
main() -> int {
    (u0, n) = unifier_fresh_var(unifier_new()); (u1, m) = unifier_fresh_var(u0);
    (zm, zmm_rank) = match check_matmul_shapes(u1, shape_matrix(size_var(n), size_from_int(4)), shape_matrix(size_var(m), size_from_int(6))) {
        #err(_) -> (-1, -1),
        #ok(u2, out, _) -> match unifier_solve(u2) {
            #err(_) -> (-1, -1),
            #ok(sol) -> match sol_resolved_const(sol, size_var(m)) { #none -> (-1, shape_rank(out)), v -> (v, shape_rank(out)) },
        },
    };
    v3 = shape_vector(size_from_int(3)); v4 = shape_vector(size_from_int(4)); v5 = shape_vector(size_from_int(5));
    v6 = shape_vector(size_from_int(6)); v7 = shape_vector(size_from_int(7));
    m44 = shape_matrix(size_from_int(4), size_from_int(4)); m45 = shape_matrix(size_from_int(4), size_from_int(5));
    flags = (match check_entrywise_shapes(unifier_new(), v5, v5) { #ok(_, _) -> 1, #err(_) -> 0 })
        + (match check_entrywise_shapes(unifier_new(), v5, v6) { #ok(_, _) -> 0, #err(_) -> 1 })
        + (match check_cross_shapes(unifier_new(), v3, v3) { #ok(_, _) -> 1, #err(_) -> 0 })
        + (match check_cross_shapes(unifier_new(), v7, v7) { #ok(_, _) -> 1, #err(_) -> 0 })
        + (match check_cross_shapes(unifier_new(), v4, v4) { #ok(_, _) -> 0, #err(_) -> 1 })
        + (match check_inv_shape(unifier_new(), m44) { #ok(_, _) -> 1, #err(_) -> 0 })
        + (match check_inv_shape(unifier_new(), m45) { #ok(_, _) -> 0, #err(_) -> 1 });
    ranks = (match check_dot_shapes(unifier_new(), v3, v3) { #ok(_, s) -> shape_rank(s), #err(_) -> -1 })
        + (match check_norm_shape(v3) { #ok(s) -> shape_rank(s), #err(_) -> -1 })
        + (match check_solve_shapes(unifier_new(), m44, v4) { #ok(_, s) -> shape_rank(s), #err(_) -> -1 });
    (uc0, vx) = unifier_fresh_var(unifier_new()); (uc1, vy) = unifier_fresh_var(uc0);
    l1 = size_add(size_mul(size_from_int(2), size_var(vx)), size_mul(size_from_int(3), size_var(vy)));
    l2 = size_add(size_mul(size_from_int(3), size_var(vx)), size_mul(size_from_int(2), size_var(vy)));
    cyc_err = match unifier_unify_size(uc1, 0, l1, size_from_int(12)) {
        #err(_) -> 1,
        #ok(uc2) -> match unifier_unify_size(uc2, 1, l2, size_from_int(13)) {
            #err(_) -> 1, #ok(uc3) -> match unifier_solve(uc3) { #err(_) -> 1, #ok(_) -> 0 },
        },
    };
    (uo0, vn) = unifier_fresh_var(unifier_new()); (uo1, vk) = unifier_fresh_var(uo0);
    zk = match unifier_unify_size(uo1, 0, size_var(vk), size_add(size_var(vn), size_from_int(2))) {
        #err(_) -> -1,
        #ok(uo2) -> match unifier_unify_size(uo2, 1, size_var(vn), size_from_int(7)) {
            #err(_) -> -1,
            #ok(uo3) -> match unifier_solve(uo3) { #err(_) -> -1, #ok(os) -> match sol_resolved_const(os, size_var(vk)) { #none -> -1, v -> v } },
        },
    };
    ztr0 = match shape_transpose_2m(shape_matrix(size_from_int(2), size_from_int(5))) {
        #err(_) -> -1, #ok(ts) -> match shape_static_dims(ts) { #none -> -1, #some(dims) -> dims[0] else #outOfBounds -> -1 },
    };
    if shapes_module_ready() == 1 then zm * 100000 + zmm_rank * 10000 + (flags + cyc_err) * 1000 + ranks * 100 + zk * 10 + ztr0 else -999
}
"#;
    assert_eq!(
        run_driver_jit("shapes_parity", zed_driver)?,
        format!("int:{rust_score}")
    );
    Ok(())
}

#[test]
fn test_03_four_way_differential_and_stripped_aot_elf() -> TestRes {
    let driver_src = r#"
import domains.injective.bit_swizzle.{apply_gf2_masks, solve_gf2_stack, swizzle_basis_masks};
import domains.shapes.expr.{SizeVarId, aff_add, aff_const, aff_eval, aff_var};
import domains.shapes.offset_uf.{ouf_find, ouf_new, ouf_union_diff};
import domains.units.ext_rat.{rat_add, rat_from_int, rat_mul, rat_new, rat_zero};
import domains.units.vec.{uvec_div, uvec_from_axis, uvec_mul, uvec_pow};
import domains.units_affine.float_core.{rat_to_f64_exact};
main() -> int {
    ok_uf = match ouf_union_diff(ouf_new(3), SizeVarId(raw: 0), SizeVarId(raw: 1), 5) {
        #err(_) -> 0,
        #ok(u1) -> match ouf_union_diff(u1, SizeVarId(raw: 1), SizeVarId(raw: 2), 3) {
            #err(_) -> 0,
            #ok(u2) -> {
                (u3, r0, d0) = ouf_find(u2, SizeVarId(raw: 0));
                (_, r2, d2) = ouf_find(u3, SizeVarId(raw: 2));
                if r0.raw == r2.raw && d0 - d2 == 8 then 1 else 0
            },
        },
    };
    ev = aff_eval(aff_add(aff_var(SizeVarId(raw: 0)), aff_const(4)), [10]) else #none -> -1;
    r1 = rat_new(1, 2) else #divByZero -> rat_zero();
    r2 = rat_new(1, 3) else #divByZero -> rat_zero();
    r3 = rat_new(6, 1) else #divByZero -> rat_zero();
    r = rat_mul(rat_add(r1, r2), r3);
    v = uvec_div(uvec_pow(uvec_mul(uvec_from_axis(0), uvec_from_axis(1)), rat_from_int(2)), uvec_from_axis(0));
    bm = swizzle_basis_masks(3, 0, 3, 6).masks;
    sw_ok = match solve_gf2_stack(6, bm) {
        #ok(res) -> if res.rank == 6 && apply_gf2_masks(apply_gf2_masks(45, bm), res.inverse_cols) == 45 then 1 else 0,
        #err(_) -> 0,
    };
    f_ok = if rat_to_f64_exact(r1).bits == 4602678819172646912 then 1 else 0;
    ok_uf * 10000 + sw_ok * 1000 + f_ok * 100 + ev + r.num + v.entries.len()
}
"#;
    let linked = link_driver_source("dom_ext_4way", driver_src)?;
    assert_4way_dot_assign_and_elf("dom_ext_4way_elf", &linked, "int:11121")
}

#[test]
fn test_04_injective_differential_parity_vs_rust() -> TestRes {
    let dom = |lo, hi| {
        KeyDomain::Int(
            IntDomain::reduce(Interval::from_i64(lo, hi), Congruence::top(), None).unwrap(),
        )
    };
    let lin = |ts: &[(u32, i64)], off: i64| KeyExpr::IntLinear {
        terms: ts.iter().map(|&(c, k)| (c, Int::from(k))).collect(),
        offset: Int::from(off),
    };
    let (top, d0_7, d0_9, d0_63) = (
        KeyDomain::Int(IntDomain::top()),
        dom(0, 7),
        dom(0, 9),
        dom(0, 63),
    );
    let (t1, t2) = (std::slice::from_ref(&top), [top.clone(), top.clone()]);
    let m303 = swizzle_basis_masks(3, 0, 3, 6).unwrap();
    let pw = KeyExpr::Piecewise {
        coord: 0,
        branches: vec![
            PieceBranch {
                domain: Interval::from_i64(0, 4),
                expr: lin(&[(0, 1)], 0),
            },
            PieceBranch {
                domain: Interval::from_i64(5, 9),
                expr: lin(&[(0, 1)], 100),
            },
        ],
    };
    let rust_cases = [
        outcome_code(&check_injective(&KeyExpr::Coord(0), t1)),
        outcome_code(&check_injective(
            &KeyExpr::Tuple(vec![KeyExpr::Coord(1), KeyExpr::Coord(0)]),
            &t2,
        )),
        outcome_code(&check_injective(
            &KeyExpr::Tuple(vec![
                lin(&[(0, 2)], 1),
                KeyExpr::IntPow { coord: 1, exp: 3 },
            ]),
            &t2,
        )),
        outcome_code(&check_injective(
            &KeyExpr::Tuple(vec![
                KeyExpr::Opaque {
                    depends_on_value: true,
                    depends_on_coords: vec![0],
                },
                KeyExpr::Coord(0),
            ]),
            t1,
        )),
        outcome_code(&check_injective(&KeyExpr::IntPow { coord: 0, exp: 3 }, t1)),
        outcome_code(&check_injective(&pw, &[d0_9])),
        outcome_code(&check_injective(
            &KeyExpr::Mod {
                inner: Box::new(KeyExpr::Coord(0)),
                modulus: Int::from(8),
            },
            std::slice::from_ref(&d0_7),
        )),
        outcome_code(&check_injective(
            &lin(&[(0, 8), (1, 1)], 0),
            &[top.clone(), d0_7],
        )),
        outcome_code(&check_injective(
            &KeyExpr::Tuple(vec![
                KeyExpr::Div {
                    inner: Box::new(KeyExpr::Coord(0)),
                    divisor: Int::from(8),
                },
                KeyExpr::Mod {
                    inner: Box::new(KeyExpr::Coord(0)),
                    modulus: Int::from(8),
                },
            ]),
            t1,
        )),
        outcome_code(&check_injective(
            &KeyExpr::Tuple(vec![lin(&[(0, 1), (1, 1)], 0), lin(&[(0, 1), (1, -1)], 0)]),
            &t2,
        )),
        outcome_code(&check_injective(
            &KeyExpr::VerifiedCall {
                target_id: 7,
                args: vec![KeyExpr::Coord(0)],
                grade: FacetProofGrade::Proved,
                bijective: true,
            },
            t1,
        )),
        outcome_code(&check_injective(
            &KeyExpr::VerifiedCall {
                target_id: 7,
                args: vec![KeyExpr::Coord(0)],
                grade: FacetProofGrade::Bounded,
                bijective: false,
            },
            t1,
        )),
        outcome_code(&check_injective(
            &KeyExpr::BitSwizzle {
                coord: 0,
                width_bits: 6,
                basis_masks: m303.clone(),
                outer_affine: None,
            },
            &[d0_63],
        )),
        outcome_code(&check_injective(&KeyExpr::IntPow { coord: 0, exp: 2 }, t1)),
        outcome_code(&check_injective(&KeyExpr::ConstInt(Int::from(5)), t1)),
    ];
    let gf2_res = solve_gf2_stack(6, &m303)?;
    assert_eq!(gf2_res.rank, 6);
    let sw_fwd = eval_bit_swizzle_int(&Int::from(45), 6, &m303, None)
        .unwrap()
        .to_i64()
        .unwrap();
    let sw_back = invert_bit_swizzle_int(&Int::from(sw_fwd), 6, &gf2_res.inverse_cols[..6], None)
        .unwrap()
        .to_i64()
        .unwrap();
    let sw_app = i64::try_from(apply_gf2_masks(45, &m303))?;
    let rust_vec: Vec<i64> = rust_cases
        .into_iter()
        .chain([sw_fwd, sw_back, sw_app])
        .collect();

    let zed_driver = r#"
import domains.injective.{check_injective, injective_apply_gf2_masks, injective_eval_bit_swizzle_int, injective_invert_bit_swizzle_int, injective_solve_gf2_stack, injective_swizzle_basis_masks};
import domains.injective.bit_swizzle_eval.{opt_outer_none};
import domains.injective.types.{InjectivityOutcome, IntTerm, PieceBranch, catalog_entry_number};
import domains.shapes.ext_dom.{iv_from_ints};
import domains.shapes.ext_dom_int.{idom_from_interval, idom_top};
code(o: InjectivityOutcome) -> int = match o { #proven(w) -> catalog_entry_number(w.entry), #collision(_) -> 20, #refused(_) -> 30 };
main() -> [int] {
    top = #intDom(id: idom_top());
    d0_7 = #intDom(id: idom_from_interval(iv_from_ints(0, 7)) else #empty -> idom_top());
    d0_9 = #intDom(id: idom_from_interval(iv_from_ints(0, 9)) else #empty -> idom_top());
    d0_63 = #intDom(id: idom_from_interval(iv_from_ints(0, 63)) else #empty -> idom_top());
    m303 = injective_swizzle_basis_masks(3, 0, 3, 6).masks;
    sw_fwd = injective_eval_bit_swizzle_int(45, 6, m303, opt_outer_none()).val;
    sw_back = match injective_solve_gf2_stack(6, m303) { #ok(res) -> injective_invert_bit_swizzle_int(sw_fwd, 6, res.inverse_cols, opt_outer_none()).val, #err(_) -> -1 };
    [
        code(check_injective(#coord(c: 0), [top])),
        code(check_injective(#tuple(elems: [#coord(c: 1), #coord(c: 0)]), [top, top])),
        code(check_injective(#tuple(elems: [#intLinear(terms: [IntTerm(coord: 0, coeff: 2)], offset: 1), #intPow(coord: 1, exp: 3)]), [top, top])),
        code(check_injective(#tuple(elems: [#opaque(depends_on_value: true, depends_on_coords: [0]), #coord(c: 0)]), [top])),
        code(check_injective(#intPow(coord: 0, exp: 3), [top])),
        code(check_injective(#piecewise(coord: 0, branches: [PieceBranch(domain: iv_from_ints(0, 4), expr: #intLinear(terms: [IntTerm(coord: 0, coeff: 1)], offset: 0)), PieceBranch(domain: iv_from_ints(5, 9), expr: #intLinear(terms: [IntTerm(coord: 0, coeff: 1)], offset: 100))]), [d0_9])),
        code(check_injective(#modExpr(inner: #coord(c: 0), modulus: 8), [d0_7])),
        code(check_injective(#intLinear(terms: [IntTerm(coord: 0, coeff: 8), IntTerm(coord: 1, coeff: 1)], offset: 0), [top, d0_7])),
        code(check_injective(#tuple(elems: [#divExpr(inner: #coord(c: 0), divisor: 8), #modExpr(inner: #coord(c: 0), modulus: 8)]), [top])),
        code(check_injective(#tuple(elems: [#intLinear(terms: [IntTerm(coord: 0, coeff: 1), IntTerm(coord: 1, coeff: 1)], offset: 0), #intLinear(terms: [IntTerm(coord: 0, coeff: 1), IntTerm(coord: 1, coeff: -1)], offset: 0)]), [top, top])),
        code(check_injective(#verifiedCall(target_id: 7, args: [#coord(c: 0)], grade: #proved, bijective: true), [top])),
        code(check_injective(#verifiedCall(target_id: 7, args: [#coord(c: 0)], grade: #bounded, bijective: false), [top])),
        code(check_injective(#bitSwizzle(coord: 0, width_bits: 6, basis_masks: m303, outer_affine: opt_outer_none()), [d0_63])),
        code(check_injective(#intPow(coord: 0, exp: 2), [top])),
        code(check_injective(#constInt(n: 5), [top])),
        sw_fwd, sw_back, injective_apply_gf2_masks(45, m303),
    ]
}
"#;
    let want = format!(
        "array:[{}]",
        rust_vec
            .iter()
            .map(|v| format!("int:{v}"))
            .collect::<Vec<_>>()
            .join(",")
    );
    assert_eq!(run_driver_jit("injective_parity", zed_driver)?, want);
    Ok(())
}

#[test]
fn test_05_units_affine_differential_parity_vs_rust() -> TestRes {
    let mut interner = Interner::new();
    let (mut reg, _) = build_prelude_registry(&mut interner)?;
    let mut deg_f = UnitDef::derived("°F", "K");
    deg_f.factor = Rat::new(Int::from(5), Int::from(9))?;
    deg_f.offset = Rat::new(Int::from(45967), Int::from(180))?;
    reg.register_def(deg_f)?;
    let (u_c, u_f, u_k) = (
        reg.resolve_text("°C", &mut interner)?,
        reg.resolve_text("°F", &mut interner)?,
        reg.resolve_text("K", &mut interner)?,
    );
    let (u_km, u_m) = (
        reg.resolve_text("km", &mut interner)?,
        reg.resolve_text("m", &mut interner)?,
    );
    let (u_deg, u_rad) = (
        reg.resolve_text("°", &mut interner)?,
        reg.resolve_text("rad", &mut interner)?,
    );
    let (u_bit, u_byte) = (
        reg.resolve_text("bit", &mut interner)?,
        reg.resolve_text("B", &mut interner)?,
    );
    let u_j = reg.resolve_text("kg m^2/s^2", &mut interner)?;
    let (u_lkm, u_lm) = (
        Unit::log(LogBase::Base10, u_km.vec.clone()),
        Unit::log(LogBase::Base10, u_m.vec.clone()),
    );
    let b64 = rat_to_f64_exact(&Rat::new(Int::from(1), Int::from(3))?).to_bits();
    let b32 = rat_to_f32_exact(&Rat::new(Int::from(1), Int::from(10))?).to_bits();
    let v212 = match apply_conversion(
        &plan_explicit_conversion(&reg, &interner, &u_c, &u_f, NumericKind::Rat)?,
        &ConstNumericVal::Rat(Rat::from_int(Int::from(100))),
    )? {
        ConstNumericVal::Rat(r) => {
            r.num_ref().to_i64().unwrap() * 10 + r.den_ref().to_i64().unwrap()
        }
        _ => -1,
    };
    let pi_b = match apply_conversion(
        &plan_explicit_conversion(&reg, &interner, &u_deg, &u_rad, NumericKind::F64)?,
        &ConstNumericVal::from_f64(180.0),
    )? {
        ConstNumericVal::F64(c) => c.to_bits(),
        _ => 0,
    };
    let v2b = match apply_conversion(
        &plan_explicit_conversion(&reg, &interner, &u_bit, &u_byte, NumericKind::Int)?,
        &ConstNumericVal::Int(Int::from(9)),
    )? {
        ConstNumericVal::Int(v) => v.to_i64().unwrap(),
        _ => -1,
    };
    let vl5 = match apply_conversion(
        &plan_explicit_conversion(&reg, &interner, &u_lkm, &u_lm, NumericKind::Int)?,
        &ConstNumericVal::Int(Int::from(2)),
    )? {
        ConstNumericVal::Int(v) => v.to_i64().unwrap(),
        _ => -1,
    };
    let cp = plan_cross_unit_cmp(
        &reg,
        &interner,
        &u_c,
        &u_f,
        NumericKind::Int,
        NumericKind::Int,
        None,
        CmpKind::Eq,
    )?;
    let cm40 = i64::from(eval_cross_unit_cmp(
        &cp,
        &ConstNumericVal::Int(Int::from(-40)),
        &ConstNumericVal::Int(Int::from(-40)),
        CmpKind::Eq,
    )?);
    let ck_e = i64::from(
        plan_cross_unit_cmp(
            &reg,
            &interner,
            &u_c,
            &u_k,
            NumericKind::Int,
            NumericKind::Int,
            None,
            CmpKind::Eq,
        )
        .is_err(),
    );
    let pt_fk = check_point_op(&reg, &interner, AffinePointOp::Add, &u_f, Some(&u_k))?;
    let pt_s =
        pt_fk.scale.num_ref().to_i64().unwrap() * 10 + pt_fk.scale.den_ref().to_i64().unwrap();
    let lg_ok = i64::from(check_log_op(&LogUnitOp::Sub, &u_lm, Some(&u_lm)).is_ok());
    let rs_l = i64::from(
        plan_implicit_rescale(
            &reg,
            &interner,
            &u_bit,
            &u_byte,
            NumericKind::Int,
            Some(&ConstNumericVal::Int(Int::from(9))),
            false,
            false,
        )
        .is_err(),
    );
    let f_eq = i64::from(
        cmp_float_scaled_f64(0.1, &Int::from(1000), 100.0, &Int::from(1))
            == Some(std::cmp::Ordering::Equal),
    );
    let idx = ShortestUnitIndex::build(&reg);
    let rust_str = format!(
        "{b64}|{b32}|{v212}|{pi_b}|{v2b}|{vl5}|{cm40}|{ck_e}|{pt_s}|{lg_ok}|{rs_l}|{f_eq}|{}|{}|{}",
        format_diagnostic_unit(&u_j, &idx, &reg, &interner),
        format_diagnostic_bytes(&Int::from(8 * 1024 * 1024)),
        format_interpolated_unit("90", &u_deg, &reg, &interner),
    );

    let zed_driver = r#"
import domains.units.def.{unit_def_derived};
import domains.units.expand.{reg_resolve_text};
import domains.units.ext_intern.{f64_from_bits, interner_new};
import domains.units.ext_num.{int_to_dec};
import domains.units.ext_rat.{rat_from_int, rat_new, rat_one, rat_zero};
import domains.units.prelude.{build_prelude_registry};
import domains.units.registry_register.{reg_register_def};
import domains.units.types.{unit_log, unit_one};
import domains.units_affine.{ua_apply_conversion, ua_build_shortest_index, ua_check_log_op, ua_check_point_op, ua_cmp_float_scaled_f64, ua_eval_cross_unit_cmp, ua_format_diagnostic_bytes, ua_format_diagnostic_unit, ua_format_interpolated_unit, ua_plan_cross_unit_cmp, ua_plan_explicit_conversion, ua_plan_implicit_rescale, ua_rat_to_f32_exact, ua_rat_to_f64_exact};
import domains.units_affine.types.{cval_from_f64_bits, opt_bounds_none, opt_cval_some, opt_unit_some};
main() -> Utf8String {
    match build_prelude_registry(interner_new()) {
        #ok(r00, i0, _) -> {
            df = unit_def_derived("°F", "K") with {
                factor = rat_new(5, 9) else #divByZero -> rat_one(),
                offset = rat_new(45967, 180) else #divByZero -> rat_zero(),
            };
            r0 = match reg_register_def(r00, df) { #ok(nr, _) -> nr, _ -> r00 };
            (r1, i1, u_c) = match reg_resolve_text(r0, "°C", i0) { #ok(a, b, u) -> (a, b, u), _ -> (r0, i0, unit_one()) };
            (r2, i2, u_f) = match reg_resolve_text(r1, "°F", i1) { #ok(a, b, u) -> (a, b, u), _ -> (r1, i1, unit_one()) };
            (r3, i3, u_k) = match reg_resolve_text(r2, "K", i2) { #ok(a, b, u) -> (a, b, u), _ -> (r2, i2, unit_one()) };
            (r4, i4, u_km) = match reg_resolve_text(r3, "km", i3) { #ok(a, b, u) -> (a, b, u), _ -> (r3, i3, unit_one()) };
            (r5, i5, u_m) = match reg_resolve_text(r4, "m", i4) { #ok(a, b, u) -> (a, b, u), _ -> (r4, i4, unit_one()) };
            (r6, i6, u_deg) = match reg_resolve_text(r5, "°", i5) { #ok(a, b, u) -> (a, b, u), _ -> (r5, i5, unit_one()) };
            (r7, i7, u_rad) = match reg_resolve_text(r6, "rad", i6) { #ok(a, b, u) -> (a, b, u), _ -> (r6, i6, unit_one()) };
            (r8, i8, u_bit) = match reg_resolve_text(r7, "bit", i7) { #ok(a, b, u) -> (a, b, u), _ -> (r7, i7, unit_one()) };
            (r9, i9, u_byte) = match reg_resolve_text(r8, "B", i8) { #ok(a, b, u) -> (a, b, u), _ -> (r8, i8, unit_one()) };
            (reg, it, u_j) = match reg_resolve_text(r9, "kg m^2/s^2", i9) { #ok(a, b, u) -> (a, b, u), _ -> (r9, i9, unit_one()) };
            u_lkm = unit_log(#base10, u_km.vec); u_lm = unit_log(#base10, u_m.vec);
            b64 = ua_rat_to_f64_exact(rat_new(1, 3) else #divByZero -> rat_zero()).bits;
            b32 = ua_rat_to_f32_exact(rat_new(1, 10) else #divByZero -> rat_zero()).bits;
            v212 = match ua_plan_explicit_conversion(reg, it, u_c, u_f, #rat) { #ok(p) -> match ua_apply_conversion(p, #rat(val: rat_from_int(100))) { #ok(#rat(rv)) -> rv.num * 10 + rv.den, _ -> -1 }, _ -> -1 };
            pi_b = match ua_plan_explicit_conversion(reg, it, u_deg, u_rad, #f64) { #ok(p) -> match ua_apply_conversion(p, cval_from_f64_bits(4640537203540230144)) { #ok(#f64(fv)) -> fv.bits, _ -> 0 }, _ -> 0 };
            v2b = match ua_plan_explicit_conversion(reg, it, u_bit, u_byte, #int) { #ok(p) -> match ua_apply_conversion(p, #int(val: 9)) { #ok(#int(v)) -> v, _ -> -1 }, _ -> -1 };
            vl5 = match ua_plan_explicit_conversion(reg, it, u_lkm, u_lm, #int) { #ok(p) -> match ua_apply_conversion(p, #int(val: 2)) { #ok(#int(v)) -> v, _ -> -1 }, _ -> -1 };
            cm40 = match ua_plan_cross_unit_cmp(reg, it, u_c, u_f, #int, #int, opt_bounds_none(), #eq) { #ok(cp) -> match ua_eval_cross_unit_cmp(cp, #int(val: -40), #int(val: -40), #eq) { #ok(true) -> 1, _ -> 0 }, _ -> 0 };
            ck_e = match ua_plan_cross_unit_cmp(reg, it, u_c, u_k, #int, #int, opt_bounds_none(), #eq) { #err(_) -> 1, _ -> 0 };
            pt_s = match ua_check_point_op(reg, it, #add, u_f, opt_unit_some(u_k)) { #ok(po) -> po.scale.num * 10 + po.scale.den, _ -> -1 };
            lg_ok = match ua_check_log_op(#sub, u_lm, opt_unit_some(u_lm)) { #ok(_) -> 1, _ -> 0 };
            rs_l = match ua_plan_implicit_rescale(reg, it, u_bit, u_byte, #int, opt_cval_some(#int(val: 9)), false, false) { #err(_) -> 1, _ -> 0 };
            f_eq = match ua_cmp_float_scaled_f64(f64_from_bits(4591870180066957722), 1000, f64_from_bits(4636737291354636288), 1) { #eq -> 1, _ -> 0 };
            idx = ua_build_shortest_index(reg);
            int_to_dec(b64) ++ "|" ++ int_to_dec(b32) ++ "|" ++ int_to_dec(v212) ++ "|" ++ int_to_dec(pi_b) ++ "|" ++ int_to_dec(v2b) ++ "|" ++ int_to_dec(vl5) ++ "|" ++ int_to_dec(cm40) ++ "|" ++ int_to_dec(ck_e) ++ "|" ++ int_to_dec(pt_s) ++ "|" ++ int_to_dec(lg_ok) ++ "|" ++ int_to_dec(rs_l) ++ "|" ++ int_to_dec(f_eq) ++ "|" ++ ua_format_diagnostic_unit(u_j, idx, reg, it) ++ "|" ++ ua_format_diagnostic_bytes(8 * 1024 * 1024) ++ "|" ++ ua_format_interpolated_unit("90", u_deg, reg, it)
        },
        _ -> "ERR",
    }
}
"#;
    assert_eq!(
        run_driver_jit("units_affine_parity", zed_driver)?,
        format!("str:\"{rust_str}\"")
    );
    Ok(())
}

#[test]
fn test_06_units_differential_parity_vs_rust() -> TestRes {
    let mut interner = Interner::new();
    let (mut reg, _) = build_prelude_registry(&mut interner)?;
    let n_spell = i64::try_from(reg.spelling_count())?;
    assert_eq!(reg.spelling_count(), PRELUDE_TOTAL_SPELLING_COUNT);
    let u_n = reg.resolve_text("N", &mut interner)?;
    let u_kgs = reg.resolve_text("kg m/s^2", &mut interner)?;
    let u_kmh = reg.resolve_text("km/h", &mut interner)?;
    let u_ms = reg.resolve_text("m/s", &mut interner)?;
    let u_gy = reg.resolve_text("Gy", &mut interner)?;
    let u_sv = reg.resolve_text("Sv", &mut interner)?;
    let u_m = reg.resolve_text("m", &mut interner)?;
    let ratio = reg
        .expand_vec_to_base(&u_kmh.vec)
        .rational_ratio_to(&reg.expand_vec_to_base(&u_ms.vec))
        .unwrap();
    let ratio_code = ratio.num_ref().to_i64().unwrap() * 100 + ratio.den_ref().to_i64().unwrap();
    let p_err = i64::from(parse_unit_text("J/kg K").is_err())
        + i64::from(parse_unit_text("ln(m)").is_err())
        + i64::from(parse_unit_text("m^1.5").is_err())
        + i64::from(lookup_prefix("u").is_some());
    let op_flags = i64::from(u_n == u_kgs)
        + i64::from(check_unit_cmp(&u_kmh, &u_ms, &reg).is_ok())
        + i64::from(check_unit_op(&UnitOp::Add, &[&u_gy, &u_sv], reg.op_context()).is_err());
    let mut solver = UnitInferSolver::new();
    let (v0, v1) = (solver.fresh_var(), solver.fresh_var());
    solver.add_eq(UnitTerm::var(v0), UnitTerm::known(u_m.vec.clone()));
    solver.add_mul(
        UnitTerm::var(v1),
        UnitTerm::var(v0),
        UnitTerm::known(u_m.vec.clone()),
    );
    let inf_ok = i64::from(solver.solve().is_ok());
    let rust_vec = [n_spell, ratio_code, p_err, op_flags, inf_ok];

    let zed_driver = r#"
import domains.units.{units_module_ready};
import domains.units.base_exp.{bexp_rational_ratio_to};
import domains.units.expand.{expand_unit_to_base, reg_resolve_text};
import domains.units.ext_intern.{interner_new};
import domains.units.infer.{solver_add_eq, solver_add_mul, solver_fresh_var, solver_new, solver_solve};
import domains.units.infer_terms.{uterm_known, uterm_var};
import domains.units.ops.{check_unit_cmp, check_unit_op};
import domains.units.parse.{parse_unit_text};
import domains.units.prefix.{lookup_prefix};
import domains.units.prelude.{build_prelude_registry};
import domains.units.registry.{reg_op_context, reg_spelling_count};
import domains.units.types.{unit_eq, unit_one};
main() -> [int] {
    match build_prelude_registry(interner_new()) {
        #ok(r0, i0, _) -> {
            n_sp = reg_spelling_count(r0);
            (r1, i1, u_n) = match reg_resolve_text(r0, "N", i0) { #ok(a, b, u) -> (a, b, u), _ -> (r0, i0, unit_one()) };
            (r2, i2, u_kgs) = match reg_resolve_text(r1, "kg m/s^2", i1) { #ok(a, b, u) -> (a, b, u), _ -> (r1, i1, unit_one()) };
            (r3, i3, u_kmh) = match reg_resolve_text(r2, "km/h", i2) { #ok(a, b, u) -> (a, b, u), _ -> (r2, i2, unit_one()) };
            (r4, i4, u_ms) = match reg_resolve_text(r3, "m/s", i3) { #ok(a, b, u) -> (a, b, u), _ -> (r3, i3, unit_one()) };
            (r5, i5, u_gy) = match reg_resolve_text(r4, "Gy", i4) { #ok(a, b, u) -> (a, b, u), _ -> (r4, i4, unit_one()) };
            (r6, i6, u_sv) = match reg_resolve_text(r5, "Sv", i5) { #ok(a, b, u) -> (a, b, u), _ -> (r5, i5, unit_one()) };
            (reg, _, u_m) = match reg_resolve_text(r6, "m", i6) { #ok(a, b, u) -> (a, b, u), _ -> (r6, i6, unit_one()) };
            rc = match bexp_rational_ratio_to(expand_unit_to_base(reg, u_kmh), expand_unit_to_base(reg, u_ms)) { #none -> -1, r -> r.num * 100 + r.den };
            p_err = (match parse_unit_text("J/kg K") { #ok(_) -> 0, _ -> 1 })
                + (match parse_unit_text("ln(m)") { #ok(_) -> 0, _ -> 1 })
                + (match parse_unit_text("m^1.5") { #ok(_) -> 0, _ -> 1 })
                + (match lookup_prefix("u") { #none -> 0, _ -> 1 });
            op_f = (if unit_eq(u_n, u_kgs) then 1 else 0)
                + (match check_unit_cmp(u_kmh, u_ms, reg) { #ok(_) -> 1, _ -> 0 })
                + (match check_unit_op(#add, [u_gy, u_sv], reg_op_context(reg)) { #ok(_) -> 0, _ -> 1 });
            (s0, v0) = solver_fresh_var(solver_new()); (s1, v1) = solver_fresh_var(s0);
            s2 = solver_add_mul(solver_add_eq(s1, uterm_var(v0), uterm_known(u_m.vec)), uterm_var(v1), uterm_var(v0), uterm_known(u_m.vec));
            inf_ok = if units_module_ready() == 1 then (match solver_solve(s2) { #ok(_) -> 1, _ -> 0 }) else 0;
            [n_sp, rc, p_err, op_f, inf_ok]
        },
        _ -> [-1],
    }
}
"#;
    let want = format!(
        "array:[{}]",
        rust_vec
            .iter()
            .map(|v| format!("int:{v}"))
            .collect::<Vec<_>>()
            .join(",")
    );
    assert_eq!(run_driver_jit("units_parity", zed_driver)?, want);
    Ok(())
}
