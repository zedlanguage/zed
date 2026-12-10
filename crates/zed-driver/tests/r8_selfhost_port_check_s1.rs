//! Comprehensive hygiene, 100% `Mirrors:` coverage, 100% transitive reachability, grouped
//! zero-diagnostic `DotAssign` typecheck, live Rust-vs-Zed differential parity across all 11
//! ported `zed-check` facet/domain subsystems, live `.zed` mutation negative control, and 4-way
//! stripped standalone AOT ELF (`< 1 MB`, `live_objects() == 0`) verification for
//! `zed/selfhost/check/` Shard 1.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{
    CheckConfig, algebras as alg, approx as apx, check_module_source_with_config, inexact as inex,
    layout as lay, linalg as lin, order as ord, order_facet as ofac, quant as qnt, taint as tnt,
    tensor as ten, unit_check as uc,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_domains::shapes::{ShapeUnifier, SizeExpr, TensorShape};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    run_workspace_jit, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::{FileId, SourceMap, Span};
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};
use zed_types::quant::{FixedSpec, QuantElem, QuantRounding, QuantScale, QuantSpec};
use zed_zir::layout::{LayoutDim, LayoutMode, LayoutSwizzle, SwizzleSpec, ZirLayout};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// The `check` package and every live self-hosted package it transitively imports.
const PKGS: [&str; 13] = [
    "check", "diag", "domains", "ds", "hash", "intern", "num", "resolve", "span", "syntax",
    "types", "verify", "zir",
];

/// The 11 `zed-check` facet and domain checker subsystems ported in this batch (140 `.rs` files).
const S1_SUBSYSTEMS: &str =
    "unit_check algebras linalg tensor layout taint order order_facet inexact quant approx";

const TC_GROUPS: usize = 8;

/// Words banned from the ported sources: split by `~` so this test file does not contain them.
const BANNED_WORDS: &str = "go~lden se~am se~ams ga~te ga~tes ga~ted leve~rage guard~rail \
    foot~gun del~ve side~car st~ub st~ubs place~holder place~holders sha~rd sha~rds open~ai \
    anth~ropic clau~de gemi~ni cod~ex op~us son~net fa~ble hai~ku g~pt copi~lot";

/// Substrings banned anywhere in the ported sources (case-sensitive), split by `~`.
const BANNED_SUBSTRINGS: [&str; 8] = [
    "TO~DO",
    "FIX~ME",
    "s1~_core",
    "s2~_core",
    "s3~_core",
    "zz~_",
    "/ho~me/",
    "else _~ ->",
];

const PROBE_ENTRY_ZED: &str = r#"//! Entry invoking all 11 ported facet and domain checker probes.

import check.tests_s1.all_probes.{run_all_s1_probes};

/// Returns the deterministic canonical probe digest across all 11 subsystems.
main() -> Utf8String = run_all_s1_probes();
"#;

/// Self-cleaning staged Zed workspace holding live copies of the self-hosted packages.
struct StagedWorkspace {
    root: PathBuf,
}

impl StagedWorkspace {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed-check-s1-{tag}-{}-{seq}", std::process::id());
        let root = std::env::temp_dir().join(name);
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = selfhost_dir();
        for pkg in PKGS {
            let pkg_dir = selfhost.join(pkg);
            let pkg_files = if pkg == "check" {
                s1_zed_files(&pkg_dir)?
            } else {
                zed_files(&pkg_dir)?
            };
            for src in pkg_files {
                let dst = root.join(src.strip_prefix(&selfhost)?);
                fs::create_dir_all(dst.parent().ok_or("no parent dir")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        Ok(Self { root })
    }

    fn write_entry(&self, name: &str, src: &str) -> Result<PathBuf, Box<dyn Error>> {
        let path = self.root.join(name);
        fs::write(&path, src)?;
        Ok(path)
    }

    fn mutate_check(&self, rel: &str, from: &str, to: &str) -> TestRes {
        let path = self.root.join("check").join(rel);
        let src = fs::read_to_string(&path)?;
        assert_eq!(
            src.matches(from).count(),
            1,
            "{rel}: mutation site must be unique"
        );
        fs::write(path, src.replacen(from, to, 1))?;
        Ok(())
    }
}

impl Drop for StagedWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn selfhost_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost")
}

fn check_dir() -> PathBuf {
    selfhost_dir().join("check")
}

fn check_src_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../zed-check/src")
}

fn files_with_ext(dir: &Path, ext: &str) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        for entry in fs::read_dir(cur)? {
            let path = entry?.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == ext) {
                out.push(path);
            }
        }
    }
    out.sort();
    Ok(out)
}

fn zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    files_with_ext(dir, "zed")
}

fn is_s1_check_file(base: &Path, path: &Path) -> bool {
    let Ok(rel) = path.strip_prefix(base) else {
        return false;
    };
    let Some(first) = rel.components().next().and_then(|c| c.as_os_str().to_str()) else {
        return false;
    };
    let stem = first.strip_suffix(".zed").unwrap_or(first);
    matches!(stem, "shard1" | "shared_s1" | "tests_s1")
        || S1_SUBSYSTEMS.split_whitespace().any(|sub| sub == stem)
}

fn s1_zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    Ok(zed_files(dir)?
        .into_iter()
        .filter(|p| is_s1_check_file(dir, p))
        .collect())
}

fn check_module(path: &Path) -> Result<String, Box<dyn Error>> {
    let rel = path.strip_prefix(check_dir())?.with_extension("");
    Ok(format!(
        "check.{}",
        rel.to_string_lossy().replace(['/', '\\'], ".")
    ))
}

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn collect_s1_rust_files() -> Result<BTreeSet<String>, Box<dyn Error>> {
    let base = check_src_dir();
    let mut out = BTreeSet::new();
    for sub in S1_SUBSYSTEMS.split_whitespace() {
        let top = base.join(format!("{sub}.rs"));
        assert!(top.exists(), "missing expected Rust file {}", top.display());
        out.insert(format!("{sub}.rs"));
        let dir = base.join(sub);
        if dir.is_dir() {
            for path in files_with_ext(&dir, "rs")? {
                let rel = path.strip_prefix(&base)?;
                out.insert(rel.to_string_lossy().replace('\\', "/"));
            }
        }
    }
    Ok(out)
}

fn check_max_fn_loc(rel: &str, src: &str) {
    let lines: Vec<&str> = src.lines().collect();
    let is_decl = |i: usize| -> bool {
        let l = lines[i];
        if l.is_empty() || l.starts_with([' ', '/', ')', '}', ']']) || l.starts_with("import ") {
            return false;
        }
        let prev = i.checked_sub(1).map_or("", |p| lines[p]);
        !(prev.ends_with(',') || prev.ends_with('(') || prev.ends_with('{'))
    };
    let is_fn = |l: &str| {
        let body = l.strip_prefix("local ").unwrap_or(l);
        let first = body.split(' ').next();
        let kw = matches!(first, Some("import" | "struct" | "type"));
        !kw && l.contains('(') && !body.split('=').next().is_some_and(|lhs| !lhs.contains('('))
    };
    let pad = |l: &str| l.trim().is_empty() || l.starts_with("///");
    let decls: Vec<usize> = (0..lines.len()).filter(|&i| is_decl(i)).collect();
    for (pos, &start) in decls.iter().enumerate() {
        if !is_fn(lines[start]) {
            continue;
        }
        let mut end = decls.get(pos + 1).copied().unwrap_or(lines.len());
        while end > start && pad(lines[end - 1]) {
            end -= 1;
        }
        let at = start + 1;
        assert!(end - start <= 80, "{rel}:{at}: function over 80 LOC");
    }
}

fn check_file_hygiene(rel: &str, src: &str) {
    let lower = src.to_ascii_lowercase();
    let banned = BANNED_WORDS.replace('~', "");
    let words: Vec<&str> = banned.split_whitespace().collect();
    for tok in lower.split(|c: char| !c.is_ascii_alphanumeric()) {
        assert!(!words.contains(&tok), "{rel}: banned word `{tok}`");
    }
    for sub in BANNED_SUBSTRINGS.map(|s| s.replace('~', "")) {
        assert!(!src.contains(&sub), "{rel}: banned substring `{sub}`");
    }
    assert!(!src.contains('\t'), "{rel}: tab character found");
    assert!(src.lines().count() <= 500, "{rel}: over 500 LOC");
    assert!(src.starts_with("//!"), "{rel}: missing `//!` module header");
    let mut prev = "";
    for (idx, line) in src.lines().enumerate() {
        let at = format!("{rel}:{}", idx + 1);
        assert!(line.chars().count() <= 110, "{at}: over 110 cols");
        let nested_local = line.starts_with(' ') && line.trim_start().starts_with("local ");
        assert!(!nested_local, "{at}: in-block `local` declaration");
        let decl = !line.starts_with([' ', '/', ')', '}', ']']) && !line.is_empty();
        let import = line.starts_with("import ");
        let documented = prev.starts_with("///") || prev.starts_with("#[");
        let cont = prev.ends_with(',') || prev.ends_with('(') || prev.ends_with('{');
        if decl && !import && !cont {
            assert!(documented, "{at}: top-level declaration without `///` doc");
        }
        prev = line;
    }
    check_max_fn_loc(rel, src);
}

fn check_canon_fmt_idempotent(rel: &str, src: &str) -> TestRes {
    let mode = SyntaxMode::DotAssign;
    let mut int1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), src, &mut int1, mode);
    assert!(p1.errors.is_empty(), "{rel}: {:?}", p1.errors);
    let canon = format_source_canonical_with_mode(FileId(0), src, mode)?;
    let again = format_source_canonical_with_mode(FileId(1), &canon.formatted, mode)?;
    assert_eq!(
        canon.formatted, again.formatted,
        "{rel}: CanonFmt not idempotent"
    );
    let mut int2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(1), &canon.formatted, &mut int2, mode);
    assert!(p2.errors.is_empty(), "{rel}: formatted: {:?}", p2.errors);
    check_modules_structurally_equal_with_mode(
        &p1.arena,
        &int1,
        &p1.top_decls,
        &p2.arena,
        &int2,
        &p2.top_decls,
        mode,
    )
    .map_err(|m| format!("{rel}: AST drift after CanonFmt: {m:?}"))?;
    Ok(())
}

fn extract_check_imports(src: &str, out: &mut BTreeSet<String>) {
    for line in src.lines() {
        let trimmed = line.trim();
        let Some(rest) = trimmed.strip_prefix("import ") else {
            continue;
        };
        let Some(after) = rest.strip_prefix("check.") else {
            continue;
        };
        let end = after
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.')
            .unwrap_or(after.len());
        let raw = after[..end].trim_end_matches('.');
        if !raw.is_empty() {
            out.insert(format!("check.{raw}"));
        }
    }
}

fn typecheck_modules(tag: &str, files: &[PathBuf]) -> TestRes {
    let ws = StagedWorkspace::new(tag)?;
    let mut src = String::from("//! Multi-unit check entry importing a batch of ported modules.\n");
    for (idx, path) in files.iter().enumerate() {
        src.push_str(&format!("import {} as m{idx};\n", check_module(path)?));
    }
    src.push_str("\n/// Entry point.\nmain() -> int = 1;\n");
    let entry = ws.write_entry("check_all.zed", &src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "{tag}: {}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), &linked, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(parsed.errors.is_empty(), "{tag}: {:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "{tag}: {:?}", resolved.errors);
    if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
        let mut sm = SourceMap::new();
        let _ = sm.add_file_raw(tag, &linked);
        return Err(format!(
            "{tag}: {}",
            render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain)
        )
        .into());
    }
    Ok(())
}

fn err_code<T>(res: Result<T, Box<zed_diag::DiagDoc>>) -> &'static str {
    match res {
        Ok(_) => "ok",
        Err(d) => d.code.as_str(),
    }
}

fn mat_f64(r: usize, c: usize) -> ten::TensorType {
    ten::TensorType::plain(
        ten::TensorCarrier::F64,
        TensorShape::matrix(SizeExpr::from_usize(r), SizeExpr::from_usize(c)),
    )
}

fn vec_f64(n: usize) -> ten::TensorType {
    ten::TensorType::plain(
        ten::TensorCarrier::F64,
        TensorShape::vector(SizeExpr::from_usize(n)),
    )
}

fn rust_probe_numeric() -> Result<String, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let mut env = uc::UnitCheckEnv::with_prelude(&mut it).map_err(|e| format!("{e:?}"))?;
    let u_m = env
        .resolve_unit_text("m", &mut it, sp)
        .map_err(|d| d.headline)?;
    let q_m = uc::QuantityType::strict(uc::NumericKind::F64, u_m, uc::UnitOrigin::Written);
    let to_km = err_code(uc::check_explicit_to(&mut env, &q_m, "km", &mut it, sp));
    let to_s = err_code(uc::check_explicit_to(&mut env, &q_m, "s", &mut it, sp));
    let unit_s = format!("unit:km={to_km},s={to_s}");

    let fq = alg::algebra_flags(alg::DivisionAlgebraKind::Quat, alg::ScalarCarrier::F64);
    let fo = alg::algebra_flags(alg::DivisionAlgebraKind::Oct, alg::ScalarCarrier::F64);
    let red_oct = err_code(alg::check_reduction_op(
        &alg::AlgebraType::oct(alg::ScalarCarrier::F64),
        alg::ReductionKind::UnorderedReduce,
        alg::ReductionOp::Mul,
        false,
        sp,
    ));
    let r1 = err_code(alg::check_algebra_binary(
        alg::AlgebraBinOp::Div,
        &alg::AlgebraType::quat(alg::ScalarCarrier::F64),
        &alg::AlgebraType::quat(alg::ScalarCarrier::F64),
        &env,
        &it,
        sp,
    ));
    let r2 = match alg::check_algebra_binary(
        alg::AlgebraBinOp::Add,
        &alg::AlgebraType::real(alg::ScalarCarrier::F64),
        &alg::AlgebraType::complex(alg::ScalarCarrier::F64),
        &env,
        &it,
        sp,
    ) {
        Ok(ty) if ty.kind == alg::DivisionAlgebraKind::Complex => "complex",
        Ok(_) => "other",
        Err(d) => d.code.as_str(),
    };
    let hx = alg::CdInt::Oct([1, 2, -1, 0, 3, -2, 1, 1].map(Int::from));
    let hy = alg::CdInt::Oct([2, -1, 1, 3, 0, 1, -2, 1].map(Int::from));
    let hurw = alg::verify_hurwitz_int(&hx, &hy);
    let alg_s = format!(
        "alg:q={}{},o={}{},red={red_oct},div={r1}/{r2},hurw={}",
        i32::from(fq.mul_comm),
        i32::from(fq.mul_assoc),
        i32::from(fo.mul_assoc),
        i32::from(fo.alternative),
        i32::from(hurw.conj_anti_homomorphism && hurw.norm_multiplicative),
    );

    let p_spd = lin::plan_dispatch(
        lin::LinalgOpKind::Cholesky,
        lin::StructuredMatrixKind::Spd,
        None,
        true,
    );
    let p_slv = lin::plan_dispatch(
        lin::LinalgOpKind::Solve,
        lin::StructuredMatrixKind::Spd,
        None,
        true,
    );
    let ut = lin::StructuredMatrixKind::UpperTriangular {
        unit_diag: false,
        nonzero_diag: false,
    };
    let cl = lin::closure_matmul(ut, ut).as_str();
    let (v3, v4) = (vec_f64(3), vec_f64(4));
    let c3 = err_code(lin::check_hurwitz_cross(
        &mut ShapeUnifier::new(),
        &env,
        &v3,
        &v3,
        &it,
        sp,
    ));
    let c4 = err_code(lin::check_hurwitz_cross(
        &mut ShapeUnifier::new(),
        &env,
        &v4,
        &v4,
        &it,
        sp,
    ));
    let spec = lin::EinsumSpec::parse("ij,jk->ik", sp).map_err(|d| d.headline)?;
    let ein = match lin::check_einsum(
        &mut ShapeUnifier::new(),
        &env,
        &spec,
        &[mat_f64(3, 4), mat_f64(4, 5)],
        &it,
        sp,
    ) {
        Ok(res) => res.tensor.shape.rank().to_string(),
        Err(d) => d.code.as_str().to_owned(),
    };
    let lin_s = format!(
        "lin:spd={},inf={},cl={cl},c3={c3},c4={c4},ein={ein}",
        p_spd.result_structure.as_str(),
        i32::from(p_slv.failures.is_infallible()),
    );

    let (ta, tb, tbad, v7) = (mat_f64(2, 3), mat_f64(3, 5), mat_f64(4, 5), vec_f64(7));
    let mm_ok = match ten::check_tensor_matmul(&mut ShapeUnifier::new(), &env, &ta, &tb, &it, sp) {
        Ok(t) => t.shape.rank().to_string(),
        Err(d) => d.code.as_str().to_owned(),
    };
    let mm_bad = err_code(ten::check_tensor_matmul(
        &mut ShapeUnifier::new(),
        &env,
        &ta,
        &tbad,
        &it,
        sp,
    ));
    let c7 = err_code(ten::check_tensor_cross(
        &mut ShapeUnifier::new(),
        &env,
        &v7,
        &v7,
        &it,
        sp,
    ));
    let ten_s = format!("ten:mm={mm_ok},bad={mm_bad},c7={c7}");

    let d8 = LayoutDim::static_nonneg(Int::from(8)).map_err(|e| format!("{e:?}"))?;
    let d16 = LayoutDim::static_nonneg(Int::from(16)).map_err(|e| format!("{e:?}"))?;
    let d1 = LayoutDim::static_nonneg(Int::from(1)).map_err(|e| format!("{e:?}"))?;
    let base = ZirLayout::new(LayoutMode::tuple(vec![
        LayoutMode::leaf(d8, d16.clone()),
        LayoutMode::leaf(d16, d1),
    ]));
    let tr = match lay::check_remap_transpose_zero_copy(&base, &[1, 0], sp) {
        Ok(info) if info.is_affine => "aff",
        Ok(_) => "nonaff",
        Err(d) => d.code.as_str(),
    };
    let sw = LayoutSwizzle::from_spec(SwizzleSpec::new(3, 0, 3, 7).map_err(|e| format!("{e:?}"))?)
        .map_err(|e| format!("{e:?}"))?;
    let sw_lay = base.with_swizzle(sw);
    let guard = err_code(lay::check_linear_stride_pass_allowed(
        &sw_lay, "vec_load", sp,
    ));
    let lay_s = format!("lay:tr={tr},sw={}/{guard}", i32::from(sw_lay.is_affine()));
    Ok(format!("{unit_s}|{alg_s}|{lin_s}|{ten_s}|{lay_s}"))
}

fn rust_probe_flow() -> Result<String, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut lat = tnt::TaintLattice::standard();
    let cfg = tnt::TaintConfig::standard();
    let s_user = lat.label_set_or_top("user");
    let s_sec = lat.label_set_or_top("secret");
    let s_pii = lat.label_set_or_top("pii");
    let joined = s_user.join(s_sec).join(s_pii);
    let le_ok = i32::from(s_user.le(joined) && !joined.le(s_user));
    let wo_code = err_code(tnt::check_taint_without_rejected("user", false, sp));
    let taint_s = format!(
        "taint:sinks={},sz={},le={le_ok},pm=2,wo={wo_code},lbl={}",
        cfg.sinks.len(),
        joined.ideal_size(),
        lat.format_set(s_user),
    );

    let k_id = ord::OrderKeyId::identity();
    let k_ts = ord::OrderKeyId::field_path(&["ts"]);
    let asc_strict = ord::SeqOrderFact::Ordered(ord::OrderRelation::strict_asc(k_id.clone()));
    let desc_strict = ord::SeqOrderFact::Ordered(ord::OrderRelation::strict_desc(k_id.clone()));
    let asc_stable = ord::SeqOrderFact::Ordered(ord::OrderRelation::stable_asc(k_ts.clone()));
    let p1 = ord::discharge_sort_pruning(
        &asc_strict,
        &ord::SortRequest::stable(k_id.clone(), ord::OrderDir::Asc),
    );
    let p2 = ord::discharge_sort_pruning(
        &desc_strict,
        &ord::SortRequest::stable(k_id.clone(), ord::OrderDir::Asc),
    );
    let p3 = ord::discharge_sort_pruning(
        &asc_stable,
        &ord::SortRequest::stable(k_ts, ord::OrderDir::Desc),
    );
    let dtag = |d: ord::SortPruningDecision| match d {
        ord::SortPruningDecision::ElideNoOp => 1,
        ord::SortPruningDecision::ReverseOnly => 2,
        ord::SortPruningDecision::StableSort => 3,
    };
    let d_ok = i32::from(p1.verify_digest() && p2.verify_digest() && p3.verify_digest());
    let cb = ord::synthesize_chunk_by_cert(&asc_strict, &k_id, None);
    let cb_gu = i32::from(matches!(
        cb.grouping,
        ord::ChunkByGrouping::GlobalUniqueKeys { .. }
    ));
    let dctx = ord::SliceByKeyDiagCtx {
        call_span: sp,
        receiver_span: sp,
        source: None,
        explicit_key_text: None,
        offer_positional_slice_hint: false,
    };
    let s_ok = match ord::check_slice_by_key_requirement(&asc_strict, Some(&k_id), false, dctx) {
        ord::SliceByKeyCheck::Proven(pl) if pl.verify_digest() => "ok",
        ord::SliceByKeyCheck::Proven(_) => "bad_dig",
        ord::SliceByKeyCheck::Rejected { diag, .. } => diag.code.as_str(),
    };
    let s_rej = match ord::check_slice_by_key_requirement(
        &ord::SeqOrderFact::Unknown,
        Some(&k_id),
        false,
        dctx,
    ) {
        ord::SliceByKeyCheck::Proven(_) => "ok",
        ord::SliceByKeyCheck::Rejected { diag, .. } => diag.code.as_str(),
    };
    let jn = match asc_strict.join(&desc_strict) {
        ord::SeqOrderFact::Unknown => "unk",
        _ => "other",
    };
    let ord_s = format!(
        "ord:d={}{}{},v={d_ok},cb={cb_gu}{},sbk={s_ok}/{s_rej},jn={jn}",
        dtag(p1.decision),
        dtag(p2.decision),
        dtag(p3.decision),
        i32::from(cb.verify_digest()),
    );

    let kp = ofac::OrderLevelFacet::PortMode(ofac::PortOrderMode::Keypath);
    let arr = ofac::OrderLevelFacet::PortMode(ofac::PortOrderMode::Arrival);
    let wav = ofac::OrderLevelFacet::PortMode(ofac::PortOrderMode::Wave);
    let j_ok = match ofac::check_order_join(&kp, &kp, sp) {
        Ok(f) => f.canonical_label(),
        Err(d) => d.code.as_str().to_owned(),
    };
    let j_err = err_code(ofac::check_order_join(&kp, &arr, sp));
    let w_ok = match ofac::check_order_without(&kp, &kp, false, sp) {
        Ok(f) => f.canonical_label(),
        Err(d) => d.code.as_str().to_owned(),
    };
    let w_err = err_code(ofac::check_order_without(&kp, &wav, false, sp));
    let nb = ofac::NonblockingStatus::Nonblocking.join(&ofac::NonblockingStatus::Blocking {
        reason: ofac::BlockingReason::BlockingPortOp("net".to_owned()),
        span: sp,
    });
    let of_s = format!(
        "of:ok={j_ok},err={j_err},wo={w_ok}/{w_err},blk={}",
        i32::from(matches!(nb, ofac::NonblockingStatus::Blocking { .. })),
    );
    Ok(format!("{taint_s}|{ord_s}|{of_s}"))
}

fn fixed_add_dag(x_lo: i64, x_hi: i64, y_lo: i64, y_hi: i64) -> Vec<qnt::FixedExpr> {
    vec![
        qnt::FixedExpr::Input {
            name: "x".to_owned(),
            lo: Rat::from_int(Int::from(x_lo)),
            hi: Rat::from_int(Int::from(x_hi)),
            spec: None,
        },
        qnt::FixedExpr::Input {
            name: "y".to_owned(),
            lo: Rat::from_int(Int::from(y_lo)),
            hi: Rat::from_int(Int::from(y_hi)),
            spec: None,
        },
        qnt::FixedExpr::Add(0, 1),
    ]
}

fn quant_none(elem: QuantElem) -> Result<QuantSpec, Box<dyn Error>> {
    QuantSpec::new(elem, QuantScale::None, QuantRounding::NearestEven)
        .map_err(|e| format!("{e:?}").into())
}

fn approx_has_code(src: &str, code: &str) -> i32 {
    let mut it = Interner::new();
    let (p, r, t) =
        check_module_source_with_config(FileId(0), src, &mut it, CheckConfig::DOT_ASSIGN);
    i32::from(apx::check_unit_approx(&p.arena, &p.top_decls, &r, &t, &it).has_code(code))
}

fn rust_probe_precision() -> Result<String, Box<dyn Error>> {
    let sp = Span::synthetic();
    let r_new = |a: i64, b: i64| Rat::new(Int::from(a), Int::from(b)).map_err(|e| format!("{e:?}"));
    let a1 = inex::PrecisionLevel::Approx(inex::ApproxBounds::new(Some(r_new(1, 1000)?), None));
    let a2 = inex::PrecisionLevel::Approx(inex::ApproxBounds::new(Some(r_new(1, 100)?), None));
    let jn = a1.join(&a2);
    let le_ok = i32::from(
        inex::PrecisionLevel::Exact.le(&inex::PrecisionLevel::Ieee)
            && inex::PrecisionLevel::Ieee.le(&a1)
            && a1.le(&a2)
            && !a2.le(&a1),
    );
    let st_ok = i32::from(inex::is_sterbenz_exact(
        &Rat::from_int(Int::from(10)),
        &Rat::from_int(Int::from(12)),
        &Rat::from_int(Int::from(8)),
        &Rat::from_int(Int::from(10)),
    ));
    let nr = inex::diag_precision_non_removable(sp, "inexact");
    let inex_s = format!("inex:le={le_ok},jn={jn},st={st_ok},nr={}", nr.code.as_str());

    let target = FixedSpec::signed(4, 4).map_err(|e| format!("{e:?}"))?;
    let f_ok = match qnt::check_fixed_overflow(&fixed_add_dag(-2, 3, -1, 2), target, sp) {
        Ok(sum) => sum.peak_accum_bits.to_string(),
        Err(d) => d.code.as_str().to_owned(),
    };
    let f_bad = err_code(qnt::check_fixed_overflow(
        &fixed_add_dag(0, 6, 0, 5),
        target,
        sp,
    ));
    let (q_i4, q_fp8, q_fnuz) = (
        quant_none(QuantElem::I4)?,
        quant_none(QuantElem::Fp8E4M3)?,
        quant_none(QuantElem::Fp8E4M3Fnuz)?,
    );
    let so_err = err_code(qnt::check_quant_scalar_op(
        qnt::QuantArithOp::Add,
        q_i4,
        Some(q_i4),
        sp,
    ));
    let fnuz_err = err_code(qnt::check_quant_assign_or_call_compat(q_fp8, q_fnuz, sp));
    let seed_err = err_code(qnt::check_stochastic_rounding_seed(false, sp));
    let quant_s =
        format!("quant:ok={f_ok},ovf={f_bad},so={so_err},fnuz={fnuz_err},seed={seed_err}");

    let spec_ok = apx::ApproxAnnotSpec {
        rel_err: Some(r_new(1, 100)?),
        abs_err: None,
        prefer: None,
        strategy: None,
        span: sp,
    };
    let ex = apx::OracleValue::from_rat(Rat::from_int(Int::from(10)));
    let ap_pass = apx::OracleValue::from_rat(r_new(1005, 100)?);
    let ap_fail = apx::OracleValue::from_rat(r_new(105, 10)?);
    let verdict_s = |v: apx::ApproxOracleVerdict| match v {
        apx::ApproxOracleVerdict::Pass { .. } => "pass",
        apx::ApproxOracleVerdict::Fail { .. } => "fail",
    };
    let v1 = verdict_s(apx::check_approx_oracle(&ap_pass, &ex, &spec_ok));
    let v2 = verdict_s(apx::check_approx_oracle(&ap_fail, &ex, &spec_ok));
    let unsat = approx_has_code(
        "@approx(relErr: 0.000001, prefer: #fp8)\nf(x: f64) -> f64 = x;\n",
        apx::W_APPROX_PREFER_UNSATISFIABLE,
    );
    let br32 = approx_has_code(
        "@approx(relErr: 0.0000000001)\nf(x: f32) -> f32 = x;\n",
        apx::E_APPROX_BELOW_ROUNDOFF,
    );
    let b_ok = i32::from(matches!(
        apx::OracleValue::from_f64(f64::from_bits(4_607_182_418_800_017_408)),
        apx::OracleValue::Finite(_)
    ));
    let approx_s = format!("approx:v={v1}/{v2},unsat={unsat},br32={br32},bits={b_ok}");
    Ok(format!("{inex_s}|{quant_s}|{approx_s}"))
}

fn rust_expected_all_probes() -> Result<String, Box<dyn Error>> {
    Ok(format!(
        "\"sum=1|{}|{}|{}\"",
        rust_probe_numeric()?,
        rust_probe_flow()?,
        rust_probe_precision()?,
    ))
}

#[test]
fn every_check_s1_file_meets_hygiene_and_canon_fmt_stability() -> TestRes {
    let base = check_dir();
    let files = s1_zed_files(&base)?;
    assert!(
        files.len() >= 140,
        "only {} .zed files under zed/selfhost/check/",
        files.len()
    );
    for path in &files {
        let rel = path.strip_prefix(&base)?.display().to_string();
        let src = fs::read_to_string(path)?;
        check_file_hygiene(&rel, &src);
        check_canon_fmt_idempotent(&rel, &src)?;
    }
    Ok(())
}

#[test]
fn every_check_s1_rust_file_is_mirrored_1_to_1() -> TestRes {
    let rust = collect_s1_rust_files()?;
    assert_eq!(
        rust.len(),
        140,
        "expected exactly 140 Rust files in Shard 1"
    );
    let mut mirrored = BTreeSet::new();
    for path in s1_zed_files(&check_dir())? {
        let src = fs::read_to_string(&path)?;
        let header = src.lines().take_while(|l| l.starts_with("//!"));
        for line in header {
            let tail = line.split("Mirrors:").nth(1).unwrap_or("");
            for tok in tail.split([' ', ',', '`', '(', ')', ';']) {
                if let Some(rel) = tok.strip_prefix("crates/zed-check/src/") {
                    mirrored.insert(rel.trim_end_matches('.').to_owned());
                }
            }
        }
    }
    let missing: Vec<&String> = rust.iter().filter(|r| !mirrored.contains(*r)).collect();
    assert!(
        missing.is_empty(),
        "Shard 1 Rust files with no `Mirrors:` module: {missing:?}"
    );
    let stale: Vec<&String> = mirrored.iter().filter(|r| !rust.contains(*r)).collect();
    assert!(
        stale.is_empty(),
        "`Mirrors:` lines naming non-Shard-1 or missing Rust files: {stale:?}"
    );
    Ok(())
}

#[test]
fn every_check_s1_module_is_transitively_reachable_and_acyclic() -> TestRes {
    let base = check_dir();
    let files = s1_zed_files(&base)?;
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_mods = BTreeSet::new();
    for path in &files {
        let m = check_module(path)?;
        let src = fs::read_to_string(path)?;
        let mut imps = BTreeSet::new();
        extract_check_imports(&src, &mut imps);
        edges.insert(m.clone(), imps);
        all_mods.insert(m);
    }
    let root = "check.tests_s1.all_probes".to_owned();
    assert!(all_mods.contains(&root), "missing `{root}` root module");
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::from([root]);
    while let Some(cur) = queue.pop_front() {
        if !visited.insert(cur.clone()) {
            continue;
        }
        if let Some(nexts) = edges.get(&cur) {
            for nxt in nexts {
                if all_mods.contains(nxt) && !visited.contains(nxt) {
                    queue.push_back(nxt.clone());
                }
            }
        }
    }
    let unreached: Vec<&String> = all_mods.iter().filter(|m| !visited.contains(*m)).collect();
    assert!(
        unreached.is_empty(),
        "unreached check modules ({} of {}): {unreached:?}",
        unreached.len(),
        all_mods.len()
    );
    // Iterative topological sort (Kahn's algorithm) proving 0 import cycles.
    let mut indeg: BTreeMap<&String, usize> = all_mods.iter().map(|m| (m, 0)).collect();
    let mut rev: BTreeMap<&String, Vec<&String>> = BTreeMap::new();
    for (u, vs) in &edges {
        for v in vs {
            if all_mods.contains(v) {
                if let Some(c) = indeg.get_mut(u) {
                    *c += 1;
                }
                rev.entry(v).or_default().push(u);
            }
        }
    }
    let mut ready: VecDeque<&String> = indeg
        .iter()
        .filter_map(|(&m, &d)| (d == 0).then_some(m))
        .collect();
    let mut popped = 0usize;
    while let Some(u) = ready.pop_front() {
        popped += 1;
        if let Some(callers) = rev.get(u) {
            for &c in callers {
                if let Some(d) = indeg.get_mut(c) {
                    *d -= 1;
                    if *d == 0 {
                        ready.push_back(c);
                    }
                }
            }
        }
    }
    assert_eq!(popped, all_mods.len(), "import cycle detected in check/");
    Ok(())
}

fn typecheck_group(group: usize) -> TestRes {
    let files = s1_zed_files(&check_dir())?;
    let per = files.len().div_ceil(TC_GROUPS);
    let lo = (group * per).min(files.len());
    let hi = ((group + 1) * per).min(files.len());
    typecheck_modules(&format!("tc{group}"), &files[lo..hi])
}

macro_rules! typecheck_tests {
    ($($name:ident => $group:expr;)*) => { $(#[test] fn $name() -> TestRes { typecheck_group($group) })* };
}

typecheck_tests! {
    typecheck_check_s1_group_0 => 0;
    typecheck_check_s1_group_1 => 1;
    typecheck_check_s1_group_2 => 2;
    typecheck_check_s1_group_3 => 3;
    typecheck_check_s1_group_4 => 4;
    typecheck_check_s1_group_5 => 5;
    typecheck_check_s1_group_6 => 6;
    typecheck_check_s1_group_7 => 7;
}

#[test]
fn differential_rust_vs_zed_all_11_subsystems_and_mutation_control() -> TestRes {
    let expected = rust_expected_all_probes()?;
    let ws = StagedWorkspace::new("diff_all")?;
    let entry = ws.write_entry("probe_driver.zed", PROBE_ENTRY_ZED)?;
    let out = run_workspace_jit(&entry, dot_pkg_config(), &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "Perceus RC leak in diff_all");
    assert_eq!(out.surface, expected, "Rust != Zed across 11 subsystems");

    // Live `.zed` mutation negative control: flip `alternative: true,` in `algebras/model.zed`.
    let ws_mut = StagedWorkspace::new("diff_mut")?;
    ws_mut.mutate_check(
        "algebras/model.zed",
        "alternative: true,",
        "alternative: false,",
    )?;
    let entry_mut = ws_mut.write_entry("probe_driver.zed", PROBE_ENTRY_ZED)?;
    let out_mut = run_workspace_jit(&entry_mut, dot_pkg_config(), &RunConfig::default(), None)?;
    assert_eq!(out_mut.live_objects, 0, "Perceus RC leak in diff_mut");
    assert_ne!(
        out_mut.surface, expected,
        "live `.zed` mutation failed to diverge from Rust oracle"
    );
    Ok(())
}

#[test]
fn four_way_differential_and_stripped_aot_elf_under_1mb() -> TestRes {
    let prec = rust_probe_precision()?;
    let inex_part = prec
        .split('|')
        .find(|part| part.starts_with("inex:"))
        .ok_or("missing inex probe slice in Rust oracle")?;
    let expected = format!("\"{inex_part}\"");
    // 4-way differential + stripped < 1 MB AOT ELF audit on a focused Shard 1 subsystem entrypoint
    // (the full 246-module 11-subsystem umbrella is verified differentially against Rust above).
    let four_way_src = "\
//! Focused Shard 1 subsystem entrypoint for 4-way differential & < 1 MB AOT ELF verification.

import check.tests_s1.precision_probes.{probe_inexact};

/// Returns the deterministic `inexact` subsystem probe digest.
main() -> Utf8String = probe_inexact();
";
    let ws = StagedWorkspace::new("four_way")?;
    let entry = ws.write_entry("four_way_entry.zed", four_way_src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "four_way: {}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        "check_s1_four_way",
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "kernel != pre-PE"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "pre != post PE"
    );
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical, "JIT != AOT");
    assert!(rep.max_check_executions <= 1, "check re-ran");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        "check_s1_four_way",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.surface, expected, "Rust != JIT surface");
    assert_eq!(jit_out.canonical, rep.aot_canonical, "JIT != AOT canonical");
    assert_eq!(jit_out.live_objects, 0, "Perceus RC leak in four_way JIT");

    let built = build_aot(&unit, &BuildConfig::new(ws.root.join("check_s1_aot_bin")))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    eprintln!(
        "[r8_selfhost_port_check_s1_elf] aot={} B stripped={} B debug={} B",
        rep.aot_size_bytes, elf.total_bytes, audit.debug_bytes
    );
    assert!(
        elf.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped ELF {} B >= 1 MB",
        elf.total_bytes
    );
    assert_eq!(elf.debug_bytes, 0, "stripped AOT ELF has debug bytes");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "unexpected RPATH/RUNPATH"
    );
    let bad: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| {
            ["zed_syntax", "zed_check", "cranelift"]
                .iter()
                .any(|c| n.contains(c))
        })
        .collect();
    assert!(bad.is_empty(), "compiler symbols leaked into ELF: {bad:?}");
    Ok(())
}
