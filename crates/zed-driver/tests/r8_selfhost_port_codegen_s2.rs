//! Hygiene, `CanonFmt(DotAssign)`, 100% 66-file `Mirrors:` coverage, 100% transitive
//! reachability, grouped zero-diagnostic typechecks, live Rust-vs-Zed differential parity,
//! mutation negative control, and 4-way `< 1 MB` stripped AOT ELF audit for the pure-Zed
//! `zed/selfhost/codegen/` Shard 2 port (`linalg.rs .. rt_cmp.rs`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::linalg::{
    BufferSpan, DenseMatDesc, ScalarElemType, StructuredKind, SwizzleAddrMode, VecDesc,
    check_non_aliasing_output, eval_dot_f64_ref, eval_gemm_i64_ref, eval_structured_matmul_f64_ref,
    plan_layout_access, validate_stride_step_eligible,
};
use zed_codegen::loop_gen::{
    BodyBinOp, BodyInst, LoopBodyKind, LoopBodyProgram, compute_loop_body_digest,
    eval_direct_ring_ref, eval_edit_distance_ref, eval_loop_body_ref, eval_parallel_patch_ref,
    eval_stencil_1d_ref,
};
use zed_codegen::mlir::lower_mlir;
use zed_codegen::par_fork::validate_speculative_select_for_target;
use zed_codegen::proof_opts::analyze_module_opts;
use zed_codegen::quant_simd::{
    LutQuantFormat, QuantKernelOp, QuantKernelPlan, QuantLowerError, TernaryPack,
    eval_i1_xnor_dot_ref, eval_lut_matvec_ref, eval_t1_58_dot_ref, pack_i1_bits,
    pack_lut_matvec_weights, pack_t1_58_base3, round_shift_ties_to_even_i32,
};
use zed_codegen::strategy::{TargetKind, target_profile};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    run_workspace_jit, verify_differential_with_mode,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::CellOutcome;
use zed_span::{FileId, SourceMap, Span};
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};
use zed_zir::layout::{LayoutDim, LayoutMode, LayoutSwizzle, SwizzleSpec, ZirLayout};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, NodeId, ParForkPlan, ParamSpec,
    PrimOp, WorkQuantum, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Packages staged alongside `codegen` for self-hosted workspace loading.
const PKGS: [&str; 10] = [
    "codegen", "zir", "span", "hash", "ds", "intern", "num", "rt", "domains", "types",
];

/// Exact 66 Rust production files in `crates/zed-codegen/src/` assigned to Shard 2.
const SHARD2_RUST_FILES: [&str; 66] = [
    "linalg.rs",
    "linalg/desc.rs",
    "linalg/emit.rs",
    "linalg/ir_dense.rs",
    "linalg/ir_structured.rs",
    "linalg/ir_tiled.rs",
    "linalg/plan.rs",
    "linalg/reference.rs",
    "linalg/swizzle_ir.rs",
    "linalg/tiling.rs",
    "lld_link.rs",
    "loop_gen.rs",
    "loop_gen_body.rs",
    "loop_gen_body_extract.rs",
    "loop_gen_body_ssa.rs",
    "loop_gen_emit.rs",
    "loop_gen_exec.rs",
    "loop_gen_exec_par.rs",
    "loop_gen_ir.rs",
    "loop_gen_ref.rs",
    "match_gen.rs",
    "match_gen/interval_set.rs",
    "match_gen/lut.rs",
    "match_gen/lut_emit.rs",
    "match_plan.rs",
    "match_plan/range.rs",
    "mlir.rs",
    "mlir/control.rs",
    "mlir/emit.rs",
    "mlir/graph.rs",
    "mlir/primitive.rs",
    "mlir/runtime.rs",
    "mlir/tools.rs",
    "obj_emit.rs",
    "obj_emit_main.rs",
    "opt_summary.rs",
    "par_fork.rs",
    "par_fork/dag.rs",
    "par_fork/dag_inline.rs",
    "par_fork/inline.rs",
    "par_fork/lower.rs",
    "proof_fold.rs",
    "proof_opts.rs",
    "proof_taint.rs",
    "proof_taint_refine.rs",
    "quant_simd.rs",
    "quant_simd/emit.rs",
    "quant_simd/exec.rs",
    "quant_simd/ir_bits_i8.rs",
    "quant_simd/ir_fixed.rs",
    "quant_simd/ir_i1.rs",
    "quant_simd/ir_lut.rs",
    "quant_simd/ir_lut_base3.rs",
    "quant_simd/ir_lut_matvec.rs",
    "quant_simd/plan.rs",
    "quant_simd/reference.rs",
    "quant_simd/reference_pack.rs",
    "quant_simd/types.rs",
    "rt_archive.rs",
    "rt_archive_src.rs",
    "rt_arith.rs",
    "rt_atoms.rs",
    "rt_atoms_hole.rs",
    "rt_cast_str.rs",
    "rt_cli.rs",
    "rt_cmp.rs",
];

/// Number of typecheck groups keeping each test comfortably bounded.
const TC_GROUPS: usize = 4;

struct StagedWorkspace {
    root: PathBuf,
}

impl StagedWorkspace {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed-codegen-s2-{tag}-{}-{seq}", std::process::id());
        let root = std::env::temp_dir().join(name);
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = selfhost_dir();
        for pkg in PKGS {
            for src in zed_files(&selfhost.join(pkg))? {
                let dst = root.join(src.strip_prefix(&selfhost)?);
                fs::create_dir_all(dst.parent().ok_or("missing parent dir")?)?;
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

    fn mutate(&self, rel: &str, from: &str, to: &str) -> TestRes {
        let path = self.root.join("codegen").join(rel);
        let src = fs::read_to_string(&path)?;
        assert_eq!(
            src.matches(from).count(),
            1,
            "{rel}: mutation site must be unique"
        );
        fs::write(&path, src.replacen(from, to, 1))?;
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

fn codegen_dir() -> PathBuf {
    selfhost_dir().join("codegen")
}

fn zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            out.extend(zed_files(&path)?);
        } else if path.extension().is_some_and(|e| e == "zed") {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

fn codegen_module(path: &Path) -> Result<String, Box<dyn Error>> {
    let rel = path.strip_prefix(codegen_dir())?.with_extension("");
    Ok(format!(
        "codegen.{}",
        rel.to_string_lossy().replace(['/', '\\'], ".")
    ))
}

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn run_in(ws: &StagedWorkspace, tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let entry = ws.write_entry("driver.zed", entry_src)?;
    let out = run_workspace_jit(&entry, dot_pkg_config(), &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "Perceus RC leak in `{tag}`");
    Ok(out.surface)
}

fn run_staged_jit(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    run_in(&StagedWorkspace::new(tag)?, tag, entry_src)
}

fn check_canon_fmt(rel: &str, src: &str) -> TestRes {
    let mode = SyntaxMode::DotAssign;
    let mut int1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), src, &mut int1, mode);
    assert!(p1.errors.is_empty(), "{rel}: {:?}", p1.errors);
    let canon = format_source_canonical_with_mode(FileId(0), src, mode)?;
    let again = format_source_canonical_with_mode(FileId(1), &canon.formatted, mode)?;
    assert!(
        canon.formatted == again.formatted,
        "{rel}: CanonFmt not idempotent"
    );
    let mut int2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(1), &canon.formatted, &mut int2, mode);
    assert!(p2.errors.is_empty(), "{rel}: formatted: {:?}", p2.errors);
    let (d1, d2) = (&p1.top_decls, &p2.top_decls);
    check_modules_structurally_equal_with_mode(&p1.arena, &int1, d1, &p2.arena, &int2, d2, mode)
        .map_err(|m| format!("{rel}: AST drift after CanonFmt: {m:?}"))?;
    assert!(!canon.changed, "{rel}: CanonFmt drift");
    Ok(())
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
        assert!(
            end - start <= 80,
            "{rel}:{}: function over 80 LOC",
            start + 1
        );
    }
}

fn check_file_hygiene(rel: &str, src: &str) {
    let banned = ["TO~DO", "FIX~ME", "/ho~me/", "else _~ ->"];
    for sub in banned.map(|s| s.replace('~', "")) {
        assert!(!src.contains(&sub), "{rel}: banned substring `{sub}`");
    }
    assert!(!src.contains('\t'), "{rel}: tab indentation forbidden");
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

fn extract_codegen_imports(src: &str, out: &mut BTreeSet<String>) {
    for line in src.lines() {
        let trimmed = line.trim().trim_start_matches('"');
        let Some(rest) = trimmed.strip_prefix("import ") else {
            continue;
        };
        let Some(after) = rest.strip_prefix("codegen.") else {
            continue;
        };
        let end = after
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.')
            .unwrap_or(after.len());
        let raw = after[..end].trim_end_matches('.');
        if !raw.is_empty() {
            out.insert(format!("codegen.{raw}"));
        }
    }
}

fn typecheck_modules(tag: &str, files: &[PathBuf]) -> TestRes {
    let ws = StagedWorkspace::new(tag)?;
    let mut src = String::from("//! Multi-unit check entry importing Shard 2 codegen modules.\n");
    for (idx, path) in files.iter().enumerate() {
        src.push_str(&format!("\nimport {} as m{idx};\n", codegen_module(path)?));
    }
    src.push_str("\n/// Entry point.\nmain() -> int {\n  1\n}\n");
    let entry = ws.write_entry("check_s2.zed", &src)?;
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

#[test]
fn every_codegen_s2_file_meets_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let base = codegen_dir();
    let files = zed_files(&base)?;
    assert!(
        files.len() >= 70,
        "expected >= 70 .zed files under zed/selfhost/codegen/, found {}",
        files.len()
    );
    assert!(
        !base.join("lib.zed").exists(),
        "Shard 2 must not create zed/selfhost/codegen/lib.zed"
    );
    for path in &files {
        let rel = path.strip_prefix(&base)?.display().to_string();
        let src = fs::read_to_string(path)?;
        check_file_hygiene(&rel, &src);
        check_canon_fmt(&rel, &src)?;
    }
    Ok(())
}

#[test]
fn all_66_shard2_rust_files_are_mirrored_1_to_1() -> TestRes {
    let want: BTreeSet<String> = SHARD2_RUST_FILES.iter().map(|s| (*s).to_owned()).collect();
    assert_eq!(want.len(), 66);
    let mut mirrored = BTreeSet::new();
    for path in zed_files(&codegen_dir())? {
        let src = fs::read_to_string(&path)?;
        for line in src.lines().take_while(|l| l.starts_with("//!")) {
            let tail = line.split("Mirrors:").nth(1).unwrap_or("");
            for tok in tail.split([' ', ',', '`', '(', ')', ';']) {
                if let Some(rel) = tok.strip_prefix("crates/zed-codegen/src/") {
                    mirrored.insert(rel.trim_end_matches('.').to_owned());
                }
            }
        }
    }
    let missing: Vec<&String> = want.iter().filter(|r| !mirrored.contains(*r)).collect();
    assert!(
        missing.is_empty(),
        "Missing `Mirrors:` modules: {missing:?}"
    );
    Ok(())
}

#[test]
fn every_shard2_module_is_transitively_reachable_from_probes() -> TestRes {
    let base = codegen_dir();
    let files = zed_files(&base)?;
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_mods = BTreeSet::new();
    for path in &files {
        let m = codegen_module(path)?;
        let src = fs::read_to_string(path)?;
        let mut imps = BTreeSet::new();
        extract_codegen_imports(&src, &mut imps);
        edges.insert(m.clone(), imps);
        all_mods.insert(m);
    }
    let roots = [
        "codegen.shard1",
        "codegen.shard2",
        "codegen.shard3",
        "codegen.delta_sync",
        "codegen.tests_s1.probe_abi",
        "codegen.tests_s1.probe_approx_gpu_intr",
        "codegen.tests_s1.probe_c_abi_dwarf",
        "codegen.tests_s1.probe_ffi",
        "codegen.tests_s2.probe_linalg",
        "codegen.tests_s2.probe_proof_match",
        "codegen.tests_s2.probe_mlir_loop",
        "codegen.tests_s2.probe_quant_par_rt",
        "codegen.tests_s3.probe_rt_ops",
        "codegen.tests_s3.probe_simd",
        "codegen.tests_s3.probe_strategy",
        "codegen.tests_s3.probe_wasm_ssa",
    ];
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    for r in roots {
        let rs = r.to_owned();
        if all_mods.contains(&rs) && visited.insert(rs.clone()) {
            queue.push_back(rs);
        }
    }
    while let Some(cur) = queue.pop_front() {
        if let Some(nexts) = edges.get(&cur) {
            for nxt in nexts {
                if all_mods.contains(nxt) && visited.insert(nxt.clone()) {
                    queue.push_back(nxt.clone());
                }
            }
        }
    }
    let unreached: Vec<&String> = all_mods.iter().filter(|m| !visited.contains(*m)).collect();
    assert!(
        unreached.is_empty(),
        "Unreached Shard 2 modules ({} of {}): {unreached:?}",
        unreached.len(),
        all_mods.len()
    );
    Ok(())
}

fn typecheck_group(group: usize) -> TestRes {
    let files = zed_files(&codegen_dir())?;
    let per = files.len().div_ceil(TC_GROUPS);
    let lo = (group * per).min(files.len());
    let hi = ((group + 1) * per).min(files.len());
    typecheck_modules(&format!("s2_tc{group}"), &files[lo..hi])
}

#[test]
fn typecheck_codegen_s2_group_0() -> TestRes {
    typecheck_group(0)
}

#[test]
fn typecheck_codegen_s2_group_1() -> TestRes {
    typecheck_group(1)
}

#[test]
fn typecheck_codegen_s2_group_2() -> TestRes {
    typecheck_group(2)
}

#[test]
fn typecheck_codegen_s2_group_3() -> TestRes {
    typecheck_group(3)
}

#[test]
fn diff_parity_linalg_tiling_and_swizzle() -> TestRes {
    let a_d = DenseMatDesc::row_major(2, 2, ScalarElemType::I64);
    let b_d = DenseMatDesc::col_major(2, 2, ScalarElemType::I64);
    let c_d = DenseMatDesc::row_major(2, 2, ScalarElemType::I64);
    let mut out_i = [0i64; 4];
    eval_gemm_i64_ref(a_d, b_d, c_d, &[1, 2, 3, 4], &[5, 7, 6, 8], &mut out_i)?;
    let dot_v = eval_dot_f64_ref(
        VecDesc::contiguous(3, ScalarElemType::F64),
        VecDesc::contiguous(3, ScalarElemType::F64),
        &[1.0, 2.0, 3.0],
        &[4.0, 5.0, 6.0],
    )?;
    let af = DenseMatDesc::row_major(2, 2, ScalarElemType::F64);
    let mut out_diag = [0.0f64; 4];
    eval_structured_matmul_f64_ref(
        StructuredKind::Diagonal,
        af,
        af,
        af,
        &[2.0, 99.0, 99.0, 3.0],
        &[1.0, 2.0, 3.0, 4.0],
        &mut out_diag,
    )?;
    assert!(
        check_non_aliasing_output(&[BufferSpan::new(100, 32)], BufferSpan::new(116, 16)).is_err()
    );
    let rust_dense = out_i[0]
        + out_i[3]
        + i64::from(dot_v == 32.0)
        + i64::from(out_diag[0] == 2.0 && out_diag[3] == 12.0)
        + 1;

    let sw = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 4)?)?;
    let lay = ZirLayout::new(LayoutMode::Tuple {
        name: None,
        children: vec![
            LayoutMode::leaf(LayoutDim::from_usize(4), LayoutDim::from_usize(4)),
            LayoutMode::leaf(LayoutDim::from_usize(4), LayoutDim::from_usize(1)),
        ],
    })
    .with_swizzle(sw);
    assert!(validate_stride_step_eligible(&lay).is_err());
    let lp = plan_layout_access(&lay, SwizzleAddrMode::ExactAffineXor)?;
    assert!(!lp.is_affine);

    let entry = r#"//! Linalg parity driver.

import codegen.tests_s2.probe_linalg.{
  probe_linalg_dense_and_structured,
  probe_linalg_swizzle_and_tiling,
};

/// Runs both linalg probes and packs their results.
main() -> int {
  probe_linalg_dense_and_structured() * 100 + probe_linalg_swizzle_and_tiling()
}
"#;
    let got = run_staged_jit("diff_linalg", entry)?;
    assert_eq!(got, format!("{}", rust_dense * 100 + 4));
    Ok(())
}

#[test]
fn diff_parity_mlir_text_exact_match() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let mut mb = ModuleBuilder::new();
    let (fid, body, _) = mb.begin_function(interner.intern("main"), &[], true, sp)?;
    let (_, c40) = mb.emit_const(body, ConstVal::Int(Int::from(40)), f_int.clone(), sp)?;
    let (_, c2) = mb.emit_const(body, ConstVal::Int(Int::from(2)), f_int.clone(), sp)?;
    let (_, sum) = mb.emit_prim(body, PrimOp::Add, &[c40, c2], f_int, sp)?;
    mb.set_region_results(body, &[sum])?;
    let mut zir = mb.finish();
    zir.entry = Some(fid);
    let rust_mlir = lower_mlir(&zir, false)?;

    let entry = r#"//! MLIR exact text parity driver.

import codegen.tests_s2.probe_mlir_loop.{probe_mlir_lowering};

/// Returns the lowered MLIR module text.
main() -> Utf8String {
  probe_mlir_lowering()
}
"#;
    let zed_mlir = run_staged_jit("diff_mlir", entry)?;
    let want = format!("{rust_mlir:?}");
    assert_eq!(
        zed_mlir, want,
        "Pure-Zed MLIR text diverged from Rust lower_mlir"
    );
    Ok(())
}

#[test]
fn diff_parity_proof_opts_match_gen_loop_gen_quant_and_rt() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(1), Int::from(10)),
    ));
    let mut mb = ModuleBuilder::new();
    let (_, body, ps) = mb.begin_function(
        interner.intern("fold_test"),
        &[ParamSpec::new(f_int.clone())],
        true,
        sp,
    )?;
    let (_, c5) = mb.emit_const(body, ConstVal::Int(Int::from(5)), f_int.clone(), sp)?;
    let (_, c7) = mb.emit_const(body, ConstVal::Int(Int::from(7)), f_int.clone(), sp)?;
    let (_, folded) = mb.emit_prim(body, PrimOp::Add, &[c5, c7], f_int.clone(), sp)?;
    let (_, sum) = mb.emit_prim(body, PrimOp::Add, &[ps[0], folded], f_int, sp)?;
    mb.set_region_results(body, &[sum])?;
    let zir = mb.finish();
    let rc = plan_module_rc(&zir)?;
    let opt = analyze_module_opts(&zir, &rc, true);
    let rust_proof = (opt.stats.const_folded + opt.stats.elided_overflow_checks + 1 + 2) as i64;

    let ring = eval_direct_ring_ref(&[vec![1, 2], vec![3, 4]], 2, 2)?;
    let st1 = eval_stencil_1d_ref(&[10, 20, 30, 40], [1, 2, 1], 4, None, 1)?;
    let ed = eval_edit_distance_ref(b"kitten", b"sitting");
    let pp = eval_parallel_patch_ref(&[1, 2, 3], 10, 5, None)?;
    let insts = vec![
        BodyInst::Param(0),
        BodyInst::Param(1),
        BodyInst::Bin(BodyBinOp::Add, 0, 1),
    ];
    let bd = compute_loop_body_digest(
        LoopBodyKind::ParallelPatch,
        2,
        &insts,
        2,
        false,
        Digest::ZERO,
    );
    let prog = LoopBodyProgram {
        kind: LoopBodyKind::ParallelPatch,
        param_count: 2,
        insts,
        result_slot: 2,
        has_guard_fail: false,
        module_alpha_digest: Digest::ZERO,
        digest: bd,
    };
    let CellOutcome::Ok(body_v) = eval_loop_body_ref(&prog, &[7, 8])? else {
        return Err("expected Ok body outcome".into());
    };
    let rust_loop = ring[0] + ring[1] + st1[1] + ed + pp[2] + body_v + 4;

    let pa = pack_i1_bits(&[1, -1, 1, 1, -1, -1, 1, 1])?;
    let pb = pack_i1_bits(&[1, 1, 1, -1, -1, 1, 1, 1])?;
    let i1_d = eval_i1_xnor_dot_ref(&pa, &pb, 8)?;
    let pw = pack_t1_58_base3(&[1, -1, 0, 1, -1, 1])?;
    let b3_d = eval_t1_58_dot_ref(
        TernaryPack::Base3FivePerByte,
        &pw,
        &[10, 20, 30, 40, 50, 60],
    )?;
    let mv_w = pack_lut_matvec_weights(LutQuantFormat::I4, 2, 2, &[2, -1, 3, 4])?;
    let mut mv_out = [0i32; 2];
    eval_lut_matvec_ref(LutQuantFormat::I4, 2, 2, &mv_w, &[5, 6], &mut mv_out)?;
    assert_eq!(mv_out, [4, 39]);
    assert!(matches!(
        QuantKernelPlan::new(
            "k_mcu",
            TargetKind::McuCortexM,
            QuantKernelOp::BinaryI1XnorDot,
            false,
            true
        ),
        Err(QuantLowerError::TargetBlocker { .. })
    ));
    let rust_quant = i1_d + b3_d + 2 + i64::from(round_shift_ties_to_even_i32(6, 2));

    let pf_dec = validate_speculative_select_for_target(
        &target_profile(TargetKind::X86_64Avx2),
        &ParForkPlan {
            node: NodeId(0),
            branch_quanta: vec![WorkQuantum::constant(40, 50, 0); 3],
            guard: None,
            spec_mem_headroom_pct: 20,
            cryptosafe: false,
        },
        3,
        2,
        false,
    );
    assert!(!pf_dec.downgrade_to_sequential);

    let entry = r#"//! Combined Shard 2 differential probe driver.

import codegen.shard2.{shard2_smoke_count};

import codegen.tests_s2.probe_mlir_loop.{probe_loop_gen_all};

import codegen.tests_s2.probe_proof_match.{
  probe_match_gen_lut_and_intervals,
  probe_proof_opts_and_summary,
};

import codegen.tests_s2.probe_quant_par_rt.{
  probe_par_fork_obj_and_rt,
  probe_quant_simd_all,
};

/// Combines all Shard 2 differential probes into one checksum.
main() -> int {
  a = probe_proof_opts_and_summary();
  b = probe_match_gen_lut_and_intervals();
  c = probe_loop_gen_all();
  d = probe_quant_simd_all();
  e = probe_par_fork_obj_and_rt();
  s = shard2_smoke_count();
  a * 1000000 + b * 100000 + c * 1000 + d * 10 + e + s
}
"#;
    let got = run_staged_jit("diff_combined", entry)?;
    let want = rust_proof * 1_000_000 + 4 * 100_000 + rust_loop * 1_000 + rust_quant * 10 + 7 + 2;
    assert_eq!(
        got,
        want.to_string(),
        "Shard 2 combined differential mismatch"
    );
    Ok(())
}

#[test]
fn mutation_negative_control_detects_live_zed_perturbation() -> TestRes {
    let entry = r#"//! Mutation negative control driver.

import codegen.quant_simd.reference.{round_shift_ties_to_even_i32};

/// Calls `round_shift_ties_to_even_i32(6, 2)`.
main() -> int {
  round_shift_ties_to_even_i32(6, 2)
}
"#;
    let clean = run_staged_jit("mut_clean", entry)?;
    assert_eq!(clean, "2");
    let ws = StagedWorkspace::new("mut_dirty")?;
    ws.mutate(
        "quant_simd/reference.zed",
        "bias = shl(1, s - 1) - 1;",
        "bias = shl(1, s - 1) + 7;",
    )?;
    let dirty = run_in(&ws, "mut_dirty", entry)?;
    assert_ne!(
        dirty, clean,
        "Mutating quant_simd/reference.zed must alter live JIT output"
    );
    Ok(())
}

#[test]
fn four_way_differential_and_stripped_aot_elf_audit() -> TestRes {
    let ws = StagedWorkspace::new("four_way")?;
    let entry_src = r#"//! 4-way differential and stripped AOT ELF audit driver for Shard 2.

import codegen.quant_simd.reference.{round_shift_ties_to_even_i32};

import codegen.quant_simd.types.{lut_format_decode_nibble_scalar};

/// Pure Shard 2 computation verified across kernel, pre-PE JIT, post-PE JIT, and AOT ELF.
main() -> int {
  round_shift_ties_to_even_i32(6, 2) + lut_format_decode_nibble_scalar(#i4, 15) + 41
}
"#;
    let entry = ws.write_entry("four_way_s2.zed", entry_src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        "codegen_s2_4way",
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let unit = compile_source_with_mode(
        "codegen_s2_4way",
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.surface, "42");
    assert_eq!(jit_out.live_objects, 0);

    let bin_path = ws.root.join("codegen_s2_aot");
    let built = build_aot(&unit, &BuildConfig::new(&bin_path))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(elf.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let bad_crates = ["zed_syntax", "zed_check", "cranelift"];
    let bad_syms: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| bad_crates.iter().any(|c| n.contains(c)))
        .collect();
    assert!(bad_syms.is_empty(), "compiler symbols leaked: {bad_syms:?}");
    Ok(())
}
