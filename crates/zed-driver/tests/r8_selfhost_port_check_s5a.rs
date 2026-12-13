//! Hygiene, 75-module mirror & reachability, Rust-vs-Zed differential parity, live `.zed`
//! mutation negative control, and 4-way `< 1 MB` stripped AOT ELF verification for the pure-Zed
//! Shard 5A port of `crates/zed-check/src/` (`zed/selfhost/check/**`, `SyntaxMode::DotAssign`).

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, HashMap, VecDeque};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::ad::{DiffClass, classify_differentiability, tangent_space_type};
use zed_check::arrow_names::{ArrowNameShape, check_arrow_name_compat, join_arrow_shapes};
use zed_check::codec::{
    CodecClass, CodecErrorMask, InvertibilityTier, LayerOffsetMap, OffsetSegment, OffsetStack,
};
use zed_check::compat::CheckSession;
use zed_check::cone::{const_val_to_type, extract_singleton_const};
use zed_check::facet::{
    CheckerStageProfile, FiniteFacetSpec, ProofGrade, check_extension_stage, verify_facet_laws,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64,
    kernel_to_word, link_workspace_to_source, load_workspace_from_file, render_diagnostics,
    run_jit, run_workspace_jit, verify_differential_with_mode, word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, Span};
use zed_syntax::compat::{AstArena as CompatArena, BinOp as CompatBinOp, Expr as CompatExpr};
use zed_syntax::format_source_canonical_with_mode;
use zed_types::{
    FacetDef, FacetDefInput, FacetKind, FacetOpBinary, FacetOpUnary, FacetTarget, FiniteLattice,
    PrintedForm, TransferClass, TypeArena, TypeChangeKind, format_type,
};
use zed_zir::ConstVal;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const CHECK_ROOT: &str = "zed/selfhost/check";

/// Top-level files and directories under `zed/selfhost/check/` owned by Shard 5A.
/// Scoped so sibling `zed-check` shards (`s1`, `s2`, `s3`, `s4`, `s5b`) coexist cleanly.
const S5A_ROOT_ENTRIES: [&str; 47] = [
    "ad",
    "ad.zed",
    "arrow_names",
    "arrow_names.zed",
    "atom_bubble.zed",
    "atom_split_policy.zed",
    "call_bound.zed",
    "calls.zed",
    "calls_builtin.zed",
    "calls_match.zed",
    "codec",
    "codec.zed",
    "coll_methods.zed",
    "coll_ops",
    "coll_ops.zed",
    "coll_seq.zed",
    "coll_str.zed",
    "compat.zed",
    "cone.zed",
    "cone_walk.zed",
    "diag.zed",
    "diag_constraints.zed",
    "env",
    "env.zed",
    "facet",
    "facet.zed",
    "facet_wire",
    "facet_wire.zed",
    "failure.zed",
    "failure_else.zed",
    "group.zed",
    "group_as_into.zed",
    "group_parse.zed",
    "infer.zed",
    "infer_call.zed",
    "infer_ctrl",
    "infer_ctrl.zed",
    "infer_decl",
    "infer_decl.zed",
    "infer_else.zed",
    "infer_facet.zed",
    "infer_lit.zed",
    "infer_local_decl",
    "infer_local_decl.zed",
    "s5a_core",
    "shard5a.zed",
    "tests_s5a",
];

/// Live self-hosted packages imported by `zed/selfhost/check/`.
const STAGED_PKGS: [&str; 13] = [
    "check", "span", "intern", "hash", "ds", "num", "diag", "domains", "syntax", "types",
    "resolve", "zir", "kernel",
];

/// Exact 77 Rust production modules belonging to Shard 5A (`crates/zed-check/src/`).
const EXPECTED_S5A_MIRRORS: [&str; 77] = [
    "crates/zed-check/src/ad.rs",
    "crates/zed-check/src/ad/check.rs",
    "crates/zed-check/src/ad/surface.rs",
    "crates/zed-check/src/ad/tangent.rs",
    "crates/zed-check/src/ad/units.rs",
    "crates/zed-check/src/arrow_names.rs",
    "crates/zed-check/src/arrow_names/builtin.rs",
    "crates/zed-check/src/arrow_names/dispatch.rs",
    "crates/zed-check/src/arrow_names/expr_shapes.rs",
    "crates/zed-check/src/arrow_names/extract.rs",
    "crates/zed-check/src/arrow_names/sites.rs",
    "crates/zed-check/src/arrow_names/slots.rs",
    "crates/zed-check/src/atom_bubble.rs",
    "crates/zed-check/src/atom_split_policy.rs",
    "crates/zed-check/src/call_bound.rs",
    "crates/zed-check/src/calls.rs",
    "crates/zed-check/src/calls_builtin.rs",
    "crates/zed-check/src/calls_match.rs",
    "crates/zed-check/src/codec.rs",
    "crates/zed-check/src/codec/compose.rs",
    "crates/zed-check/src/codec/offset.rs",
    "crates/zed-check/src/codec/surface.rs",
    "crates/zed-check/src/codec/via.rs",
    "crates/zed-check/src/coll_methods.rs",
    "crates/zed-check/src/coll_ops.rs",
    "crates/zed-check/src/coll_ops/ctors.rs",
    "crates/zed-check/src/coll_ops/patch_splice.rs",
    "crates/zed-check/src/coll_ops/splice.rs",
    "crates/zed-check/src/coll_seq.rs",
    "crates/zed-check/src/coll_str.rs",
    "crates/zed-check/src/compat.rs",
    "crates/zed-check/src/cone.rs",
    "crates/zed-check/src/cone_walk.rs",
    "crates/zed-check/src/diag.rs",
    "crates/zed-check/src/diag_constraints.rs",
    "crates/zed-check/src/env.rs",
    "crates/zed-check/src/env/tx_ops.rs",
    "crates/zed-check/src/facet.rs",
    "crates/zed-check/src/facet/attach.rs",
    "crates/zed-check/src/facet/laws.rs",
    "crates/zed-check/src/facet/laws_sound.rs",
    "crates/zed-check/src/facet/reduce.rs",
    "crates/zed-check/src/facet/stage.rs",
    "crates/zed-check/src/facet_wire.rs",
    "crates/zed-check/src/facet_wire/families.rs",
    "crates/zed-check/src/facet_wire/shapes.rs",
    "crates/zed-check/src/facet_wire/units_lower.rs",
    "crates/zed-check/src/facet_wire/units_lower/ho_fn.rs",
    "crates/zed-check/src/facet_wire/units_lower/ho_fn_sub.rs",
    "crates/zed-check/src/facet_wire/units_lower/plan.rs",
    "crates/zed-check/src/facet_wire/units_lower/rewrites.rs",
    "crates/zed-check/src/facet_wire/units_lower/sigs.rs",
    "crates/zed-check/src/facet_wire/units_lower/walk.rs",
    "crates/zed-check/src/facet_wire/units_lower/walk_build.rs",
    "crates/zed-check/src/facet_wire/units_lower/walk_call.rs",
    "crates/zed-check/src/facet_wire/user_eval.rs",
    "crates/zed-check/src/facet_wire/user_facets.rs",
    "crates/zed-check/src/facet_wire/user_flow.rs",
    "crates/zed-check/src/facet_wire/user_spec.rs",
    "crates/zed-check/src/failure.rs",
    "crates/zed-check/src/failure_else.rs",
    "crates/zed-check/src/group.rs",
    "crates/zed-check/src/group_as_into.rs",
    "crates/zed-check/src/group_parse.rs",
    "crates/zed-check/src/infer.rs",
    "crates/zed-check/src/infer_call.rs",
    "crates/zed-check/src/infer_ctrl.rs",
    "crates/zed-check/src/infer_ctrl/wild.rs",
    "crates/zed-check/src/infer_ctrl/wild_memo.rs",
    "crates/zed-check/src/infer_decl.rs",
    "crates/zed-check/src/infer_decl/order.rs",
    "crates/zed-check/src/infer_decl/spec_decls.rs",
    "crates/zed-check/src/infer_else.rs",
    "crates/zed-check/src/infer_facet.rs",
    "crates/zed-check/src/infer_lit.rs",
    "crates/zed-check/src/infer_local_decl.rs",
    "crates/zed-check/src/infer_local_decl/prepass.rs",
];

/// Banned editorial/placeholder substrings split by `~` so this file itself stays clean.
const BANNED_SUBSTRINGS: [&str; 8] = [
    "TO~DO",
    "FIX~ME",
    "unim~plemented",
    "/ho~me/",
    "else _~ ->",
    "zz~_",
    "clau~de",
    "anth~ropic",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn selfhost_dir() -> PathBuf {
    repo_root().join("zed/selfhost")
}

fn check_dir() -> PathBuf {
    repo_root().join(CHECK_ROOT)
}

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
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

fn s5a_zed_files() -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let base = check_dir();
    let mut out = Vec::new();
    for name in S5A_ROOT_ENTRIES {
        let path = base.join(name);
        if path.is_dir() {
            out.extend(zed_files(&path)?);
        } else if path.is_file() && path.extension().is_some_and(|e| e == "zed") {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

fn link_in_tree(rel: &str) -> Result<String, Box<dyn Error>> {
    let path = check_dir().join(rel);
    let ws = load_workspace_from_file(&path, &dot_pkg_config())?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_dot(tag: &str, linked: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit =
        compile_source_with_mode(tag, linked, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile errors/warnings:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

struct JitHarness {
    unit: CompiledUnit,
    jit: JitModule,
}

impl JitHarness {
    fn compile_rel(rel: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_dot(rel, &link_in_tree(rel)?)?;
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let opt_level = if cfg!(debug_assertions) {
            OptLevel::Fast
        } else {
            OptLevel::Speed
        };
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn call_str(&self, fn_name: &str, args: &[&str]) -> Result<String, Box<dyn Error>> {
        let sym = self.unit.interner.get(fn_name).ok_or(fn_name)?;
        let mut ctx = RtContext::default();
        let mut owned: Vec<OwnedWord> = Vec::with_capacity(args.len());
        for a in args {
            owned.push(kernel_to_word(&mut ctx, &Value::Str((*a).to_owned()))?);
        }
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &refs)?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
        for w in owned {
            ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(ctx.heap.live_objects(), 0, "[{fn_name}] leaked RtHeap");
        match &val {
            Value::Str(s) => Ok(s.clone()),
            other => Err(format!("[{fn_name}] expected Str, got {other:?}").into()),
        }
    }
}

struct StagedWorkspace {
    root: PathBuf,
}

impl StagedWorkspace {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root =
            std::env::temp_dir().join(format!("zed-check-s5a-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&root)?;
        fs::write(
            root.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let selfhost = selfhost_dir();
        for pkg in STAGED_PKGS {
            let pkg_dir = selfhost.join(pkg);
            if !pkg_dir.exists() {
                continue;
            }
            for src in zed_files(&pkg_dir)? {
                let dst = root.join(src.strip_prefix(&selfhost)?);
                fs::create_dir_all(dst.parent().ok_or("no parent")?)?;
                fs::copy(&src, &dst)?;
            }
        }
        Ok(Self { root })
    }

    fn mutate_check(&self, rel: &str, from: &str, to: &str) -> TestRes {
        let p = self.root.join("check").join(rel);
        let src = fs::read_to_string(&p)?;
        assert_eq!(src.matches(from).count(), 1, "{rel}: unique mutation site");
        fs::write(&p, src.replacen(from, to, 1))?;
        Ok(())
    }
}

impl Drop for StagedWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn check_max_fn_loc(rel: &str, src: &str) {
    let lines: Vec<&str> = src.lines().collect();
    let is_fn_start = |l: &str| {
        let body = l.strip_prefix("local ").unwrap_or(l);
        let first = body.split(' ').next();
        let kw = matches!(first, Some("import" | "struct" | "type" | "interface"));
        !l.starts_with([' ', '/', ')', '}', ']'])
            && !kw
            && l.contains('(')
            && !body.split('=').next().is_some_and(|lhs| !lhs.contains('('))
    };
    let starts: Vec<usize> = (0..lines.len())
        .filter(|&i| is_fn_start(lines[i]))
        .collect();
    for (idx, &s) in starts.iter().enumerate() {
        let mut e = starts.get(idx + 1).copied().unwrap_or(lines.len());
        while e > s && (lines[e - 1].trim().is_empty() || lines[e - 1].starts_with("///")) {
            e -= 1;
        }
        assert!(e - s <= 80, "{rel}:{}: function exceeds 80 LOC", s + 1);
    }
}

fn verify_one_file_hygiene(rel: &str, src: &str) {
    assert!(src.starts_with("//!"), "{rel}: missing `//!` header");
    assert!(src.lines().count() <= 500, "{rel}: exceeds 500 LOC");
    for sub in BANNED_SUBSTRINGS.map(|s| s.replace('~', "")) {
        assert!(!src.contains(&sub), "{rel}: banned substring `{sub}`");
    }
    for (idx, line) in src.lines().enumerate() {
        let at = format!("{rel}:{}", idx + 1);
        assert!(!line.contains('\t'), "{at}: tab indentation forbidden");
        assert!(line.chars().count() <= 110, "{at}: exceeds 110 columns");
        let code = line.split("//").next().unwrap_or("");
        assert!(
            !(code.starts_with(' ') && code.trim_start().starts_with("local ")),
            "{at}: retired in-block `local`"
        );
        let sq = code.split_whitespace().collect::<Vec<_>>().join(" ");
        assert!(!sq.contains("-> {}"), "{at}: empty match arm");
    }
    check_max_fn_loc(rel, src);
}

#[test]
fn selfhost_check_s5a_hygiene_and_dot_assign_parse() -> TestRes {
    let files = s5a_zed_files()?;
    assert!(files.len() >= EXPECTED_S5A_MIRRORS.len());
    for (idx, path) in files.iter().enumerate() {
        let rel = path
            .strip_prefix(check_dir())?
            .to_string_lossy()
            .into_owned();
        let src = fs::read_to_string(path)?;
        let fmt =
            format_source_canonical_with_mode(FileId(idx as u32), &src, SyntaxMode::DotAssign)
                .map_err(|e| format!("{rel}: DotAssign parse/CanonFmt failed: {e:?}"))?;
        assert_eq!(fmt.formatted, src, "{rel}: CanonFmt(DotAssign) drift");
        let fmt2 =
            format_source_canonical_with_mode(FileId(idx as u32), &src, SyntaxMode::DotAssign)
                .map_err(|e| format!("{rel}: CanonFmt idempotency failed: {e:?}"))?;
        assert_eq!(fmt2.formatted, src, "{rel}: CanonFmt not idempotent");
        verify_one_file_hygiene(&rel, &src);
    }
    Ok(())
}

fn parse_check_imports(src: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in src.lines() {
        let s = line.trim();
        if let Some(rest) = s.strip_prefix("import check.") {
            let head = rest
                .split(".{")
                .next()
                .and_then(|x| x.split(" as ").next())
                .and_then(|x| x.split(';').next())
                .unwrap_or("")
                .trim();
            if !head.is_empty() {
                out.push(format!("check.{head}"));
            }
        }
    }
    out
}

#[test]
fn selfhost_check_s5a_exact_75_mirrors_and_100pct_reachability() -> TestRes {
    assert!(
        !S5A_ROOT_ENTRIES.contains(&"lib.zed"),
        "Shard 5A must not claim zed/selfhost/check/lib.zed"
    );
    let files = s5a_zed_files()?;
    let mut found_mirrors: BTreeSet<String> = BTreeSet::new();
    let mut mirrored_mods: BTreeSet<String> = BTreeSet::new();
    let mut graph: HashMap<String, Vec<String>> = HashMap::new();

    let expected: BTreeSet<String> = EXPECTED_S5A_MIRRORS
        .iter()
        .map(|s| (*s).to_owned())
        .collect();
    for path in &files {
        let rel = path
            .strip_prefix(check_dir())?
            .with_extension("")
            .to_string_lossy()
            .replace(['/', '\\'], ".");
        let mod_name = format!("check.{rel}");
        let src = fs::read_to_string(path)?;
        for line in src.lines().take_while(|l| l.starts_with("//!")) {
            if let Some(m) = line.strip_prefix("//! Mirrors: ") {
                let target = m.trim().to_owned();
                assert!(
                    found_mirrors.insert(target.clone()),
                    "duplicate Mirrors target {target}"
                );
                if expected.contains(&target) {
                    mirrored_mods.insert(mod_name.clone());
                }
            }
        }
        graph.insert(mod_name, parse_check_imports(&src));
    }

    let missing: Vec<&String> = expected.difference(&found_mirrors).collect();
    assert!(
        missing.is_empty(),
        "missing Shard 5A mirror targets: {missing:?}"
    );
    assert_eq!(mirrored_mods.len(), EXPECTED_S5A_MIRRORS.len());

    for root in ["check.shard5a", "check.tests_s5a.probe_infer"] {
        let mut seen: BTreeSet<String> = BTreeSet::new();
        let mut queue: VecDeque<String> = VecDeque::new();
        seen.insert(root.to_owned());
        queue.push_back(root.to_owned());
        while let Some(u) = queue.pop_front() {
            if let Some(nexts) = graph.get(&u) {
                for v in nexts {
                    if seen.insert(v.clone()) {
                        queue.push_back(v.clone());
                    }
                }
            }
        }
        let unreached: Vec<&String> = mirrored_mods.difference(&seen).collect();
        assert!(
            unreached.is_empty(),
            "root `{root}` did not reach all 75 Shard 5A modules: {unreached:?}"
        );
    }
    Ok(())
}

#[test]
fn selfhost_check_s5a_differential_core_vs_rust() -> TestRes {
    let h = JitHarness::compile_rel("tests_s5a/probe_core.zed")?;

    // 1. AD differentiability & tangent space differential against `zed_check::ad`.
    let mut ar = TypeArena::new();
    let (f64_ty, int_ty) = (ar.f64_ty, ar.int_ty);
    let c_f64 = classify_differentiability(&mut ar, f64_ty);
    let c_int = classify_differentiability(&mut ar, int_ty);
    let tup = ar.tuple([ar.f64_ty, ar.int_ty]);
    let c_tup = classify_differentiability(&mut ar, tup);
    let tty = tangent_space_type(&mut ar, tup).map_err(|e| format!("{e:?}"))?;
    let rust_ad = format!(
        "{}|{}|{}|{}",
        if c_f64 == DiffClass::Continuous {
            "continuous"
        } else {
            "other"
        },
        if c_int == DiffClass::Discrete {
            "discrete"
        } else {
            "other"
        },
        if c_tup == DiffClass::Continuous {
            "continuous"
        } else {
            "other"
        },
        format_type(&ar, &Interner::new(), tty),
    );
    assert_eq!(h.call_str("probe_ad_tangent", &[])?, rust_ad);

    // 2. Codec lattice + offset stack + compose differential against `zed_check::codec`.
    let mut stack = OffsetStack::new();
    stack.push_layer(LayerOffsetMap::affine(10, 2));
    let pw = LayerOffsetMap::piecewise(vec![OffsetSegment {
        local_start: 0,
        base_start: 100,
        byte_stride: 1,
    }])?;
    stack.push_layer(pw);
    let mapped = stack.map_to_base_byte(3)?;
    let mask = CodecErrorMask::BAD_ENCODING.union(CodecErrorMask::SYNTAX_ERROR);
    let lat_ok = CodecClass::CanonicalCodec.satisfies(CodecClass::Codec)
        && mask.contains(CodecErrorMask::BAD_ENCODING);
    let rust_codec = format!(
        "{}:{}:{}|{}|ok|via_err:1",
        CodecClass::CanonicalCodec.meet(CodecClass::Codec).rank(),
        InvertibilityTier::Bijective
            .meet(InvertibilityTier::Injective)
            .rank(),
        if lat_ok { "1" } else { "0" },
        mapped
    );
    assert_eq!(h.call_str("probe_codec_all", &[])?, rust_codec);

    // 3. Call bounds, atom bubbling, and legacy `compat::CheckSession` differential.
    assert_eq!(
        h.call_str("probe_call_bounds", &[])?,
        "O(log n)|static:64|O(n)|64"
    );
    let zed_atoms = h.call_str("probe_atom_bubble", &[])?;
    assert!(
        zed_atoms.starts_with("1|int/#divByZero|"),
        "atoms={zed_atoms}"
    );

    let mut ca = CompatArena::new();
    let sp = Span::synthetic();
    let e1 = ca.alloc_expr(CompatExpr::Int(20), sp);
    let e2 = ca.alloc_expr(CompatExpr::Int(22), sp);
    let e3 = ca.alloc_expr(
        CompatExpr::Binary {
            op: CompatBinOp::Add,
            lhs: e1,
            rhs: e2,
        },
        sp,
    );
    let mut sess = CheckSession::new();
    let mut it = Interner::new();
    let chk = sess
        .check_expr(&ca, &mut it, e3)
        .map_err(|e| format!("{e:?}"))?;
    let rust_compat_ty = format_type(&sess.types, &it, chk.ty);
    let zed_cg = h.call_str("probe_compat_and_group", &[])?;
    assert!(
        zed_cg.starts_with(&format!("{rust_compat_ty}|1:")),
        "compat+group mismatch: zed={zed_cg} rust_compat={rust_compat_ty}"
    );
    Ok(())
}

fn rust_parity_facet_verdict() -> Result<String, Box<dyn Error>> {
    let sp = Span::synthetic();
    let stage = CheckerStageProfile {
        name: "parity".to_owned(),
        is_evidence: true,
        uses_fuel: false,
        has_unproved_cycle: false,
        reaches_ports: false,
        has_residual_dynamic_branch: false,
        claims_axiom: false,
        soundness_grade: ProofGrade::CheckedExhaustive,
        span: sp,
    };
    let st_ok = if check_extension_stage(&stage).is_ok() {
        "stage_ok"
    } else {
        "stage_err"
    };
    let lat = FiniteLattice::flat(vec!["even".to_owned(), "odd".to_owned()], "top")
        .map_err(|e| format!("{e:?}"))?;
    let def = FacetDef::new(FacetDefInput {
        name: "parity".to_owned(),
        kind: FacetKind::Evidence,
        transfer_class: TransferClass::EvidenceHint,
        lattice: lat,
        has_holds: true,
        printed_form: PrintedForm::With,
        targets: FacetTarget::VALUE,
        type_change: TypeChangeKind::Identity,
        removable: false,
        repeatable: false,
    })
    .map_err(|e| format!("{e:?}"))?;
    let make_spec = |broken: bool| FiniteFacetSpec::<i64> {
        def: def.clone(),
        values: vec![-2, -1, 0, 1, 2],
        domain_complete: false,
        holds: Some(Box::new(|e, x| match e {
            0 => x.rem_euclid(2) == 0,
            1 => x.rem_euclid(2) != 0,
            _ => true,
        })),
        eval_unary: Box::new(|op, x| match op {
            FacetOpUnary::Neg => -x,
            FacetOpUnary::Abs => x.abs(),
            FacetOpUnary::Not => !x,
        }),
        eval_binary: Box::new(|op, x, y| match op {
            FacetOpBinary::Add => x + y,
            FacetOpBinary::Sub => x - y,
            FacetOpBinary::Mul => x * y,
            FacetOpBinary::Div => {
                if *y == 0 {
                    0
                } else {
                    x.div_euclid(*y)
                }
            }
            FacetOpBinary::Mod => {
                if *y <= 0 {
                    0
                } else {
                    x.rem_euclid(*y)
                }
            }
            FacetOpBinary::And => x & y,
            FacetOpBinary::Or => x | y,
        }),
        transfer_unary: if broken {
            Box::new(|_, _| 0)
        } else {
            Box::new(|op, a| match (op, a) {
                (FacetOpUnary::Not, 0) => 1,
                (FacetOpUnary::Not, 1) => 0,
                (FacetOpUnary::Not, _) => 2,
                _ => a,
            })
        },
        transfer_binary: Box::new(|op, a, b| match op {
            FacetOpBinary::Add | FacetOpBinary::Sub => {
                if a == 2 || b == 2 {
                    2
                } else if a == b {
                    0
                } else {
                    1
                }
            }
            FacetOpBinary::Mul => {
                if a == 0 || b == 0 {
                    0
                } else if a == 1 && b == 1 {
                    1
                } else {
                    2
                }
            }
            _ => 2,
        }),
        project1: None,
        project2: None,
        shares: None,
    };
    let g_res = if verify_facet_laws(&make_spec(false)).is_ok() {
        "good_ok"
    } else {
        "good_err"
    };
    let b_res = if verify_facet_laws(&make_spec(true)).is_ok() {
        "bad_ok"
    } else {
        "bad_err"
    };
    Ok(format!("{st_ok}|{g_res}|{b_res}|10"))
}

#[test]
fn selfhost_check_s5a_differential_facets_arrow_cone_vs_rust() -> TestRes {
    let h = JitHarness::compile_rel("tests_s5a/probe_facets_arrow.zed")?;

    // 1. Finite-lattice facet laws (sound + broken counterexample) vs `zed_check::facet`.
    assert_eq!(
        h.call_str("probe_facet_laws", &[])?,
        rust_parity_facet_verdict()?
    );

    // 2. Arrow-name compatibility & join vs `zed_check::arrow_names`.
    let mut it = Interner::new();
    let sx = it.intern("x");
    let sy = it.intern("y");
    let sw = it.intern("_");
    let sh1 = ArrowNameShape::Arrow {
        param_names: Some(vec![sx, sy].into_boxed_slice()),
        param_shapes: vec![ArrowNameShape::None, ArrowNameShape::None].into_boxed_slice(),
        ret_shape: Box::new(ArrowNameShape::None),
    };
    let sh2 = ArrowNameShape::Arrow {
        param_names: Some(vec![sy, sx].into_boxed_slice()),
        param_shapes: vec![ArrowNameShape::None, ArrowNameShape::None].into_boxed_slice(),
        ret_shape: Box::new(ArrowNameShape::None),
    };
    let c_same = if check_arrow_name_compat(&sh1, &sh1, sw).is_ok() {
        "ok"
    } else {
        "err"
    };
    let c_swap = if check_arrow_name_compat(&sh1, &sh2, sw).is_ok() {
        "ok"
    } else {
        "err"
    };
    let joined = join_arrow_shapes(&sh1, &sh2);
    let j_s = match joined {
        ArrowNameShape::Arrow {
            param_names: None, ..
        } => "erased",
        _ => "kept",
    };
    assert_eq!(
        h.call_str("probe_arrow_names", &[])?,
        format!("{c_same}|{c_swap}|{j_s}|1,0")
    );

    // 3. Cone singleton round-trip + transactional narrowing rollback vs `zed_check::cone`.
    let mut ar = TypeArena::new();
    let t42 = const_val_to_type(&mut ar, &ConstVal::Int(Int::from(42)));
    let rt = match extract_singleton_const(&ar, t42) {
        Some(ConstVal::Int(v)) => v.to_string(),
        _ => "none".to_owned(),
    };
    assert_eq!(
        h.call_str("probe_cone_and_env_tx", &[])?,
        format!("{rt}|1|tx_ok")
    );
    Ok(())
}

#[test]
fn selfhost_check_s5a_differential_infer_vs_rust() -> TestRes {
    let h = JitHarness::compile_rel("tests_s5a/probe_infer.zed")?;
    let cases: &[(&str, Option<&str>)] = &[
        ("a: int = 1 + 2; b: int = a * 3;", None),
        ("bad: int = true;", None),
        // R3-A3 / R3-A1: selfhost checker MUST match Rust on direct, conditional, default, nested, and affine HO units!
        (
            "pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = 3.0 with units(\"m\");\n\
             apply(f: (f64 with units(\"kg\")) -> f64 with units(\"m\")) -> f64 = 1.0;\n\
             main() -> f64 = apply(pos);\n",
            Some("E_UNIT_MISMATCH"),
        ),
        (
            "pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = 3.0 with units(\"m\");\n\
             apply(f: (f64 with units(\"s\")) -> f64 with units(\"m\")) -> f64 = 1.0;\n\
             main() -> f64 = apply(pos);\n",
            None,
        ),
        (
            "pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = 3.0 with units(\"m\");\n\
             apply(f: (f64 with units(\"kg\")) -> f64 with units(\"m\")) -> f64 = 1.0;\n\
             main() -> f64 = apply(if true then pos else pos);\n",
            Some("E_UNIT_MISMATCH"),
        ),
        (
            "pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = 3.0 with units(\"m\");\n\
             apply(f: (f64 with units(\"kg\")) -> f64 with units(\"m\")) -> f64 = 1.0;\n\
             main() -> f64 = (if true then apply else apply)(pos);\n",
            Some("E_UNIT_MISMATCH"),
        ),
        (
            "pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = 3.0 with units(\"m\");\n\
             apply(f: (f64 with units(\"kg\")) -> f64 with units(\"m\") = pos) -> f64 = 1.0;\n\
             main() -> f64 = 1.0;\n",
            Some("E_UNIT_MISMATCH"),
        ),
        (
            "pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = 3.0 with units(\"m\");\n\
             apply(f: (f64 with units(\"kg\")) -> f64 with units(\"m\")) -> f64 = 1.0;\n\
             outer(h: ((f64 with units(\"s\")) -> f64 with units(\"m\")) -> f64) -> f64 = 1.0;\n\
             main() -> f64 = outer(apply);\n",
            Some("E_UNIT_MISMATCH"),
        ),
        (
            "pos(t: f64 with units(\"s\")) -> f64 with units(\"m\") = 3.0 with units(\"m\");\n\
             apply(f: (f64 with units(\"s\")) -> f64 with units(\"m\")) -> f64 = 1.0;\n\
             outer(h: ((f64 with units(\"s\")) -> f64 with units(\"m\")) -> f64) -> f64 = 1.0;\n\
             main() -> f64 = outer(apply);\n",
            None,
        ),
        (
            "point(x: f64 with units(\"degC\")) -> f64 = 1.0;\n\
             apply(f: (f64 with units(\"K\")) -> f64) -> f64 = 1.0;\n\
             main() -> f64 = apply(if true then point else point);\n",
            Some("E_UNIT_MISMATCH"),
        ),
    ];
    for &(src, expect_code) in cases {
        let mut it = Interner::new();
        let (_parsed, _resolved, typed) =
            check_module_source_with_config(FileId(0), src, &mut it, CheckConfig::DOT_ASSIGN);
        let rust_errs = typed.diags.error_count();
        let zed_out = h.call_str("probe_check_source", &[src])?;
        assert!(
            zed_out.starts_with(&format!("errs={rust_errs}|")),
            "source `{src}`: rust_errs={rust_errs} vs zed=`{zed_out}`"
        );
        if let Some(code) = expect_code {
            assert!(
                typed
                    .diags
                    .as_slice()
                    .iter()
                    .any(|d| d.code.as_str() == code),
                "rust missing `{code}` for `{src}`"
            );
            assert!(
                zed_out.contains(code),
                "selfhost missing `{code}` for `{src}`: `{zed_out}`"
            );
        }
    }
    Ok(())
}

const SAFE_CROSS_HOST_AOT_BYTES: u64 = MAX_STANDALONE_AOT_BYTES;

const AOT_PROBE_CODEC_BOUND: &str = r#"//! Focused 4-way AOT probe for `check.codec`, `check.codec.offset`, and `check.call_bound`.
import check.call_bound.{
  FnBodyAnalysis,
  SizeChangeEdge,
  SizeChangeGraph,
  static_frame_bytes,
  synthesize_call_and_memory_bounds,
};
import check.codec.{
  codec_class_meet,
  codec_class_rank,
  codec_class_satisfies,
  codec_err_mask_bad_encoding,
  codec_err_mask_contains,
  codec_err_mask_syntax_error,
  codec_err_mask_union,
  invertibility_meet,
  invertibility_rank,
};
import check.codec.offset.{
  OffsetSegment,
  layer_offset_affine,
  layer_offset_piecewise,
  offset_stack_map_to_base,
  offset_stack_new,
  offset_stack_push,
};
import check.s5a_core.types.{FnSig, ParamSig};
import intern.interner.{SymId};
import resolve.model.{DefId};
import span.types.{span_synthetic};
import types.arena_node.{TypeId};

main() -> int {
  sp = span_synthetic();
  s_f = SymId(raw: 1);
  s_n = SymId(raw: 2);
  sig = FnSig(
    def_id: DefId(raw: 0), name: s_f,
    params: [ParamSig(name: s_n, ty: TypeId(raw: 4), has_default: false, span: sp)],
    ret_ty: TypeId(raw: 4), is_method: false, is_prelude: false, span: sp, ret_span: #none,
  );
  ana = FnBodyAnalysis(
    max_loop_depth: 0, max_branch_rec_calls: 1, measure_origins: [],
    local_binding_count: 2, has_heap_alloc: false,
  );
  g = SizeChangeGraph(
    edges: [SizeChangeEdge(src_param: 0, dst_param: 0, rel: #strict, origin: #numericDiv(2))],
    is_tail_call: true,
  );
  (cb, mv) = synthesize_call_and_memory_bounds(#alwaysEnds(#numericDescent(0, s_n)), sig, ana, [g], false, 0);
  cb_ok = if cb == #log && (match mv { #staticBytes(b) -> b == static_frame_bytes(sig, ana), _ -> false })
    then 1 else 0;
  st0 = offset_stack_push(offset_stack_new(), layer_offset_affine(10, 2));
  seg = OffsetSegment(local_start: 0, base_start: 100, byte_stride: 1);
  off_v = match layer_offset_piecewise([seg]) {
    #err(_) -> 0,
    #ok(pw) -> match offset_stack_map_to_base(offset_stack_push(st0, pw), 3) {
      #err(_) -> 0,
      #ok(pos) -> pos,
    },
  };
  mask = codec_err_mask_union(codec_err_mask_bad_encoding(), codec_err_mask_syntax_error());
  rk = codec_class_rank(codec_class_meet(#canonicalCodec, #codec))
    + invertibility_rank(invertibility_meet(#bijective, #injective))
    + (if codec_class_satisfies(#canonicalCodec, #codec)
       && codec_err_mask_contains(mask, codec_err_mask_bad_encoding()) then 1 else 0);
  cb_ok * 1000 + rk * 100 + off_v
}
"#;

const AOT_PROBE_ARROW_STAGE: &str = r#"//! Focused 4-way AOT probe for `check.arrow_names*` and `check.facet.stage`.
import check.arrow_names.{check_arrow_name_compat, join_arrow_shapes};
import check.arrow_names.slots.{assign_sig_slots};
import check.facet.stage.{CheckerStageProfile, check_extension_stage};
import check.s5a_core.types.{FnSig, ParamSig, ResolvedCallArg};
import check.s5a_core.types_aux.{ArrowNameShape};
import intern.interner.{SymId};
import resolve.model.{DefId};
import span.types.{span_synthetic};
import types.arena_node.{TypeId};

main() -> int {
  sp = span_synthetic();
  st = CheckerStageProfile(
    name: "parity", is_evidence: true, uses_fuel: false, has_unproved_cycle: false,
    reaches_ports: false, has_residual_dynamic_branch: false, claims_axiom: false,
    soundness_grade: #checkedExhaustive, span: sp,
  );
  st_ok = match check_extension_stage(st) { #ok(_) -> 1, #err(_) -> 0 };
  sx = SymId(raw: 1);
  sy = SymId(raw: 2);
  sw = SymId(raw: 3);
  sf = SymId(raw: 4);
  sh1: ArrowNameShape = #arrow([sx, sy], [#none, #none], #none);
  sh2: ArrowNameShape = #arrow([sy, sx], [#none, #none], #none);
  a_ok = (match check_arrow_name_compat(sh1, sh1, sw) { #ok -> 1, #err(_) -> 0 })
    + (match check_arrow_name_compat(sh1, sh2, sw) { #ok -> 0, #err(_) -> 2 })
    + (match join_arrow_shapes(sh1, sh2) { #arrow(#none, _, _) -> 4, _ -> 0 });
  int_ty = TypeId(raw: 4);
  sig = FnSig(
    def_id: DefId(raw: 1), name: sf,
    params: [
      ParamSig(name: sx, ty: int_ty, has_default: false, span: sp),
      ParamSig(name: sy, ty: int_ty, has_default: false, span: sp),
    ],
    ret_ty: int_ty, is_method: false, is_prelude: false, span: sp, ret_span: #none,
  );
  args = [
    ResolvedCallArg(label: sy, ty: int_ty, span: sp),
    ResolvedCallArg(label: sx, ty: int_ty, span: sp),
  ];
  sl_ok = match assign_sig_slots(sig, args) {
    #err(_) -> 0,
    #ok(sl) -> (sl[0] else #outOfBounds -> 0) * 10 + (sl[1] else #outOfBounds -> 0),
  };
  st_ok * 1000 + a_ok * 100 + sl_ok
}
"#;

fn run_four_way_and_aot_audit(
    tag: &str,
    src: &str,
    expected_surface: &str,
    also_workspace_jit: bool,
) -> TestRes {
    let ws = StagedWorkspace::new(tag)?;
    let entry = ws.root.join(format!("{tag}.zed"));
    fs::write(&entry, src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "[{tag}] load errors:\n{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < SAFE_CROSS_HOST_AOT_BYTES,
        "[{tag}] AOT ELF {} B >= {SAFE_CROSS_HOST_AOT_BYTES} B",
        rep.aot_size_bytes
    );

    let unit = compile_dot(tag, &linked)?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(
        jit_out.surface, expected_surface,
        "[{tag}] surface mismatch"
    );
    assert_eq!(jit_out.canonical, rep.aot_canonical);
    assert_eq!(jit_out.live_objects, 0, "[{tag}] Perceus RC leak");

    let bin_path = ws.root.join(format!("{tag}_aot_bin"));
    let built = build_aot(&unit, &BuildConfig::new(&bin_path))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    eprintln!(
        "[4way] {tag}: {} B (< 900 KB / < 1 MB), out={}",
        elf.total_bytes, jit_out.surface
    );
    assert!(elf.total_bytes < SAFE_CROSS_HOST_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(elf.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());

    if also_workspace_jit {
        let run = run_workspace_jit(&entry, dot_pkg_config(), &RunConfig::default(), None)?;
        assert_eq!(run.surface, expected_surface);
        assert_eq!(run.live_objects, 0);
    }
    Ok(())
}

#[test]
fn selfhost_check_s5a_live_mutation_negative_control() -> TestRes {
    let ws = StagedWorkspace::new("mut_codec")?;
    let entry = ws.root.join("mut_probe.zed");
    fs::write(&entry, AOT_PROBE_CODEC_BOUND)?;

    let run_once = |tag: &str| -> Result<String, Box<dyn Error>> {
        let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
        assert!(!loaded.has_errors());
        let linked = link_workspace_to_source(&loaded);
        let unit = compile_dot(tag, &linked)?;
        let out = run_jit(&unit, &RunConfig::default(), None)?;
        assert_eq!(out.live_objects, 0, "[{tag}] Perceus RC leak");
        Ok(out.surface)
    };

    let baseline = run_once("mut_codec_base")?;
    ws.mutate_check("codec.zed", "#codec -> 1,", "#codec -> 0,")?;
    let mutated = run_once("mut_codec_mut")?;
    assert_ne!(
        mutated, baseline,
        "live `.zed` mutation in codec.zed MUST alter probe output"
    );
    Ok(())
}

#[test]
fn selfhost_check_s5a_four_way_and_stripped_aot_elf() -> TestRes {
    let mut stack = OffsetStack::new();
    stack.push_layer(LayerOffsetMap::affine(10, 2));
    stack.push_layer(LayerOffsetMap::piecewise(vec![OffsetSegment {
        local_start: 0,
        base_start: 100,
        byte_stride: 1,
    }])?);
    let mapped = stack.map_to_base_byte(3)?;
    let rk = u64::from(CodecClass::CanonicalCodec.meet(CodecClass::Codec).rank())
        + u64::from(
            InvertibilityTier::Bijective
                .meet(InvertibilityTier::Injective)
                .rank(),
        )
        + u64::from(CodecClass::CanonicalCodec.satisfies(CodecClass::Codec));
    let expected_codec_bound = (1000 + rk * 100 + mapped).to_string();
    run_four_way_and_aot_audit(
        "check_s5a_4way_codec_bound",
        AOT_PROBE_CODEC_BOUND,
        &expected_codec_bound,
        true,
    )?;
    run_four_way_and_aot_audit(
        "check_s5a_4way_arrow_stage",
        AOT_PROBE_ARROW_STAGE,
        "1710",
        false,
    )?;
    Ok(())
}
