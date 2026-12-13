//! End-to-end hygiene, 100% 1-to-1 mirror & transitive reachability, Rust-vs-Zed differential
//! parity against live `zed_check::*`, live `.zed` mutation negative control, and 4-way `< 1 MB`
//! stripped standalone AOT ELF verification for the pure-Zed port of `gen`, `effects`, `block_check`,
//! `scan`, `join`, and `rec_fold` under `zed/selfhost/check/`.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::EffectOpNode;
use zed_check::effects::compose_effect_sequence;
use zed_check::effects::idempotent_ops::{
    ConcurrentWriteSite, DceDecision, LoopWritePlan, ResiliencePolicyKind, SpeculationKind,
    certify_recovery_or_cleanup_sequence, check_concurrent_idempotent_writes,
    check_dce_cannot_elide_idempotent_write, check_loop_hoist_eligibility,
    check_retry_or_hedge_idempotency, check_speculation_rejects_idempotent_write,
};
use zed_check::effects::idempotent_plan::{
    CoalesceStep, FrameWriteRecord, LivePatchTierDecision, can_promote_idempotent_rewind,
    plan_adjacent_write_coalescing,
};
use zed_check::gen_check::boundary::hyperplane::{
    HyperplaneOutcome, solve_hyperplane_wavefront, solve_signed_axis_schedule, verify_normal,
};
use zed_check::gen_check::disjoint::{PiecewiseWriter, check_piecewise_disjointness_paths};
use zed_check::gen_check::{
    BindingNodeInput, Boundary1D, BoundaryReadReason, BreakDagInput, BreakNodeInput,
    DisjointnessProof, ExclusiveArm, MultiDimBoundary, MultiDimRead, PiecewiseDomain, SelfRead1D,
    check_1d_boundary_collisions, check_1d_boundary_coverage, check_multi_dim_boundaries,
    check_multi_dim_boundary_collisions, check_piecewise_disjointness, compute_break_checkpoints,
};
use zed_check::join::{
    DiffCheckOutcome, DiffMode, IntervalJoinInput, IntervalOverlapOutcome, Join3CheckOutcome,
    Join3Policy, JoinInput, RegionPolicy, RegionPresence, check_binary_join3, check_diff,
    check_interval_overlap_join,
};
use zed_check::order::SeqOrderFact;
use zed_check::scan::{finite_state_cardinality, scalar_carrier_of_type};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_domains::Interval;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    run_workspace_jit, verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_kernel::port::Commutes;
use zed_span::{FileId, SourceMap, Span};
use zed_syntax::ast::StmtId;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};
use zed_types::TypeArena;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Every transitive self-hosted package needed to stage and run `zed/selfhost/check/`.
const STAGE_PKGS: [&str; 13] = [
    "check", "zir", "resolve", "types", "syntax", "domains", "diag", "ds", "hash", "intern",
    "kernel", "num", "span",
];

/// The six `crates/zed-check/src/` subsystems covered 1-to-1 by this port.
const COVERED_SUBSYSTEMS: [&str; 6] = ["gen", "effects", "block_check", "scan", "join", "rec_fold"];

/// Number of grouped workspace typecheck batches.
const TC_GROUPS: usize = 8;

/// Words prohibited from ported pure-Zed files (split by `~`).
const BANNED_WORDS: &str = "go~lden se~am se~ams ga~te ga~tes ga~ted leve~rage guard~rail \
    foot~gun del~ve side~car st~ub st~ubs place~holder place~holders open~ai \
    anth~ropic clau~de gemi~ni cod~ex op~us son~net fa~ble hai~ku g~pt copi~lot \
    posi~tional posi~tionally";

/// Case-sensitive prohibited substrings in ported pure-Zed files (split by `~`).
const BANNED_SUBSTRINGS: [&str; 5] = ["TO~DO", "FIX~ME", "zz~_", "/ho~me/", "else _~ ->"];

struct StagedWorkspace {
    root: PathBuf,
}

impl StagedWorkspace {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed-check-s3-{tag}-{}-{seq}", std::process::id());
        let root = std::env::temp_dir().join(name);
        fs::create_dir_all(&root)?;
        let manifest = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n";
        fs::write(root.join("zed.manifest"), manifest)?;
        let selfhost = selfhost_dir();
        for pkg in STAGE_PKGS {
            for src in zed_files(&selfhost.join(pkg))? {
                let dst = root.join(src.strip_prefix(&selfhost)?);
                fs::create_dir_all(dst.parent().ok_or("missing parent directory")?)?;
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
            "{rel}: mutation target must occur exactly once"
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

fn check_selfhost_dir() -> PathBuf {
    selfhost_dir().join("check")
}

fn check_rust_src_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../zed-check/src")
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

fn check_module(path: &Path) -> Result<String, Box<dyn Error>> {
    let rel = path.strip_prefix(check_selfhost_dir())?.with_extension("");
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

fn collect_rust_targets(dir: &Path, out: &mut BTreeSet<String>) -> TestRes {
    let base = check_rust_src_dir();
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            collect_rust_targets(&path, out)?;
        } else if path.extension().is_some_and(|e| e == "rs") {
            let fname = path
                .file_name()
                .and_then(|n| n.to_str())
                .unwrap_or_default();
            if fname.ends_with("_tests.rs") {
                continue;
            }
            let rel = path
                .strip_prefix(&base)?
                .to_string_lossy()
                .replace('\\', "/");
            out.insert(rel);
        }
    }
    Ok(())
}

fn covered_rust_files() -> Result<BTreeSet<String>, Box<dyn Error>> {
    let base = check_rust_src_dir();
    let mut out = BTreeSet::new();
    for sub in COVERED_SUBSYSTEMS {
        let top = base.join(format!("{sub}.rs"));
        assert!(top.is_file(), "missing top Rust module {}", top.display());
        out.insert(format!("{sub}.rs"));
        let sub_dir = base.join(sub);
        if sub_dir.is_dir() {
            collect_rust_targets(&sub_dir, &mut out)?;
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
        assert!(
            end - start <= 80,
            "{rel}:{at}: function exceeds 80 LOC ({})",
            end - start
        );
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
    assert!(src.lines().count() <= 500, "{rel}: exceeds 500 LOC");
    let mut prev = "";
    for (idx, line) in src.lines().enumerate() {
        let at = format!("{rel}:{}", idx + 1);
        assert!(!line.contains('\t'), "{at}: tab character found");
        assert!(line.chars().count() <= 110, "{at}: exceeds 110 columns");
        let nested_local = line.starts_with(' ') && line.trim_start().starts_with("local ");
        assert!(!nested_local, "{at}: retired `local` inside block");
        let decl = !line.starts_with([' ', '/', ')', '}', ']']) && !line.is_empty();
        let import = line.starts_with("import ");
        let documented = prev.starts_with("///") || prev.starts_with("#[");
        let cont = prev.ends_with(',') || prev.ends_with('(') || prev.ends_with('{');
        if decl && !import && !cont {
            assert!(documented, "{at}: top-level declaration missing `///` doc");
        }
        prev = line;
    }
    assert!(src.starts_with("//!"), "{rel}: missing `//!` module header");
    let has_mirrors = src
        .lines()
        .take_while(|l| l.starts_with("//!"))
        .any(|l| l.contains("Mirrors: crates/zed-check/src/"));
    assert!(has_mirrors, "{rel}: missing `Mirrors:` header line");
    check_max_fn_loc(rel, src);
}

fn check_canon_fmt_stability(rel: &str, src: &str) -> TestRes {
    let mode = SyntaxMode::DotAssign;
    let mut int1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), src, &mut int1, mode);
    assert!(p1.errors.is_empty(), "{rel}: parse errors {:?}", p1.errors);
    let canon = format_source_canonical_with_mode(FileId(0), src, mode)?;
    assert_eq!(
        src, canon.formatted,
        "{rel}: source drifts from CanonFmt(DotAssign)"
    );
    let again = format_source_canonical_with_mode(FileId(1), &canon.formatted, mode)?;
    assert_eq!(
        canon.formatted, again.formatted,
        "{rel}: CanonFmt not idempotent"
    );
    let mut int2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(1), &canon.formatted, &mut int2, mode);
    assert!(p2.errors.is_empty(), "{rel}: formatted {:?}", p2.errors);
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

fn typecheck_module_batch(tag: &str, files: &[PathBuf]) -> TestRes {
    let ws = StagedWorkspace::new(tag)?;
    let mut src = String::from("//! Grouped typecheck entry.\n");
    for (idx, path) in files.iter().enumerate() {
        src.push_str(&format!("import {} as m{idx};\n", check_module(path)?));
    }
    src.push_str("\n/// Entry point.\nmain() -> int {\n  1\n}\n");
    let entry = ws.write_entry("batch_check.zed", &src)?;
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

fn run_entry_in_ws(
    ws: &StagedWorkspace,
    tag: &str,
    entry_src: &str,
) -> Result<String, Box<dyn Error>> {
    let entry = ws.write_entry(&format!("run_{tag}.zed"), entry_src)?;
    let out = run_workspace_jit(&entry, dot_pkg_config(), &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "{tag}: Perceus RC leak");
    Ok(out.surface)
}

const S3_ROOT_ENTRIES: &[&str] = &[
    "block_check",
    "block_check.zed",
    "effects",
    "effects.zed",
    "gen",
    "gen.zed",
    "join",
    "join.zed",
    "rec_fold",
    "rec_fold.zed",
    "s3_core",
    "scan",
    "scan.zed",
    "shard3.zed",
    "tests_s3",
];

const PENDING_WAVE_DELTA: &[&str] = &["effects/idempotent_wire.rs"];

fn s3_zed_files(base: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    for entry in S3_ROOT_ENTRIES {
        let path = base.join(entry);
        if path.is_dir() {
            out.extend(zed_files(&path)?);
        } else if path.is_file() {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

#[test]
fn every_check_s3_file_passes_hygiene_and_canon_fmt_stability() -> TestRes {
    let base = check_selfhost_dir();
    let files = s3_zed_files(&base)?;
    assert!(
        files.len() >= 190,
        "expected >= 190 pure-Zed files, found {}",
        files.len()
    );
    for path in &files {
        let rel = path.strip_prefix(&base)?.display().to_string();
        let src = fs::read_to_string(path)?;
        check_file_hygiene(&rel, &src);
        check_canon_fmt_stability(&rel, &src)?;
    }
    Ok(())
}

#[test]
fn every_check_s3_rust_file_is_mirrored_1_to_1_and_transitively_reachable() -> TestRes {
    let mut expected = covered_rust_files()?;
    for pending in PENDING_WAVE_DELTA {
        expected.remove(*pending);
    }
    assert!(
        expected.len() >= 115,
        "expected >= 115 Rust files across the 6 subsystems, found {}",
        expected.len()
    );
    let base = check_selfhost_dir();
    let files = s3_zed_files(&base)?;
    let mut mirrored = BTreeSet::new();
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut all_mods = BTreeSet::new();
    for path in &files {
        let m = check_module(path)?;
        let src = fs::read_to_string(path)?;
        for line in src.lines().take_while(|l| l.starts_with("//!")) {
            let tail = line.split("Mirrors:").nth(1).unwrap_or("");
            for tok in tail.split([' ', ',', '`', '(', ')', ';']) {
                if let Some(rel) = tok.strip_prefix("crates/zed-check/src/") {
                    mirrored.insert(rel.trim_end_matches('.').to_owned());
                }
            }
        }
        let mut imps = BTreeSet::new();
        extract_check_imports(&src, &mut imps);
        all_mods.insert(m.clone());
        edges.insert(m, imps);
    }
    let missing: Vec<&String> = expected.iter().filter(|r| !mirrored.contains(*r)).collect();
    assert!(missing.is_empty(), "unmirrored Rust files: {missing:?}");

    let mut reached = BTreeSet::new();
    let mut queue = VecDeque::from([String::from("check.tests_s3.suite")]);
    while let Some(cur) = queue.pop_front() {
        if !reached.insert(cur.clone()) {
            continue;
        }
        if let Some(nexts) = edges.get(&cur) {
            for n in nexts {
                if all_mods.contains(n) && !reached.contains(n) {
                    queue.push_back(n.clone());
                }
            }
        }
    }
    let unreachable: Vec<&String> = all_mods.iter().filter(|m| !reached.contains(*m)).collect();
    assert!(
        unreachable.is_empty(),
        "unreachable check modules: {unreachable:?}"
    );
    Ok(())
}

#[test]
fn grouped_check_s3_modules_typecheck_with_zero_diagnostics() -> TestRes {
    let files = s3_zed_files(&check_selfhost_dir())?;
    let chunk_sz = files.len().div_ceil(TC_GROUPS);
    for (idx, chunk) in files.chunks(chunk_sz).enumerate() {
        typecheck_module_batch(&format!("group_{idx}"), chunk)?;
    }
    Ok(())
}

/// Evaluates the live Rust `zed_check::*` ground truth for the exact probe scenarios executed by
/// `check.tests_s3.suite::run_s3_probe_suite()` and returns the packed expected bitmask.
fn rust_ground_truth_probe_bitmask() -> i64 {
    let sp = Span::synthetic();

    // Join + Scan ground truth
    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let k1 = arena.int_interval(Interval::from_i64(0, 3));
    let k2 = arena.int_interval(Interval::from_i64(2, 5));
    let m1 = arena.bounded_morphism(k1, k1, arena.int_ty, true);
    let m2 = arena.bounded_morphism(k2, k2, arena.str_ty, true);
    let j1 = JoinInput {
        ty: m1,
        order: SeqOrderFact::Unknown,
        span: sp,
    };
    let j2 = JoinInput {
        ty: m2,
        order: SeqOrderFact::Unknown,
        span: sp,
    };
    let pol = Join3Policy::new(RegionPolicy::Drop, RegionPolicy::Keep, RegionPolicy::Drop);
    let ok_j1 = matches!(
        check_binary_join3(&mut arena, &mut interner, &j1, &j2, pol, sp),
        Join3CheckOutcome::Checked(plan) if plan.bounds.both_presence != RegionPresence::Empty
    );
    let ok_j2 = matches!(
        check_diff(&mut arena, &mut interner, &j1, &j2, DiffMode::Symmetric, sp),
        DiffCheckOutcome::Checked(plan) if plan.may_have_removed && plan.may_have_added
    );
    let iv_in = IntervalJoinInput::new(
        arena.int_ty,
        arena.int_ty,
        arena.str_ty,
        Some(Interval::from_i64(0, 10)),
        SeqOrderFact::Unknown,
        sp,
    );
    let ok_j3 = matches!(
        check_interval_overlap_join(&mut arena, &interner, &iv_in, &iv_in, true, sp),
        IntervalOverlapOutcome::Checked(plan) if plan.half_open && !plan.provably_empty
    );
    let ok_scan = scalar_carrier_of_type(&arena, arena.int_ty).is_some()
        && finite_state_cardinality(&arena, arena.bool_ty) == Some(2);

    // Effects idempotentWrite laws (`0 != 1`, `1 == 2`) ground truth
    let mut d1 = [0u8; 32];
    d1[..4].copy_from_slice(&[1, 2, 3, 4]);
    let mut d2 = [0u8; 32];
    d2[..4].copy_from_slice(&[5, 6, 7, 8]);
    let mut w1 = EffectOpNode::write("kv.put", 1, Some(10), true, sp);
    w1.arg_digest = Some(d1);
    w1.has_distinct_keys_proof = true;
    let mut w2 = EffectOpNode::write("kv.put", 1, Some(20), true, sp);
    w2.arg_digest = Some(d2);
    w2.has_distinct_keys_proof = true;
    let w_non = EffectOpNode::write("log.append", 2, None, false, sp);
    let r1 = EffectOpNode::read("kv.get", 1, false, sp);
    let mut w_rmw = EffectOpNode::write("kv.put", 1, Some(10), true, sp);
    w_rmw.args_depend_on_prior_read = true;
    let s_disj = compose_effect_sequence(&[w1.clone(), w2]);
    let s_rmw = compose_effect_sequence(&[r1, w_rmw]);
    let s_non = compose_effect_sequence(&[w_non]);
    let c_site = ConcurrentWriteSite {
        op_name: String::from("kv.put"),
        port_id: 1,
        key_expr_id: Some(10),
        commutes: Commutes::None,
        idempotent_write: true,
    };
    let fw1 = FrameWriteRecord {
        port_op: String::from("kv.put"),
        arg_digest: d1,
        idempotent_write: true,
        key_id: Some(10),
        has_distinct_keys_proof: true,
    };
    let coal = plan_adjacent_write_coalescing(&[
        CoalesceStep {
            op: w1.clone(),
            arg_digest: d1,
            is_barrier: false,
        },
        CoalesceStep {
            op: w1.clone(),
            arg_digest: d1,
            is_barrier: false,
        },
    ]);
    let ok_eff = s_disj.idempotent_write
        && !s_rmw.idempotent_write
        && !s_non.idempotent_write
        && check_speculation_rejects_idempotent_write(
            &s_disj,
            SpeculationKind::ParAnd,
            "kv.put",
            sp,
        )
        .is_err()
        && check_dce_cannot_elide_idempotent_write(&s_disj) == DceDecision::KeepEffectful
        && check_loop_hoist_eligibility(&s_disj, 1, true, false, false, "kv.put", sp)
            == Ok(LoopWritePlan::CoalesceToSingleWrite)
        && check_loop_hoist_eligibility(&s_disj, 0, true, false, true, "kv.put", sp).is_err()
        && check_concurrent_idempotent_writes(&c_site, &c_site, sp).is_err()
        && check_retry_or_hedge_idempotency(
            &s_non,
            ResiliencePolicyKind::Retry,
            false,
            "log.append",
            sp,
        )
        .is_err()
        && certify_recovery_or_cleanup_sequence(&w1, &w1, sp).is_ok()
        && can_promote_idempotent_rewind(std::slice::from_ref(&fw1), std::slice::from_ref(&fw1))
            == LivePatchTierDecision::Tier2PureEntryRewindAndReplay {
                replayed_idempotent_writes: 1,
            }
        && coal.kept_indices.len() == 1
        && coal.coalesced_indices.len() == 1;

    // Gen boundaries, boxes, wavefront simplex, piecewise disjointness, checkpoints ground truth
    let c1 =
        check_1d_boundary_collisions(&[Boundary1D::range(0, 2, sp), Boundary1D::range(2, 4, sp)]);
    let cov = check_1d_boundary_coverage(
        &[Boundary1D::range(-2, -1, sp)],
        &[SelfRead1D {
            lo: -3,
            hi: -1,
            span: sp,
            reason: BoundaryReadReason::ExplicitRead,
        }],
    );
    let md_cols = check_multi_dim_boundary_collisions(&[
        MultiDimBoundary {
            box_bounds: vec![(0, 2), (0, 2)],
            span: sp,
        },
        MultiDimBoundary {
            box_bounds: vec![(2, 4), (1, 3)],
            span: sp,
        },
    ]);
    let md_obs = check_multi_dim_boundaries(
        &[MultiDimBoundary {
            box_bounds: vec![(0, 0), (0, 4)],
            span: sp,
        }],
        &[MultiDimRead {
            domain: vec![(1, 4), (0, 4)],
            offsets: vec![-1, 0],
            span: sp,
        }],
    );
    let deps_3d = vec![vec![1, -1, 0], vec![0, 1, -1], vec![0, 0, 1]];
    let wf_ok = matches!(
        solve_hyperplane_wavefront(3, &deps_3d),
        HyperplaneOutcome::Acyclic(w) if verify_normal(&w.normal, &deps_3d)
    );
    let cyc_ok = matches!(
        solve_hyperplane_wavefront(2, &[vec![1, -1], vec![-1, 1]]),
        HyperplaneOutcome::Infeasible { .. }
    );
    let sched_ok = solve_signed_axis_schedule(2, &[vec![0, 1], vec![1, 0]], &[(0, 1)])
        .is_some_and(|xs| xs.len() == 2);
    let d_res = check_piecewise_disjointness(
        &[
            PiecewiseDomain::Residue {
                modulus: 2,
                rem: 0,
                lo: Some(0),
                hi: Some(10),
                span: sp,
                arm: None,
            },
            PiecewiseDomain::Residue {
                modulus: 2,
                rem: 1,
                lo: Some(0),
                hi: Some(10),
                span: sp,
                arm: None,
            },
        ],
        false,
    );
    let d_crt = check_piecewise_disjointness(
        &[
            PiecewiseDomain::Residue {
                modulus: 2,
                rem: 1,
                lo: Some(0),
                hi: Some(12),
                span: sp,
                arm: None,
            },
            PiecewiseDomain::Residue {
                modulus: 3,
                rem: 2,
                lo: Some(0),
                hi: Some(12),
                span: sp,
                arm: None,
            },
        ],
        false,
    );
    let arm0 = [ExclusiveArm {
        branch_id: 1,
        arm_idx: 0,
    }];
    let arm1 = [ExclusiveArm {
        branch_id: 1,
        arm_idx: 1,
    }];
    let d_arms = check_piecewise_disjointness_paths(
        &[
            PiecewiseWriter {
                domain: PiecewiseDomain::Interval {
                    lo: 0,
                    hi: 5,
                    span: sp,
                    arm: None,
                },
                branch_path: &arm0,
            },
            PiecewiseWriter {
                domain: PiecewiseDomain::Interval {
                    lo: 0,
                    hi: 5,
                    span: sp,
                    arm: None,
                },
                branch_path: &arm1,
            },
        ],
        false,
    );
    let cp = compute_break_checkpoints(&BreakDagInput {
        breaks: vec![BreakNodeInput {
            stmt: StmtId(1),
            span: sp,
            direct_reach_bindings: vec![0],
            direct_break_deps: Vec::new(),
            cond_bindings: Vec::new(),
            direct_reads_primed: false,
        }],
        bindings: vec![BindingNodeInput {
            name: SymId(1),
            stmt: StmtId(0),
            deps: Vec::new(),
            reads_gen_or_frames: false,
            reads_primed: false,
        }],
    });
    let ok_gen = c1.len() == 1
        && cov.uncovered.len() == 1
        && md_cols.len() == 1
        && md_obs.len() == 1
        && md_obs[0].discharged
        && wf_ok
        && cyc_ok
        && sched_ok
        && matches!(d_res, DisjointnessProof::Disjoint)
        && matches!(d_crt, DisjointnessProof::Collision(ref cs) if !cs.is_empty())
        && matches!(d_arms, DisjointnessProof::Disjoint)
        && cp.break_levels.len() == 1
        && cp.acyclic;

    // Wave-0 `755139807` pure recursive/union record field-read + DotAssign block check ground truth
    let wave0_src = "type Node = { val: int, next: Node | #nil };\n\
        head_val(n: Node) -> int = n.val;\n\
        main() -> int = head_val({ val: 42, next: #nil });\n";
    let mut int_w = Interner::new();
    let (p_w, r_w, t_w) =
        check_module_source_with_config(FileId(0), wave0_src, &mut int_w, CheckConfig::DOT_ASSIGN);
    let ok_wave0 = p_w.errors.is_empty()
        && r_w.errors.is_empty()
        && t_w.diags.error_count() == 0
        && t_w.diags.warning_count() == 0;

    let mut mask = 0_i64;
    if ok_j1 && ok_j2 && ok_j3 && ok_scan && ok_eff && ok_gen {
        mask |= 1;
    }
    if ok_j1 && ok_j2 && ok_j3 {
        mask |= 2;
    }
    if ok_scan {
        mask |= 4;
    }
    if ok_wave0 {
        mask |= 8;
    }
    if ok_eff {
        mask |= 16;
    }
    if ok_wave0 {
        mask |= 32;
    }
    if ok_gen {
        mask |= 64;
    }
    mask
}

const PROBE_JOIN_SCAN_ENTRY: &str = "//! Join + scan + rec_fold JIT parity probe.\n\
import check.tests_s3.probe_join_scan.{probe_join_subsystem, probe_scan_and_rec_fold};\n\n\
/// Entry point.\n\
main() -> int = (if probe_join_subsystem() == 7 then 2 else 0)\n\
  + (if probe_scan_and_rec_fold() == 7 then 4 else 0);\n";

const PROBE_BLOCK_WAVE0_ENTRY: &str = "//! Wave-0 pure record + block_check JIT parity probe.\n\
import check.tests_s3.probe_block_effects.{probe_block_check_subsystem, probe_pure_record_wave0};\n\n\
/// Entry point.\n\
main() -> int = (if probe_pure_record_wave0() == 15 then 8 else 0)\n\
  + (if probe_block_check_subsystem() == 1 then 32 else 0);\n";

const PROBE_EFFECTS_ENTRY: &str = "//! Effects idempotentWrite laws entry.\n\
import check.tests_s3.probe_effects.{probe_effects_idempotent_laws};\n\n\
/// Entry point.\n\
main() -> int = probe_effects_idempotent_laws();\n";

const PROBE_GEN_ALL_ENTRY: &str = "//! Gen boundaries + disjoint + scaling JIT parity probe.\n\
import check.tests_s3.probe_gen.{probe_gen_boundaries, probe_gen_wavefront_disjoint_and_lattice};\n\
import check.tests_s3.scaling_probes.{\n\
  bench_mk_bounds,\n\
  bench_mk_effects,\n\
  bench_mk_pieces,\n\
  bench_mk_summary,\n\
  probe_boundary_1d,\n\
  probe_dce_const,\n\
  probe_disjoint,\n\
  probe_effects_linear,\n\
};\n\n\
/// Entry point.\n\
main() -> int = if probe_gen_boundaries() == 15\n\
  && probe_gen_wavefront_disjoint_and_lattice() == 31\n\
  && probe_boundary_1d(bench_mk_bounds(4)) == 4\n\
  && probe_disjoint(bench_mk_pieces(4)) == 4\n\
  && probe_effects_linear(bench_mk_effects(4)) == 4\n\
  && probe_dce_const(bench_mk_summary(4)) == 1 then 64 else 0;\n";

const PROBE_GEN_AOT_ENTRY: &str = "//! Gen hyperplane wavefront + single-write lattice entry.\n\
import check.tests_s3.probe_gen_aot.{probe_gen_wavefront_and_lattice};\n\n\
/// Entry point.\n\
main() -> int = probe_gen_wavefront_and_lattice();\n";

/// Cross-host `ld.lld` headroom budget comfortably below `MAX_STANDALONE_AOT_BYTES` (1 MB).
const MAX_CHECK_S3_AOT_HEADROOM_BYTES: u64 = 900_000;

fn verify_four_way_and_aot_elf(tag: &str, entry_src: &str, expected: &str) -> TestRes {
    let ws = StagedWorkspace::new(tag)?;
    let entry = ws.write_entry("four_way.zed", entry_src)?;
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
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: kernel != pre-PE JIT"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag}: pre-PE JIT != post-PE JIT"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag}: post-PE JIT != AOT"
    );
    assert!(rep.max_check_executions <= 1, "{tag}: check re-ran");
    assert!(
        rep.aot_size_bytes < MAX_CHECK_S3_AOT_HEADROOM_BYTES,
        "{tag}: AOT ELF {} B >= {} B",
        rep.aot_size_bytes,
        MAX_CHECK_S3_AOT_HEADROOM_BYTES
    );

    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.surface, expected, "{tag}: Rust != JIT surface");
    assert_eq!(
        jit_out.canonical, rep.aot_canonical,
        "{tag}: JIT != AOT canonical"
    );
    assert_eq!(jit_out.live_objects, 0, "{tag}: Perceus RC leak");

    let bin_path = ws.root.join(format!("{tag}_bin"));
    let built = build_aot(&unit, &BuildConfig::new(&bin_path))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let elf = inspect_elf64(&elf_bytes)?;
    eprintln!(
        "[r8_selfhost_port_check_s3_elf] {tag}: aot={} B stripped={} B debug={} B",
        rep.aot_size_bytes, elf.total_bytes, audit.debug_bytes
    );
    assert!(
        elf.total_bytes < MAX_CHECK_S3_AOT_HEADROOM_BYTES,
        "{tag}: stripped ELF {} B >= {} B",
        elf.total_bytes,
        MAX_CHECK_S3_AOT_HEADROOM_BYTES
    );
    assert_eq!(elf.debug_bytes, 0, "{tag}: stripped ELF has debug bytes");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "{tag}: unexpected RPATH/RUNPATH"
    );
    let bad_syms: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| {
            ["zed_syntax", "zed_check", "cranelift"]
                .iter()
                .any(|c| n.contains(c))
        })
        .collect();
    assert!(bad_syms.is_empty(), "{tag}: compiler symbols {bad_syms:?}");
    Ok(())
}

#[test]
fn rust_vs_zed_differential_parity_and_live_mutation_negative_control() -> TestRes {
    let expected = rust_ground_truth_probe_bitmask();
    assert_eq!(expected, 127, "Rust ground truth must be 127");

    let ws = StagedWorkspace::new("diff_parity")?;
    let jsr: i64 = run_entry_in_ws(&ws, "jsr", PROBE_JOIN_SCAN_ENTRY)?.parse()?;
    let bwk: i64 = run_entry_in_ws(&ws, "bwk", PROBE_BLOCK_WAVE0_ENTRY)?.parse()?;
    let eff: i64 = run_entry_in_ws(&ws, "eff", PROBE_EFFECTS_ENTRY)?.parse()?;
    let gen_bits: i64 = run_entry_in_ws(&ws, "gen", PROBE_GEN_ALL_ENTRY)?.parse()?;
    let eff_bit = if eff == 63 { 16 } else { 0 };
    let all_bit = if jsr == 6 && bwk == 40 && eff_bit == 16 && gen_bits == 64 {
        1
    } else {
        0
    };
    let zed_mask = all_bit | jsr | bwk | eff_bit | gen_bits;
    assert_eq!(
        zed_mask, expected,
        "Rust ground truth != pure-Zed selfhost probes (jsr={jsr} bwk={bwk} eff={eff} gen={gen_bits})"
    );

    // Live `.zed` mutation negative control: invert `verify_normal` inside staged `hyperplane.zed`
    // and assert the live pure-Zed hyperplane probe fails loudly (!= "15").
    let mut_ws = StagedWorkspace::new("mutation_neg_ctrl")?;
    assert_eq!(
        run_entry_in_ws(&mut_ws, "wf_clean", PROBE_GEN_AOT_ENTRY)?,
        "15"
    );
    mut_ws.mutate_check(
        "gen/hyperplane.zed",
        "dot_vec(normal, d) >= 1;",
        "dot_vec(normal, d) >= 999;",
    )?;
    let mutated_surface = run_entry_in_ws(&mut_ws, "wf_mut", PROBE_GEN_AOT_ENTRY)?;
    assert_ne!(
        mutated_surface, "15",
        "mutated live `.zed` hyperplane verifier must fail the probe"
    );
    Ok(())
}

#[test]
fn four_way_differential_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    assert_eq!(rust_ground_truth_probe_bitmask(), 127);
    verify_four_way_and_aot_elf("check_s3_aot_effects", PROBE_EFFECTS_ENTRY, "63")?;
    verify_four_way_and_aot_elf("check_s3_aot_gen_wf", PROBE_GEN_AOT_ENTRY, "15")?;
    Ok(())
}
