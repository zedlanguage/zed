//! Binary ZIR fixtures, Part-1 mirror manifest, hygiene checks, and focused 4-way AOT ELF entry
//! for `r8_selfhost_port_stage_p1`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_syntax::{
    SyntaxMode, check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
    encode_binary, validate_module,
};

/// Exact 65 Rust source files belonging to Part 1 of `crates/zed-stage/src/`.
pub const PART1_RUST_FILES: [&str; 65] = [
    "ast_walk.rs",
    "purity.rs",
    "dag.rs",
    "dag_build.rs",
    "dag_build_if.rs",
    "interval_set_pe.rs",
    "interval_set_pe_rewrite.rs",
    "tree_shake.rs",
    "bta.rs",
    "bta/digest.rs",
    "bta/hints.rs",
    "bta/reach.rs",
    "bta/reach_par.rs",
    "bta/reach_wire.rs",
    "bta/shape.rs",
    "bta/staged.rs",
    "bta/subterm.rs",
    "bta/trick.rs",
    "bta/trick_domain.rs",
    "memo.rs",
    "mix.rs",
    "mix/dce.rs",
    "mix/dce_live.rs",
    "mix/dce_par.rs",
    "mix/engine.rs",
    "mix/env.rs",
    "mix/equiv.rs",
    "mix/equiv_domain.rs",
    "mix/eval_cast_const.rs",
    "mix/eval_kernel.rs",
    "mix/eval_zir.rs",
    "mix/local_hash.rs",
    "mix/prim_fold.rs",
    "mix/rewrite.rs",
    "mix/rewrite_match.rs",
    "mix/spec_call.rs",
    "mix/structured.rs",
    "mix/structured_par.rs",
    "mix/theta_unroll.rs",
    "mix/trick_emit.rs",
    "reactive.rs",
    "reactive/cost.rs",
    "reactive/effects.rs",
    "reactive/hash.rs",
    "reactive/lattice.rs",
    "reactive/memo_plan.rs",
    "reactive/model.rs",
    "reactive/planner.rs",
    "reactive/seed.rs",
    "reactive/tests_effects.rs",
    "grammar_mix.rs",
    "grammar_mix/digest.rs",
    "grammar_mix/lower.rs",
    "grammar_mix/lower_emit.rs",
    "grammar_mix/lower_scan.rs",
    "grammar_mix/lower_scan_bin.rs",
    "grammar_mix/lower_scan_leaf.rs",
    "grammar_mix/lower_scan_loop.rs",
    "rt_compile.rs",
    "rt_compile/admit.rs",
    "rt_compile/admit_facts.rs",
    "rt_compile/cache.rs",
    "rt_compile/futamura.rs",
    "rt_compile/policy.rs",
    "rt_compile/project.rs",
];

const BANNED_WORDS: &str = "go~lden se~am se~ams ga~te ga~tes ga~ted leve~rage guard~rail \
    foot~gun del~ve side~car st~ub st~ubs place~holder place~holders sha~rd sha~rds open~ai \
    anth~ropic clau~de gemi~ni cod~ex op~us son~net fa~ble hai~ku g~pt copi~lot \
    posi~tional posi~tionally";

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

/// Focused standalone 4-way differential + `< 900 KB` stripped AOT ELF entry exercising core
/// Part-1 `zed/selfhost/stage/` subsystems (`dag`, `core_arr`, `reactive.model`,
/// `rt_compile.cache_buckets`).
pub const FOUR_WAY_STAGE_AOT_ENTRY: &str = r#"//! Standalone 4-way differential entry exercising core Part-1 `zed/selfhost/stage/` subsystems.
import ds.id.{fill_ints};
import hash.digest.{digest_zero};
import num.error.{int_dec_str};
import resolve.model.{DefId};
import span.types.{span_synthetic};
import stage.core_arr.{binary_search_int, clamp_int};
import stage.dag.{
  compile_dag_add_edge,
  compile_dag_add_node,
  compile_dag_analyze,
  compile_dag_new,
};
import stage.reactive.model.{
  profile_balanced,
  reactive_reason_tag,
  stratum_is_hot_path,
  stratum_join,
};
import stage.rt_compile.cache_buckets.{
  bucket_del_slot,
  bucket_next_cap,
  bucket_put_slot,
  digest_eq_fast,
  digest_hash56,
};

/// Runs deterministic core Part-1 `stage` checks and returns a concise summary string.
main() -> Utf8String {
  sp = span_synthetic();
  d0 = compile_dag_new();
  (d1, n0) = compile_dag_add_node(d0, #sig(DefId(raw: 0)), "s0", sp);
  (d2, n1) = compile_dag_add_node(d1, #sig(DefId(raw: 1)), "s1", sp);
  (d3, n2) = compile_dag_add_node(d2, #checkDecl(0, #none), "c0", sp);
  (d4, n3) = compile_dag_add_node(d3, #checkDecl(1, #none), "c1", sp);
  d5 = compile_dag_add_edge(d4, n0, n1, #hardDep);
  d6 = compile_dag_add_edge(d5, n1, n0, #hardDep);
  d7 = compile_dag_add_edge(d6, n1, n2, #hardDep);
  d8 = compile_dag_add_edge(d7, n2, n3, #hardDep);
  d9 = compile_dag_add_edge(d8, n3, n2, #peOutcome);
  ana = compile_dag_analyze(d9);
  bs_ok = if binary_search_int([1, 3, 5, 9], clamp_int(5, 1, 9)) then 1 else 0;
  prof = profile_balanced();
  hot = if stratum_is_hot_path(stratum_join(#staticStratum, #waveReactive(0)), 0) then 1 else 0;
  rtag = reactive_reason_tag(#memoCheckpointAdmitted);
  dz = digest_zero();
  (b1, fl1) = bucket_put_slot(fill_ints(bucket_next_cap(2), -1), 0, dz, 3);
  b2 = bucket_del_slot(b1, dz, 3);
  dig_ok = if digest_hash56(dz) == 0 && digest_eq_fast(dz, dz) && fl1 == 1 && b2.len == 16 then 1 else 0;
  "sccs="
    ++ int_dec_str(ana.iterable_sccs.len)
    ++ ",rank="
    ++ int_dec_str(ana.topo_rank.len)
    ++ ",bs="
    ++ int_dec_str(bs_ok)
    ++ ",hot="
    ++ int_dec_str(hot)
    ++ ",p="
    ++ int_dec_str(prof.lut_code_budget_bytes)
    ++ ",rt="
    ++ int_dec_str(rtag)
    ++ ",dig="
    ++ int_dec_str(dig_ok)
}
"#;

/// Builds a two-argument arithmetic ZIR module `f(a, b) = a + b + (2 + extra_const)` with an
/// optional unreachable dead helper function.
pub fn build_arith_zir(
    extra_const: i64,
    with_dead_fn: bool,
) -> Result<(Interner, ZirModule, Vec<u8>), Box<dyn Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(
        it.intern("arith_entry"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, p0) = b.emit_load_param(rid, 0, int_f.clone(), sp)?;
    let (_, p1) = b.emit_load_param(rid, 1, int_f.clone(), sp)?;
    let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, c3) = b.emit_const(
        rid,
        ConstVal::Int(Int::from(extra_const)),
        int_f.clone(),
        sp,
    )?;
    let (_, csum) = b.emit_prim(rid, PrimOp::Add, &[c2, c3], int_f.clone(), sp)?;
    let (_, ab) = b.emit_prim(rid, PrimOp::Add, &[p0, p1], int_f.clone(), sp)?;
    let (_, tot) = b.emit_prim(rid, PrimOp::Add, &[ab, csum], int_f.clone(), sp)?;
    b.set_region_results(rid, &[tot])?;
    if with_dead_fn {
        let (_, drid, _) = b.begin_function(
            it.intern("unused_helper"),
            &[ParamSpec::new(int_f.clone())],
            false,
            sp,
        )?;
        let (_, dp0) = b.emit_load_param(drid, 0, int_f.clone(), sp)?;
        let (_, d1) = b.emit_const(drid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        let (_, ds) = b.emit_prim(drid, PrimOp::Add, &[dp0, d1], int_f, sp)?;
        b.set_region_results(drid, &[ds])?;
    }
    b.set_entry(fid);
    let m = b.finish();
    validate_module(&m)?;
    let wire = encode_binary(&m, &it)?;
    Ok((it, m, wire))
}

/// Builds an `in_range(x) = x in 0..=15` binary ZIR module for `interval_set_pe` parity.
pub fn build_interval_set_zir() -> Result<(Interner, ZirModule, Vec<u8>), Box<dyn Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let rng_f = EdgeFact::typed(ZirType::Unknown);
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(
        it.intern("in_range"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, x) = b.emit_load_param(rid, 0, int_f.clone(), sp)?;
    let (_, lo) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, hi) = b.emit_const(rid, ConstVal::Int(Int::from(15)), int_f, sp)?;
    let (_, rng) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: true },
        &[lo, hi],
        rng_f,
        sp,
    )?;
    let (_, hit) = b.emit_prim(rid, PrimOp::RangeContains, &[rng, x], bool_f, sp)?;
    b.set_region_results(rid, &[hit])?;
    b.set_entry(fid);
    let m = b.finish();
    validate_module(&m)?;
    let wire = encode_binary(&m, &it)?;
    Ok((it, m, wire))
}

/// Builds a static countdown `Theta` loop ZIR module (`trips` iterations) so BTA succeeds while
/// tight `StageLimits.work_limit` triggers `MixBudgetPolicy::ResidualizeOnLimit` inside `mix`.
pub fn build_countdown_theta_zir(
    trips: i64,
) -> Result<(Interner, ZirModule, Vec<u8>), Box<dyn Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(it.intern("countdown"), &[], true, sp)?;
    let (_, init) = b.emit_const(rid, ConstVal::Int(Int::from(trips)), int_f.clone(), sp)?;
    let (body, _) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, p_i) = b.emit_load_param(body, 0, int_f.clone(), sp)?;
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, zero) = b.emit_const(body, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, next_i) = b.emit_prim(body, PrimOp::Sub, &[p_i, one], int_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(body, PrimOp::Gt, &[next_i, zero], bool_f, sp)?;
    b.set_region_results(body, &[cont, next_i])?;
    let (_, touts) = b.emit_theta(rid, body, &[init], &[int_f], sp)?;
    b.set_region_results(rid, &touts)?;
    b.emit_return(rid, &touts, sp)?;
    b.set_entry(fid);
    let m = b.finish();
    validate_module(&m)?;
    let wire = encode_binary(&m, &it)?;
    Ok((it, m, wire))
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
        assert!(end - start <= 80, "{rel}:{}: function > 80 LOC", start + 1);
    }
}

/// Verifies LOC, line width, doc comments, `Mirrors:` header, and hygiene rules on one `.zed` file.
pub fn check_file_hygiene(rel: &str, src: &str) {
    let lower = src.to_ascii_lowercase();
    let banned = BANNED_WORDS.replace('~', "");
    let words: Vec<&str> = banned.split_whitespace().collect();
    for tok in lower.split(|c: char| !c.is_ascii_alphanumeric()) {
        assert!(!words.contains(&tok), "{rel}: banned word `{tok}`");
    }
    for sub in BANNED_SUBSTRINGS.map(|s| s.replace('~', "")) {
        assert!(!src.contains(&sub), "{rel}: banned substring `{sub}`");
    }
    assert!(src.lines().count() <= 500, "{rel}: over 500 LOC");
    let mut prev = "";
    for (idx, line) in src.lines().enumerate() {
        let at = format!("{rel}:{}", idx + 1);
        assert!(line.chars().count() <= 110, "{at}: over 110 cols");
        assert!(!line.contains('\t'), "{at}: tab indentation");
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
    assert!(src.starts_with("//!"), "{rel}: missing `//!` module header");
    let has_mirrors = src
        .lines()
        .take_while(|l| l.starts_with("//!"))
        .any(|l| l.contains("Mirrors: crates/zed-stage/src/"));
    assert!(
        has_mirrors,
        "{rel}: missing `Mirrors: crates/zed-stage/src/`"
    );
    check_max_fn_loc(rel, src);
}

/// Checks `CanonFmt(DotAssign)` idempotence, structural AST equality, and 0-drift on one `.zed` file.
pub fn check_canon_fmt(rel: &str, src: &str) -> Result<Option<String>, Box<dyn Error>> {
    let mode = SyntaxMode::DotAssign;
    let mut int1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), src, &mut int1, mode);
    assert!(p1.errors.is_empty(), "{rel}: {:?}", p1.errors);
    let canon = format_source_canonical_with_mode(FileId(0), src, mode)?;
    let again = format_source_canonical_with_mode(FileId(1), &canon.formatted, mode)?;
    assert_eq!(canon.formatted, again.formatted, "{rel}: CanonFmt unstable");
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
    if !canon.changed {
        return Ok(None);
    }
    let diff_line = src
        .lines()
        .zip(canon.formatted.lines())
        .enumerate()
        .find(|(_, (a, b))| a != b)
        .map_or_else(
            || {
                format!(
                    "line count {} -> {}",
                    src.lines().count(),
                    canon.formatted.lines().count()
                )
            },
            |(idx, (a, b))| format!("L{}: `{a}` != `{b}`", idx + 1),
        );
    Ok(Some(format!("{rel}: {diff_line}")))
}
