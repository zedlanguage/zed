//! Rust-to-Zed differential parity, 4-way stripped AOT ELF (< 1 MB) checks, and a `ty_union` scaling
//! test for the core half of `crates/zed-types/src/` ported to DotAssign Zed in `zed/selfhost/types/`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use zed_codegen::{JitConfig, JitModule};
use zed_domains::{Congruence, IntDomain, Interval};
use zed_driver::{
    BuildConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig,
    SyntaxMode, build_workspace_aot, compile_workspace_file, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, run_workspace_jit,
    verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_num::{Int, Rat};
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};
use zed_types::int_set::int_diff_is_empty;
use zed_types::quant::{
    FixedSpec, QuantElem, QuantRounding, QuantScale, QuantSpec, ScaleCarrier, StochasticSeed,
    ZeroPointMode, fixed_add_exact, fixed_mul_round_ties_to_even, fixed_sub_exact,
    quantize_rat_ties_to_even, shift_round_ties_to_even, stochastic_prng_u64,
};
use zed_types::{
    ALL_CARRIERS, CARRIER_COUNT, CanonicalIntervalSet, Carrier, CarrierMask, ClosedInterval,
    FacetArg, FacetAttachment, FacetDef, FacetDefInput, FacetOrigin, FacetRegistry, FacetSet,
    FiniteLattice, FloatDomain, FloatKind, MuError, PRELUDE_FACET_COUNT, ReductionDef,
    ReductionDefInput, TypeArena, TypeId, TypeNode, TypeRefusal, ValueRepr, atom_tags,
    extract_atoms, extract_i64_interval_set, float_diff_is_empty, has_atoms, interval_set_to_type,
    language_defined_facts, merge_float_domains, record_field_type, record_fields,
    record_with_fields, without_atom_tag, without_atoms,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Self-cleaning temporary Zed package holding copies of `zed/selfhost/{types,hash,domains}/`.
struct StagedWorkspace {
    root: PathBuf,
}

impl StagedWorkspace {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!("zed-ty-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&root)?;
        let manifest = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n";
        fs::write(root.join("zed.manifest"), manifest)?;
        // `types` imports the live `hash` and `domains` packages, so all three are staged.
        let selfhost = types_selfhost_dir().join("..");
        for pkg in ["types", "hash", "domains"] {
            for src in zed_files(&selfhost.join(pkg))? {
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
}

impl Drop for StagedWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn types_selfhost_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost/types")
}

/// Returns every `.zed` file under `dir`, recursively, in sorted order.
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

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn run_staged_jit(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let ws = StagedWorkspace::new(tag)?;
    let entry = ws.write_entry("driver.zed", entry_src)?;
    let out = run_workspace_jit(&entry, dot_pkg_config(), &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "Perceus RC leak in `{tag}`");
    Ok(out.surface)
}

fn check_max_fn_loc(rel: &str, src: &str) {
    // A function starts at an unindented line with `(` that is not a comment, import, or type.
    let lines: Vec<&str> = src.lines().collect();
    let is_fn = |l: &str| {
        let body = l.strip_prefix("local ").unwrap_or(l);
        let first = body.split(' ').next();
        let kw = matches!(first, Some("import" | "struct" | "type"));
        !l.starts_with([' ', '/']) && !kw && l.contains('(')
    };
    let pad = |l: &str| l.trim().is_empty() || l.starts_with("///");
    let starts: Vec<usize> = (0..lines.len()).filter(|&i| is_fn(lines[i])).collect();
    for (pos, &start) in starts.iter().enumerate() {
        // The span ends before the next function's blank lines and `///` doc block.
        let mut end = starts.get(pos + 1).copied().unwrap_or(lines.len());
        while end > start && pad(lines[end - 1]) {
            end -= 1;
        }
        let at = start + 1;
        assert!(end - start <= 80, "{rel}:{at}: function over 80 LOC");
    }
}

/// Words banned from the ported sources: prose terms (standards §3), then vendor and model names.
/// A `~` splits each word so that this test file does not contain it.
const BANNED_WORDS: &str = "go~lden se~am se~ams ga~te ga~tes ga~ted leve~rage guard~rail \
    foot~gun del~ve side~car open~ai anth~ropic clau~de gemi~ni cod~ex op~us son~net fa~ble \
    hai~ku g~pt copi~lot";

fn check_file_hygiene(rel: &str, src: &str) {
    // `positional` is banned as a substring; the other words are banned as whole tokens.
    let lower = src.to_ascii_lowercase();
    assert!(!lower.contains("positional"), "{rel}: `positional`");
    let banned = BANNED_WORDS.replace('~', "");
    let words: Vec<&str> = banned.split_whitespace().collect();
    for tok in lower.split(|c: char| !c.is_ascii_alphanumeric()) {
        assert!(!words.contains(&tok), "{rel}: banned word `{tok}`");
    }
    assert!(src.lines().count() <= 500, "{rel}: over 500 LOC");
    for (idx, line) in src.lines().enumerate() {
        let at = format!("{rel}:{}", idx + 1);
        assert!(line.chars().count() <= 110, "{at}: over 110 cols");
        let nested_local = line.starts_with(' ') && line.trim_start().starts_with("local ");
        assert!(!nested_local, "{at}: in-block `local` declaration");
        let unfinished = line.contains("TODO") || line.contains("FIXME");
        assert!(!unfinished, "{at}: unfinished marker");
    }
    let has_mod_doc = src.lines().any(|l| l.starts_with("//!"));
    assert!(has_mod_doc, "{rel}: missing `//!` module doc comment");
    check_max_fn_loc(rel, src);
}

#[test]
fn selfhost_types_core_parse_canon_fmt_typecheck_and_hygiene() -> TestRes {
    let base = types_selfhost_dir();
    let files = zed_files(&base)?;
    assert!(!files.is_empty(), "no .zed files under zed/selfhost/types/");
    let mode = SyntaxMode::DotAssign;
    let mut drift_files = Vec::new();
    for path in &files {
        let rel = path.strip_prefix(&base)?.display().to_string();
        let src = fs::read_to_string(path)?;
        check_file_hygiene(&rel, &src);
        let mut int1 = Interner::new();
        let p1 = parse_module_with_mode(FileId(0), &src, &mut int1, mode);
        assert!(p1.errors.is_empty(), "{rel}: {:?}", p1.errors);
        let canon = format_source_canonical_with_mode(FileId(0), &src, mode)?;
        let again = format_source_canonical_with_mode(FileId(1), &canon.formatted, mode)?;
        let idem = canon.formatted == again.formatted;
        assert!(idem, "{rel}: CanonFmt not idempotent");
        let mut int2 = Interner::new();
        let p2 = parse_module_with_mode(FileId(1), &canon.formatted, &mut int2, mode);
        assert!(p2.errors.is_empty(), "{rel}: formatted: {:?}", p2.errors);
        let (d1, d2) = (&p1.top_decls, &p2.top_decls);
        check_modules_structurally_equal_with_mode(
            &p1.arena, &int1, d1, &p2.arena, &int2, d2, mode,
        )
        .map_err(|m| format!("{rel}: AST drift after CanonFmt: {m:?}"))?;
        if canon.changed {
            drift_files.push(rel);
        }
    }
    assert!(drift_files.is_empty(), "CanonFmt drift: {drift_files:?}");

    // Typecheck one workspace whose entry imports every ported module, so each unit is
    // checked exactly once with zero errors and zero warnings.
    let ws = StagedWorkspace::new("compile_core")?;
    let mut entry_src = String::from("//! Multi-unit check entry importing every ported module.\n");
    for (idx, path) in files.iter().enumerate() {
        let rel = path.strip_prefix(&base)?.with_extension("");
        let module = rel.to_string_lossy().replace(['/', '\\'], ".");
        entry_src.push_str(&format!("import types.{module} as m{idx};\n"));
    }
    entry_src.push_str("\nmain() -> int {\n  1\n}\n");
    let entry = ws.write_entry("check_all_core.zed", &entry_src)?;
    let cw = compile_workspace_file(&entry, dot_pkg_config())?;
    let diags = cw.render_diagnostics(DiagFormat::Plain);
    assert!(!cw.has_errors() && cw.diagnostics.is_empty(), "{diags}");
    let units = &cw.workspace.as_ref().ok_or("missing workspace")?.units;
    let loaded = units.iter().filter(|u| u.dotted.starts_with("types."));
    assert_eq!(loaded.count(), files.len(), "all modules loaded");
    Ok(())
}

/// Renders a `Union`/`Inter` node as `kind[t.. t..]`, and any other node as `other`.
fn node_str(arena: &TypeArena, id: TypeId) -> String {
    let (kind, members) = match arena.get(id) {
        Some(TypeNode::Union(ms)) => ("union", ms),
        Some(TypeNode::Inter(ms)) => ("inter", ms),
        _ => return "other".to_owned(),
    };
    let ids: Vec<String> = members.iter().map(ToString::to_string).collect();
    format!("{kind}[{}]", ids.join(" "))
}

#[test]
fn differential_parity_carriers_errors_floats_and_arena() -> TestRes {
    // 1. Rust reference values across Carrier, CarrierMask, TypeRefusal, MuError, FloatDomain, TypeArena.
    let carrier_bits = ALL_CARRIERS.iter().map(|c| c.mask().bits());
    let rust_carrier_bits = carrier_bits.fold(0u32, |acc, b| acc | b);
    let rust_all_bits = CarrierMask::ALL.bits();
    let n_where = |f: fn(&Carrier) -> bool| ALL_CARRIERS.iter().filter(|c| f(c)).count();
    let rust_scalar_cnt = n_where(|c| c.is_unboxed_scalar());
    let rust_rc_cnt = n_where(|c| c.is_heap_rc());
    let rust_refusal_cap = TypeRefusal::capacity_overflow("type arena").to_string();
    let rust_refusal_coprime = TypeRefusal::coprime_congruence_cover(3).to_string();
    let detail = "cycle".to_owned();
    let rust_mu_err = MuError::NonContractive { detail }.to_string();
    // FloatDomain IEEE 754 totalOrder `-0.0` + `+0.0` merge and difference.
    let k_neg0 = zed_types::float_domain::f64_to_key(zed_num::CanonF64::from_bits(1u64 << 63));
    let k_pos0 = zed_types::float_domain::f64_to_key(zed_num::CanonF64::from_bits(0));
    let d_neg0 = FloatDomain::from_key_range(FloatKind::F64, Some((k_neg0, k_neg0)), false);
    let d_pos0 = FloatDomain::from_key_range(FloatKind::F64, Some((k_pos0, k_pos0)), false);
    let d_nan = FloatDomain::from_key_range(FloatKind::F64, None, true);
    let rust_f_merged = merge_float_domains(FloatKind::F64, &[d_neg0, d_pos0, d_nan]);
    let rust_f_diff_1 = float_diff_is_empty(&[d_neg0, d_pos0], &[FloatDomain::top(FloatKind::F64)]);
    let rust_f_diff_2 = float_diff_is_empty(&[d_nan], &[d_neg0, d_pos0]);
    // TypeArena hash-consing, capacity overflow, union/inter/diff/neg, ValueRepr.
    let mut arena = TypeArena::new();
    let t1 = arena.int_singleton(Int::from(1));
    let t2 = arena.int_singleton(Int::from(2));
    let t1_again = arena.int_singleton(Int::from(1));
    let u12 = arena.union([t1, t2]);
    let i_bool = arena.inter([arena.bool_ty, arena.bool_true]);
    let d_bool = arena.diff(arena.bool_ty, arena.bool_true);
    let neg_int = arena.neg(arena.int_ty);
    let neg_neg = arena.neg(neg_int);
    let repr_i = arena.classify_repr(t1);
    let repr_s = arena.classify_repr(arena.str_ty);
    let repr_m = arena.classify_repr(arena.int_ty);
    let mut small = TypeArena::with_max_nodes(17);
    let _nodes = (small.atom(SymId(1)), small.atom(SymId(2)));
    let rust_overflowed = small.has_overflowed();
    // Node kind and members of four union/intersection results.
    let n1 = arena.neg(t1);
    let i1 = arena.inter([arena.int_ty, n1]);
    let u2 = arena.union([arena.int_ty, arena.str_ty]);
    let i2 = arena.inter([u2, n1]);
    let nodes = [u12, i1, u2, i2].map(|id| node_str(&arena, id)).join(";");

    let expected = format!(
        "({CARRIER_COUNT}, {rust_carrier_bits}, {rust_all_bits}, {rust_scalar_cnt}, {rust_rc_cnt}, \
         {}, {rust_f_diff_1}, {rust_f_diff_2}, {}, {}, {}, {}, {}, {}, {}, {rust_overflowed}, \
         {rust_refusal_cap:?}, {rust_refusal_coprime:?}, {rust_mu_err:?}, {:?}, {nodes:?})",
        rust_f_merged.len(),
        t1 == t1_again,
        i_bool == arena.bool_true,
        d_bool == arena.bool_false,
        neg_neg == arena.int_ty,
        u12 != arena.never,
        repr_i == ValueRepr::UnboxedScalar,
        repr_s == ValueRepr::HeapRc && repr_m == ValueRepr::Mixed,
        u12.to_string(),
    );

    let zed_src = r#"//! Differential parity driver for carriers, errors, float domains, and TypeArena.
import types.arena.{ty_arena_get, ty_arena_has_overflowed, ty_arena_new, ty_arena_with_max_nodes,
  ty_atom, ty_int_singleton};
import types.arena_node.{TypeArena, TypeId, type_id_display, type_id_eq};
import types.arena_ops.{ty_classify_repr, ty_diff, ty_inter, ty_neg, ty_union};
import types.carrier.{all_carriers, carrier_count, carrier_is_heap_rc, carrier_is_unboxed_scalar,
  carrier_mask, carrier_mask_all, carrier_mask_union};
import types.core_rt.fmt_num.{join_strs};
import types.error.{mu_error_display, refusal_capacity_overflow, refusal_coprime_congruence_cover,
  refusal_display};
import types.float_domain.{KeyRange, f64_to_key, float_domain_from_key_range, float_domain_top};
import types.float_domain_ops.{float_diff_is_empty, merge_float_domains};

local ids(ms: [TypeId]) -> Utf8String {
  join_strs(loop {
    initial i = 0; initial .out: [Utf8String] = []; while i < ms.len;
    out' = out.push(type_id_display(ms[i] else #outOfBounds -> TypeId(raw: 0))); i' = i + 1;
  }.out, " ")
}
local node_str(ar: TypeArena, id: TypeId) -> Utf8String {
  match ty_arena_get(ar, id) {
    #union(ms) -> "union[" ++ ids(ms) ++ "]", #inter(ms) -> "inter[" ++ ids(ms) ++ "]", _ -> "other",
  }
}
main() -> (
  int, int, int, int, int, int, bool, bool, bool, bool, bool, bool, bool, bool, bool, bool,
  Utf8String, Utf8String, Utf8String, Utf8String, Utf8String
) {
  cs = all_carriers();
  c_stats = loop {
    initial i = 0; initial .bits = 0; initial .sc = 0; initial .rc = 0; while i < cs.len;
    c = cs[i] else #outOfBounds -> #unit;
    bits' = carrier_mask_union(carrier_mask(#unit) with { bits = bits }, carrier_mask(c)).bits;
    sc' = sc + if carrier_is_unboxed_scalar(c) { 1 } else { 0 };
    rc' = rc + if carrier_is_heap_rc(c) { 1 } else { 0 }; i' = i + 1;
  };
  k_neg0 = f64_to_key(9223372036854775808); k_pos0 = f64_to_key(0);
  d_neg0 = float_domain_from_key_range(#f64, KeyRange(lo: k_neg0, hi: k_neg0), false);
  d_pos0 = float_domain_from_key_range(#f64, KeyRange(lo: k_pos0, hi: k_pos0), false);
  d_nan = float_domain_from_key_range(#f64, #none, true);
  f_merged = merge_float_domains(#f64, [d_neg0, d_pos0, d_nan]);
  f_d1 = float_diff_is_empty([d_neg0, d_pos0], [float_domain_top(#f64)]);
  f_d2 = float_diff_is_empty([d_nan], [d_neg0, d_pos0]);
  r1 = ty_int_singleton(ty_arena_new(), 1); r2 = ty_int_singleton(r1.arena, 2);
  r1b = ty_int_singleton(r2.arena, 1); ru = ty_union(r1b.arena, [r1.id, r2.id]);
  ri = ty_inter(ru.arena, [ru.arena.bool_ty, ru.arena.bool_true]);
  rd = ty_diff(ri.arena, ri.arena.bool_ty, ri.arena.bool_true);
  rn1 = ty_neg(rd.arena, rd.arena.int_ty); rn2 = ty_neg(rn1.arena, rn1.id); ar = rn2.arena;
  ri_ok = match ty_classify_repr(ar, r1.id) { #unboxedScalar -> true, _ -> false };
  rs_ok = match ty_classify_repr(ar, ar.str_ty) { #heapRc -> true, _ -> false };
  rm_ok = match ty_classify_repr(ar, ar.int_ty) { #mixed -> true, _ -> false };
  sm1 = ty_atom(ty_arena_with_max_nodes(17), 1); sm2 = ty_atom(sm1.arena, 2);
  n1 = ty_neg(ar, r1.id); i1 = ty_inter(n1.arena, [ar.int_ty, n1.id]);
  u2 = ty_union(i1.arena, [ar.int_ty, ar.str_ty]); i2 = ty_inter(u2.arena, [u2.id, n1.id]); a2 = i2.arena;
  nodes = node_str(a2, ru.id) ++ ";" ++ node_str(a2, i1.id) ++ ";" ++ node_str(a2, u2.id) ++ ";"
    ++ node_str(a2, i2.id);
  (
    carrier_count(), c_stats.bits, carrier_mask_all().bits, c_stats.sc, c_stats.rc, f_merged.len,
    f_d1, f_d2, type_id_eq(r1.id, r1b.id), type_id_eq(ri.id, ar.bool_true),
    type_id_eq(rd.id, ar.bool_false), type_id_eq(rn2.id, ar.int_ty), !type_id_eq(ru.id, ar.never),
    ri_ok, rs_ok && rm_ok, ty_arena_has_overflowed(sm2.arena),
    refusal_display(refusal_capacity_overflow("type arena")),
    refusal_display(refusal_coprime_congruence_cover(3)),
    mu_error_display(#nonContractive("cycle")), type_id_display(ru.id), nodes,
  )
}
"#;
    assert_eq!(run_staged_jit("parity_core", zed_src)?, expected);
    Ok(())
}

#[test]
fn differential_parity_records_atoms_and_interval_sets() -> TestRes {
    // Rust reference: record ops (narrowed union + neg + closed), atoms, interval sets.
    let mut arena = TypeArena::new();
    let (x, y, z) = (SymId(1), SymId(2), SymId(3));
    let (it, bt) = (arena.int_ty, arena.bool_ty);
    let zero = arena.int_singleton(Int::zero());
    let one = arena.int_singleton(Int::one());
    let r_xy = arena.record([(x, it), (y, it)]);
    let r_xz = arena.record([(x, it), (z, bt)]);
    let r0 = arena.record([(x, zero)]);
    let neg_r0 = arena.neg(r0);
    let union_r = arena.union([r_xy, r_xz]);
    let narrowed = arena.inter([union_r, neg_r0]);
    let upd = record_with_fields(&mut arena, narrowed, &[(x, one)]);
    let rust_rec_proj_ok = upd.and_then(|t| record_field_type(&mut arena, t, x)) == Some(one);
    let rust_fields_len = record_fields(&mut arena, narrowed).map_or(0, |fs| fs.len());
    let closed_x = arena.closed_record([(x, it)]);
    let rust_closed_inter_never = arena.inter([closed_x, r_xy]) == arena.never;

    // Atoms: `(int | #10 | #20(bool))`.
    let a10 = arena.atom(SymId(10));
    let a20 = arena.atom_payload(SymId(20), bt);
    let au = arena.union([it, a10, a20]);
    let st10 = without_atom_tag(&mut arena, au, SymId(10));
    let ex = extract_atoms(&mut arena, st10);
    let wa = without_atoms(&mut arena, st10);
    let rust_tags: Vec<u32> = atom_tags(&arena, ex).into_iter().map(SymId::raw).collect();
    let rust_atom_ok =
        has_atoms(&arena, au) && !has_atoms(&arena, wa) && wa == it && rust_tags == vec![20];

    // CanonicalIntervalSet extraction & lowering roundtrip.
    let set = |ivs: &[(i64, i64)]| {
        let ivs = ivs
            .iter()
            .filter_map(|&(lo, hi)| ClosedInterval::new(lo, hi));
        CanonicalIntervalSet::from_intervals(ivs)
    };
    let s1 = set(&[(10, 20), (21, 30), (50, 50)]);
    let t_s1 = interval_set_to_type(&mut arena, &s1);
    let back = extract_i64_interval_set(&arena, t_s1).ok_or("extract failed")?;
    let rust_iv_ok = back == s1 && back.interval_count() == 2 && back.total_len() == 22;
    // `split_dense_prefix`: 3 intervals (too few), span <= 4096 (no split), and a 4 + 2 split.
    let split = |ivs: &[(i64, i64)]| match set(ivs).split_dense_prefix() {
        None => "none".to_owned(),
        Some((p, t)) => {
            let (pc, tc) = (p.interval_count(), t.interval_count());
            format!("{pc}/{tc}/{}/{}", p.total_len(), t.total_len())
        }
    };
    let low4 = [(0, 1), (10, 11), (20, 21), (30, 31)];
    let mid = [low4.as_slice(), &[(40, 41), (50, 51)]].concat();
    let far = [low4.as_slice(), &[(10_000, 10_001), (20_000, 20_001)]].concat();
    let splits = [split(&low4[..3]), split(&mid), split(&far)].join(",");

    let expected = format!(
        "({rust_rec_proj_ok}, {rust_fields_len}, {rust_closed_inter_never}, \
         {rust_atom_ok}, {rust_iv_ok}, {splits:?})"
    );

    let zed_src = r#"//! Differential parity driver for records, atoms, and interval_set_arena.
import types.arena.{ty_arena_new, ty_atom, ty_atom_payload, ty_closed_record, ty_int_singleton,
  ty_record};
import types.arena_node.{RecordField, type_id_eq};
import types.arena_ops.{ty_inter, ty_neg, ty_union};
import types.atoms.{atom_tags, extract_atoms, has_atoms, without_atom_tag, without_atoms};
import types.interval_set.{ClosedInterval, cis_eq, cis_from_intervals, cis_interval_count,
  cis_total_len, closed_interval_singleton};
import types.core_rt.fmt_num.{int_to_str};
import types.interval_set_arena.{extract_i64_interval_set, interval_set_to_type};
import types.interval_set_dense.{cis_split_dense_prefix};
import types.record.{rec_guaranteed_fields, rec_project_field, rec_with_fields};

local iv(lo: int, hi: int) -> ClosedInterval { ClosedInterval(lo: lo, hi: hi) }
local split(ivs: [ClosedInterval]) -> Utf8String {
  match cis_split_dense_prefix(cis_from_intervals(ivs)) {
    #none -> "none",
    sp -> int_to_str(cis_interval_count(sp.prefix)) ++ "/" ++ int_to_str(cis_interval_count(sp.tail))
      ++ "/" ++ int_to_str(cis_total_len(sp.prefix)) ++ "/" ++ int_to_str(cis_total_len(sp.tail)),
  }
}
main() -> (bool, int, bool, bool, bool, Utf8String) {
  a0 = ty_arena_new(); it = a0.int_ty; bt = a0.bool_ty;
  r_zero = ty_int_singleton(a0, 0); r_one = ty_int_singleton(r_zero.arena, 1);
  r_xy = ty_record(r_one.arena, [RecordField(name: 1, ty: it), RecordField(name: 2, ty: it)]);
  r_xz = ty_record(r_xy.arena, [RecordField(name: 1, ty: it), RecordField(name: 3, ty: bt)]);
  r0 = ty_record(r_xz.arena, [RecordField(name: 1, ty: r_zero.id)]);
  neg_r0 = ty_neg(r0.arena, r0.id); u_r = ty_union(neg_r0.arena, [r_xy.id, r_xz.id]);
  nar = ty_inter(u_r.arena, [u_r.id, neg_r0.id]);
  upd = rec_with_fields(nar.arena, nar.id, [RecordField(name: 1, ty: r_one.id)]);
  rec_proj_ok = match upd.ty { #none -> false, ut -> match rec_project_field(upd.arena, ut, 1).ty {
    #none -> false, pt -> type_id_eq(pt, r_one.id) } };
  gf = rec_guaranteed_fields(upd.arena, nar.id); fields_len = match gf.fields { #none -> 0, fs -> fs.len };
  cx = ty_closed_record(gf.arena, [RecordField(name: 1, ty: it)]); ci = ty_inter(cx.arena, [cx.id, r_xy.id]);
  closed_never = type_id_eq(ci.id, ci.arena.never);
  a10 = ty_atom(ci.arena, 10); a20 = ty_atom_payload(a10.arena, 20, bt);
  au = ty_union(a20.arena, [it, a10.id, a20.id]); st10 = without_atom_tag(au.arena, au.id, 10);
  ex = extract_atoms(st10.arena, st10.id); wa = without_atoms(ex.arena, st10.id);
  tags = atom_tags(wa.arena, ex.id); t0 = tags[0] else #outOfBounds -> -1;
  atom_ok = has_atoms(wa.arena, au.id) && !has_atoms(wa.arena, wa.id) && type_id_eq(wa.id, it)
    && tags.len == 1 && t0 == 20;
  s1 = cis_from_intervals([iv(10, 20), iv(21, 30), closed_interval_singleton(50)]);
  ts1 = interval_set_to_type(wa.arena, s1);
  iv_ok = match extract_i64_interval_set(ts1.arena, ts1.id) {
    #none -> false, back -> cis_eq(back, s1) && cis_interval_count(back) == 2 && cis_total_len(back) == 22,
  };
  low3 = [iv(0, 1), iv(10, 11), iv(20, 21)]; low4 = low3.push(iv(30, 31));
  splits = split(low3) ++ "," ++ split(low4.push(iv(40, 41)).push(iv(50, 51))) ++ ","
    ++ split(low4.push(iv(10000, 10001)).push(iv(20000, 20001)));
  (rec_proj_ok, fields_len, closed_never, atom_ok, iv_ok, splits)
}
"#;
    assert_eq!(run_staged_jit("parity_rec_atoms_iv", zed_src)?, expected);
    Ok(())
}

/// Arena-free entry for the 4-way check. Every program that builds a `TypeArena` links to a
/// stripped ELF above 1 MB, so this entry covers carriers, interval sets, quant, and hashing.
const FOUR_WAY_ENTRY: &str = r#"//! 4-way differential parity driver over the arena-free core modules.
import domains.core_rat.{rat_new};
import types.carrier.{carrier_mask, carrier_mask_union};
import types.interval_set.{ClosedInterval, cis_diff, cis_from_intervals, cis_intersect,
  cis_interval_count, cis_total_len, cis_union};
import types.quant.{quant_hash_elem, quant_parse_elem};
import types.quant.fixed.{FixedSpec, fixed_add_exact, fixed_mul_round_ties_to_even,
  fixed_spec_signed, quantize_rat_ties_to_even, shift_round_ties_to_even};
import types.quant.spec.{QuantSpec, quant_spec_content_hash, quant_spec_effective_bits_per_elem,
  quant_spec_new, quant_spec_packed_storage_bytes, stochastic_prng_u64};
main() -> (int, int, int, int, bool, Utf8String, int, int, int, int, Utf8String, int, int, int, int) {
  ca = cis_from_intervals([ClosedInterval(lo: 0, hi: 10), ClosedInterval(lo: 20, hi: 30)]);
  cb = cis_from_intervals([ClosedInterval(lo: 5, hi: 25)]);
  m = carrier_mask_union(carrier_mask(#int), carrier_mask(#atom)).bits;
  bf8_rej = match quant_parse_elem("bf8") { #err(_) -> true, #ok(_) -> false };
  fp8_h = quant_hash_elem(#fp8E4M3).to_hex; q1 = FixedSpec(int_bits: 1, frac_bits: 0, signed: true);
  q4_2 = match fixed_spec_signed(4, 2) { #ok(s) -> s, #err(_) -> q1 };
  r_qr = match quantize_rat_ties_to_even(rat_new(3, 8), q4_2) { #ok(v) -> v, _ -> -1 };
  r_ad = match fixed_add_exact(4, q4_2, 3, q4_2, q4_2) { #ok(v) -> v, #err(_) -> -1 };
  r_ml = match fixed_mul_round_ties_to_even(3, q4_2, 3, q4_2, q4_2) { #ok(v) -> v, #err(_) -> -1 };
  def_qs = QuantSpec(elem: #i8, scale: #none, rounding: #nearestEven);
  mx = match quant_spec_new(#fp4E2M1, #mx(32, #e8m0), #stochastic(#constSeed(3405691582))) {
    #ok(s) -> s, #err(_) -> def_qs,
  };
  mx_eb = quant_spec_effective_bits_per_elem(mx);
  mx_b = match quant_spec_packed_storage_bytes(mx, 64) { #none -> -1, v -> v };
  (
    cis_total_len(cis_diff(ca, cb)), cis_total_len(cis_intersect(ca, cb)),
    cis_interval_count(cis_union(ca, cb)), m, bf8_rej, fp8_h, shift_round_ties_to_even(6, 2),
    r_qr, r_ad, r_ml, quant_spec_content_hash(mx).to_hex, mx_eb.num, mx_eb.den,
    mx_b, stochastic_prng_u64(3405691582, [3, 7, 11]),
  )
}
"#;

#[test]
fn four_way_differential_and_stripped_aot_elf_under_1mb() -> TestRes {
    // Rust reference values for every component of the 4-way entry tuple.
    let iv = |lo, hi| ClosedInterval::new(lo, hi).ok_or("iv");
    let ca = CanonicalIntervalSet::from_intervals([iv(0, 10)?, iv(20, 30)?]);
    let cb = CanonicalIntervalSet::from_intervals([iv(5, 25)?]);
    let mask = Carrier::Int.mask().union(Carrier::Atom.mask()).bits();
    let bf8_rejected = QuantElem::parse("bf8").is_err();
    let fp8_hash = QuantElem::Fp8E4M3.content_hash().to_hex();
    let q4_2 = FixedSpec::signed(4, 2)?;
    let r_qrat = quantize_rat_ties_to_even(&Rat::new(Int::from(3), Int::from(8))?, q4_2)?;
    let r_add = fixed_add_exact(&Int::from(4), q4_2, &Int::from(3), q4_2, q4_2)?;
    let r_mul = fixed_mul_round_ties_to_even(&Int::from(3), q4_2, &Int::from(3), q4_2, q4_2)?;
    let scale = QuantScale::Mx {
        block_size: 32,
        scale_type: ScaleCarrier::E8M0,
    };
    let seed = StochasticSeed::Const(0xCAFE_BABE);
    let rounding = QuantRounding::Stochastic { seed };
    let mx = QuantSpec::new(QuantElem::Fp4E2M1, scale, rounding)?;
    let mx_eb = mx.effective_bits_per_elem();
    let expected = format!(
        "({}, {}, {}, {mask}, {bf8_rejected}, {fp8_hash:?}, {}, {r_qrat}, {r_add}, {r_mul}, \
         {:?}, {}, {}, {}, {})",
        ca.diff(&cb).total_len(),
        ca.intersect(&cb).total_len(),
        ca.union(&cb).interval_count(),
        shift_round_ties_to_even(&Int::from(6), 2),
        mx.content_hash().to_hex(),
        mx_eb.num(),
        mx_eb.den(),
        mx.packed_storage_bytes(64).ok_or("mx bytes")?,
        stochastic_prng_u64(0xCAFE_BABE, &[3, 7, 11]),
    );
    // Rust == JIT surface value, with zero live RC objects after the run.
    assert_eq!(run_staged_jit("four_way_jit", FOUR_WAY_ENTRY)?, expected);

    // Kernel == Pre-PE JIT == Post-PE JIT == standalone AOT ELF.
    let ws = StagedWorkspace::new("four_way")?;
    let entry = ws.write_entry("four_way_entry.zed", FOUR_WAY_ENTRY)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(!loaded.has_errors(), "workspace load errors");
    let linked = link_workspace_to_source(&loaded);
    let (tag, oracle) = ("r8_selfhost_port_ty_core_4way", OracleConfig::default());
    let rep = verify_differential_with_mode(tag, &linked, &oracle, SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    let has_hash = rep.kernel_canonical.contains(&fp8_hash);
    assert!(has_hash, "kernel lost the Rust hash");
    let aot = rep.aot_size_bytes;
    assert!(aot < MAX_STANDALONE_AOT_BYTES, "AOT ELF {aot} B >= 1 MB");

    // Explicitly inspect stripped standalone ELF bytes, debug sections, and compiler symbols.
    let bin_path = ws.root.join("ty_core_aot_bin");
    let _built = build_workspace_aot(&entry, dot_pkg_config(), &BuildConfig::new(&bin_path))?;
    let elf = inspect_elf64(&fs::read(&bin_path)?)?;
    let total = elf.total_bytes;
    assert!(total < MAX_STANDALONE_AOT_BYTES, "ELF {total} B >= 1 MB");
    assert_eq!(elf.debug_bytes, 0, "stripped AOT ELF has debug bytes");
    let crates = ["zed_syntax", "zed_check", "cranelift"];
    let compiler = |n: &&str| crates.iter().any(|c| n.contains(c));
    let names = elf.defined.iter().map(|s| s.name.as_str());
    let bad_syms: Vec<&str> = names.filter(compiler).collect();
    assert!(bad_syms.is_empty(), "compiler symbols: {bad_syms:?}");
    Ok(())
}

#[test]
fn differential_parity_quant_and_intset_congruences() -> TestRes {
    // Rust reference values for QuantElem, FixedSpec, and QuantSpec.
    let elem_cnt = QuantElem::ALL.len();
    let fnuz_hash = QuantElem::Fp8E4M3Fnuz.content_hash().to_hex();
    let q1_15 = FixedSpec::signed(1, 15)?;
    let q_hash = q1_15.content_hash().to_hex();
    let q_wide = q1_15.mul_widened(FixedSpec::signed(8, 8)?)?;
    let q4_2 = FixedSpec::signed(4, 2)?;
    let r_sub = fixed_sub_exact(&Int::from(4), q4_2, &Int::from(3), q4_2, q4_2)?;
    let r_qneg = quantize_rat_ties_to_even(&Rat::new(Int::from(-5), Int::from(8))?, q4_2)?;
    let nv_scale = QuantScale::NvFp4 {
        block_size: 16,
        scale_type: ScaleCarrier::Fp8E4M3,
        outer_type: ScaleCarrier::F32,
    };
    let nv = QuantSpec::new(QuantElem::Fp4E2M1, nv_scale, QuantRounding::NearestEven)?;
    let grp_scale = QuantScale::Group {
        size: 64,
        scale_type: ScaleCarrier::F16,
        zero_point: ZeroPointMode::Asymmetric,
    };
    let grp = QuantSpec::new(QuantElem::I4, grp_scale, QuantRounding::ToZero)?;
    let nv_bytes = nv.packed_storage_bytes(32).ok_or("nv bytes")?;
    let grp_bytes = grp.packed_storage_bytes(64).ok_or("grp bytes")?;
    let grp_hash = grp.content_hash().to_hex();

    // Rust IntSet difference emptiness over congruence and interval domains.
    let dom = |lo: Option<i64>, m: i64, r: i64| {
        let iv = lo.map_or_else(Interval::top, |l| Interval::from_i64(l, l + 9));
        IntDomain::reduce(iv, Congruence::new(Int::from(m), Int::from(r)), None).ok_or("dom")
    };
    let c = |m, r| dom(None, m, r);
    let (top, w0) = (c(1, 0)?, dom(Some(0), 1, 0)?);
    let cases: [(Vec<IntDomain>, Vec<IntDomain>); 6] = [
        (vec![top.clone()], vec![c(2, 0)?, c(4, 1)?, c(4, 3)?]),
        (vec![top.clone()], vec![c(2, 0)?, c(4, 1)?]),
        (vec![top.clone()], vec![c(2, 0)?, c(3, 0)?, c(3, 1)?]),
        (vec![w0.clone()], vec![c(3, 0)?, c(3, 1)?, c(3, 2)?]),
        (vec![w0], vec![c(3, 0)?, dom(Some(2), 1, 0)?]),
        (vec![], vec![top]),
    ];
    // Each result is `"1"`/`"0"` or the refusal message, in Debug form.
    let diffs = cases
        .iter()
        .map(|(pos, neg)| match int_diff_is_empty(pos, neg) {
            Ok(v) => format!("{:?}", u8::from(v).to_string()),
            Err(e) => format!("{:?}", e.to_string()),
        });
    let diffs: Vec<String> = diffs.collect();

    let expected = format!(
        "({elem_cnt}, {fnuz_hash:?}, {q_hash:?}, {}, {}, {r_sub}, {r_qneg}, {nv_bytes}, {grp_bytes}, \
         {grp_hash:?}, {})",
        q_wide.int_bits,
        q_wide.frac_bits,
        diffs.join(", "),
    );

    let zed_src = r#"//! Differential parity driver for quant specs and int_set_diff congruences.
import domains.congruence.{cong_new};
import domains.core_rat.{rat_new};
import domains.interval.{iv_from_i64, iv_top};
import domains.product.{IntDomain, idom_reduce};
import types.error.{refusal_display};
import types.int_set_diff.{int_diff_is_empty};
import types.quant.{quant_all_elems, quant_hash_elem};
import types.quant.fixed.{FixedSpec, fixed_spec_content_hash, fixed_spec_mul_widened,
  fixed_spec_signed, fixed_sub_exact, quantize_rat_ties_to_even};
import types.quant.spec.{QuantSpec, quant_spec_content_hash, quant_spec_new};
import types.quant.spec.{quant_spec_packed_storage_bytes};

local empty_dom() -> IntDomain { IntDomain(interval: #empty, congruence: cong_new(1, 0), finite: #none) }
local dom_cong(m: int, r: int) -> IntDomain {
  match idom_reduce(iv_top(), cong_new(m, r), #none) { #none -> empty_dom(), d -> d }
}
local dom_window(lo: int) -> IntDomain {
  match idom_reduce(iv_from_i64(lo, lo + 9), cong_new(1, 0), #none) { #none -> empty_dom(), d -> d }
}
local diff_code(pos: [IntDomain], neg: [IntDomain]) -> Utf8String {
  match int_diff_is_empty(pos, neg) { #ok(v) -> if v { "1" } else { "0" }, #err(e) -> refusal_display(e) }
}
main() -> (
  int, Utf8String, Utf8String, int, int, int, int, int, int, Utf8String,
  Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String
) {
  q1 = FixedSpec(int_bits: 1, frac_bits: 0, signed: true);
  q1_15 = match fixed_spec_signed(1, 15) { #ok(s) -> s, #err(_) -> q1 };
  q8_8 = match fixed_spec_signed(8, 8) { #ok(s) -> s, #err(_) -> q1 };
  q4_2 = match fixed_spec_signed(4, 2) { #ok(s) -> s, #err(_) -> q1 };
  qw = match fixed_spec_mul_widened(q1_15, q8_8) { #ok(s) -> s, #err(_) -> q1 };
  r_sb = match fixed_sub_exact(4, q4_2, 3, q4_2, q4_2) { #ok(v) -> v, #err(_) -> -1 };
  r_qn = match quantize_rat_ties_to_even(rat_new(-5, 8), q4_2) { #ok(v) -> v, _ -> -1 };
  def_qs = QuantSpec(elem: #i8, scale: #none, rounding: #nearestEven);
  nv = match quant_spec_new(#fp4E2M1, #nvFp4(16, #fp8E4M3, #f32), #nearestEven) { #ok(s) -> s, _ -> def_qs };
  grp = match quant_spec_new(#i4, #group(64, #f16, #asymmetric), #toZero) { #ok(s) -> s, #err(_) -> def_qs };
  nv_b = match quant_spec_packed_storage_bytes(nv, 32) { #none -> -1, v -> v };
  grp_b = match quant_spec_packed_storage_bytes(grp, 64) { #none -> -1, v -> v }; top = dom_cong(1, 0);
  (
    quant_all_elems().len, quant_hash_elem(#fp8E4M3Fnuz).to_hex,
    fixed_spec_content_hash(q1_15).to_hex, qw.int_bits, qw.frac_bits, r_sb, r_qn,
    nv_b, grp_b, quant_spec_content_hash(grp).to_hex,
    diff_code([top], [dom_cong(2, 0), dom_cong(4, 1), dom_cong(4, 3)]),
    diff_code([top], [dom_cong(2, 0), dom_cong(4, 1)]),
    diff_code([top], [dom_cong(2, 0), dom_cong(3, 0), dom_cong(3, 1)]),
    diff_code([dom_window(0)], [dom_cong(3, 0), dom_cong(3, 1), dom_cong(3, 2)]),
    diff_code([dom_window(0)], [dom_cong(3, 0), dom_window(2)]),
    diff_code([], [top]),
  )
}
"#;
    assert_eq!(run_staged_jit("parity_quant_intset", zed_src)?, expected);
    Ok(())
}

#[test]
fn differential_parity_facet_registry_lattice_and_prelude() -> TestRes {
    // Rust reference values for the prelude registry, FacetId display, errors, and lattices.
    let reg = FacetRegistry::with_prelude();
    let id = |name: &str| reg.id_by_name(name).ok_or("prelude facet id");
    let def = |name: &str| reg.get_by_name(name).ok_or("prelude facet def");
    let mut ids = Vec::new();
    for name in ["units", "taint", "order", "bits", "stack"] {
        ids.push(id(name)?.to_string());
    }
    let units = id("units")?;
    let units_reds = reg.ordered_reduction_ids_for(units).len();
    // Same name, different content address: `taint` renamed to `units` must be refused.
    let mut reg2 = FacetRegistry::empty();
    reg2.register_facet(def("units")?.clone())?;
    let mut renamed = def("taint")?.clone();
    renamed.name = "units".into();
    let dup_err = reg2.register_facet(renamed).err().ok_or("dup ok")?;
    let empty_err = FiniteLattice::chain(Vec::new()).err().ok_or("empty ok")?;
    let chain = FiniteLattice::chain(vec!["lo".into(), "mid".into(), "hi".into()])?;
    let meet = match chain.meet(1, 2) {
        None => -2,
        Some(None) => -1,
        Some(Some(d)) => i64::from(d),
    };
    let flat = FiniteLattice::flat(vec!["a".into(), "b".into()], "top")?;
    let fa = flat.elem_index("a").ok_or("a")?;
    let fb = flat.elem_index("b").ok_or("b")?;
    let flat_join = flat.elem_name(flat.join(fa, fb)).ok_or("join")?;
    // `ReductionDef::id` for three user reductions over prelude facets.
    let red_hex = |of: &str, from: &str, (of_len, from_len), table| -> Result<_, Box<dyn Error>> {
        let name = format!("{of}_from_{from}");
        let (of, from) = (id(of)?, id(from)?);
        let input = ReductionDefInput {
            name,
            of,
            from,
            of_len,
            from_len,
            table,
        };
        Ok(ReductionDef::new(input)?.id.digest().to_hex())
    };
    let reds = [
        red_hex("units", "taint", (2, 3), vec![0, 1, 1, 0, 0, 1])?,
        red_hex("order", "bits", (1, 2), vec![0, 0])?,
        red_hex("stack", "units", (3, 1), vec![2, 1, 0])?,
    ]
    .join(",");
    // `FacetSet::canonical_digest` with one single slot, then with a multi slot holding two args.
    let t = def("taint")?.clone();
    let tags = FacetDef::new(FacetDefInput {
        name: "tags".into(),
        kind: t.kind,
        transfer_class: t.transfer_class,
        lattice: t.lattice,
        has_holds: t.has_holds,
        printed_form: t.printed_form,
        targets: t.targets,
        type_change: t.type_change,
        removable: false,
        repeatable: true,
    })?;
    let mut reg3 = FacetRegistry::with_prelude();
    let tags_id = reg3.register_facet(tags)?;
    let (origin, site) = (FacetOrigin::Written, None);
    let att = |facet_id, arg| FacetAttachment {
        facet_id,
        arg,
        origin,
        site,
    };
    let mut set = FacetSet::new();
    set.attach(&reg3, att(units, FacetArg::Str("m/s".into())), None)?;
    let single_hex = set.canonical_digest().to_hex();
    for tag in ["b", "a"] {
        set.attach(&reg3, att(tags_id, FacetArg::Atom(tag.into())), None)?;
    }
    let set_hexes = format!("{single_hex},{}", set.canonical_digest().to_hex());

    let expected = format!(
        "({PRELUDE_FACET_COUNT}, {}, {}, {:?}, {units_reds}, {}, {}, {:?}, {:?}, \
         {}, {}, {meet}, {}, {flat_join:?}, {}, {:?}, {reds:?}, {set_hexes:?})",
        reg.facet_count(),
        reg.reduction_count(),
        ids.join(","),
        language_defined_facts().len(),
        reg.lookup_lang_fact("assume").is_some(),
        dup_err.to_string(),
        empty_err.to_string(),
        chain.join(0, 2),
        chain.le(0, 1),
        chain.verify_laws().is_ok(),
        flat.verify_laws().is_ok(),
        FacetSet::new().canonical_digest().to_hex(),
    );

    let zed_src = r#"//! Differential parity driver for the facet registry, prelude, and finite lattices.
import types.facet.{facet_def_new, facet_error_display, facet_registry_empty,
  facet_registry_get_by_name, facet_registry_id_by_name, facet_registry_lookup_lang_fact,
  facet_registry_ordered_reduction_ids_for, facet_registry_register_facet,
  facet_registry_with_prelude, facet_set_attach, facet_set_canonical_digest, facet_set_new,
  language_defined_facts, lattice_verify_laws, prelude_facet_count, reduction_def_new};
import types.facet.arg.{FacetArg};
import types.facet.defs.{FacetDef, FacetDefInput, ReductionDefInput};
import types.facet.facet_set_types.{FacetAttachment};
import types.facet.facet_set.{FacetSet};
import types.facet.lattice.{lattice_chain, lattice_elem_index, lattice_elem_name, lattice_flat,
  lattice_join, lattice_le, lattice_meet, lattice_trivial};
import types.facet.registry.{FacetRegistry, facet_registry_facet_count, facet_registry_reduction_count};
import types.facet.types.{FacetId, facet_id_display};

local red_hex(reg: FacetRegistry, of: Utf8String, from: Utf8String, of_len: int, from_len: int,
  table: [int]) -> Utf8String {
  match facet_registry_id_by_name(reg, of) { #none -> "?", o -> match facet_registry_id_by_name(reg, from) {
    #none -> "?",
    f -> match reduction_def_new(ReductionDefInput(name: of ++ "_from_" ++ from, of: o, from: f,
      of_len: of_len, from_len: from_len, table: table)) {
      #ok(red) -> red.id.digest.to_hex, #err(e) -> facet_error_display(e),
    },
  } }
}
local add(set: FacetSet, reg: FacetRegistry, id: FacetId, arg: FacetArg) -> FacetSet {
  att = FacetAttachment(facet_id: id, arg: arg, origin: #written, site: #none);
  match facet_set_attach(set, reg, att, #none) { #ok(o) -> o.set, #err(_) -> facet_set_new() }
}
local set_hexes(reg: FacetRegistry, units: FacetId, t: FacetDef) -> Utf8String {
  input = FacetDefInput(name: "tags", kind: t.kind, transfer_class: t.transfer_class,
    lattice: t.lattice, has_holds: t.has_holds, printed_form: t.printed_form, targets: t.targets,
    type_change: t.type_change, removable: false, repeatable: true);
  match facet_def_new(input) {
    #err(e) -> facet_error_display(e),
    #ok(d) -> match facet_registry_register_facet(reg, d) {
      #err(e) -> facet_error_display(e), #ok(out) -> facet_set_hexes(out.registry, units, out.id),
    },
  }
}
local facet_set_hexes(reg: FacetRegistry, units: FacetId, tags: FacetId) -> Utf8String {
  s1 = add(facet_set_new(), reg, units, #str("m/s"));
  s2 = add(add(s1, reg, tags, #atom("b")), reg, tags, #atom("a"));
  facet_set_canonical_digest(s1).to_hex ++ "," ++ facet_set_canonical_digest(s2).to_hex
}
local id_str(reg: FacetRegistry, name: Utf8String) -> Utf8String {
  match facet_registry_id_by_name(reg, name) { #none -> "?", id -> facet_id_display(id) }
}
main() -> (
  int, int, int, Utf8String, int, int, bool, Utf8String, Utf8String,
  int, bool, int, bool, Utf8String, bool, Utf8String, Utf8String, Utf8String
) {
  reg = facet_registry_with_prelude();
  reds = red_hex(reg, "units", "taint", 2, 3, [0, 1, 1, 0, 0, 1]) ++ ","
    ++ red_hex(reg, "order", "bits", 1, 2, [0, 0]) ++ "," ++ red_hex(reg, "stack", "units", 3, 1, [2, 1, 0]);
  set_hx = match facet_registry_id_by_name(reg, "units") {
    #none -> "?",
    u -> match facet_registry_get_by_name(reg, "taint") { #none -> "?", t -> set_hexes(reg, u, t) },
  };
  ids = id_str(reg, "units") ++ "," ++ id_str(reg, "taint") ++ "," ++ id_str(reg, "order")
    ++ "," ++ id_str(reg, "bits") ++ "," ++ id_str(reg, "stack");
  units_reds = match facet_registry_id_by_name(reg, "units") {
    #none -> -1, id -> facet_registry_ordered_reduction_ids_for(reg, id).len,
  };
  dup_err = match facet_registry_get_by_name(reg, "units") {
    #none -> "",
    units -> match facet_registry_get_by_name(reg, "taint") {
      #none -> "",
      taint -> match facet_registry_register_facet(facet_registry_empty(), units) {
        #err(_) -> "",
        #ok(out) -> match facet_registry_register_facet(out.registry, taint with { name = "units" }) {
          #ok(_) -> "", #err(e) -> facet_error_display(e),
        },
      },
    },
  };
  empty_err = match lattice_chain([]) { #ok(_) -> "", #err(e) -> facet_error_display(e) };
  chain = match lattice_chain(["lo", "mid", "hi"]) { #ok(l) -> l, #err(_) -> lattice_trivial("x") };
  meet = match lattice_meet(chain, 1, 2) { #none -> -2, #empty -> -1, #elem(d) -> d };
  flat = match lattice_flat(["a", "b"], "top") { #ok(l) -> l, #err(_) -> lattice_trivial("x") };
  fa = match lattice_elem_index(flat, "a") { #none -> -1, i -> i };
  fb = match lattice_elem_index(flat, "b") { #none -> -1, i -> i };
  flat_join = match lattice_elem_name(flat, lattice_join(flat, fa, fb)) { #none -> "", n -> n };
  has_assume = match facet_registry_lookup_lang_fact(reg, "assume") { #none -> false, _ -> true };
  chain_ok = match lattice_verify_laws(chain) { #ok -> true, #err(_) -> false };
  flat_ok = match lattice_verify_laws(flat) { #ok -> true, #err(_) -> false };
  (
    prelude_facet_count(), facet_registry_facet_count(reg), facet_registry_reduction_count(reg), ids,
    units_reds, language_defined_facts().len, has_assume, dup_err, empty_err,
    lattice_join(chain, 0, 2), lattice_le(chain, 0, 1), meet, chain_ok, flat_join, flat_ok,
    facet_set_canonical_digest(facet_set_new()).to_hex, reds, set_hx,
  )
}
"#;
    assert_eq!(run_staged_jit("parity_facet", zed_src)?, expected);
    Ok(())
}

#[test]
fn differential_parity_float_endpoint_display() -> TestRes {
    use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64};
    use zed_types::float_domain::format_float_endpoint;
    // Specials, subnormal/binade edges, long fixed-notation values, random bits, f16/bf16 sweeps.
    let edges = "0 8000000000000000 7FF0000000000000 FFF0000000000000 7FF8000000000000 1 \
                 000FFFFFFFFFFFFF 0010000000000000 7FEFFFFFFFFFFFFF";
    let mut f64_bits: Vec<u64> = edges
        .split_whitespace()
        .map(|h| u64::from_str_radix(h, 16))
        .collect::<Result<_, _>>()?;
    f64_bits.extend([0.1f64, 1e23, -1.5, 1e21, 1.0].map(f64::to_bits));
    let mut cases: Vec<(&str, u64)> = f64_bits.into_iter().map(|b| ("f64", b)).collect();
    let mut x: u64 = 0x9E37_79B9_7F4A_7C15;
    for i in 0..400usize {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        cases.push([("f64", x), ("f32", x >> 32)][i % 2]);
    }
    for b in (0..0x1_0000u64).step_by(61) {
        cases.extend([("f16", b), ("bf16", b)]);
    }
    let mut rust = Vec::new();
    for &(kind, b) in &cases {
        rust.push(match kind {
            "f64" => format_float_endpoint(CanonF64::from_bits(b)),
            "f32" => format_float_endpoint(CanonF32::from_bits(u32::try_from(b)?)),
            "f16" => format_float_endpoint(CanonF16::from_bits(u16::try_from(b)?)),
            _ => format_float_endpoint(CanonBf16::from_bits(u16::try_from(b)?)),
        });
    }
    let kinds: Vec<String> = cases.iter().map(|(k, _)| format!("#{k}")).collect();
    let bits: Vec<String> = cases.iter().map(|(_, b)| b.to_string()).collect();
    let zed_src = format!(
        "//! Differential parity driver for float endpoint formatting.\n\
         import types.core_rt.fmt_num.{{join_strs}};\n\
         import types.float_domain.{{FloatKind}};\n\
         import types.float_domain_ops.{{format_float_endpoint}};\n\n\
         main() -> Utf8String {{\n  kinds: [FloatKind] = [{}];\n  bits: [int] = [{}];\n  join_strs(loop {{\n\
         \x20   initial i = 0; initial .out: [Utf8String] = []; while i < bits.len; i' = i + 1;\n\
         \x20   k = kinds[i] else #outOfBounds -> #f64; b = bits[i] else #outOfBounds -> 0;\n\
         \x20   out' = out.push(format_float_endpoint(k, b));\n  }}.out, \"|\")\n}}\n",
        kinds.join(", "),
        bits.join(", "),
    );
    let expected = format!("{:?}", rust.join("|"));
    assert_eq!(run_staged_jit("parity_float_endpoint", &zed_src)?, expected);
    Ok(())
}

/// Scaling driver: `union_members(k)` builds `k` distinct atoms and returns the member count of
/// their `ty_union`. `main` keeps `union_members` reachable in the residual module.
const UNION_SCALING_ENTRY: &str = r#"//! Scaling driver for `ty_union` over `k` distinct atoms.
import types.arena.{ty_arena_get, ty_arena_new, ty_atom};
import types.arena_node.{TypeId};
import types.arena_ops.{ty_union};
union_members(k: int) -> int {
  st = loop {
    initial i = 0; initial .ar = ty_arena_new(); initial .ids: [TypeId] = []; while i < k;
    r = ty_atom(ar, 1000 + i); ar' = r.arena; ids' = ids.push(r.id); i' = i + 1;
  };
  u = ty_union(st.ar, st.ids);
  match ty_arena_get(u.arena, u.id) { #union(ms) -> ms.len, _ -> -1 }
}
main() -> int { union_members(4) }
"#;

#[test]
fn arena_union_scales_linearly_from_k2048_to_k4096() -> TestRes {
    let ws = StagedWorkspace::new("union_scaling")?;
    let entry = ws.write_entry("union_scaling.zed", UNION_SCALING_ENTRY)?;
    let cw = compile_workspace_file(&entry, dot_pkg_config())?;
    let unit = cw.require_compiled()?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let config = JitConfig {
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, config)?;
    let sym = unit.interner.get("union_members").ok_or("no sym")?;
    let mut rt = RtContext::new(RunConfig::default().stack_limit);
    // Only execution is timed. Sizes alternate so outside load hits both alike; best of 3 each.
    let mut run_secs = |k: i64| -> Result<f64, Box<dyn Error>> {
        let t0 = Instant::now();
        let out = jit.call_by_name_owned(sym, &mut rt, &[&OwnedWord::int(k)])?;
        let secs = t0.elapsed().as_secs_f64();
        let members = out.as_ref(&rt.heap).ok().and_then(|w| w.as_int());
        rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
        assert_eq!(members, Some(k), "`ty_union` of {k} atoms lost members");
        Ok(secs)
    };
    let (mut t_small, mut t_large) = (f64::INFINITY, f64::INFINITY);
    for _ in 0..3 {
        t_small = t_small.min(run_secs(2048)?);
        t_large = t_large.min(run_secs(4096)?);
    }
    let live = rt.heap.live_objects();
    assert_eq!(live, 0, "Perceus RC leak in `union_members`");
    // Linear work roughly doubles from K=2048 to K=4096; allow up to 3x for timing noise.
    let ratio = t_large / t_small;
    eprintln!("ty_union K=2048: {t_small:.4}s, K=4096: {t_large:.4}s, ratio {ratio:.2}");
    assert!(ratio < 3.0, "`ty_union` time ratio {ratio:.2} >= 3.0");
    Ok(())
}
