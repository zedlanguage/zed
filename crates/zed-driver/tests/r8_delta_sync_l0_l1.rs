//! Mechanical post-Wave-2 & post-Phase-C-audit selfhost delta-sync differential parity,
//! hygiene, fail-closed negative-control, and 4-way `< 1 MB` stripped AOT ELF verification
//! across all six L0/L1 crates (`span`, `ds`, `num`, `intern`, `domains`, `kernel`).
#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_domains::injective::{InjectivityOutcome, KeyDomain, KeyExpr, check_injective};
use zed_domains::shapes::{AffineSize, ShapeUnifier, SizeExpr};
use zed_domains::units::{UnitDef, UnitError, build_prelude_registry, parse_unit_text};
use zed_domains::{
    Bound, CmpOp, Congruence, DiffConstraint, DiffGraph, DiffSolution, Guard, IntDomain, Interval,
    LinearConstraint, LinearTerm, PreimageOutcome, RefusalKind, ScalarDomain, VarId, WtoConfig,
    WtoCtxLattice, guard_to_linear, guard_to_utvpi, narrow_guards, solve_wto, solve_wto_with_ctx,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, discover_zed_files, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    verify_differential_with_mode,
};
use zed_ds::{DenseMap, DiGraph, DiGraphBuilder, NodeId};
use zed_hash::Digest;
use zed_intern::{Interner, SymId, SymMap, SymSet};
use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, FuncMemoTable, MemoryPorts, PortOp, Prim, Term,
    TermArena, Value, free_vars, term_node_digest_with_interner,
};
use zed_num::{Int, Rat, parse_f64_str, parse_int_str, rat_to_f32_round, rat_to_f64_round};
use zed_span::{FileId, LineIndex};
use zed_syntax::ast::Decl;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

const MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n\
cprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";

const L0_L1_CRATES: [&str; 8] = [
    "span", "hash", "ds", "num", "intern", "diag", "domains", "kernel",
];

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        static SEQ: AtomicU64 = AtomicU64::new(1);
        let dir = std::env::temp_dir().join(format!(
            "zed_r8_delta_sync_{tag}_{}_{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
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

fn copy_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for ent in fs::read_dir(src)? {
        let ent = ent?;
        let to = dst.join(ent.file_name());
        if ent.file_type()?.is_dir() {
            copy_tree(&ent.path(), &to)?;
        } else {
            fs::copy(ent.path(), &to)?;
        }
    }
    Ok(())
}

fn link_packages(tag: &str, pkgs: &[&str], entry_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.path().join("zed.manifest"), MANIFEST)?;
    let selfhost = repo_root().join("zed/selfhost");
    for pkg in pkgs {
        copy_tree(&selfhost.join(pkg), &tmp.path().join(pkg))?;
    }
    let entry = tmp.path().join("entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    assert!(
        !ws.has_errors(),
        "[{tag}] workspace load failed:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    Ok(link_workspace_to_source(&ws))
}

fn assert_jit_parity(
    tag: &str,
    linked: &str,
    expected: &str,
) -> Result<zed_driver::CompiledUnit, Box<dyn Error>> {
    let unit =
        compile_source_with_mode(tag, linked, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile errors/warnings:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "[{tag}] JIT leaked heap objects");
    assert_eq!(jit_out.canonical, expected, "[{tag}] run_jit mismatch");
    Ok(unit)
}

fn assert_4way_elf_and_zero_leaks(tag: &str, linked: &str, expected: &str) -> TestRes {
    let unit = assert_jit_parity(tag, linked, expected)?;
    let rep = verify_differential_with_mode(
        tag,
        linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(
        [
            rep.kernel_canonical.as_str(),
            rep.jit_pre_pe_canonical.as_str(),
            rep.jit_post_pe_canonical.as_str(),
            rep.aot_canonical.as_str(),
        ],
        [expected; 4],
        "[{tag}] 4-way mismatch"
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let tmp = TempDirGuard::new(&format!("aot_{tag}"))?;
    let elf_path = tmp.path().join(format!("{tag}.elf"));
    let _art = build_aot(&unit, &BuildConfig::new(&elf_path))?;
    let elf_bytes = fs::read(&elf_path)?;
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    assert_eq!(inspect_elf64(&elf_bytes)?.debug_bytes, 0);
    Ok(())
}

fn iv_closed_i64(lo: i64, hi: i64) -> Interval {
    Interval::closed(Bound::Finite(Int::from(lo)), Bound::Finite(Int::from(hi)))
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct CtxInt(i64);

impl WtoCtxLattice<Vec<u32>> for CtxInt {
    fn bottom(_: &mut Vec<u32>) -> Self {
        Self(-1)
    }
    fn is_leq(&self, other: &Self, _: &mut Vec<u32>) -> bool {
        self.0 <= other.0
    }
    fn join(&self, other: &Self, _: &mut Vec<u32>) -> Self {
        Self(self.0.max(other.0))
    }
    fn widen_with(&self, next: &Self, lm: &[Int], _r: usize, _: &mut Vec<u32>) -> Self {
        if next.0 <= self.0 {
            *self
        } else {
            Self(
                lm.iter()
                    .filter_map(Int::to_i64)
                    .find(|&x| x >= next.0)
                    .unwrap_or(100),
            )
        }
    }
    fn on_update(node: NodeId, _v: &Self, ctx: &mut Vec<u32>) {
        ctx.push(node.0);
    }
}

#[test]
fn hygiene_canon_fmt_and_limits_all_synced_zed_files() -> TestRes {
    let base = repo_root().join("zed/selfhost");
    let banned = [
        concat!("TO", "DO"),
        concat!("FIX", "ME"),
        concat!("/ho", "me/"),
        concat!("/Use", "rs/"),
    ];
    let mut files = Vec::new();
    for krate in L0_L1_CRATES {
        files.extend(discover_zed_files(&base.join(krate))?);
    }
    assert!(
        files.len() >= 365,
        "expected >= 365 synced L0/L1 .zed files, got {}",
        files.len()
    );
    let mut violations = Vec::new();
    for (idx, abs) in files.iter().enumerate() {
        let rel = abs.strip_prefix(&base)?.to_string_lossy().into_owned();
        let src = fs::read_to_string(abs)?;
        let fid = FileId(u32::try_from(idx + 1)?);
        let fmt = format_source_canonical_with_mode(fid, &src, SyntaxMode::DotAssign)
            .map_err(|e| format!("{rel}: {e:?}"))?;
        let fmt2 = format_source_canonical_with_mode(fid, &fmt.formatted, SyntaxMode::DotAssign)
            .map_err(|e| format!("{rel}: re-format {e:?}"))?;
        if src != fmt.formatted || fmt.formatted != fmt2.formatted {
            violations.push(format!("{rel}: CanonFmt(DotAssign) drift/non-idempotent"));
        }
        if !src.starts_with("//!") || src.lines().count() > 500 {
            violations.push(format!("{rel}: missing //! or LOC > 500"));
        }
        if banned.iter().any(|t| src.contains(t))
            || (!rel.ends_with("diag_catalog_part3.zed") && src.contains("else _ ->"))
        {
            violations.push(format!("{rel}: banned token or wildcard `else _ ->`"));
        }
        if let Some((ln, line)) = src
            .lines()
            .enumerate()
            .find(|(_, l)| l.chars().count() > 110)
        {
            violations.push(format!("{rel}:{}: > 110 cols: {line}", ln + 1));
        }
        let mut it = Interner::new();
        let parsed = parse_module_with_mode(fid, &src, &mut it, SyntaxMode::DotAssign);
        if !parsed.errors.is_empty() {
            violations.push(format!("{rel}: parse errors {:?}", parsed.errors));
        }
        for did in parsed.top_decls {
            if let Some(Decl::Function { name, .. }) = parsed.arena.decl(did) {
                let sp = parsed.arena.decl_span(did).ok_or("span")?;
                let fl = src[sp.start.as_usize()..sp.end.as_usize()].lines().count();
                if fl > 80 {
                    violations.push(format!(
                        "{rel}::{}: fn LOC {fl} > 80",
                        it.resolve(*name).unwrap_or("?")
                    ));
                }
            }
        }
    }
    assert!(
        violations.is_empty(),
        "L0/L1 hygiene violations:\n{}",
        violations.join("\n")
    );
    Ok(())
}

#[test]
fn differential_l0_span_ds_num_intern_deltas_and_4way_parity() -> TestRes {
    assert_eq!(
        LineIndex::new("ab\ncd").line_byte_range("ab\ncdEXTRA", 2),
        Some((3, 5))
    );
    let mut r_dm: DenseMap<u32, i32> = DenseMap::new();
    assert_eq!(r_dm.insert(u32::MAX, 42), None);
    assert!(r_dm.is_empty() && r_dm.insert(0, 7).is_none());
    let mut r_gb = DiGraphBuilder::new();
    r_gb.add_edge(NodeId(0), NodeId(u32::MAX));
    r_gb.add_edge(NodeId(0), NodeId(u32::MAX - 1));
    r_gb.add_edge(NodeId(u32::MAX - 1), NodeId(0));
    assert_eq!(r_gb.build().node_count(), 0);
    assert_eq!(DiGraph::default().node_count(), 0);

    let r_big = "123456789012345678901234567890";
    assert_eq!(
        parse_int_str(r_big).map(|n| n.to_string()),
        Some(r_big.to_owned())
    );
    assert_eq!(parse_int_str("-00000000000000000000"), Some(Int::zero()));
    for bad in ["", "-", "+", " 5", "5 ", "0x1F", "1_000", "3.5", "abc"] {
        assert_eq!(parse_int_str(bad), None);
    }
    assert_eq!(
        parse_f64_str("-0.0").map(f64::to_bits),
        Some((-0.0_f64).to_bits())
    );
    assert_eq!(
        parse_f64_str("-1e-400").map(f64::to_bits),
        Some((-0.0_f64).to_bits())
    );
    assert_eq!(parse_f64_str("1.7976931348623157e308"), Some(f64::MAX));
    for bad in [
        "", "-", ".", " 1.0", "1.0 ", "1e", "1e+", "NaN", "inf", "-inf", "1e999", "1e309", "abc",
    ] {
        assert_eq!(parse_f64_str(bad), None);
    }
    let big2 = Int::from(2i64)
        .pow_checked(&Int::from(20_000i64), 1 << 20)
        .map_err(|e| format!("{e:?}"))?;
    let tiny_neg = Rat::new(Int::from(-1i64), big2.clone()).map_err(|e| format!("{e:?}"))?;
    let giant_pos = Rat::new(big2, Int::one()).map_err(|e| format!("{e:?}"))?;
    assert_eq!(rat_to_f64_round(&tiny_neg).to_bits(), (-0.0_f64).to_bits());
    assert_eq!(rat_to_f32_round(&tiny_neg).to_bits(), (-0.0_f32).to_bits());
    assert_eq!(rat_to_f64_round(&giant_pos), f64::INFINITY);
    assert_eq!(rat_to_f32_round(&giant_pos), f32::INFINITY);

    let mut r_sm: SymMap<i32> = SymMap::new();
    assert_eq!(r_sm.insert(SymId(u32::MAX), 1), None);
    assert!(r_sm.is_empty());
    let mut r_ss = SymSet::new();
    assert!(!r_ss.insert(SymId(u32::MAX)) && r_ss.is_empty());

    let entry_sdi = r#"//! L0 span/ds/intern delta-sync 4-way differential probe.
import span.line_index.{line_index_new};
import span.utf8.{clamp_source_len, clamp_source_len_bytes};
import ds.dense_map.{dense_map_get, dense_map_insert, dense_map_is_empty, dense_map_new, dense_str_map_insert, dense_str_map_len, dense_str_map_new};
import ds.graph.{checked_digraph_add_node, checked_digraph_capacity, digraph_builder_add_edge, digraph_builder_build, digraph_builder_new, digraph_default, digraph_node_count, max_digraph_nodes};
import ds.id.{node_id, u32_max};
import intern.interner.{SymId, interner_intern, interner_new};
import intern.spelling.buckets.{ordered_buckets_head, ordered_buckets_insert, ordered_buckets_new, ordered_buckets_remove, spelling_key_folded};
import intern.sym_map.{sym_map_insert, sym_map_is_empty, sym_map_new, sym_str_map_insert, sym_str_map_new};
import intern.sym_set.{sym_set_insert, sym_set_is_empty, sym_set_new};
local check_span_delta() -> bool {
  u = "aα😀b";
  clamp_source_len("abc", 10) == 3 && clamp_source_len("abc", 0) == 0 && clamp_source_len(u, 2) == 1
    && clamp_source_len(u, 3) == 3 && clamp_source_len(u, 5) == 3 && clamp_source_len(u, 7) == 7
    && clamp_source_len("a\r\nb", 2) == 1 && clamp_source_len("a\r\nb", 3) == 3
    && clamp_source_len("\r\n", 1) == 0 && clamp_source_len("a\rb", 2) == 2 && clamp_source_len_bytes("a\r\nb".bytes(), 2) == 1
    && match line_index_new("ab\ncd").line_byte_range("ab\ncdEXTRA", 2) { #none -> false, (s, e) -> s == 3 && e == 5 }
}
local check_ds_delta() -> bool {
  (dm1, p0) = dense_map_insert(dense_map_new(), u32_max(), 42); (dm2, p1) = dense_map_insert(dm1, 0, 7);
  (sm1, p2) = dense_str_map_insert(dense_str_map_new(), u32_max(), "bad");
  dm_ok = match p0 { #none -> true, _ -> false } && match p1 { #none -> true, _ -> false } && match p2 { #none -> true, _ -> false }
    && dense_map_is_empty(dm1) && (dense_map_get(dm2, 0) else #none -> -1) == 7 && dense_str_map_len(sm1) == 0;
  a_ok = match checked_digraph_add_node(u32_max() - 2) { #capacityOverflow(_) -> false, #nodeOutOfBounds(_, _) -> false, n -> n == u32_max() - 2 };
  a_err = match checked_digraph_add_node(u32_max() - 1) { #capacityOverflow(_) -> true, _ -> false };
  c_ok = match checked_digraph_capacity(max_digraph_nodes(), 0) { #capacityOverflow(_) -> false, #nodeOutOfBounds(_, _) -> false, b -> b };
  c_err = match checked_digraph_capacity(u32_max(), 0) { #capacityOverflow(_) -> true, _ -> false };
  b2 = digraph_builder_add_edge(digraph_builder_add_edge(digraph_builder_add_edge(digraph_builder_new(), node_id(0), node_id(u32_max())), node_id(0), node_id(u32_max() - 1)), node_id(u32_max() - 1), node_id(0));
  dm_ok && a_ok && a_err && c_ok && c_err && digraph_node_count(digraph_builder_build(b2)) == 0 && digraph_node_count(digraph_default()) == 0
}
local check_intern_delta() -> bool {
  (sm1, q0) = sym_map_insert(sym_map_new(), SymId(raw: u32_max()), 1);
  (ssm1, q1) = sym_str_map_insert(sym_str_map_new(), SymId(raw: u32_max()), "x");
  (ss1, added) = sym_set_insert(sym_set_new(), SymId(raw: u32_max()));
  sent_ok = match q0 { #none -> true, _ -> false } && match q1 { #none -> true, _ -> false } && sym_map_is_empty(sm1) && ssm1.len == 0 && !added && sym_set_is_empty(ss1);
  names = ["m_00", "a_01", "z_02", "f_03", "q_04", "b_05", "y_06", "k_07", "d_08", "w_09", "c_10", "x_11", "h_12", "r_13", "e_14", "t_15"];
  key = spelling_key_folded(4, 0x12345678);
  built = loop i {
    initial .it = interner_new(); initial .syms: [SymId] = []; initial .ob = ordered_buckets_new(); initial .ok = true; while i < names.len;
    (it1, s) = interner_intern(it, names[i] else #outOfBounds -> ""); ob1 = ordered_buckets_insert(ob, it1, key, s);
    it' = it1; syms' = syms.push(s); ob' = ob1;
    ok' = ok && match ordered_buckets_head(ob1, key) { #none -> false, hd -> hd.count == i + 1 && hd.min_sym.raw == 0 && hd.max_sym.raw == i };
  };
  rem_ord = [0, 15, 1, 14, 7, 13, 2, 12, 3, 11, 4, 10, 5, 9, 6, 8];
  removed = loop step {
    initial .ob = built.ob; initial .alive: [bool] = [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true];
    initial .ok = built.ok; while step < rem_ord.len;
    idx = rem_ord[step] else #outOfBounds -> 0;
    ob1 = ordered_buckets_remove(ob, built.it, key, built.syms[idx] else #outOfBounds -> SymId(raw: 0));
    al1: [bool] = if idx >= 0 && idx < alive.len then (alive.set(idx, false) else #outOfBounds -> []) else alive;
    exp = loop k { initial .cnt = 0; initial .mn = 999; initial .mx = -1; while k < al1.len; if al1[k] else #outOfBounds -> false { cnt' = cnt + 1; if k < mn { mn' = k; }; if k > mx { mx' = k; }; }; };
    step_ok = if exp.cnt == 0 { match ordered_buckets_head(ob1, key) { #none -> true, _ -> false } } else { match ordered_buckets_head(ob1, key) { #none -> false, hd -> hd.count == exp.cnt && hd.min_sym.raw == exp.mn && hd.max_sym.raw == exp.mx } };
    ob' = ob1; alive' = al1; ok' = ok && step_ok;
  };
  sent_ok && removed.ok
}
main() -> int = (if check_span_delta() then 1 else 0) + (if check_ds_delta() then 10 else 0) + (if check_intern_delta() then 100 else 0);
"#;
    let entry_num = r#"//! L0 num delta-sync 4-way differential probe.
import num.convert_cast.{parse_f64_str, parse_int_str, rat_to_f32_round_bits, rat_to_f64_round};
import num.float.{F32_POS_INF_BITS, F32_SIGN_MASK, F64_POS_INF_BITS, f64_to_bits};
import num.int.{int_eq, int_from_zed, int_is_zero, int_neg, int_one, int_to_string, int_zero};
import num.int.ops.{int_pow2};
import num.rat.{rat_new, rat_zero};
main() -> int {
  big = "123456789012345678901234567890";
  i_ok = int_is_zero(parse_int_str("-0") else #none -> int_one()) && int_is_zero(parse_int_str("-00000000000000000000") else #none -> int_one())
    && int_eq(parse_int_str("+007") else #none -> int_zero(), int_from_zed(7)) && int_to_string(parse_int_str(big) else #none -> int_zero()) == big
    && int_to_string(parse_int_str("-" ++ big) else #none -> int_zero()) == "-" ++ big;
  bad_ints = ["", "-", "+", " 5", "5 ", "0x1F", "1_000", "3.5", "abc"];
  i_rej = loop i { initial .ok = true; while ok && i < bad_ints.len; ok' = match parse_int_str(bad_ints[i] else #outOfBounds -> "bad") { #none -> true, _ -> false }; }.ok;
  neg0 = shl(1, 63);
  f_ok = (parse_f64_str("0.5") else #none -> 0.0) == 0.5 && (parse_f64_str("-12.25") else #none -> 0.0) == -12.25
    && (parse_f64_str("+1e3") else #none -> 0.0) == 1000.0 && (parse_f64_str(".5") else #none -> 0.0) == 0.5
    && (parse_f64_str("1" ++ loop i { initial .z = ""; while i < 200; z' = z ++ "0"; }.z ++ "e-200") else #none -> 0.0) == 1.0
    && f64_to_bits(parse_f64_str("-0.0") else #none -> 1.0) == neg0 && f64_to_bits(parse_f64_str("-1e-400") else #none -> 1.0) == neg0
    && (parse_f64_str("1.7976931348623157e308") else #none -> 0.0) > 1.79e308;
  bad_fs = ["", "-", ".", " 1.0", "1.0 ", "1e", "1e+", "NaN", "inf", "-inf", "1e999", "1e309", "abc"];
  f_rej = loop i { initial .ok = true; while ok && i < bad_fs.len; ok' = match parse_f64_str(bad_fs[i] else #outOfBounds -> "bad") { #none -> true, _ -> false }; }.ok;
  p2k = int_pow2(20000); tn = rat_new(int_neg(int_one()), p2k) else #divByZero -> rat_zero(); gp = rat_new(p2k, int_one()) else #divByZero -> rat_zero();
  r_ok = f64_to_bits(rat_to_f64_round(tn)) == neg0 && rat_to_f32_round_bits(tn) == F32_SIGN_MASK
    && f64_to_bits(rat_to_f64_round(gp)) == F64_POS_INF_BITS && rat_to_f32_round_bits(gp) == F32_POS_INF_BITS;
  if i_ok && i_rej && f_ok && f_rej && r_ok then 1 else 0
}"#;
    let linked_sdi = link_packages("l0_sdi_deltas", &["span", "ds", "intern"], entry_sdi)?;
    assert_4way_elf_and_zero_leaks("l0_sdi_deltas", &linked_sdi, "int:111")?;
    let linked_num = link_packages("l0_num_deltas", &["num"], entry_num)?;
    assert_4way_elf_and_zero_leaks("l0_num_deltas", &linked_num, "int:1")
}

#[test]
fn differential_domains_core_deltas_and_4way_parity() -> TestRes {
    let (mut dg, mut bt) = (DiffGraph::new(3), DiffGraph::new(3));
    for (u, v, w) in [(0, 1, 3), (1, 0, -3), (1, 2, 2), (2, 1, -2), (0, 2, 5)] {
        dg.add(DiffConstraint::diff(VarId(u), VarId(v), Int::from(w)))?;
    }
    for (u, v, w) in [(0, 1, 4), (1, 0, 0), (1, 2, 3), (2, 1, -1)] {
        bt.add(DiffConstraint::diff(VarId(u), VarId(v), Int::from(w)))?;
    }
    assert!(
        matches!(dg.solve()?, DiffSolution::Sat { .. })
            && matches!(bt.solve()?, DiffSolution::Sat { .. })
    );
    let lt = |v, c| LinearTerm {
        var: VarId(v),
        coeff: Rat::from_int(Int::from(c)),
    };
    let vcv = |x, y| Guard::VarCmpVar {
        x: VarId(x),
        op: CmpOp::Le,
        y: VarId(y),
    };
    let lc = LinearConstraint::new(
        vec![lt(0, 2), lt(1, 1), lt(2, 1)],
        CmpOp::Eq,
        Rat::from_int(Int::from(12)),
    );
    let guards = vec![vcv(0, 1), vcv(1, 2), vcv(2, 0), Guard::Linear(lc.clone())];
    assert_eq!(guard_to_linear(&guards[3]), Some(lc));
    assert_eq!(guard_to_utvpi(&guards[0]).len(), 1);
    let env = vec![ScalarDomain::int_interval(iv_closed_i64(0, 10)); 3];
    let PreimageOutcome::Narrowed(r_nar) = narrow_guards(&env, &guards)? else {
        return Err("expected Narrowed".into());
    };
    assert_eq!(r_nar[0], ScalarDomain::int_interval(iv_closed_i64(0, 6)));
    let cfg_w = WtoConfig::new()
        .with_landmarks(vec![Int::from(10), Int::from(5), Int::from(10)])
        .with_widen_delay(1)
        .with_narrowing(false);
    assert_eq!(cfg_w.landmarks(), &[Int::from(5), Int::from(10)]);
    let g_loop = DiGraph::from_edges(2, &[(NodeId(0), NodeId(1)), (NodeId(1), NodeId(0))]);
    let r_wto = solve_wto(&g_loop, NodeId(0), cfg_w.clone(), |n, _, st| {
        if n == NodeId(0) {
            Interval::singleton(Int::from(0)).join(&st[1])
        } else {
            st[0]
                .meet(&iv_closed_i64(0, 4))
                .add(&Interval::singleton(Int::from(1)))
        }
    })?;
    assert_eq!(
        (r_wto.narrowings, &r_wto.states[0]),
        (0, &iv_closed_i64(0, 5))
    );
    let mut r_ctx_log: Vec<u32> = Vec::new();
    let r_ctx_rep = solve_wto_with_ctx::<CtxInt, _, _>(
        &g_loop,
        NodeId(0),
        &mut r_ctx_log,
        &cfg_w,
        |n, _, st, _| {
            if n == NodeId(0) {
                CtxInt(0_i64.max(st[1].0))
            } else if st[0].0 < 0 {
                CtxInt(-1)
            } else {
                CtxInt(st[0].0.min(4) + 1)
            }
        },
    )?;
    assert!(r_ctx_rep.states[0] == CtxInt(5) && !r_ctx_log.is_empty());

    let entry = r#"//! Domains core delta-sync 4-way differential probe.
import domains.constraint.{DiffConstraint, LinearConstraint, LinearTerm, VarId, linear_constraint_new};
import domains.core_ds.{digraph_from_edges};
import domains.core_rat.{rat_from_int, rat_one, rat_zero};
import domains.diff_graph.{DiffGraph, diff_graph_add, diff_graph_new, diff_graph_solve};
import domains.interval.{iv_add, iv_closed, iv_eq, iv_join, iv_meet, iv_singleton};
import domains.preimage.{narrow_guards};
import domains.preimage_int.{Guard, guard_to_linear, guard_to_utvpi};
import domains.product_scalar.{ScalarDomain, sdom_eq, sdom_int_interval};
import domains.wto_ctx.{WtoCtxOps, solve_wto_with_ctx};
import domains.wto_solver.{solve_wto_cfg};
import domains.wto_val.{
  get_wval, wto_bot_interval, wto_config_landmarks, wto_config_new,
  wto_config_with_landmarks, wto_config_with_narrowing, wto_config_with_widen_delay,
};

local add_dg(g: DiffGraph, u: int, v: int, w: int) -> DiffGraph {
  c: DiffConstraint = #diff(to: VarId(id: u), from: VarId(id: v), bound: w);
  match diff_graph_add(g, c) { #dgOk(g1) -> g1, #dgRefused(_) -> g }
}

local check_diff_bfct_delta() -> bool {
  g0 = add_dg(add_dg(add_dg(add_dg(add_dg(diff_graph_new(3), 0, 1, 3), 1, 0, -3), 1, 2, 2), 2, 1, -2), 0, 2, 5);
  ok1 = match diff_graph_solve(g0) { #dgSol(#sat(_, _)) -> true, _ -> false };
  bt = add_dg(add_dg(add_dg(add_dg(diff_graph_new(3), 0, 1, 4), 1, 0, 0), 1, 2, 3), 2, 1, -1);
  ok2 = match diff_graph_solve(bt) { #dgSol(#sat(_, _)) -> true, _ -> false };
  bad_eq = add_dg(add_dg(add_dg(add_dg(add_dg(diff_graph_new(3), 0, 1, 3), 1, 0, -3), 1, 2, 2), 2, 1, -2), 0, 2, 4);
  ok3 = match diff_graph_solve(bad_eq) { #dgSol(#unsat(#negativeCycle(cyc, tw))) -> cyc.len == 3 && tw == -1, _ -> false };
  neg2 = add_dg(add_dg(diff_graph_new(2), 0, 1, 1), 1, 0, -2);
  ok4 = match diff_graph_solve(neg2) { #dgSol(#unsat(#negativeCycle(cyc, tw))) -> cyc.len == 2 && tw == -1, _ -> false };
  ok1 && ok2 && ok3 && ok4
}

local check_preimage_rel_delta() -> bool {
  lc = linear_constraint_new([
    LinearTerm(var: VarId(id: 0), coeff: rat_from_int(2)),
    LinearTerm(var: VarId(id: 1), coeff: rat_one()),
    LinearTerm(var: VarId(id: 2), coeff: rat_one()),
  ], #eq, rat_from_int(12));
  gs: [Guard] = [
    #varCmpVar(x: VarId(id: 0), op: #le, y: VarId(id: 1)),
    #varCmpVar(x: VarId(id: 1), op: #le, y: VarId(id: 2)),
    #varCmpVar(x: VarId(id: 2), op: #le, y: VarId(id: 0)),
    #linear(lc:),
  ];
  lin_ok = match guard_to_linear(#linear(lc:)) { #none -> false, _ -> true }
    && guard_to_utvpi(#varCmpVar(x: VarId(id: 0), op: #le, y: VarId(id: 1))).len == 1;
  iv010 = sdom_int_interval(iv_closed(#finite(v: 0), #finite(v: 10)));
  env: [ScalarDomain] = [iv010, iv010, iv010];
  sat_ok = match narrow_guards(env, gs) {
    #preOk(#preNarrowed(out)) -> sdom_eq(out[0] else #outOfBounds -> #bottom, sdom_int_interval(iv_closed(#finite(v: 0), #finite(v: 6)))),
    _ -> false,
  };
  bad_lc = LinearConstraint(terms: [LinearTerm(var: VarId(id: 0), coeff: rat_zero())], op: #eq, rhs: rat_zero());
  oob_lc = linear_constraint_new([LinearTerm(var: VarId(id: 99), coeff: rat_one())], #eq, rat_zero());
  neg_ok = match narrow_guards(env, [#linear(lc: bad_lc)]) { #preRefused(e) -> e.kind == #invalidConstraint, _ -> false }
    && match narrow_guards(env, [#linear(lc: oob_lc)]) { #preRefused(e) -> e.kind == #varOutOfBounds, _ -> false };
  lin_ok && sat_ok && neg_ok
}

local check_wto_delta() -> bool {
  cfg = wto_config_with_narrowing(wto_config_with_widen_delay(wto_config_with_landmarks(wto_config_new(), [10, 5, 10]), 1), false);
  lms = wto_config_landmarks(cfg);
  rev32 = loop i { initial .xs: [int] = []; while i < 32; xs' = xs.push(31 - i); }.xs.push(15).push(0).push(31);
  s32 = wto_config_landmarks(wto_config_with_landmarks(wto_config_new(), rev32));
  lm_ok = lms.len == 2 && (lms[0] else #outOfBounds -> 0) == 5 && (lms[1] else #outOfBounds -> 0) == 10
    && s32.len == 32 && (s32[0] else #outOfBounds -> -1) == 0 && (s32[31] else #outOfBounds -> -1) == 31;
  g = digraph_from_edges(2, [0, 1], [1, 0]); bot = wto_bot_interval();
  rep_ok = match solve_wto_cfg(g, 0, bot, cfg, (n, _ps, st) -> if n == 0 {
    s1 = match get_wval(st, 1, bot) { #wIv(iv) -> iv, _ -> iv_singleton(0) }; #wIv(iv: iv_join(iv_singleton(0), s1))
  } else {
    s0 = match get_wval(st, 0, bot) { #wIv(iv) -> iv, _ -> iv_singleton(0) }; #wIv(iv: iv_add(iv_meet(s0, iv_closed(#finite(v: 0), #finite(v: 4))), iv_singleton(1)))
  }) { #nodeOutOfBounds -> false, r -> r.narrowings == 0 && match get_wval(r.states, 0, bot) { #wIv(iv) -> iv_eq(iv, iv_closed(#finite(v: 0), #finite(v: 5))), _ -> false } };
  ops = WtoCtxOps(
    bottom: (c) -> (-1, c), is_leq: (a, b, c) -> (a <= b, c), join: (a, b, c) -> (if a >= b then a else b, c),
    widen_with: (old, nxt, lm, _r, c) -> if nxt <= old { (old, c) } else {
      found = loop i { initial .v = 100; initial hit = false; while !hit && i < lm.len; cand = lm[i] else #outOfBounds -> 100; if cand >= nxt { v' = cand; hit' = true; }; }.v;
      (found, c)
    },
    narrow: (a, _b, c) -> (a, c), on_update: (nd, _v, c) -> c.push(nd),
  );
  ctx_ok = match solve_wto_with_ctx(g, 0, [], ops, cfg, (n, _ps, st, c) -> if n == 0 {
    s1 = st[1] else #outOfBounds -> -1; (if s1 > 0 then s1 else 0, c)
  } else {
    s0 = st[0] else #outOfBounds -> -1; (if s0 < 0 then -1 else (if s0 < 4 then s0 else 4) + 1, c)
  }) { #nodeOutOfBounds -> false, r -> (r.states[0] else #outOfBounds -> -1) == 5 && r.ctx.len > 0 };
  lm_ok && rep_ok && ctx_ok
}

main() -> int = (if check_diff_bfct_delta() then 1 else 0)
  + (if check_preimage_rel_delta() then 10 else 0)
  + (if check_wto_delta() then 100 else 0);
"#;
    let linked = link_packages("dom_core_deltas", &["domains"], entry)?;
    let _ = assert_jit_parity("dom_core_deltas", &linked, "int:111")?;
    let entry_4way = r#"//! Focused 4-way < 1 MB AOT ELF probe for domains core deltas (wto_ctx + WtoConfig landmarks/delay).
import domains.core_ds.{digraph_from_edges};
import domains.wto_ctx.{WtoCtxOps, solve_wto_with_ctx};
import domains.wto_val.{wto_config_new, wto_config_with_landmarks, wto_config_with_narrowing, wto_config_with_widen_delay};

main() -> int {
  cfg = wto_config_with_narrowing(wto_config_with_widen_delay(wto_config_with_landmarks(wto_config_new(), [5, 10]), 1), false);
  ops = WtoCtxOps(
    bottom: (c) -> (-1, c), is_leq: (a, b, c) -> (a <= b, c), join: (a, b, c) -> (if a >= b then a else b, c),
    widen_with: (old, nxt, lm, _r, c) -> if nxt <= old { (old, c) } else { (lm[0] else #outOfBounds -> 100, c) },
    narrow: (a, _b, c) -> (a, c), on_update: (nd, _v, c) -> c.push(nd),
  );
  match solve_wto_with_ctx(digraph_from_edges(2, [0, 1], [1, 0]), 0, [], ops, cfg, (n, _ps, st, c) -> if n == 0 {
    s1 = st[1] else #outOfBounds -> -1; (if s1 > 0 then s1 else 0, c)
  } else {
    s0 = st[0] else #outOfBounds -> -1; (if s0 < 0 then -1 else (if s0 < 4 then s0 else 4) + 1, c)
  }) { #nodeOutOfBounds -> 0, r -> if (r.states[0] else #outOfBounds -> -1) == 5 && r.ctx.len > 0 then 11 else 0 }
}
"#;
    assert_4way_elf_and_zero_leaks(
        "dom_core_4way",
        &link_packages("dom_core_4way", &["domains"], entry_4way)?,
        "int:11",
    )
}

#[test]
fn differential_domains_ext_deltas_and_4way_parity() -> TestRes {
    let idom = IntDomain::reduce(iv_closed_i64(0, 5), Congruence::top(), None)
        .ok_or("expected non-empty IntDomain")?;
    let doms = vec![KeyDomain::Int(idom)];
    let div0 = KeyExpr::Div {
        inner: Box::new(KeyExpr::Coord(0)),
        divisor: Int::zero(),
    };
    assert!(matches!(
        check_injective(&div0, &doms),
        InjectivityOutcome::Refused(r)
            if r.domain_refusal.as_ref().is_some_and(|d| d.kind == RefusalKind::InvalidConstraint)
    ));
    let nested_tup = KeyExpr::Tuple(vec![KeyExpr::Tuple(vec![KeyExpr::Mod {
        inner: Box::new(KeyExpr::Coord(0)),
        modulus: Int::from(2),
    }])]);
    assert!(matches!(
        check_injective(&nested_tup, &doms),
        InjectivityOutcome::Collision(_)
    ));
    let mut su = ShapeUnifier::new();
    let (va, vb, vc) = (su.fresh_var(), su.fresh_var(), su.fresh_var());
    su.unify_size(0, &SizeExpr::var(va), &SizeExpr::var(vb))?;
    let sum_abc = SizeExpr::Affine(
        AffineSize::var(va)
            .add(&AffineSize::var(vb))
            .add(&AffineSize::var(vc)),
    );
    su.unify_size(0, &sum_abc, &SizeExpr::from_usize(10))?;
    su.unify_size(0, &SizeExpr::var(vc), &SizeExpr::from_usize(4))?;
    assert_eq!(
        su.solve()?.bounds(va),
        Some(&Interval::singleton(Int::from(3)))
    );
    let mut it = Interner::new();
    let (mut reg, _ids) = build_prelude_registry(&mut it)?;
    reg.register_def(UnitDef::derived("log_m", "log(m)"))?;
    assert!(matches!(
        reg.resolve_text("log_m m", &mut it),
        Err(UnitError::LogUnitInCompound { .. })
    ));
    assert!(matches!(
        reg.resolve_text("log(log_m)", &mut it),
        Err(UnitError::LogUnitInCompound { .. })
    ));
    assert!(parse_unit_text("m / s").is_err());

    let entry_inj_sh = r#"//! Domains ext (injective + shapes) delta-sync 4-way differential probe.
import domains.injective.{check_injective};
import domains.injective.eval.{eval_key_expr};
import domains.injective.types.{KeyDomain, KeyExpr};
import domains.injective.types_ops.{witness_val_eq};
import domains.shapes.ext_dom.{iv_closed, iv_eq, iv_singleton};
import domains.shapes.ext_dom_int.{idom_from_interval};
import domains.shapes.size_expr.{size_add, size_from_int, size_var};
import domains.shapes.unify.{sol_bounds, unifier_fresh_var, unifier_new, unifier_solve, unifier_unify_size};

local check_injective_delta() -> bool {
  doms: [KeyDomain] = match idom_from_interval(iv_closed(#finite(v: 0), #finite(v: 5))) { #empty -> [], id -> [#intDom(id:)] };
  div0_ok = match check_injective(#divExpr(inner: #coord(coord: 0), divisor: 0), doms) { #refused(r) -> r.domain_refusal.has && r.domain_refusal.val.kind == #invalidConstraint, _ -> false };
  nt: KeyExpr = #tuple(elems: [#tuple(elems: [#modExpr(inner: #coord(coord: 0), modulus: 2)])]);
  nt_ok = match check_injective(nt, doms) {
    #collision(col) -> match col.shared_output { #wTuple(a) -> a.len() == 1 && match a[0] else #outOfBounds -> #wOpaqueVal { #wTuple(b) -> b.len() == 1, _ -> false }, _ -> false },
    _ -> false,
  };
  deep_tag = loop i { initial .e: KeyExpr = #coord(coord: 0); while i < 150; e' = #tag(tag_id: i, inner: e); }.e;
  tag_ok = match check_injective(deep_tag, doms) { #proven(_) -> true, _ -> false };
  ev1 = eval_key_expr(deep_tag, [#wInt(v: 3)]); ev2 = eval_key_expr(deep_tag, [#wInt(v: 3)]);
  div0_ok && nt_ok && tag_ok && ev1.has && ev2.has && witness_val_eq(ev1.val, ev2.val)
}

local check_shapes_delta() -> bool {
  (s1, va) = unifier_fresh_var(unifier_new()); (s2, vb) = unifier_fresh_var(s1); (s3, vc) = unifier_fresh_var(s2);
  match unifier_unify_size(s3, 0, size_var(va), size_var(vb)) {
    #err(_) -> false,
    #ok(s4) -> match unifier_unify_size(s4, 0, size_add(size_add(size_var(va), size_var(vb)), size_var(vc)), size_from_int(10)) {
      #err(_) -> false,
      #ok(s5) -> match unifier_unify_size(s5, 0, size_var(vc), size_from_int(4)) {
        #err(_) -> false,
        #ok(s6) -> match unifier_solve(s6) { #err(_) -> false, #ok(sol) -> match sol_bounds(sol, va) { #some(iv) -> iv_eq(iv, iv_singleton(3)), #none -> false } },
      },
    },
  }
}

main() -> int = (if check_injective_delta() then 1 else 0) + (if check_shapes_delta() then 10 else 0);
"#;
    let entry_units = r#"//! Domains ext (units + bigfloat) delta-sync 4-way differential probe.
import domains.units.def.{unit_def_base, unit_def_derived};
import domains.units.expand.{reg_resolve_text};
import domains.units.ext_intern.{interner_new};
import domains.units.parse_num.{collapse_slash_spaces};
import domains.units.parse_num_utf8.{is_unit_alpha};
import domains.units.registry.{reg_new};
import domains.units.registry_register.{reg_register_def};
import domains.units_affine.bigfloat.{BigFloat, bf_zero};
import domains.units_affine.bigfloat_trans.{bf_round_to_i64};

main() -> int {
  it1 = interner_new();
  reg_ok = match reg_register_def(reg_new(), unit_def_base("m")) {
    #ok(r0, _) -> match reg_register_def(r0, unit_def_derived("log_m", "log(m)")) {
      #ok(r1, _) -> match reg_resolve_text(r1, "log_m m", it1) { #logUnitInCompound(_) -> true, _ -> false }
        && match reg_resolve_text(r1, "log(log_m)", it1) { #logUnitInCompound(_) -> true, _ -> false },
      _ -> false,
    },
    _ -> false,
  };
  alpha_ok = is_unit_alpha(109) && is_unit_alpha(0x03BC) && !is_unit_alpha(0x0345)
    && !is_unit_alpha(0x05B0) && !is_unit_alpha(0x093E) && !is_unit_alpha(0x1F130);
  slash_ok = collapse_slash_spaces("m  /  s /  kg") == "m/s/kg" && collapse_slash_spaces("  a b  ") == "  a b  ";
  bf_ok = bf_round_to_i64(BigFloat(neg: false, mant: 5, exp: 0)) == 5
    && bf_round_to_i64(BigFloat(neg: true, mant: 3, exp: 2)) == -12
    && bf_round_to_i64(BigFloat(neg: true, mant: 7, exp: -1)) == -4
    && bf_round_to_i64(BigFloat(neg: false, mant: 1, exp: 1000)) == 9223372036854775807
    && bf_round_to_i64(BigFloat(neg: true, mant: 1, exp: 63)) == (-9223372036854775807 - 1)
    && bf_round_to_i64(bf_zero()) == 0;
  if reg_ok && alpha_ok && slash_ok && bf_ok then 1 else 0
}
"#;
    let _ = assert_jit_parity(
        "dom_ext_inj_sh",
        &link_packages("dom_ext_inj_sh", &["domains"], entry_inj_sh)?,
        "int:11",
    )?;
    let _ = assert_jit_parity(
        "dom_ext_units",
        &link_packages("dom_ext_units", &["domains"], entry_units)?,
        "int:1",
    )?;
    let entry_ext_4way = r#"//! Focused 4-way < 1 MB AOT ELF probe for domains ext deltas.
import domains.units.parse_num.{collapse_slash_spaces};
import domains.units.parse_num_utf8.{is_unit_alpha};
import domains.units_affine.bigfloat.{BigFloat, bf_zero};
import domains.units_affine.bigfloat_trans.{bf_round_to_i64};
main() -> int {
  a_ok = is_unit_alpha(109) && is_unit_alpha(0x03BC) && !is_unit_alpha(0x0345) && !is_unit_alpha(0x1F130);
  s_ok = collapse_slash_spaces("m  /  s /  kg") == "m/s/kg" && collapse_slash_spaces("  a b  ") == "  a b  ";
  b_ok = bf_round_to_i64(BigFloat(neg: false, mant: 5, exp: 0)) == 5
    && bf_round_to_i64(BigFloat(neg: true, mant: 3, exp: 2)) == -12 && bf_round_to_i64(BigFloat(neg: true, mant: 7, exp: -1)) == -4
    && bf_round_to_i64(BigFloat(neg: false, mant: 1, exp: 1000)) == 9223372036854775807
    && bf_round_to_i64(BigFloat(neg: true, mant: 1, exp: 63)) == (-9223372036854775807 - 1) && bf_round_to_i64(bf_zero()) == 0;
  (if a_ok then 1 else 0) + (if s_ok then 10 else 0) + (if b_ok then 100 else 0)
}"#;
    assert_4way_elf_and_zero_leaks(
        "dom_ext_4way",
        &link_packages("dom_ext_4way", &["domains"], entry_ext_4way)?,
        "int:111",
    )
}

#[test]
fn differential_kernel_deltas_and_4way_parity() -> TestRes {
    let mut it = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut it);
    let (port_fs, sym_x, sym_f, sym_a) = (
        it.intern("fs"),
        it.intern("x"),
        it.intern("f"),
        it.intern("a"),
    );
    let mut ta = TermArena::new();
    let vx = ta.alloc(Term::Var(sym_x));
    let psync = ta.alloc(Term::Port(PortOp::Sync {
        port: port_fs,
        op: 7,
        args: vx,
    }));
    let r_sync_d = term_node_digest_with_interner(&ta, psync, Digest::ZERO, Some(&it));
    let (r_sync_b0, r_sync_b31) = (
        i64::from(r_sync_d.as_bytes()[0]),
        i64::from(r_sync_d.as_bytes()[31]),
    );
    assert_eq!(free_vars(&ta, psync, &[]), BTreeSet::from([sym_x]));
    let mut ports = MemoryPorts::new();
    let sync_out = EvalSession::new(
        &ta,
        BTreeMap::from([(sym_x, Value::Int(Int::from(9)))]),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(&it)
    .eval(psync)?;
    assert_eq!(sync_out, Value::atom(atoms.io_error));
    let mut ta_kp = TermArena::new();
    let k_10 = ta_kp.alloc(Term::Lit(Value::Int(Int::from(10))));
    let k_abc = ta_kp.alloc(Term::Lit(Value::Str("abc".to_owned())));
    let k_tup = ta_kp.alloc(Term::Tuple(vec![k_10, k_abc]));
    let (k_pl, k_sc) = (
        ta_kp.alloc(Term::Lit(Value::Int(Int::from(2)))),
        ta_kp.alloc(Term::Lit(Value::Int(Int::from(17)))),
    );
    let k_sh = ta_kp.alloc(Term::Prim {
        prim: Prim::KeypathShard,
        args: vec![k_tup, k_pl, k_sc],
    });
    let mut ports_kp = MemoryPorts::new();
    let Value::Int(ref r_sh_i) = EvalSession::new(
        &ta_kp,
        BTreeMap::new(),
        &mut ports_kp,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(&it)
    .eval(k_sh)?
    else {
        return Err("expected Int shard".into());
    };
    let r_shard = r_sh_i.to_i64().ok_or("shard i64")?;
    let mut ta_m = TermArena::new();
    let (va, vf) = (ta_m.alloc(Term::Var(sym_a)), ta_m.alloc(Term::Var(sym_f)));
    let (c2, c1, c5, c7) = (
        ta_m.alloc(Term::Lit(Value::Int(Int::from(2)))),
        ta_m.alloc(Term::Lit(Value::Int(Int::from(1)))),
        ta_m.alloc(Term::Lit(Value::Int(Int::from(5)))),
        ta_m.alloc(Term::Lit(Value::Int(Int::from(7)))),
    );
    let mk_p = |a: &mut TermArena, p, args| a.alloc(Term::Prim { prim: p, args });
    let mk_a = |a: &mut TermArena, arg| {
        a.alloc(Term::App {
            callee: vf,
            args: vec![arg],
        })
    };
    let mul = mk_p(&mut ta_m, Prim::Mul, vec![va, c2]);
    let body = mk_p(&mut ta_m, Prim::Add, vec![mul, c1]);
    let lam = ta_m.alloc(Term::Lambda {
        params: vec![sym_a],
        body,
    });
    let (a1, a2, a3) = (
        mk_a(&mut ta_m, c5),
        mk_a(&mut ta_m, c5),
        mk_a(&mut ta_m, c7),
    );
    let s12 = mk_p(&mut ta_m, Prim::Add, vec![a1, a2]);
    let s123 = mk_p(&mut ta_m, Prim::Add, vec![s12, a3]);
    let root_m = ta_m.alloc(Term::Let {
        name: sym_f,
        value: lam,
        body: s123,
    });
    let mut tbl = FuncMemoTable::new();
    tbl.fn_bodies.insert(body, 0);
    let mut ports_m = MemoryPorts::new();
    let mut sess_m = EvalSession::new(
        &ta_m,
        BTreeMap::new(),
        &mut ports_m,
        atoms,
        EvalConfig::default(),
    )
    .with_func_memo(tbl);
    assert_eq!(sess_m.eval(root_m)?, Value::Int(Int::from(37)));
    assert_eq!(sess_m.memo_stats(), (1, 2));

    let entry_k4way = r#"//! Focused 4-way < 1 MB AOT ELF probe for kernel deltas + BLAKE3 XOF & PSeq hardening.
import hash.blake3.{blake3_new};
import intern.interner.{SymId};
import kernel.analysis.{free_vars};
import kernel.pseq.{EMPTY_SEQ, pseq_arena_new, pseq_push, pseq_to_vec};
import kernel.term.{term_alloc, term_arena_new};
import kernel.term_prim.{prim_debug_name, prim_is_coll_prim};
main() -> int {
  (ta1, vx) = term_alloc(term_arena_new(), #var(SymId(raw: 7)));
  (ta2, psync) = term_alloc(ta1, #port(#sync(SymId(raw: 3), 9, vx)));
  fvs = free_vars(ta2, psync, []);
  fv_ok = fvs.len == 1 && (fvs[0] else #outOfBounds -> SymId(raw: -1)).raw == 7;
  p_ok = prim_debug_name(#dbspApply) == "DbspApply" && prim_debug_name(#rtCompile) == "RtCompile"
    && prim_debug_name(#grammarParse) == "GrammarParse" && prim_debug_name(#storeOp) == "StoreOp"
    && prim_debug_name(#keypathShard) == "KeypathShard" && prim_is_coll_prim(#keypathEntries)
    && prim_is_coll_prim(#rtCompile) && prim_is_coll_prim(#dbspApply);
  x64 = blake3_new().finalize_xof(64); x260 = blake3_new().finalize_xof(260);
  xof_ok = x260.len == 260 && (x260[0] else #outOfBounds -> -1) != (x260[64] else #outOfBounds -> -1)
    && loop i { initial .ok = true; while ok && i < 64; ok' = (x64[i] else #outOfBounds -> -1) == (x260[i] else #outOfBounds -> -2); }.ok;
  ps = loop i { initial .a = pseq_arena_new(16); initial .r = EMPTY_SEQ; while i < 70; (a1, r1) = pseq_push(a, r, i * 2); a' = a1; r' = r1; };
  flat = pseq_to_vec(ps.a, ps.r);
  pseq_ok = flat.len == 70 && (flat[0] else #outOfBounds -> -1) == 0 && (flat[69] else #outOfBounds -> -1) == 138;
  (if fv_ok then 1 else 0) + (if p_ok then 10 else 0) + (if xof_ok && pseq_ok then 100 else 0)
}"#;
    let k_pkgs = &["span", "ds", "num", "intern", "hash", "kernel"];
    assert_4way_elf_and_zero_leaks(
        "kernel_4way_deltas",
        &link_packages("kernel_4way_deltas", k_pkgs, entry_k4way)?,
        "int:111",
    )?;

    let (op_rb, op_wb) = (
        zed_zir::port_ops::OP_FS_READ_BYTES,
        zed_zir::port_ops::OP_FS_WRITE_BYTES,
    );
    assert_eq!((op_rb, op_wb), (5, 6));
    let entry_eval = format!(
        r#"//! Full kernel delta-sync parity probe (`PortOp::Sync` hash/eval incl. `OP_FS_READ_BYTES`/`OP_FS_WRITE_BYTES`, `prim_cast`, `ZEDTY` `type_test`, `Keypath*`, `eval_memo`, `RtCompile`, `DbspApply`).
import hash.digest.{{digest_zero}};
import intern.interner.{{interner_intern, interner_new}};
import kernel.analysis_ports.{{has_eager_port_push}};
import kernel.coll_store.{{coll_store_from_vals}};
import kernel.error.{{builtin_atoms_from_interner, opt_interner_none, opt_interner_some}};
import kernel.eval_state.{{
  eval_session_memo_stats, eval_session_new, eval_session_with_dbsp, eval_session_with_func_memo,
  eval_session_with_interner, eval_session_with_port_sync,
}};
import kernel.eval_types.{{FuncMemoTable, eval_config_default, func_memo_table_new}};
import kernel.eval_wire.{{eval_session_eval}};
import kernel.join_nway_sweep.{{IvTriple, sweep_interval_overlaps}};
import kernel.port.{{memory_ports_new}};
import kernel.prim_cast.{{eval_prim_cast}};
import kernel.remap_classes.{{ClassEdge, build_min_key_classes}};
import kernel.term.{{term_alloc, term_arena_new}};
import kernel.term_hash.{{term_node_digest_with_interner}};
import kernel.type_test.{{eval_test_or_interval_set_store}};
import kernel.value_types.{{ValId, val_arena_new, val_bytes, val_get, val_i64, val_str, val_tuple}};
import num.int.convert.{{int_to_i64}};

local check_eval_deltas() -> int {{
  (it0, atoms) = builtin_atoms_from_interner(interner_new());
  (it1, port_fs) = interner_intern(it0, "fs"); (it2, sym_x) = interner_intern(it1, "x");
  (it3, sym_a) = interner_intern(it2, "a"); (it4, sym_b) = interner_intern(it3, "b"); (it5, sym_f) = interner_intern(it4, "f");
  (ta1, vx) = term_alloc(term_arena_new(), #var(sym_x)); (ta2, psync) = term_alloc(ta1, #port(#sync(port_fs, 7, vx)));
  (ta3, p_wb) = term_alloc(ta2, #port(#sync(port_fs, {op_wb}, vx)));
  (ta4, p_rb) = term_alloc(ta3, #port(#sync(port_fs, {op_rb}, vx)));
  d = term_node_digest_with_interner(val_arena_new(), ta2, psync, digest_zero(), opt_interner_some(it2)).as_bytes;
  (va1, v9) = val_i64(val_arena_new(), 9);
  (va_b1, vp_bin) = val_str(va1, "bin.dat");
  (va_b2, v_raw) = val_bytes(va_b1, [0, 255, 13, 10, 127]);
  (va_b3, v_wb_args) = val_tuple(va_b2, [vp_bin, v_raw]);
  s0 = eval_session_with_interner(eval_session_new(ta4, va_b3, Map().set(sym_x.raw, v9), memory_ports_new(), atoms, eval_config_default()), it5);
  s_bin = eval_session_with_port_sync(
    eval_session_with_interner(eval_session_new(ta4, va_b3, Map().set(sym_x.raw, v_wb_args), memory_ports_new(), atoms, eval_config_default()), it5),
    (va, ps, _p, op, args, _kp, _a) -> if op == {op_wb} && args.len == 2 {{
      match val_get(va, args[1] else #outOfBounds -> ValId(raw: 0)) {{
        #bytes(bs) -> {{ (va2, rv) = val_i64(va, bs.len); #ok(va2, ps, rv) }},
        _ -> {{ (va2, rv) = val_i64(va, -1); #ok(va2, ps, rv) }},
      }}
    }} else if op == {op_rb} {{
      (va2, bv) = val_bytes(va, [0, 255, 13, 10, 127]);
      #ok(va2, ps, bv)
    }} else {{ (va2, rv) = val_i64(va, -2); #ok(va2, ps, rv) }},
  );
  (vc1, s_neg) = val_str(val_arena_new(), "-42"); (vc2, s_bad) = val_str(vc1, "0x1F"); (vc3, s_flt) = val_str(vc2, "3.5");
  bin_ok = match eval_session_eval(s_bin, p_wb) {{
      #ok(s1, v) -> match val_get(s1.store.vals, v) {{ #int(n) -> (int_to_i64(n) else #none -> 0) == 5, _ -> false }}, _ -> false,
    }}
    && match eval_session_eval(s_bin, p_rb) {{
      #ok(s1, v) -> match val_get(s1.store.vals, v) {{ #bytes(bs) -> bs.len == 5 && (bs[1] else #outOfBounds -> 0) == 255, _ -> false }}, _ -> false,
    }};
  sync_ok = bin_ok && (d[0] else #outOfBounds -> -1) == {r_sync_b0} && (d[31] else #outOfBounds -> -1) == {r_sync_b31}
    && has_eager_port_push(val_arena_new(), ta2, psync, memory_ports_new())
    && match eval_session_eval(s0, psync) {{ #ok(s1, v) -> match val_get(s1.store.vals, v) {{ #atom(nm, _) -> nm.raw == atoms.io_error.raw, _ -> false }}, _ -> false }}
    && match eval_session_eval(eval_session_with_port_sync(s0, (va, ps, _p, op, args, _kp, _a) -> {{ (va2, rv) = val_i64(va, op * 10 + args.len); #ok(va2, ps, rv) }}), psync) {{
      #ok(s1, v) -> match val_get(s1.store.vals, v) {{ #int(n) -> (int_to_i64(n) else #none -> 0) == 71, _ -> false }}, _ -> false,
    }}
    && match eval_prim_cast(vc3, #castToInt, [s_neg], atoms) {{ #ok(va, v) -> match val_get(va, v) {{ #int(n) -> (int_to_i64(n) else #none -> 0) == -42, _ -> false }}, _ -> false }}
    && match eval_prim_cast(vc3, #castToInt, [s_bad], atoms) {{ #ok(va, v) -> match val_get(va, v) {{ #atom(nm, _) -> nm.raw == atoms.invalid.raw, _ -> false }}, _ -> false }}
    && match eval_prim_cast(vc3, #castToF64, [s_flt], atoms) {{ #ok(va, v) -> match val_get(va, v) {{ #f64(f) -> f.bits == 0x400C_0000_0000_0000, _ -> false }}, _ -> false }};
  spec = [90, 69, 68, 84, 89, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 3, 10, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0];
  (vt1, bv) = val_bytes(val_arena_new(), spec); (vt2, v15) = val_i64(vt1, 15); (vt3, v25) = val_i64(vt2, 25);
  (vt4, bad_b) = val_bytes(vt3, [90, 69, 68, 84, 89, 1, 0, 0, 0, 0]); st_t = coll_store_from_vals(vt4);
  (va5, v10) = val_i64(va1, 10); (va6, vabc) = val_str(va5, "abc"); (va7, v2) = val_i64(va6, 2); (va8, v17) = val_i64(va7, 17);
  (va9, kt) = val_tuple(va8, [v10, vabc]); (tk1, tk) = term_alloc(term_arena_new(), #lit(kt));
  (tk2, tpl) = term_alloc(tk1, #lit(v2)); (tk3, tsc) = term_alloc(tk2, #lit(v17));
  (tk4, tsh) = term_alloc(tk3, #prim(#keypathShard, [tk, tpl, tsc]));
  sk0 = eval_session_with_interner(eval_session_new(tk4, va9, Map(), memory_ports_new(), atoms, eval_config_default()), it5);
  (vk1, k_fld) = val_i64(va9, 2); (vk2, s_x) = val_str(vk1, "x"); (vk3, k_rk) = val_i64(vk2, 1); (vk4, v3) = val_i64(vk3, 3);
  (ts1, t_u) = term_alloc(term_arena_new(), #lit(v3)); (ts2, t_kf) = term_alloc(ts1, #lit(k_fld));
  (ts3, t_sx) = term_alloc(ts2, #lit(s_x)); (ts4, t_kr) = term_alloc(ts3, #lit(k_rk));
  (ts5, t_show) = term_alloc(ts4, #prim(#keypathShow, [t_u, t_kf, t_sx, t_kr, t_u]));
  ss0 = eval_session_with_interner(eval_session_new(ts5, vk4, Map(), memory_ports_new(), atoms, eval_config_default()), it5);
  kp_ok = match eval_test_or_interval_set_store(st_t, [bv, v15]) {{ #ok(s1, v) -> match val_get(s1.vals, v) {{ #bool(b) -> b, _ -> false }}, _ -> false }}
    && match eval_test_or_interval_set_store(st_t, [bv, v25]) {{ #ok(s1, v) -> match val_get(s1.vals, v) {{ #bool(b) -> !b, _ -> false }}, _ -> false }}
    && match eval_test_or_interval_set_store(st_t, [bad_b, v15]) {{ #err(#typeMismatch(_)) -> true, _ -> false }}
    && match eval_session_eval(sk0, tsh) {{ #ok(s1, v) -> match val_get(s1.store.vals, v) {{ #int(n) -> (int_to_i64(n) else #none -> -1) == {r_shard}, _ -> false }}, _ -> false }}
    && match eval_session_eval(ss0, t_show) {{ #ok(s1, v) -> match val_get(s1.store.vals, v) {{ #str(txt) -> txt == "[.x, @3]", _ -> false }}, _ -> false }};
  (vm1, m2) = val_i64(val_arena_new(), 2); (vm2, m1) = val_i64(vm1, 1); (vm3, m5) = val_i64(vm2, 5); (vm4, m7) = val_i64(vm3, 7);
  (tm1, t_a) = term_alloc(term_arena_new(), #var(sym_a)); (tm2, t_2) = term_alloc(tm1, #lit(m2)); (tm3, t_1) = term_alloc(tm2, #lit(m1));
  (tm4, t_mul) = term_alloc(tm3, #prim(#mul, [t_a, t_2])); (tm5, t_body) = term_alloc(tm4, #prim(#add, [t_mul, t_1]));
  (tm6, t_lam) = term_alloc(tm5, #lambda([sym_a], t_body)); (tm7, t_f) = term_alloc(tm6, #var(sym_f));
  (tm8, t_5) = term_alloc(tm7, #lit(m5)); (tm9, t_7) = term_alloc(tm8, #lit(m7));
  (tm10, c1) = term_alloc(tm9, #app(t_f, [t_5])); (tm11, c2) = term_alloc(tm10, #app(t_f, [t_5])); (tm12, c3) = term_alloc(tm11, #app(t_f, [t_7]));
  (tm13, s12) = term_alloc(tm12, #prim(#add, [c1, c2])); (tm14, s123) = term_alloc(tm13, #prim(#add, [s12, c3]));
  (tm15, root) = term_alloc(tm14, #letBind(sym_f, t_lam, s123));
  tbl = FuncMemoTable(fn_bodies: func_memo_table_new().fn_bodies.set(t_body.raw, 0));
  sm0 = eval_session_with_func_memo(eval_session_new(tm15, vm4, Map(), memory_ports_new(), atoms, eval_config_default()), tbl);
  (tr1, r_a) = term_alloc(term_arena_new(), #var(sym_a)); (tr2, r_b) = term_alloc(tr1, #var(sym_b));
  (tr3, r_add) = term_alloc(tr2, #prim(#add, [r_a, r_b])); (tr4, r_lam) = term_alloc(tr3, #lambda([sym_a, sym_b], r_add));
  (tr5, r_0) = term_alloc(tr4, #lit(m1)); (tr6, r_10) = term_alloc(tr5, #lit(m5));
  (tr7, r_sp) = term_alloc(tr6, #prim(#rtCompile, [r_0, r_0, r_0, r_lam, r_10])); (tr8, r_call) = term_alloc(tr7, #app(r_sp, [r_10]));
  sr0 = eval_session_with_interner(eval_session_new(tr8, vm4, Map(), memory_ports_new(), atoms, eval_config_default()), it5);
  (td1, td_l) = term_alloc(term_arena_new(), #lit(m1)); (td2, td_dbsp) = term_alloc(td1, #prim(#dbspApply, [td_l, td_l, td_l, td_l]));
  sd0 = eval_session_with_dbsp(eval_session_new(td2, vm4, Map(), memory_ports_new(), atoms, eval_config_default()), (va, op, _a, _b, _c, _at) -> {{ (va2, rv) = val_i64(va, op + 99); #ok(va2, rv) }});
  memo_host_ok = match eval_session_eval(sm0, root) {{ #ok(s1, v) -> {{ (hits, misses) = eval_session_memo_stats(s1); match val_get(s1.store.vals, v) {{ #int(n) -> (int_to_i64(n) else #none -> 0) == 37, _ -> false }} && hits == 1 && misses == 2 }}, _ -> false }}
    && match eval_session_eval(sr0, r_call) {{ #ok(s1, v) -> match val_get(s1.store.vals, v) {{ #int(n) -> (int_to_i64(n) else #none -> 0) == 10, _ -> false }}, _ -> false }}
    && match eval_session_eval(sd0, td_dbsp) {{ #ok(s1, v) -> match val_get(s1.store.vals, v) {{ #int(n) -> (int_to_i64(n) else #none -> 0) == 100, _ -> false }}, _ -> false }};
  ns = loop i {{ initial .va = val_arena_new(); initial .vs: [ValId] = []; while i < 8; (v1, vid) = val_i64(va, i); va' = v1; vs' = vs.push(vid); }};
  es = loop i {{ initial .out: [ClassEdge] = []; while i < 7; out' = out.push(ClassEdge(a: ns.vs[i] else #outOfBounds -> ValId(raw: 0), b: ns.vs[i + 1] else #outOfBounds -> ValId(raw: 0))); }}.out;
  (va_c, cls) = build_min_key_classes(ns.va, ns.vs, es, opt_interner_none());
  ivs = loop i {{ initial .out: [IvTriple] = []; while i < 4; lo = ns.vs[i] else #outOfBounds -> ValId(raw: 0); hi = ns.vs[i + 2] else #outOfBounds -> ValId(raw: 0); out' = out.push(IvTriple(lo:, hi:, idx: i, val: lo)); }}.out;
  (_, ov) = sweep_interval_overlaps(va_c, ivs, ivs, true, opt_interner_none());
  hard_ok = match val_get(va_c, cls) {{ #family(fs) -> fs.len == 1, _ -> false }} && ov.len == 10;
  (if sync_ok then 1 else 0) + (if kp_ok then 10 else 0) + (if memo_host_ok && hard_ok then 100 else 0)
}}

main() -> int = check_eval_deltas();
"#
    );
    let _ = assert_jit_parity(
        "kernel_eval_deltas",
        &link_packages("kernel_eval_deltas", k_pkgs, &entry_eval)?,
        "int:111",
    )?;
    Ok(())
}
