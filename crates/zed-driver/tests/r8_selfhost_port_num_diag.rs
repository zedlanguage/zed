#![forbid(unsafe_code)]
//! Differential parity, canonical-format, and 4-way stripped AOT ELF suite for
//! `zed/selfhost/num/` (`crates/zed-num`) and `zed/selfhost/diag/` (`crates/zed-diag`).
use std::sync::atomic::{AtomicU64, Ordering as AtomOrd};
use std::{error::Error, fmt::Display, fs, hash::Hash, hash::Hasher, num::ParseIntError};
use std::{num::Wrapping, path::Path, path::PathBuf};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST as DENY, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_diag::{DiagError as DE, RepairSafety as RS, *};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::*;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::{CanonBf16 as Bf16, CanonF16 as F16, RoundMode as M, *};
use zed_rt::{OwnedWord, RtContext};
use zed_span::{BytePos, FileId, SourceMap, Span};
use zed_syntax::ast_eq::ast_structurally_equal;
use zed_syntax::{format_source_canonical_with_mode, parse_module_with_mode};
type TestRes = Result<(), Box<dyn Error>>;
/// Joins the `Display` forms of its arguments with `|`, matching the probe output layout.
macro_rules! cat {
    ($($e:expr),+ $(,)?) => { [$($e.to_string()),+].join("|") };
}
struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, AtomOrd::Relaxed);
        let name = format!("zed_r8_port_nd_{label}_{}_{id}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
fn dot_assign_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    }
}
fn no_prelude() -> CompileConfig {
    CompileConfig {
        use_prelude: false,
        ..CompileConfig::default()
    }
}
/// Appends every file under `dir` to `out`, then sorts `out`.
fn walk(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    for e in fs::read_dir(dir)? {
        let p = e?.path();
        if p.is_dir() {
            walk(&p, out)?;
        } else {
            out.push(p);
        }
    }
    out.sort();
    Ok(())
}
/// Stages `num/`, `diag/` and their `span/` dependency in a fresh temporary workspace.
fn stage_ws(label: &str) -> Result<TempDirGuard, Box<dyn Error>> {
    let tmp = TempDirGuard::new(label)?;
    let manifest = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\n\
        options = \"bootstrap, deterministic\";\n";
    fs::write(tmp.0.join("zed.manifest"), manifest)?;
    let (root, mut files) = (Path::new(ROOT).join("zed/selfhost"), Vec::new());
    walk(&root.join("num"), &mut files)?;
    walk(&root.join("diag"), &mut files)?;
    walk(&root.join("span"), &mut files)?;
    for f in files {
        let out = tmp.0.join(f.strip_prefix(&root)?);
        fs::create_dir_all(out.parent().ok_or("no parent")?)?;
        fs::copy(&f, out)?;
    }
    Ok(tmp)
}
/// A probe module compiled through the residual JIT; every probe takes and returns strings.
struct CompiledProbe {
    unit: CompiledUnit,
    jit: JitModule,
}
impl CompiledProbe {
    fn build(ws_root: &Path, entry_rel: &str, entry_src: &str) -> Result<Self, Box<dyn Error>> {
        let entry = ws_root.join(entry_rel);
        fs::write(&entry, entry_src)?;
        let ws = load_workspace_from_file(&entry, &dot_assign_pkg_cfg())?;
        let d = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
        assert!(!ws.has_errors(), "{d}");
        let linked = link_workspace_to_source(&ws);
        let unit = compile_source_with_mode(entry_rel, &linked, no_prelude(), DotAssign)?;
        if unit.has_errors() {
            return Err(unit.render_diagnostics(DiagFormat::Plain).into());
        }
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let cfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
        Ok(Self { unit, jit })
    }
    /// Calls `fn_name` with string arguments and checks that the heap is empty afterward.
    fn s(&self, fn_name: &str, args: &[&str]) -> Result<String, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let mut owned = Vec::with_capacity(args.len());
        for a in args {
            owned.push(ctx.heap.alloc_rope_str_owned(a)?);
        }
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let sym = self.unit.interner.get(fn_name);
        let sym = sym.ok_or_else(|| format!("missing `{fn_name}`"))?;
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &refs)?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
        for w in owned {
            ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(ctx.heap.live_objects(), 0, "RtHeap leak after `{fn_name}`");
        match &val {
            Value::Str(s) => Ok(s.clone()),
            other => Err(format!("`{fn_name}` returned {other:?}").into()),
        }
    }
}
/// Splits a `;`-separated table of whitespace-separated rows.
fn rows(table: &str) -> impl Iterator<Item = Vec<&str>> {
    table.split(';').map(|r| r.split_whitespace().collect())
}
/// Parses whitespace-separated hexadecimal bit patterns.
fn hex(s: &str) -> Result<Vec<u64>, ParseIntError> {
    let words = s.split_whitespace();
    words.map(|x| u64::from_str_radix(x, 16)).collect()
}
fn int(s: &str) -> Int {
    let (neg, digs) = s.strip_prefix('-').map_or((false, s), |r| (true, r));
    let ten = Int::from(10i64);
    let v = digs
        .bytes()
        .fold(Int::zero(), |a, b| a.mul(&ten).add(&Int::from(b - b'0')));
    if neg { v.neg() } else { v }
}
/// Evaluates a sum of signed terms such as `-p64+p10-3`, where `pK` stands for `2^K`.
fn pw(s: &str) -> Result<Int, Box<dyn Error>> {
    let mut acc = Int::zero();
    for t in s.replace('-', "+-").split('+').filter(|t| !t.is_empty()) {
        let (neg, b) = t.strip_prefix('-').map_or((false, t), |r| (true, r));
        let v = b
            .strip_prefix('p')
            .map_or_else(|| Ok(int(b)), |k| k.parse().map(|k| Int::from(2).pow(k)))?;
        acc = acc.add(&if neg { v.neg() } else { v });
    }
    Ok(acc)
}
/// One step of Knuth's MMIX linear congruential generator.
fn lcg(st: &mut u64) -> u64 {
    *st = (Wrapping(*st) * Wrapping(0x5851_f42d_4c95_7f2d) + Wrapping(0x1405_7b7e_f767_814f)).0;
    *st
}
fn res<T: Display>(r: Result<T, NumError>) -> String {
    r.map_or_else(|e| e.to_string(), |v| v.to_string())
}
fn opt<T: Display>(o: Option<T>) -> String {
    o.map_or_else(|| "none".to_owned(), |v| v.to_string())
}
fn join<T: Display>(xs: &[T]) -> String {
    xs.iter().map(T::to_string).collect::<Vec<_>>().join(",")
}
fn pair(r: Result<Option<(Int, Int)>, NumError>) -> String {
    res(r.map(|o| opt(o.map(|(x, m)| format!("{x},{m}")))))
}
fn sp(f: FileId, s: u32, e: u32) -> Span {
    Span::new(f, BytePos(s), BytePos(e))
}
/// Records the `Hash` token stream of an [`Int`] so the Zed `int_hash_tokens` port can be compared.
#[derive(Default)]
struct TokenHasher(Vec<u64>);
impl Hasher for TokenHasher {
    fn finish(&self) -> u64 {
        0
    }
    /// `write_u8`, `write_usize` and `write_u64` forward their native-endian bytes here.
    fn write(&mut self, b: &[u8]) {
        // Little-endian decode; the AOT checks in this file also require an x86-64 host.
        self.0
            .push(b.iter().rev().fold(0, |a, &x| (a << 8) | u64::from(x)));
    }
}
fn rust_hash_tokens(n: &Int) -> String {
    let mut h = TokenHasher::default();
    n.hash(&mut h);
    join(&h.0)
}
#[test]
fn test_01_hygiene_canon_fmt_and_dot_assign_typecheck() -> TestRes {
    let (root, mut files) = (Path::new(ROOT), Vec::new());
    walk(&root.join("zed/selfhost/num"), &mut files)?;
    let num_n = files.len();
    walk(&root.join("zed/selfhost/diag"), &mut files)?;
    assert!(num_n >= 21 && files.len() - num_n >= 22);
    let mut drift = Vec::new();
    for path in &files {
        let rel = path.strip_prefix(root)?.display().to_string();
        let is_zed = path.extension() == Some("zed".as_ref());
        assert!(is_zed, "{rel} is not a .zed file");
        let src = fs::read_to_string(path)?;
        assert!(src.lines().count() <= 500, "{rel} > 500 LOC");
        let doc = src.starts_with("//!") && src.contains("///");
        assert!(doc, "{rel} missing ZedDoc");
        // A top-level item (each function) is its column-0 header plus the indented and closing
        // lines after it; `run` counts those lines, skipping blank ones, and must stay below 80.
        let mut run = 0;
        for (i, line) in src.lines().enumerate().filter(|(_, l)| !l.is_empty()) {
            run = (run + 1) * usize::from(line.starts_with([' ', '\t', '}', ')', ']']));
            assert!(run < 80, "{rel}:{} function > 80 LOC", i + 1);
        }
        for (i, line) in src.lines().enumerate() {
            assert!(line.chars().count() <= 110, "{rel}:{} > 110 cols", i + 1);
            // Split so that this file does not itself contain a host path prefix.
            let host = line.contains(concat!("/ho", "me/"));
            assert!(!host, "{rel}:{} host path", i + 1);
            let nested = line.starts_with(' ') || line.starts_with('\t');
            let bad = nested && line.trim_start().starts_with("local ");
            assert!(!bad, "{rel}:{} nested `local`", i + 1);
        }
        let mut i1 = Interner::new();
        let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, DotAssign);
        assert!(p1.errors.is_empty(), "{rel} parse: {:?}", p1.errors);
        let f1 = format_source_canonical_with_mode(FileId(0), &src, DotAssign)?;
        if f1.changed || f1.formatted != src {
            drift.push(rel.clone());
        }
        let f2 = format_source_canonical_with_mode(FileId(0), &f1.formatted, DotAssign)?;
        assert_eq!(f1.formatted, f2.formatted, "{rel} CanonFmt non-idempotent");
        let mut i2 = Interner::new();
        let p2 = parse_module_with_mode(FileId(1), &f1.formatted, &mut i2, DotAssign);
        assert!(p2.errors.is_empty(), "{rel} reparse: {:?}", p2.errors);
        let same =
            ast_structurally_equal(&p1.arena, &i1, &p1.top_decls, &p2.arena, &i2, &p2.top_decls);
        assert!(same, "{rel} CanonFmt changed the AST");
    }
    assert!(drift.is_empty(), "CanonFmt DotAssign drift: {drift:?}");
    let ws = stage_ws("ws_chk")?;
    for entry in ["num/lib.zed", "diag/lib.zed"] {
        let c = compile_workspace_file(&ws.0.join(entry), dot_assign_pkg_cfg())?;
        let ok = !c.has_errors() && c.diagnostics.warning_count() == 0;
        assert!(ok, "{entry}:\n{}", c.render_diagnostics(DiagFormat::Plain));
    }
    Ok(())
}
const PROBE_NUM_ZED: &str = r#"
//! Differential parity probe for `zed/selfhost/num/`.
import num.arith.{CrtPair, ceil_div, crt, egcd, floor_div, gcd, iroot, isqrt, lcm, lcm_checked};
import num.arith_crt.{crt_many};
import num.convert_cast.{f64_to_int_trunc, format_f32_canonical_bits, format_f64_canonical,
  int_to_f32_round_bits, int_to_f64_round, rat_to_f32_round_bits, rat_to_f64_round, rat_to_int_trunc};
import num.bfloat16.{canon_bf16_classify, canon_bf16_cmp, canon_bf16_from_bits, canon_bf16_from_f32_bits,
  canon_bf16_from_f64, canon_bf16_next_down, canon_bf16_next_up, canon_bf16_to_bits, canon_bf16_to_f32_bits,
  canon_bf16_to_f64};
import num.error.{NumError, Ord, int_dec_str, num_error_message, ord_to_int};
import num.float.{CanonF64, FloatClass, canon_f64_classify, canon_f64_from_bits, canon_f64_next_down,
  canon_f64_next_up, canon_f64_sort_slice, canon_f64_to_bits, canon_f64_total_order_key, f64_from_bits,
  f64_to_bits, int_to_f64_exact};
import num.float.display.{canon_bf16_to_string, canon_f16_to_string, canon_f32_to_string,
  canon_f64_to_string};
import num.float.pow.{float_pow_int};
import num.float16.{canon_f16_classify, canon_f16_cmp, canon_f16_from_bits, canon_f16_from_f32_bits,
  canon_f16_from_f64, canon_f16_next_down, canon_f16_next_up, canon_f16_to_bits, canon_f16_to_f32_bits,
  canon_f16_to_f64};
import num.float32.{canon_f32_classify, canon_f32_cmp, canon_f32_from_bits, canon_f32_next_down,
  canon_f32_next_up, canon_f32_to_bits};
import num.int.{Int, int_abs, int_add, int_bit_len, int_cmp, int_from_bigint, int_from_zed, int_hash_tokens,
  int_is_odd, int_mul, int_neg, int_signum, int_sub, int_to_string, int_to_zed, int_zero};
import num.int.bigint.{limbs_from_dec};
import num.int.convert.{int_pow_checked, int_to_i128, int_to_i16, int_to_i32, int_to_i64, int_to_i8,
  int_to_u128, int_to_u16, int_to_u32, int_to_u64, int_to_u8};
import num.int.ops.{int_div_euclid, int_div_floor, int_gcd, int_lcm, int_mod_floor, int_pow_u32,
  int_rem_euclid, int_rem_positive};
import num.rat.{Rat, rat_add, rat_ceil, rat_cmp, rat_cmp_int, rat_div, rat_floor, rat_from_int, rat_mul,
  rat_new, rat_pow_checked, rat_recip, rat_sub, rat_to_string, rat_trunc};
import num.rat.float_conv.{canon_bf16_from_rat, canon_f16_from_rat, rat_cmp_canon_bf16, rat_cmp_canon_f16,
  rat_cmp_f32_bits, rat_cmp_f64, rat_from_f32_bits, rat_from_f64, rat_to_f32_rne_bits, rat_to_f64_rne};
import num.rat.round.{rat_allocate, rat_round_int, rat_round_places};
import num.rat.sort.{rat_sort_slice};
local parse_int(s: Utf8String) -> Int {
  bs = s.bytes(); if bs.len > 0 && (bs[0] else #outOfBounds -> 0) == 45 {
    int_from_bigint(true, limbs_from_dec(str_from_bytes(bs.slice(1, bs.len)) else _ -> "0")
      else #invalidDecimal -> [])
  } else { int_from_bigint(false, limbs_from_dec(s) else #invalidDecimal -> []) }
}
local zi(s: Utf8String) -> int = int_to_zed(parse_int(s));
// Parses a `,`-separated list of decimal integers.
local ints(s: Utf8String) -> [Int] { bs = s.bytes(); loop i { initial .xs: [Int] = []; initial .a = 0;
  while i <= bs.len; sep = i == bs.len || (bs[i] else #outOfBounds -> 44) == 44;
  xs' = if sep { xs.push(parse_int(str_from_bytes(bs.slice(a, i)) else _ -> "0")) } else { xs };
  a' = if sep then i + 1 else a; }.xs }
local d(x: int) -> Utf8String = "|" ++ int_dec_str(x); local o(x: Ord) -> Utf8String = d(ord_to_int(x));
local n(x: Int) -> Utf8String = "|" ++ int_to_string(x);
local q(r: Rat) -> Utf8String = "|" ++ rat_to_string(r);
// Errors print their `Display` text through `num_error_message`.
local fe(e: NumError) -> Utf8String = "|" ++ num_error_message(e);
// A struct pattern takes the value; the remaining arm then holds only `NumError`.
local fi(r: Int | NumError) -> Utf8String = match r { Int(repr: x) -> n(Int(repr: x)), e -> fe(e) };
local fr(r: Rat | NumError) -> Utf8String =
  match r { Rat(num: a, den: b) -> q(Rat(num: a, den: b)), e -> fe(e) };
local fcrt(r: CrtPair | #none | NumError) -> Utf8String = match r { #none -> "|none",
  CrtPair(rem: a, modulus: m) -> n(a) ++ "," ++ int_to_string(m), e -> fe(e) };
local foi(v: int | #none) -> Utf8String = match v { #none -> "|none", x -> d(x) };
local foo(v: Ord | #none) -> Utf8String = match v { #none -> "|none", x -> o(x) };
local fcls(c: FloatClass) -> Utf8String = match c { #nan -> "|Nan", #negInf -> "|NegInf",
  #posInf -> "|PosInf", #negZero -> "|NegZero", #posZero -> "|PosZero", #subnormal -> "|Subnormal",
  #normal -> "|Normal" };
local list(xs: [Utf8String]) -> Utf8String = loop i { initial .s = ""; while i < xs.len;
  s' = s ++ (if i > 0 then "," else "") ++ (xs[i] else #outOfBounds -> ""); }.s;
local rats(xs: [Rat]) -> Utf8String = "|" ++ list(loop i { initial .s: [Utf8String] = []; while i < xs.len;
  s' = s.push(match xs[i] { #outOfBounds -> "", v -> rat_to_string(v) }); }.s);
// Every probe returns its fields as `|f1|f2|...`; the Rust side drops the leading `|`.
p_int_bin(a_s: Utf8String, b_s: Utf8String) -> Utf8String { a = parse_int(a_s); b = parse_int(b_s);
  n(int_add(a, b)) ++ n(int_sub(a, b)) ++ n(int_mul(a, b)) ++ fi(int_div_floor(a, b))
  ++ fi(int_mod_floor(a, b)) ++ fi(int_div_euclid(a, b)) ++ fi(int_rem_euclid(a, b))
  ++ fi(int_rem_positive(a, b)) ++ n(int_gcd(a, b)) ++ n(int_lcm(a, b)) ++ o(int_cmp(a, b)) }
p_int_unary(a_s: Utf8String) -> Utf8String { a = parse_int(a_s); ht = int_hash_tokens(a);
  hts = if ht.sign_tag == 0 { "|0" } else {
    loop i { initial .s = d(ht.sign_tag) ++ "," ++ int_dec_str(ht.u64_digits.len);
    while i < ht.u64_digits.len; s' = s ++ "," ++ int_dec_str(ht.u64_digits[i] else #outOfBounds -> 0); }.s };
  n(a) ++ n(int_neg(a)) ++ n(int_abs(a)) ++ d(int_signum(a)) ++ d(int_bit_len(a))
  ++ (if int_is_odd(a) then "|1" else "|0") ++ foi(int_to_i8(a)) ++ foi(int_to_u8(a)) ++ foi(int_to_i16(a))
  ++ foi(int_to_u16(a)) ++ foi(int_to_i32(a)) ++ foi(int_to_u32(a)) ++ foi(int_to_i64(a))
  ++ foi(int_to_u64(a)) ++ foi(int_to_i128(a)) ++ foi(int_to_u128(a)) ++ hts }
p_int_pow(b_s: Utf8String, e_s: Utf8String, mb: Utf8String) -> Utf8String { b = parse_int(b_s);
  e = parse_int(e_s); fi(int_pow_checked(b, e, zi(mb)))
  ++ match int_to_u32(e) { #none -> "|none", u -> if u <= 64 then n(int_pow_u32(b, u)) else "|none" } }
p_arith(a_s: Utf8String, b_s: Utf8String, c_s: Utf8String, d_s: Utf8String, mb_s: Utf8String) -> Utf8String {
  a = parse_int(a_s); b = parse_int(b_s); c = parse_int(c_s); dd = parse_int(d_s); mb = zi(mb_s);
  eg = egcd(a, b); n(gcd(a, b)) ++ n(lcm(a, b)) ++ fi(lcm_checked(a, b, mb)) ++ n(eg.g)
  ++ "," ++ int_to_string(eg.x) ++ "," ++ int_to_string(eg.y) ++ fcrt(crt(a, b, c, dd, mb))
  ++ fi(floor_div(a, b)) ++ fi(ceil_div(a, b)) ++ fi(isqrt(a)) ++ fi(iroot(a, 2)) ++ fi(iroot(a, 3))
  ++ fi(iroot(a, 0)) }
p_crt_many(mode_s: Utf8String) -> Utf8String { mode = zi(mode_s);
  mk = (r: int, m: int) -> CrtPair(rem: int_from_zed(r), modulus: int_from_zed(m));
  ps9: [CrtPair] = [mk(1, 2), mk(2, 3), mk(3, 5), mk(4, 7), mk(5, 11), mk(6, 13), mk(7, 17), mk(8, 19),
    mk(9, 23)];
  rev = loop i { initial .r: [CrtPair] = []; while i < ps9.len;
    r' = r.push(ps9[ps9.len - 1 - i] else #outOfBounds -> mk(0, 1)); }.r;
  if mode == 0 { fcrt(crt_many([], 4096)) } else if mode == 1 { fcrt(crt_many(ps9, 4096)) }
  else if mode == 2 { fcrt(crt_many(rev, 4096)) }
  else if mode == 3 { fcrt(crt_many([mk(1, 4), mk(2, 6)], 4096)) } else { fcrt(crt_many(ps9, 10)) } }
local parse_rat(nn: Utf8String, dd: Utf8String) -> Rat | #none =
  rat_new(parse_int(nn), parse_int(dd)) else _ -> #none;
p_rat_bin(an: Utf8String, ad: Utf8String, bn: Utf8String, bd: Utf8String) -> Utf8String =
  match parse_rat(an, ad) { #none -> "|a_div0", ra -> match parse_rat(bn, bd) { #none -> "|b_div0",
    rb -> q(ra) ++ q(rb) ++ q(rat_add(ra, rb)) ++ q(rat_sub(ra, rb)) ++ q(rat_mul(ra, rb))
      ++ fr(rat_div(ra, rb)) ++ fr(rat_recip(ra)) ++ o(rat_cmp(ra, rb)) ++ n(rat_floor(ra)) ++ n(rat_ceil(ra))
      ++ n(rat_trunc(ra)) ++ o(rat_cmp_int(ra, parse_int(bn))) } };
p_rat_pr(n_s: Utf8String, d_s: Utf8String, e_s: Utf8String, k_s: Utf8String) -> Utf8String =
  match parse_rat(n_s, d_s) { #none -> "|div0", r -> { k = zi(k_s);
    fr(rat_pow_checked(r, parse_int(e_s), 4096)) ++ n(rat_round_int(r, #floor)) ++ n(rat_round_int(r, #ceil))
    ++ n(rat_round_int(r, #trunc)) ++ n(rat_round_int(r, #awayFromZero)) ++ n(rat_round_int(r, #tiesEven))
    ++ n(rat_round_int(r, #tiesAway)) ++ fr(rat_round_places(r, k, #tiesEven))
    ++ fr(rat_round_places(r, k, #tiesAway)) ++ d(f64_to_bits(rat_to_f64_rne(r))) ++ d(rat_to_f32_rne_bits(r))
    ++ d(canon_f16_to_bits(canon_f16_from_rat(r))) ++ d(canon_bf16_to_bits(canon_bf16_from_rat(r))) } };
p_rat_alloc(n_s: Utf8String, d_s: Utf8String, ws: Utf8String, k_s: Utf8String) -> Utf8String =
  match parse_rat(n_s, d_s) { #none -> "|div0", r -> match rat_allocate(r, ints(ws), zi(k_s)) {
      #none -> "|none", #divByZero -> fe(#divByZero), #nonPositiveModulus -> fe(#nonPositiveModulus),
      #negativeExponent -> fe(#negativeExponent), #negativeRoot -> fe(#negativeRoot),
      #nonPositiveDegree -> fe(#nonPositiveDegree), #exponentOverflow(b) -> fe(#exponentOverflow(b)),
      #modulusOverflow(b) -> fe(#modulusOverflow(b)), #invalidFloat -> fe(#invalidFloat), xs -> rats(xs) } };
p_rat_flt(b64: Utf8String, b32: Utf8String, rn: Utf8String, rd: Utf8String) -> Utf8String =
  match parse_rat(rn, rd) { #none -> "|div0", r -> { f = f64_from_bits(zi(b64)); f32_b = zi(b32);
    fr(rat_from_f64(f)) ++ fr(rat_from_f32_bits(f32_b)) ++ foo(rat_cmp_f64(r, f))
    ++ foo(rat_cmp_f32_bits(r, f32_b)) ++ foo(rat_cmp_canon_f16(r, canon_f16_from_f64(f)))
    ++ foo(rat_cmp_canon_bf16(r, canon_bf16_from_f64(f))) } };
p_rat_sort(cnt_s: Utf8String) -> Utf8String { cnt = zi(cnt_s);
  rs = loop i { initial .s: [Rat] = []; while i < cnt;
    ni = if i mod 4 == 0 { 1000000000 + ((cnt - i) mod 17) } else if i mod 4 == 1 { -(i * 37 - 1000) }
      else if i mod 4 == 2 { (i * 13) mod 29 - 14 } else { 100000000000000000 + ((i * 7) mod 13) };
    di = if i mod 4 == 0 { 1000000001 } else if i mod 4 == 3 { 100000000000000001 } else { (i mod 11) + 1 };
    s' = s.push(rat_new(int_from_zed(ni), int_from_zed(di)) else _ -> rat_from_int(int_zero())); }.s;
  rats(rat_sort_slice(rs)) }
p_flt(b64_s: Utf8String, b32_s: Utf8String, b16_s: Utf8String, bbf_s: Utf8String) -> Utf8String {
  b64 = zi(b64_s); b32 = zi(b32_s); f64v = f64_from_bits(b64);
  c64 = canon_f64_from_bits(b64); u = canon_f32_from_bits(b32);
  h = canon_f16_from_bits(zi(b16_s)); w = canon_bf16_from_bits(zi(bbf_s));
  d(canon_f64_to_bits(c64)) ++ fcls(canon_f64_classify(c64)) ++ d(canon_f64_to_bits(canon_f64_next_up(c64)))
  ++ d(canon_f64_to_bits(canon_f64_next_down(c64))) ++ d(canon_f64_total_order_key(c64))
  ++ d(canon_f32_to_bits(u)) ++ fcls(canon_f32_classify(u)) ++ d(canon_f32_to_bits(canon_f32_next_up(u)))
  ++ d(canon_f32_to_bits(canon_f32_next_down(u))) ++ o(canon_f32_cmp(u, canon_f32_from_bits(0)))
  ++ d(canon_f16_to_bits(h)) ++ fcls(canon_f16_classify(h)) ++ d(canon_f16_to_bits(canon_f16_next_up(h)))
  ++ d(canon_f16_to_bits(canon_f16_next_down(h))) ++ o(canon_f16_cmp(h, canon_f16_from_bits(0)))
  ++ d(canon_f16_to_bits(canon_f16_from_f32_bits(b32))) ++ d(canon_f16_to_bits(canon_f16_from_f64(f64v)))
  ++ d(canon_f16_to_f32_bits(h)) ++ d(f64_to_bits(canon_f16_to_f64(h)))
  ++ d(canon_bf16_to_bits(w)) ++ fcls(canon_bf16_classify(w)) ++ d(canon_bf16_to_bits(canon_bf16_next_up(w)))
  ++ d(canon_bf16_to_bits(canon_bf16_next_down(w))) ++ o(canon_bf16_cmp(w, canon_bf16_from_bits(0)))
  ++ d(canon_bf16_to_bits(canon_bf16_from_f32_bits(b32))) ++ d(canon_bf16_to_bits(canon_bf16_from_f64(f64v)))
  ++ d(canon_bf16_to_f32_bits(w)) ++ d(f64_to_bits(canon_bf16_to_f64(w))) }
p_f64_pow(b64: Utf8String, exp_s: Utf8String) -> Utf8String =
  d(f64_to_bits(float_pow_int(f64_from_bits(zi(b64)), parse_int(exp_s))));
p_f64_sort() -> Utf8String {
  sp: [int] = [9221120237041090561, 18442240474082181120, 9218868437227405312, 9223372036854775808,
    0, 1, 9223372036854775809, 4607182418800017408, 13830554455654793216];
  xs = loop i { initial .s: [CanonF64] = []; while i < 160;
    b = if i < sp.len { sp[i] else #outOfBounds -> 0 } else { f64_to_bits(int_to_f64_exact(i - 80) * 0.125) };
    s' = s.push(canon_f64_from_bits(b)); }.s;
  sr = canon_f64_sort_slice(xs);
  "|" ++ list(loop i { initial .s: [Utf8String] = []; while i < sr.len;
    s' = s.push(match sr[i] { #outOfBounds -> "0", v -> int_dec_str(canon_f64_to_bits(v)) }); }.s) }
p_cast(b64: Utf8String, b32: Utf8String, nn: Utf8String, dd: Utf8String) -> Utf8String { i = parse_int(nn);
  f = f64_from_bits(zi(b64)); (match f64_to_int_trunc(f) { #none -> "|none", v -> n(v) })
  ++ d(f64_to_bits(int_to_f64_round(i))) ++ d(int_to_f32_round_bits(i)) ++ "|" ++ format_f64_canonical(f)
  ++ "|" ++ format_f32_canonical_bits(zi(b32)) ++ match parse_rat(nn, dd) { #none -> "|div0",
    r -> n(rat_to_int_trunc(r)) ++ d(f64_to_bits(rat_to_f64_round(r))) ++ d(rat_to_f32_round_bits(r)) } }
// The `Display` probe returns the bare text without a leading `|`.
p_flt_str(kind: Utf8String, b_s: Utf8String) -> Utf8String { b = zi(b_s);
  if kind == "f64" { canon_f64_to_string(canon_f64_from_bits(b)) }
  else if kind == "f32" { canon_f32_to_string(canon_f32_from_bits(b)) }
  else if kind == "f16" { canon_f16_to_string(canon_f16_from_bits(b)) }
  else { canon_bf16_to_string(canon_bf16_from_bits(b)) } }
main() -> int = 0;
"#;
const INT_PAIRS: &str = "0 1;7 0;-7 3;7 -3;-7 -3;9223372036854775807 1;-9223372036854775808 -1;\
    -9223372036854775808 9223372036854775807;\
    123456789012345678901234567890123456789 -98765432109876543210987654321;\
    -340282366920938463463374607431768211456 170141183460469231731687303715884105727";
const INT_SINGLES: &str = "0 1 -1 127 -128 255 32767 -32768 65535 2147483647 -2147483648 4294967295 \
    9223372036854775807 -9223372036854775808 18446744073709551615 \
    170141183460469231731687303715884105727 -170141183460469231731687303715884105728 \
    340282366920938463463374607431768211455 340282366920938463463374607431768211456";
const ARITH_ROWS: &str = "1071 462 3 7 256;-27 6 5 9 256;2 6 5 9 256;2 6 3 9 256;1 0 2 3 256;\
    1000000000000000000000000000000000 1000000007 123 1000000009 512;\
    12345678901234567890 9876543210987654321 1 9876543210987654323 32";
/// Hex bit patterns: f64, f32, f16, bf16.
const FLT_ROWS: &str = "0 0 0 0;8000000000000000 80000000 8000 8000;1 1 1 1;\
    3ff8000000000000 3fc00000 3e00 3fc0;7fefffffffffffff 7f7fffff 7bff 7f7f;\
    7ff0000000000000 7f800000 7c00 7f80;fff0000000000000 ff800000 fc00 ff80;\
    fff8123456789abc ffc01234 fe01 ffc1;3ff0040000000001 3f801001 3c01 3f81";
/// f64 base bits (hex) and integer exponent for `float_pow_int`.
const POW_ROWS: &str = "7ff8000000000000 0;0 -3;8000000000000000 -3;8000000000000000 2;\
    bff0000000000000 100000000000000000000001;fff0000000000000 -3;4000000000000000 1023;\
    4000000000000000 -1074;3ff0000000000001 100000;3ff000001ad7f29b -500000;\
    3ff8000000000000 100000000000000000000";
/// `num/den` cast rows in [`pw`] notation: integer ties, f64/f32 overflow, subnormals, underflow.
const CAST_ROWS: &str = "p70/1 -p70/3 p64+p10/1 p64+p10+1/1 p1024-p971/1 p1024-1/1 -p1024+1/1 p130/1 \
    p70+p46+1/1 -7/2 1/p1074 1/p1075 3/p1075 1/p1080 p54-2/p1076 p1025/1 p1024-p970/1 p1024-p970-1/1 \
    -p1024+p970/1 p80/1 p53+1/2 p53+3/2 0/1 -123/1 1/p149 1/p150 3/p151 p128-p104/1 p128-p103/1 5/3 -1/3";
/// f64 bit patterns (hex) cycled through the cast rows: zeros, fractions, ±2^70, NaNs, ±inf, limits.
const CAST_F64: &str = "0 8000000000000000 3feffffde7210be9 10000000000000 4045733333333333 \
    c045733333333333 4450000000000000 c450000000000000 7ff8000000000000 fff8123456789abc \
    7ff0000000000000 fff0000000000000 400c000000000000 7fefffffffffffff 1";
/// f32 bit patterns (hex): NaNs, ±inf, 0.1, -0, 3.5, the largest and smallest values, and 1e30.
const CAST_F32: &str =
    "7fc00000 ffc01234 7f800000 ff800000 3dcccccd 80000000 40600000 7f7fffff 1 7149f2ca";
#[test]
fn test_02_differential_parity_zed_num() -> TestRes {
    let ws = stage_ws("num_par")?;
    let probe = CompiledProbe::build(&ws.0, "probe_num.zed", PROBE_NUM_ZED)?;
    // Every probe used here prefixes each field with `|`; drop the first one.
    let call = |f: &str, a: &[&str]| probe.s(f, a).map(|mut s| s.split_off(1));
    for v in rows(INT_PAIRS) {
        let (a, b) = (int(v[0]), int(v[1]));
        let exp = cat! {
            a.add(&b), a.sub(&b), a.mul(&b), res(a.div_floor(&b)), res(a.mod_floor(&b)),
            res(a.div_euclid(&b)), res(a.rem_euclid(&b)), res(a.rem_positive(&b)), a.gcd(&b),
            a.lcm(&b), a.cmp(&b) as i8
        };
        assert_eq!(call("p_int_bin", &v)?, exp);
    }
    for s in INT_SINGLES.split_whitespace() {
        let a = int(s);
        let exp = cat! {
            a, a.neg(), a.abs(), a.signum(), a.bit_len(), u8::from(a.is_odd()), opt(a.to_i8()),
            opt(a.to_u8()), opt(a.to_i16()), opt(a.to_u16()), opt(a.to_i32()), opt(a.to_u32()),
            opt(a.to_i64()), opt(a.to_u64()), opt(a.to_i128()), opt(a.to_u128()),
            rust_hash_tokens(&a)
        };
        assert_eq!(call("p_int_unary", &[s])?, exp);
    }
    for v in rows("0 0 64;2 64 128;-3 15 128;2 100 64;5 -1 64;1 99999999999999999999999 0;2 1 0") {
        let (b, e, mb) = (int(v[0]), int(v[1]), v[2].parse::<u64>()?);
        let eu = opt(e.to_u32().filter(|&u| u <= 64).map(|u| b.pow(u)));
        assert_eq!(call("p_int_pow", &v)?, cat!(res(b.pow_checked(&e, mb)), eu));
    }
    for v in rows(ARITH_ROWS) {
        let ([a, b, c, d], mb) = ([0, 1, 2, 3].map(|i| int(v[i])), v[4].parse::<u64>()?);
        let (g, x, y) = egcd(&a, &b);
        let exp = cat! {
            gcd(&a, &b), lcm(&a, &b), res(lcm_checked(&a, &b, mb)), format!("{g},{x},{y}"),
            pair(crt(&a, &b, &c, &d, mb)), res(floor_div(&a, &b)), res(ceil_div(&a, &b)),
            res(isqrt(&a)), res(iroot(&a, 2)), res(iroot(&a, 3)), res(iroot(&a, 0))
        };
        assert_eq!(call("p_arith", &v)?, exp);
    }
    let ps9: Vec<(Int, Int)> = rows("1 2;2 3;3 5;4 7;5 11;6 13;7 17;8 19;9 23")
        .map(|v| (int(v[0]), int(v[1])))
        .collect();
    let rev: Vec<(Int, Int)> = ps9.iter().rev().cloned().collect();
    let small = [(Int::from(1), Int::from(4)), (Int::from(2), Int::from(6))];
    let sets: [&[(Int, Int)]; 4] = [&[], &ps9, &rev, &small];
    let crts = sets.map(|ps| crt_many(ps, 4096));
    for (mode, r) in crts.into_iter().chain([crt_many(&ps9, 10)]).enumerate() {
        let got = call("p_crt_many", &[&mode.to_string()])?;
        assert_eq!(got, pair(r), "crt_many {mode}");
    }
    for v in rows("6 -9 1 3;0 5 7 11;3 4 -3 4;123456789012345678901 987654321098765432109 -42 17") {
        let ra = Rat::new(int(v[0]), int(v[1]))?;
        let rb = Rat::new(int(v[2]), int(v[3]))?;
        let exp = cat! {
            ra, rb, ra.add(&rb), ra.sub(&rb), ra.mul(&rb), res(ra.div(&rb)), res(ra.recip()),
            ra.cmp(&rb) as i8, ra.floor(), ra.ceil(), ra.trunc(), ra.cmp_int(&int(v[2])) as i8
        };
        assert_eq!(call("p_rat_bin", &v)?, exp);
    }
    let big = "100000000000000000000000000000000";
    let table = format!("5 2 3 0;-5 2 -2 1;7 3 0 2;1 {big} 1 -2;{big} 3 1 0");
    for v in rows(&table) {
        let (r, k) = (Rat::new(int(v[0]), int(v[1]))?, v[3].parse::<i64>()?);
        let rd = |m| r.round_int(m);
        let rp = |m| res(r.round_places(k, m));
        let exp = cat! {
            res(r.pow_checked(&int(v[2]), 4096)), rd(M::Floor), rd(M::Ceil), rd(M::Trunc),
            rd(M::AwayFromZero), rd(M::TiesEven), rd(M::TiesAway), rp(M::TiesEven), rp(M::TiesAway),
            r.to_f64_rne().to_bits(), r.to_f32_rne().to_bits(), F16::from_rat(&r).to_bits(),
            Bf16::from_rat(&r).to_bits()
        };
        assert_eq!(call("p_rat_pr", &v)?, exp);
    }
    // Rows `num den weights k`: fixed rows (the last two reorder unequal remainders), then random rows.
    let mut alloc = String::from(
        "100 1 1,1,1 2;10 3 2,3,5 1;100 1 0,0,0 2;100 1 1,-1,2 2;-180 3 1,81,0 -1;2960 2 2,1,1,3 1",
    );
    let mut st = 0xa110_c8ed_u64;
    for _ in 0..50 {
        let (a, b, c) = (lcg(&mut st), lcg(&mut st), lcg(&mut st));
        let w: Vec<_> = (0..=(b >> 61) % 5).map(|j| (c >> (8 * j)) % 100).collect();
        let sign = if a >> 60 == 0 { "-" } else { "" };
        let n = (a % 20_001).cast_signed() - 10_000;
        let k = ((a >> 40) % 6).cast_signed() - 2;
        alloc += &format!(";{n} {} {sign}{} {k}", b % 97 + 1, join(&w));
    }
    for v in rows(&alloc) {
        let r = Rat::new(int(v[0]), int(v[1]))?;
        let ws: Vec<Int> = v[2].split(',').map(int).collect();
        let got = r.allocate(&ws, v[3].parse()?);
        let exp = res(got.map(|o| opt(o.map(|xs| join(&xs)))));
        assert_eq!(call("p_rat_alloc", &v)?, exp, "alloc {v:?}");
    }
    let chk_cast = |b: u64, b32: u64, n: Int, d: Int| -> TestRes {
        let (f, r) = (f64::from_bits(b), Rat::new(n.clone(), d.clone())?);
        let exp = cat! {
            opt(f64_to_int_trunc(f)), int_to_f64_round(&n).to_bits(),
            int_to_f32_round(&n).to_bits(), format_f64_canonical(f),
            format_f32_canonical(f32::from_bits(u32::try_from(b32)?)), rat_to_int_trunc(&r),
            rat_to_f64_round(&r).to_bits(), rat_to_f32_round(&r).to_bits()
        };
        let args = [b.to_string(), b32.to_string(), n.to_string(), d.to_string()];
        let got = call("p_cast", &args.each_ref().map(String::as_str))?;
        assert_eq!(got, exp, "cast {:?}", &args[..2]);
        Ok(())
    };
    let (f64s, f32s) = (hex(CAST_F64)?, hex(CAST_F32)?);
    for (i, nd) in CAST_ROWS.split_whitespace().enumerate() {
        let (n, d) = nd.split_once('/').ok_or("bad cast row")?;
        chk_cast(f64s[i % f64s.len()], f32s[i % f32s.len()], pw(n)?, pw(d)?)?;
    }
    // Pseudo-random rows: random bit patterns, and `num/den` whose magnitude spans 2^-1087..2^1087.
    for _ in 0..60 {
        let (a, b, c) = (lcg(&mut st), lcg(&mut st), lcg(&mut st));
        let n = Int::from(b).mul(&Int::from(2).pow(u32::try_from(a >> 54)?));
        let d = Int::from(c | 1).mul(&Int::from(2).pow(u32::try_from(c >> 54)?));
        chk_cast(a, b >> 32, if a & 1 == 1 { n.neg() } else { n }, d)?;
    }
    let e17 = 100_000_000_000_000_000i64;
    for cnt in [32i64, 160] {
        let mut rs = Vec::new();
        for i in 0..cnt {
            let (ni, di) = match i % 4 {
                0 => (1_000_000_000 + ((cnt - i) % 17), 1_000_000_001),
                1 => (-(i * 37 - 1000), (i % 11) + 1),
                2 => ((i * 13) % 29 - 14, (i % 11) + 1),
                _ => (e17 + ((i * 7) % 13), e17 + 1),
            };
            rs.push(Rat::new(Int::from(ni), Int::from(di))?);
        }
        Rat::sort_slice(&mut rs);
        assert_eq!(call("p_rat_sort", &[&cnt.to_string()])?, join(&rs));
    }
    let q = Rat::new(Int::from(3), Int::from(2))?;
    let (z32, z16, zb) = (CanonF32::new(0.0), F16::from_bits(0), Bf16::from_bits(0));
    for row in FLT_ROWS.split(';') {
        let h = hex(row)?;
        let (f64v, f32v) = (f64::from_bits(h[0]), f32::from_bits(u32::try_from(h[1])?));
        let (c64, c32) = (CanonF64::new(f64v), CanonF32::new(f32v));
        let c16 = F16::from_bits(u16::try_from(h[2])?);
        let cbf = Bf16::from_bits(u16::try_from(h[3])?);
        let exp = cat! {
            c64.to_bits(), format!("{:?}", c64.classify()), c64.next_up().to_bits(),
            c64.next_down().to_bits(), c64.total_order_key(), c32.to_bits(),
            format!("{:?}", c32.classify()), c32.next_up().to_bits(), c32.next_down().to_bits(),
            c32.cmp(&z32) as i8, c16.to_bits(), format!("{:?}", c16.classify()),
            c16.next_up().to_bits(), c16.next_down().to_bits(), c16.cmp(&z16) as i8,
            F16::from_f32(f32v).to_bits(), F16::from_f64(f64v).to_bits(), c16.to_f32().to_bits(),
            c16.to_f64().to_bits(), cbf.to_bits(), format!("{:?}", cbf.classify()),
            cbf.next_up().to_bits(), cbf.next_down().to_bits(), cbf.cmp(&zb) as i8,
            Bf16::from_f32(f32v).to_bits(), Bf16::from_f64(f64v).to_bits(), cbf.to_f32().to_bits(),
            cbf.to_f64().to_bits()
        };
        let d: Vec<String> = h.iter().map(u64::to_string).collect();
        let got = call("p_flt", &[&d[0], &d[1], &d[2], &d[3]])?;
        assert_eq!(got, exp, "flt {row}");
        let rf = cat! {
            res(Rat::from_f64(f64v)), res(Rat::from_f32(f32v)),
            opt(q.cmp_f64(f64v).map(|v| v as i8)), opt(q.cmp_f32(f32v).map(|v| v as i8)),
            opt(q.cmp_canon_f16(F16::from_f64(f64v)).map(|v| v as i8)),
            opt(q.cmp_canon_bf16(Bf16::from_f64(f64v)).map(|v| v as i8))
        };
        let got = call("p_rat_flt", &[&d[0], &d[1], "3", "2"])?;
        assert_eq!(got, rf, "rat_flt {row}");
    }
    for v in rows(POW_ROWS) {
        let b = hex(v[0])?[0];
        let exp = float_pow_int(f64::from_bits(b), &int(v[1])).to_bits();
        let got = call("p_f64_pow", &[&b.to_string(), v[1]])?;
        assert_eq!(got, exp.to_string(), "pow {v:?}");
    }
    let specials = "7ff8000000000001 fff0000000000000 7ff0000000000000 8000000000000000 0 1 \
        8000000000000001 3ff0000000000000 bff0000000000000";
    let mut bits = hex(specials)?;
    bits.extend((9..160).map(|i: i32| (f64::from(i - 80) * 0.125).to_bits()));
    let mut fv: Vec<CanonF64> = bits.into_iter().map(CanonF64::from_bits).collect();
    CanonF64::sort_slice(&mut fv);
    let bits: Vec<u64> = fv.iter().map(|v| v.to_bits()).collect();
    assert_eq!(call("p_f64_sort", &[])?, join(&bits));
    Ok(())
}
const PROBE_DIAG_ZED: &str = r#"
//! Differential parity probe for `zed/selfhost/diag/`.
import diag.bag.{diag_bag_error_count, diag_bag_has_errors, diag_bag_into_sorted, diag_bag_new, diag_bag_push,
  diag_bag_remark_count, diag_bag_warning_count};
import diag.diag_catalog.{all_rules, lookup_rule, render_all_rules_json};
import diag.diag_catalog_types.{rule_explain_render_plain};
import diag.dot_assign_repairs.{E_BLOCK_BARE_WITH_EXPOSED, E_BRANCH_EXPOSED_MISMATCH,
  E_DOT_EXPOSED_UNBOUND_BLOCK, E_DOT_ON_STATE_UPDATE, E_DOT_WILDCARD, E_DUPLICATE_NEXT_STATE_ASSIGN,
  E_EMPTY_DOT_EXPOSURE, E_IF_THEN_MISSING_ELSE, E_LEADING_DOT_EXPR, E_MIXED_IF_BRANCH_FORM,
  E_REDUNDANT_DOT_EXPOSURE, E_RETIRED_LOCAL_BINDING, E_SYN_BARE_ELSE, E_TOP_LEVEL_DOT_BINDING,
  W_REDUNDANT_SELF_NEXT_ASSIGN, W_UNUSED_VALUE, repair_delete_retired_local, repair_discard_unused_expr,
  repair_insert_leading_dot, repair_move_dot_to_initial, repair_remove_redundant_self_next_assign,
  repair_strip_leading_dot, repair_wrap_arm_in_braces, repairs_if_then_missing_else,
  repairs_missing_semi_before_dot_bind};
import diag.fix_plan.{fix_plan_from_diagnostics, fix_plan_render_json, fix_plan_render_plain};
import diag.model.{DiagDoc, diag_error, diag_remark, diag_warning, diag_with_active_constraint,
  diag_with_derivation_step, diag_with_note, diag_with_repair, diag_with_secondary_label,
  diag_with_target_blocker};
import diag.render_json.{render_json, render_json_batch};
import diag.render_text.{render, render_ansi, render_ansi_batch, render_plain, render_plain_batch};
import diag.repair.{TextEdit, repair_apply, repair_multi, repair_safety_as_str, repair_safety_description,
  repair_safety_parse, repair_single, repair_with_safety};
import diag.target_blocker.{target_blocker_new, target_blocker_stage_as_str, target_blocker_stage_parse,
  target_blocker_with_required_mode};
import diag.text_util.{diag_int_dec, repeat_str};
import diag.unicode_width.{display_cell_width};
import span.source.{SourceMap, source_map_new};
import span.types.{BytePos, FileId, Span, file_id_new, file_id_synthetic};
local span_raw(f: FileId, a: int, b: int) -> Span =
  Span(file: f, start: BytePos(raw: a), end: BytePos(raw: b));
local source_map_add_file(m: SourceMap, name: Utf8String, src: Utf8String) -> { map: SourceMap, id: FileId } =
  match m.add_file_raw(name, src) { #fileTooLarge(_, _) -> { .map = m; .id = file_id_synthetic(); },
    #tooManyFiles -> { .map = m; .id = file_id_synthetic(); }, (mm, f) -> { .map = mm; .id = f; } };
local build_fx() -> { sm: SourceMap, f0: FileId, src0: Utf8String, d1: DiagDoc, d2: DiagDoc, d3: DiagDoc } {
  .src0 = "\tlet café = 1 + \"🔥\" + e\u{0301};\nline2\nline3\nline4\nline5\nline6\nline7\n";
  a0 = source_map_add_file(source_map_new(), "demo\u{001B}[31m.zed", src0);
  a1 = source_map_add_file(a0.map, "other.zed", "alpha beta gamma\n"); .sm = a1.map; .f0 = a0.id;
  sp_c = span_raw(a0.id, 5, 10); sp_m = span_raw(a0.id, 1, 58); sp_o = span_raw(a1.id, 6, 10);
  b1 = diag_with_secondary_label(diag_with_secondary_label(
    diag_error("E_TYPE_MISMATCH", sp_c, "bad\u{202E}type"), sp_m, "multi-line span"), sp_o, "defined here");
  b2 = loop i { initial .d = b1; while i < 10;
    d' = diag_with_derivation_step(d, sp_c, "step " ++ diag_int_dec(i)); }.d;
  tb = target_blocker_with_required_mode(target_blocker_new("gpu", "cuda", #lower, "dynamic_alloc"),
    "noalloc");
  b3 = diag_with_target_blocker(
    diag_with_note(diag_with_active_constraint(b2, "x: int[0..]"), "see spec\tsection"), tb);
  r2 = repair_with_safety(repair_single(sp_o, "BETA", "widen"), #apiChanging);
  .d1 = diag_with_repair(diag_with_repair(b3, repair_single(sp_c, "cafe", "rename")), r2);
  .d2 = loop i { initial .d = diag_error("E_RES_CYCLE", sp_o, "import cycle"); while i < 10;
    d' = diag_with_derivation_step(d, #none, "edge " ++ diag_int_dec(i)); }.d;
  .d3 = diag_remark("R_INLINED", sp_o, "inlined helper");
}
p_diag_suite(mode: Utf8String) -> Utf8String {
  fx = build_fx(); bt = [fx.d1, fx.d2, fx.d3]; pl = fix_plan_from_diagnostics(bt, #localControlOrFallback);
  if mode == "0" { render_plain(fx.d1, fx.sm) } else if mode == "1" { render_ansi(fx.d1, fx.sm) }
  else if mode == "2" { render_json(fx.d1, fx.sm) } else if mode == "3" { render_plain_batch(bt, fx.sm) }
  else if mode == "4" { render_ansi_batch(bt, fx.sm) } else if mode == "5" { render_json_batch(bt, fx.sm) }
  else if mode == "6" { render(fx.d1, "remapped.zed", fx.src0) } else if mode == "7" {
    ll = repeat_str("a", 10000) ++ "TARGET1" ++ repeat_str("b", 10000) ++ "TARGET2";
    la = source_map_add_file(source_map_new(), "long.zed", ll);
    render_plain(diag_with_secondary_label(diag_error("E_LONG", span_raw(la.id, 10000, 10007), "long line"),
      span_raw(la.id, 20007, 20014), "far away"), la.map)
  } else if mode == "8" { fix_plan_render_plain(pl, fx.sm) }
  else if mode == "9" { fix_plan_render_json(pl, fx.sm) } else {
    w = diag_warning("W_UNUSED", span_raw(fx.f0, 0, 1), "unused");
    b = diag_bag_push(diag_bag_push(diag_bag_push(diag_bag_push(diag_bag_new(), fx.d3), fx.d1), w), fx.d1);
    diag_int_dec(diag_bag_error_count(b)) ++ "|" ++ diag_int_dec(diag_bag_warning_count(b))
    ++ "|" ++ diag_int_dec(diag_bag_remark_count(b)) ++ "|" ++ (if diag_bag_has_errors(b) then "1" else "0")
    ++ "|" ++ render_json_batch(diag_bag_into_sorted(b), fx.sm)
  } }
p_repair_apply(cid: Utf8String) -> Utf8String {
  f0 = file_id_new(0); f1 = file_id_new(1); src = "héllo world";
  te = (a: int, b: int, r: Utf8String) -> TextEdit(span: span_raw(f0, a, b), replacement: r);
  opt = if cid == "0" { repair_multi("two", [te(7, 12, "zed"), te(0, 6, "hi")]) }
    else if cid == "1" { repair_single(span_raw(f1, 0, 1), "x", "fm") }
    else if cid == "2" { repair_single(span_raw(f0, 5, 3), "x", "inv") }
    else if cid == "3" { repair_single(span_raw(f0, 0, 99), "x", "oob") }
    else if cid == "4" { repair_single(span_raw(f0, 1, 2), "x", "utf8") }
    else { repair_multi("ovl", [te(0, 4, "a"), te(3, 6, "b")]) };
  match repair_apply(opt, src, f0) {
    #fileMismatch(e, g) -> "fm:" ++ diag_int_dec(e.raw) ++ ":" ++ diag_int_dec(g.raw),
    #invertedSpan(sp) -> "inv:" ++ diag_int_dec(sp.start.raw) ++ ":" ++ diag_int_dec(sp.end.raw),
    #outOfBounds(sp, l) -> "oob:" ++ diag_int_dec(sp.end.raw) ++ ":" ++ diag_int_dec(l),
    #invalidCharBoundary(sp) -> "utf8:" ++ diag_int_dec(sp.start.raw),
    #overlappingEdits(a, b) -> "ovl:" ++ diag_int_dec(a.end.raw) ++ ":" ++ diag_int_dec(b.start.raw),
    p -> "ok:" ++ p,
  } }
p_da_repairs() -> Utf8String {
  a = source_map_add_file(source_map_new(), "da.zed", "local x = 1;\n.y = 2\nif a then b\n"); f = a.id;
  codes = E_RETIRED_LOCAL_BINDING ++ "|" ++ E_TOP_LEVEL_DOT_BINDING ++ "|" ++ E_DOT_EXPOSED_UNBOUND_BLOCK
    ++ "|" ++ E_DOT_WILDCARD ++ "|" ++ E_REDUNDANT_DOT_EXPOSURE ++ "|" ++ E_EMPTY_DOT_EXPOSURE
    ++ "|" ++ E_LEADING_DOT_EXPR ++ "|" ++ E_DOT_ON_STATE_UPDATE ++ "|" ++ E_BLOCK_BARE_WITH_EXPOSED
    ++ "|" ++ E_BRANCH_EXPOSED_MISMATCH ++ "|" ++ E_DUPLICATE_NEXT_STATE_ASSIGN
    ++ "|" ++ E_MIXED_IF_BRANCH_FORM ++ "|" ++ E_IF_THEN_MISSING_ELSE ++ "|" ++ E_SYN_BARE_ELSE
    ++ "|" ++ W_UNUSED_VALUE ++ "|" ++ W_REDUNDANT_SELF_NEXT_ASSIGN;
  ms = repairs_missing_semi_before_dot_bind(span_raw(f, 12, 12), span_raw(f, 13, 14));
  ie = repairs_if_then_missing_else(span_raw(f, 20, 31), span_raw(f, 25, 29), span_raw(f, 30, 31));
  reps = [repair_delete_retired_local(span_raw(f, 0, 6)),
    repair_strip_leading_dot(span_raw(f, 13, 14), "strip dot", #behaviorPreserving),
    repair_insert_leading_dot(span_raw(f, 6, 6), "insert dot", #apiChanging),
    repair_move_dot_to_initial(span_raw(f, 6, 6), span_raw(f, 13, 14), "x")] ++ ms ++ ie
    ++ [repair_wrap_arm_in_braces(span_raw(f, 20, 20), span_raw(f, 31, 31)),
    repair_remove_redundant_self_next_assign(span_raw(f, 0, 12), "x"),
    repair_discard_unused_expr(span_raw(f, 6, 6))];
  doc = loop i { initial .d = diag_error("E_TEST", span_raw(f, 0, 5), "da repairs"); while i < reps.len;
    nd = match reps[i] { #outOfBounds -> d, r -> diag_with_repair(d, r) }; d' = nd; }.d;
  codes ++ "\n" ++ render_json(doc, a.map) }
p_width() -> Utf8String { cps: [int] = [9, 27, 127, 133, 97, 172, 173, 0x301, 0x5B0, 0x64B, 0x600, 0x93C,
  0x941, 0xE31, 0x1161, 0x20DD, 0x754C, 0x26A1, 0x1F600, 0xE9, 0x10FFFD];
  loop i { initial .s = ""; while i < cps.len;
    s' = s ++ diag_int_dec(display_cell_width(cps[i] else #outOfBounds -> 0)); }.s }
p_cat_count() -> Utf8String = diag_int_dec(all_rules().len);
p_cat_json() -> Utf8String = render_all_rules_json();
p_cat_lookup(c: Utf8String) -> Utf8String =
  match lookup_rule(c) { #none -> "<NONE>", r -> rule_explain_render_plain(r) };
p_safety_stage(s: Utf8String) -> Utf8String = (match repair_safety_parse(s) { #none -> "none",
    v -> repair_safety_as_str(v) ++ ":" ++ repair_safety_description(v) })
  ++ "|" ++ (match target_blocker_stage_parse(s) { #none -> "none", v -> target_blocker_stage_as_str(v) });
main() -> int = 0;
"#;
#[test]
fn test_03_differential_parity_zed_diag() -> TestRes {
    let ws = stage_ws("diag_par")?;
    let probe = CompiledProbe::build(&ws.0, "probe_diag.zed", PROBE_DIAG_ZED)?;
    let src0 = "\tlet café = 1 + \"🔥\" + e\u{0301};\nline2\nline3\nline4\nline5\nline6\nline7\n";
    let mut sm = SourceMap::new();
    let f0 = sm.add_file("demo\u{001B}[31m.zed", src0)?;
    let f1 = sm.add_file("other.zed", "alpha beta gamma\n")?;
    let (sp_c, sp_m, sp_o) = (sp(f0, 5, 10), sp(f0, 1, 58), sp(f1, 6, 10));
    let mut d1 = DiagDoc::error("E_TYPE_MISMATCH", sp_c, "bad\u{202E}type")
        .with_secondary_label(sp_m, "multi-line span")
        .with_secondary_label(sp_o, "defined here");
    for i in 0..10 {
        d1 = d1.with_derivation_step(Some(sp_c), format!("step {i}"));
    }
    let tb = TargetBlocker::new("gpu", "cuda", TargetBlockerStage::Lower, "dynamic_alloc");
    let widen = RepairOption::single(sp_o, "BETA", "widen").with_safety(RS::ApiChanging);
    let d1 = d1
        .with_active_constraint("x: int[0..]")
        .with_note("see spec\tsection")
        .with_target_blocker(tb.with_required_mode("noalloc"))
        .with_repair(RepairOption::single(sp_c, "cafe", "rename"))
        .with_repair(widen);
    let mut d2 = DiagDoc::error("E_RES_CYCLE", sp_o, "import cycle");
    for i in 0..10 {
        d2 = d2.with_derivation_step(None, format!("edge {i}"));
    }
    let d3 = DiagDoc::remark("R_INLINED", sp_o, "inlined helper");
    let batch = [d1.clone(), d2, d3.clone()];
    let mut lsm = SourceMap::new();
    let long = format!("{}TARGET1{}TARGET2", "a".repeat(10_000), "b".repeat(10_000));
    let lf = lsm.add_file("long.zed", long)?;
    let ld = DiagDoc::error("E_LONG", sp(lf, 10_000, 10_007), "long line")
        .with_secondary_label(sp(lf, 20_007, 20_014), "far away");
    let plan = DiagnosticFixPlan::from_diagnostics(&batch, RS::LocalControlOrFallback);
    let mut bag = DiagBag::new();
    let w = DiagDoc::warning("W_UNUSED", sp(f0, 0, 1), "unused");
    for d in [d3, d1.clone(), w, d1.clone()] {
        bag.push(d);
    }
    let counts = cat!(bag.error_count(), bag.warning_count(), bag.remark_count());
    let has = u8::from(bag.has_errors());
    let bag_out = cat!(counts, has, render_json_batch(&bag.into_sorted(), &sm));
    let suite = [
        render_plain(&d1, &sm),
        render_ansi(&d1, &sm),
        render_json(&d1, &sm),
        render_plain_batch(&batch, &sm),
        render_ansi_batch(&batch, &sm),
        render_json_batch(&batch, &sm),
        render(&d1, "remapped.zed", src0),
        render_plain(&ld, &lsm),
        plan.render_plain(&sm),
        plan.render_json(&sm),
        bag_out,
    ];
    for (mode, exp) in suite.iter().enumerate() {
        let got = probe.s("p_diag_suite", &[&mode.to_string()])?;
        assert_eq!(&got, exp, "suite {mode}");
    }
    let (rf0, rf1) = (FileId(0), FileId(1));
    let te = |span, rep: &str| TextEdit {
        span,
        replacement: rep.to_owned(),
    };
    let mut inverted = sp(rf0, 3, 3);
    inverted.start = BytePos(5);
    let two = vec![te(sp(rf0, 7, 12), "zed"), te(sp(rf0, 0, 6), "hi")];
    let ovl = vec![te(sp(rf0, 0, 4), "a"), te(sp(rf0, 3, 6), "b")];
    let opts = [
        RepairOption::multi("two", two),
        RepairOption::single(sp(rf1, 0, 1), "x", "fm"),
        RepairOption::single(inverted, "x", "inv"),
        RepairOption::single(sp(rf0, 0, 99), "x", "oob"),
        RepairOption::single(sp(rf0, 1, 2), "x", "utf8"),
        RepairOption::multi("ovl", ovl),
    ];
    for (idx, opt) in opts.iter().enumerate() {
        let exp = match opt.apply("héllo world", rf0) {
            Ok(s) => format!("ok:{s}"),
            Err(DE::FileMismatch { expected, found }) => format!("fm:{}:{}", expected.0, found.0),
            Err(DE::InvertedSpan { span: s }) => format!("inv:{}:{}", s.start.0, s.end.0),
            Err(DE::OutOfBounds { span, len }) => format!("oob:{}:{len}", span.end.0),
            Err(DE::InvalidCharBoundary { span }) => format!("utf8:{}", span.start.0),
            Err(DE::OverlappingEdits { first, second }) => {
                format!("ovl:{}:{}", first.end.0, second.start.0)
            }
        };
        assert_eq!(probe.s("p_repair_apply", &[&idx.to_string()])?, exp);
    }
    let mut dsm = SourceMap::new();
    let df = dsm.add_file("da.zed", "local x = 1;\n.y = 2\nif a then b\n")?;
    let s = |a, b| sp(df, a, b);
    let codes = cat! {
        E_RETIRED_LOCAL_BINDING, E_TOP_LEVEL_DOT_BINDING, E_DOT_EXPOSED_UNBOUND_BLOCK,
        E_DOT_WILDCARD, E_REDUNDANT_DOT_EXPOSURE, E_EMPTY_DOT_EXPOSURE, E_LEADING_DOT_EXPR,
        E_DOT_ON_STATE_UPDATE, E_BLOCK_BARE_WITH_EXPOSED, E_BRANCH_EXPOSED_MISMATCH,
        E_DUPLICATE_NEXT_STATE_ASSIGN, E_MIXED_IF_BRANCH_FORM, E_IF_THEN_MISSING_ELSE,
        E_SYN_BARE_ELSE, W_UNUSED_VALUE, W_REDUNDANT_SELF_NEXT_ASSIGN
    };
    let mut reps = vec![
        repair_delete_retired_local(s(0, 6)),
        repair_strip_leading_dot(s(13, 14), "strip dot", RS::BehaviorPreserving),
        repair_insert_leading_dot(s(6, 6), "insert dot", RS::ApiChanging),
        repair_move_dot_to_initial(s(6, 6), s(13, 14), "x"),
    ];
    reps.extend(repairs_missing_semi_before_dot_bind(s(12, 12), s(13, 14)));
    let ie = repairs_if_then_missing_else(s(20, 31), s(25, 29), s(30, 31));
    reps.extend(ie);
    reps.push(repair_wrap_arm_in_braces(s(20, 20), s(31, 31)));
    reps.push(repair_remove_redundant_self_next_assign(s(0, 12), "x"));
    reps.push(repair_discard_unused_expr(s(6, 6)));
    let doc0 = DiagDoc::error("E_TEST", s(0, 5), "da repairs");
    let da_doc = reps.into_iter().fold(doc0, |d, r| d.with_repair(r));
    let da_exp = format!("{codes}\n{}", render_json(&da_doc, &dsm));
    assert_eq!(probe.s("p_da_repairs", &[])?, da_exp);
    // Rust `display_cell_width` is `pub(crate)`: the expected widths are those of its unit test,
    // preceded by TAB, ESC, DEL and NEL, which take one cell like every code point below U+00AD.
    assert_eq!(probe.s("p_width", &[])?, "111111000000000022211");
    let rules = all_rules();
    assert_eq!(probe.s("p_cat_count", &[])?, rules.len().to_string());
    assert_eq!(probe.s("p_cat_json", &[])?, render_all_rules_json());
    for rule in rules {
        let got = probe.s("p_cat_lookup", &[rule.code])?;
        assert_eq!(got, rule.render_plain(), "{}", rule.code);
    }
    let fz = "  e_type_mismatch  ";
    let fuzzy = lookup_rule(fz).ok_or("missing")?.render_plain();
    assert_eq!(probe.s("p_cat_lookup", &[fz])?, fuzzy);
    assert_eq!(probe.s("p_cat_lookup", &["E_NO_SUCH"])?, "<NONE>");
    let toks = "format-only behavior_preserving ApiChanging proof-waiver target-selection \
        backend_selection Toolchain unknown";
    for tok in toks.split_whitespace() {
        let rs = RS::parse(tok).map(|v| format!("{}:{}", v.as_str(), v.description()));
        let ts = TargetBlockerStage::parse(tok).map(|v| v.as_str());
        assert_eq!(probe.s("p_safety_stage", &[tok])?, cat!(opt(rs), opt(ts)));
    }
    Ok(())
}
/// Checks Kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF for `main() -> int` returning 1.
fn verify_4way_elf(tag: &str, ws_root: &Path, entry_src: &str) -> TestRes {
    let entry = ws_root.join(format!("{tag}.zed"));
    fs::write(&entry, entry_src)?;
    let ws = load_workspace_from_file(&entry, &dot_assign_pkg_cfg())?;
    let d = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
    assert!(!ws.has_errors(), "[{tag}] {d}");
    let linked = link_workspace_to_source(&ws);
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign);
    let rep = rep.map_err(|e| format!("[{tag}] {e:?}"))?;
    // All four paths must agree on the same canonical result.
    assert_eq!(rep.kernel_canonical, "int:1", "[{tag}] kernel");
    assert_eq!(rep.jit_pre_pe_canonical, "int:1", "[{tag}] pre-PE JIT");
    assert_eq!(rep.jit_post_pe_canonical, "int:1", "[{tag}] post-PE JIT");
    assert_eq!(rep.aot_canonical, "int:1", "[{tag}] AOT ELF");
    assert!(rep.max_check_executions <= 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(tag, &linked, no_prelude(), DotAssign)?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, "int:1", "[{tag}] run_jit");
    assert_eq!(jit_out.live_objects, 0, "[{tag}] live objects");
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.0.join("aot_bin")))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(&elf, DENY, Some(MAX_STANDALONE_AOT_BYTES))?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "[{tag}] rpath");
    let info = inspect_elf64(&elf)?;
    let names = info.defined.iter().map(|s| s.name.as_str());
    for sym in names.chain(info.undefined.iter().map(String::as_str)) {
        let low = sym.to_ascii_lowercase();
        let hit = DENY.iter().any(|b| low.contains(&b.to_ascii_lowercase()));
        assert!(!hit, "[{tag}] compiler symbol `{sym}`");
    }
    Ok(())
}
/// Runs [`verify_4way_elf`] on each `{lib}_{part}_self_check`; the combined self-check of either
/// library exceeds the 1 MB ELF budget, so each part is checked alone.
fn four_way_parts(lib: &str, parts: [&str; 3]) -> TestRes {
    let ws = stage_ws(lib)?;
    for part in parts {
        let name = format!("{lib}_{part}_self_check");
        let src = format!("import {lib}.lib.{{{name}}};\nmain() -> int = {name}();\n");
        verify_4way_elf(&name, &ws.0, &src)?;
    }
    Ok(())
}
#[test]
fn test_04_four_way_num_self_checks() -> TestRes {
    four_way_parts("num", ["int", "rat", "float"])
}
#[test]
fn test_05_four_way_diag_self_checks() -> TestRes {
    four_way_parts("diag", ["render", "model", "catalog"])
}
#[test]
fn test_06_float_display_parity() -> TestRes {
    let ws = stage_ws("flt_str")?;
    let probe = CompiledProbe::build(&ws.0, "probe_num.zed", PROBE_NUM_ZED)?;
    let chk = |kind: &str, b: u64, exp: String| -> TestRes {
        let got = probe.s("p_flt_str", &[kind, &b.to_string()])?;
        assert_eq!(got, exp, "{kind} {b:#x}");
        Ok(())
    };
    // Every 11th f16 and bf16 pattern, plus each pattern whose low 7 bits are all zeros or all
    // ones; that set holds every power of two and its predecessor in both formats.
    for b in (0..=u16::MAX).filter(|b| b % 11 == 0 || (b.wrapping_add(1) & 0x7f) <= 1) {
        chk("f16", b.into(), F16::from_bits(b).to_string())?;
        chk("bf16", b.into(), Bf16::from_bits(b).to_string())?;
    }
    // Every f64 power of two (asymmetric rounding interval) and its predecessor, and decimal edge
    // cases; a full f64 sweep with neighbors and negations exceeds the 60 s test budget.
    let mut f64s: Vec<u64> = (1..2047u64)
        .flat_map(|e| [e << 52, (e << 52) - 1])
        .collect();
    let dec = "0.1 0.3 0.30000000000000004 1e-7 1e21 1e22 1e23 123.456 2.5e-308 5e-324 \
        2.2250738585072014e-308 1.7976931348623157e308";
    for d in dec.split_whitespace() {
        f64s.push(d.parse::<f64>()?.to_bits());
    }
    f64s.extend(hex("1 2 fffffffffffff 7ff0000000000000 fff8000000000001")?);
    let mut f32s: Vec<u32> = (1..255u32)
        .flat_map(|e| [e << 23, (e << 23) - 1, (e << 23) + 1, (e << 23) | (1 << 31)])
        .collect();
    f32s.extend([0.1f32, 0.3, 1e-45, f32::MAX].map(f32::to_bits));
    // Pseudo-random bit patterns across the whole encoding space (Knuth's MMIX LCG).
    let mut st = 0x5eed_u64;
    for _ in 0..1500 {
        f64s.push(lcg(&mut st));
        f32s.push((st >> 32) as u32);
    }
    for b in f64s {
        chk("f64", b, CanonF64::from_bits(b).to_string())?;
    }
    for b in f32s {
        chk("f32", b.into(), CanonF32::from_bits(b).to_string())?;
    }
    Ok(())
}
