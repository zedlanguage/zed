//! Pre-v0.0.1 pure-Zed selfhost closure audit for `zed/selfhost/types/` (162 files) and
//! `zed/selfhost/domains/` (139 files) — 301 files total:
//! - Full hygiene (`<= 500` LOC, `<= 110` cols, 0 `.filter(`, 0 `CanonFmt(DotAssign)` drift).
//! - 4-way parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `debug_bytes == 0`, 0 compiler symbols, 0 RPATHs, `live_objects() == 0`).
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + all 3 negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    PackageConfig, SyntaxMode, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_unit_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\noptions = \"bootstrap, deterministic\";\n";

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed_td_{tag}_{}_{seq}", std::process::id()));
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

struct PrebuiltArg {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
    kept: RefCell<Vec<OwnedWord>>,
}
impl Drop for PrebuiltArg {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        for w in self.kept.get_mut().drain(..) {
            let _ = ctx.heap.release(w);
        }
        let owned = std::mem::replace(&mut self.arg, OwnedWord::int(0));
        let _ = ctx.heap.release(owned);
        assert_eq!(ctx.heap.live_objects(), 0, "heap leak releasing setup arg");
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn walk_zed(src: &Path, dst: Option<&Path>, out: &mut Vec<PathBuf>) -> TestRes {
    if let Some(d) = dst {
        fs::create_dir_all(d)?;
    }
    let mut entries: Vec<PathBuf> = fs::read_dir(src)?
        .map(|e| e.map(|x| x.path()))
        .collect::<Result<_, _>>()?;
    entries.sort();
    for p in entries {
        let sub_dst = dst.map(|d| d.join(p.file_name().unwrap_or_default()));
        if p.is_dir() {
            walk_zed(&p, sub_dst.as_deref(), out)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            if let Some(d) = sub_dst {
                fs::copy(&p, &d)?;
            } else {
                out.push(p);
            }
        }
    }
    Ok(())
}

fn link_selfhost_entry(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    fs::write(tmp.0.join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = repo_root().join("zed/selfhost");
    for lib in ["hash", "num", "span", "ds", "intern", "domains", "types"] {
        walk_zed(&selfhost.join(lib), Some(&tmp.0.join(lib)), &mut Vec::new())?;
    }
    let entry = tmp.0.join("entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn compile_jit_fns(
    tag: &str,
    src: &str,
    names: &[&str],
) -> Result<(JitModule, Vec<FuncId>), Box<dyn Error>> {
    let linked = link_selfhost_entry(tag, src)?;
    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let mut fids = Vec::with_capacity(names.len());
    for &fn_name in names {
        let sym = unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing `{fn_name}`"))?;
        fids.push(
            jit.func_by_name(sym)
                .ok_or_else(|| format!("compiled missing `{fn_name}`"))?,
        );
    }
    Ok((jit, fids))
}

fn run_prebuilt(
    jit: &JitModule,
    setup: FuncId,
    bench: FuncId,
    name: &str,
    base: usize,
    alloc: bool,
) -> Result<ScalingReport, Box<dyn Error>> {
    let mk = |n: usize| {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let n_arg = OwnedWord::int(black_box(n as i64));
        let res = jit.call_func_owned(setup, &mut ctx, &[&n_arg]);
        assert!(res.is_ok(), "setup failed");
        let arg = res.unwrap_or_else(|_| OwnedWord::int(0));
        PrebuiltArg {
            ctx: RefCell::new(ctx),
            arg,
            kept: RefCell::new(Vec::with_capacity(16)),
        }
    };
    let step = |pre: &PrebuiltArg| {
        let mut ctx = pre.ctx.borrow_mut();
        let res = jit.call_func_owned(bench, &mut ctx, &[&pre.arg]);
        assert!(res.is_ok(), "bench failed");
        if let Ok(out) = res {
            if alloc {
                pre.kept.borrow_mut().push(out);
            } else {
                let _ = ctx.heap.release(out);
            }
        }
    };
    Ok(if alloc {
        check_scaling_allocating(name, base, 3, mk, step)?
    } else {
        check_scaling(name, base, 3, mk, step)?
    })
}

fn check_pmu(
    rep: &ScalingReport,
    linear: bool,
    bytes: BytesExpectation,
    max_w: f64,
    max_b: f64,
) -> TestRes {
    eprintln!(
        "[PMU] {}: work={:.2}x bytes={:?}",
        rep.name, rep.work_ratio, rep.bytes_ratio
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    if linear {
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    }
    assert!(
        rep.work_ratio <= max_w,
        "{}: work {:.2}x > {max_w:.2}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(bytes)?;
    if let BytesExpectation::MustAllocate = bytes {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(br <= max_b, "{}: bytes {:.2}x > {max_b:.2}x", rep.name, br);
    }
    Ok(())
}

const ENTRY_4WAY_SRC: &str = r#"
import domains.congruence.{cong_add, cong_contains, cong_is_subset_of, cong_join, cong_meet_default, cong_new, cong_top};
import domains.finite_set.{fs_from_sorted_unique, fs_len};
import domains.interval.{iv_closed, iv_top};
import domains.product.{idom_is_subset_of, idom_neg, idom_reduce, idom_top};
import types.dnf.scalar_float.{FloatSet, float_set_union};
import types.dnf_scalar.{IntSet, int_set_union};
import types.empty.fast_cover.{bound_entry_new, pure_int_cover_any, pure_int_cover_collect, pure_int_cover_new};
import types.float_domain.{KeyRange};
import types.int_set.{IntSpan};
main() -> int {
  c_top = cong_top(); c_even = cong_new(2, 0);
  c_ok = cong_contains(c_top, 99) && cong_is_subset_of(c_even, c_even)
    && cong_join(c_top, c_even).modulus == 1 && cong_add(c_top, c_even).modulus == 1
    && match cong_meet_default(c_top, c_even) { #some(c) -> c.modulus == 2, _ -> false };
  fs = fs_from_sorted_unique([2, 4, 6, 8, 10]);
  d_fin = idom_reduce(iv_closed(#finite(v: 4), #finite(v: 10)), c_even, #some(set: fs)) else #none -> idom_top();
  d_inf = idom_reduce(iv_closed(#finite(v: 0), #finite(v: 100)), c_even, #none) else #none -> idom_top();
  dom_ok = idom_is_subset_of(d_fin, d_inf) && match idom_neg(d_fin).finite { #some(s) -> fs_len(s) == 4, #none -> false };
  fu = float_set_union(
    FloatSet(ranges: [KeyRange(lo: 10, hi: 20), KeyRange(lo: 40, hi: 50)], may_nan: false),
    FloatSet(ranges: [KeyRange(lo: 21, hi: 30), KeyRange(lo: 45, hi: 60)], may_nan: true),
  );
  flt_ok = fu.may_nan && fu.ranges.len == 2;
  ia: IntSet = #pure([IntSpan(lo: #finite(v: 1), hi: #finite(v: 5)), IntSpan(lo: #finite(v: 10), hi: #finite(v: 12))]);
  ib: IntSet = #pure([IntSpan(lo: #finite(v: 6), hi: #finite(v: 8)), IntSpan(lo: #finite(v: 11), hi: #finite(v: 15))]);
  int_ok = match int_set_union(ia, ib) { #pure(sp) -> sp.len == 2, _ -> false };
  cov = pure_int_cover_new([bound_entry_new(#finite(v: 0), #finite(v: 10), 1), bound_entry_new(#finite(v: 5), #finite(v: 20), 2)]);
  cov_ok = pure_int_cover_any(cov, #finite(v: 6), #finite(v: 18)) && pure_int_cover_collect(cov, #finite(v: 6), #finite(v: 9)).len == 2;
  (if c_ok then 1 else 0) + (if dom_ok then 2 else 0) + (if flt_ok then 4 else 0)
    + (if int_ok then 8 else 0) + (if cov_ok then 16 else 0)
}
"#;

const ENTRY_SRC: &str = r#"
import domains.congruence.{cong_top, cong_new};
import domains.finite_set.{fs_from_sorted_unique};
import domains.interval.{iv_closed, iv_top};
import domains.product.{IntDomain, idom_is_subset_of, idom_reduce, idom_top};
import types.arena_ctors.{arena_int_domain};
import types.arena_intern.{arena_new};
import types.arena_node.{TypeArena, TypeId};
import types.arena_ops_union.{arena_union};
import types.dnf.scalar_float.{FloatSet, float_set_union};
import types.dnf_scalar.{IntSet, int_set_union};
import types.float_domain.{KeyRange};
import types.int_set.{IntSpan};
import types.subtype.{is_subtype};
struct SubsetCase { fin: IntDomain, inf: IntDomain }
struct SubtypeCase { arena: TypeArena, sub: int, sup: int }
struct IntPair { a: IntSet, b: IntSet }
struct FloatPair { a: FloatSet, b: FloatSet }
setup_idom_subset(n: int) -> SubsetCase {
  elems: [int] = for i in 0..<n { i * 2 };
  fin = idom_reduce(iv_top(), cong_top(), #some(set: fs_from_sorted_unique(elems))) else #none -> idom_top();
  inf = idom_reduce(iv_closed(#finite(v: 0), #finite(v: n * 4)), cong_new(2, 0), #none) else #none -> idom_top();
  SubsetCase(fin:, inf:)
}
bench_idom_subset_o1(c: SubsetCase) -> int = loop i {
  initial .acc = 0; while i < 2000;
  acc' = acc + (if idom_is_subset_of(c.fin, c.inf) then 1 else 0);
}.acc;
setup_union_subtype(k: int) -> SubtypeCase {
  built = loop i {
    initial .a = arena_new(); initial .ms: [TypeId] = []; while i < k;
    d = idom_reduce(iv_closed(#finite(v: i * 4), #finite(v: i * 4 + 1)), cong_top(), #none) else #none -> idom_top();
    r = arena_int_domain(a, d); a' = r.arena; ms' = ms.push(r.id);
  };
  u = arena_union(built.a, built.ms);
  SubtypeCase(arena: u.arena, sub: (built.ms[k div 2] else #outOfBounds -> TypeId(raw: 0)).raw, sup: u.id.raw)
}
bench_union_subtype_ologk(c: SubtypeCase) -> int = loop i {
  initial .acc = 0; while i < 500;
  acc' = acc + (if (match is_subtype(c.arena, c.sub, c.sup) { #ok(b) -> b, _ -> false }) then 1 else 0);
}.acc;
setup_int_union(n: int) -> IntPair {
  a: [IntSpan] = for i in 0..<n { IntSpan(lo: #finite(v: i * 6), hi: #finite(v: i * 6 + 1)) };
  b: [IntSpan] = for i in 0..<n { IntSpan(lo: #finite(v: i * 6 + 3), hi: #finite(v: i * 6 + 4)) };
  IntPair(a: #pure(a), b: #pure(b))
}
bench_int_union_linear(p: IntPair) -> IntSet = int_set_union(p.a, p.b);
setup_float_union(n: int) -> FloatPair {
  a: [KeyRange] = for i in 0..<n { KeyRange(lo: i * 6, hi: i * 6 + 1) };
  b: [KeyRange] = for i in 0..<n { KeyRange(lo: i * 6 + 3, hi: i * 6 + 4) };
  FloatPair(a: FloatSet(ranges: a, may_nan: false), b: FloatSet(ranges: b, may_nan: true))
}
bench_float_union_linear(p: FloatPair) -> FloatSet = float_set_union(p.a, p.b);
main() -> int = 1;
"#;

#[test]
fn selfhost_types_domains_hygiene_and_canon_fmt_zero_drift() -> TestRes {
    let root = repo_root();
    let mut files = Vec::new();
    walk_zed(&root.join("zed/selfhost/types"), None, &mut files)?;
    walk_zed(&root.join("zed/selfhost/domains"), None, &mut files)?;
    assert_eq!(files.len(), 301, "expected 301 types+domains .zed files");
    let (mut over_500, mut over_110, mut stale_filter, mut fmt_drift) = (0, 0, 0, 0);
    for path in &files {
        let rel = path.strip_prefix(&root).unwrap_or(path);
        let text = fs::read_to_string(path)?;
        assert!(!text.trim().is_empty(), "empty file: {}", rel.display());
        let lines: Vec<&str> = text.lines().collect();
        if lines.len() > 500 {
            over_500 += 1;
        }
        for (idx, line) in lines.iter().enumerate() {
            if line.chars().count() > 110 {
                over_110 += 1;
            }
            if line.contains(".filter(") {
                stale_filter += 1;
            }
            assert!(
                !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
                "{}:{idx}",
                rel.display()
            );
            assert!(
                !line.contains(concat!("/", "home", "/")),
                "{}:{idx}",
                rel.display()
            );
        }
        if format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?.formatted
            != text
        {
            fmt_drift += 1;
        }
    }
    assert_eq!((over_500, over_110, stale_filter, fmt_drift), (0, 0, 0, 0));
    Ok(())
}

#[test]
fn selfhost_types_domains_4way_parity_and_stripped_elf() -> TestRes {
    let linked = link_selfhost_entry("td_4way", ENTRY_4WAY_SRC)?;
    let mut unit = compile_source_with_mode(
        "td_4way",
        &linked,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let rep = verify_unit_differential("td_4way", &mut unit, &OracleConfig::default())?;
    let outs = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(outs.iter().all(|o| *o == "int:31"), "mismatch: {outs:?}");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert!(ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0);
    let tmp = TempDirGuard::new("td_aot")?;
    let mut bcfg = BuildConfig::new(tmp.0.join("td_aot"));
    bcfg.strip = true;
    let elf = fs::read(&build_aot(&unit, &bcfg)?.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&elf)?.is_empty(), "unexpected RPATH");
    Ok(())
}

#[test]
fn selfhost_types_domains_pmu_scaling_and_negative_controls() -> TestRes {
    let (jit, fids) = compile_jit_fns(
        "td_pmu",
        ENTRY_SRC,
        &[
            "setup_idom_subset",
            "bench_idom_subset_o1",
            "setup_union_subtype",
            "bench_union_subtype_ologk",
            "setup_int_union",
            "bench_int_union_linear",
            "setup_float_union",
            "bench_float_union_linear",
        ],
    )?;
    let cases = [
        (
            0,
            1,
            "selfhost_idom_subset_o1",
            128,
            false,
            BytesExpectation::ExpectZero,
            1.5,
            1.5,
        ),
        (
            2,
            3,
            "selfhost_union_subtype_ologk",
            64,
            false,
            BytesExpectation::ExpectZero,
            2.0,
            2.0,
        ),
        (
            4,
            5,
            "selfhost_int_set_union_linear",
            512,
            true,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
            HARD_LIMIT_RATIO,
        ),
        (
            6,
            7,
            "selfhost_float_set_union_linear",
            512,
            true,
            BytesExpectation::MustAllocate,
            PREFERRED_RATIO,
            HARD_LIMIT_RATIO,
        ),
    ];
    let mut reps = Vec::with_capacity(cases.len());
    for (si, bi, nm, base, lin, be, mw, mb) in cases {
        let rep = run_prebuilt(&jit, fids[si], fids[bi], nm, base, lin)?;
        check_pmu(&rep, lin, be, mw, mb)?;
        reps.push(rep);
    }
    let (r_o1, r_int) = (&reps[0], &reps[2]);

    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_sub = check_scaling(
        "neg_ctrl_sublinear_work",
        1024,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..((n as f64).sqrt() as usize) {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            let _ = black_box(s);
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    assert!(r_int.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(r_o1.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
