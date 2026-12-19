//! Pre-freeze pure-Zed selfhost deep closure audit for the 7 foundation crates:
//! `zed/selfhost/{types,domains,span,intern,hash,ds,diag}/**` (excluding `domains/labeled_uf.zed`).
//! - Hygiene (`OVER_500 = 0`, `OVER_110 = 0`, `STALE_FILTER = 0`, `CanonFmt`), Rust-vs-Zed parity,
//!   4-way `< 1 MB` stripped ELF parity (`live_objects() == 0`, `unique_poison_trips() == 0`), and
//!   Core-0 Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_diag::{DiagDoc, render_plain};
use zed_domains::{Bound, Congruence, Interval};
use zed_driver::{
    BuildConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    SyntaxMode, build_aot, compile_workspace_file, verify_unit_differential, word_to_kernel,
};
use zed_ds::{BitSet, UnionFind};
use zed_hash::{Domain, FramedHasher};
use zed_intern::StringInterner;
use zed_kernel::Value;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::{BytePos, FileId, LineIndex, SourceMap, Span};
use zed_syntax::format_source_canonical_with_mode;
use zed_types::{CanonicalIntervalSet, ClosedInterval};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const FOUNDATION_DIRS: &[&str] = &["types", "domains", "span", "intern", "hash", "ds", "diag"];
const EXCLUDED_REL: &str = "domains/labeled_uf.zed";
const PROBE_REL: &str = "zed/selfhost/types/tests/foundation7_parity_probe.zed";

fn temp_elf_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("zed_f7_{tag}_{}_{seq}.elf", std::process::id()))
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
        assert_eq!(ctx.heap.unique_poison_trips(), 0, "unique poison trip");
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn walk_zed(src: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    let mut es: Vec<PathBuf> = fs::read_dir(src)?
        .map(|e| e.map(|x| x.path()))
        .collect::<Result<_, _>>()?;
    es.sort();
    for p in es {
        if p.is_dir() {
            walk_zed(&p, out)?;
        } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(p);
        }
    }
    Ok(())
}

fn line_has_code_filter_call(line: &str) -> bool {
    let (b, mut out, mut i, mut s) = (line.as_bytes(), Vec::with_capacity(line.len()), 0, false);
    while i < b.len() {
        if s {
            if b[i] == b'\\' && i + 1 < b.len() {
                i += 2;
                continue;
            }
            s = b[i] != b'"';
        } else if b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'/' {
            break;
        } else if b[i] == b'"' {
            s = true;
        } else {
            out.push(b[i]);
        }
        i += 1;
    }
    String::from_utf8_lossy(&out).contains(".filter(")
}

fn compile_probe_unit() -> Result<CompiledUnit, Box<dyn Error>> {
    let entry = repo_root().join(PROBE_REL);
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = compile_workspace_file(&entry, cfg)?;
    let unit = ws.compiled.ok_or("missing compiled unit for probe")?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn compile_probe_jit(unit: &CompiledUnit) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?)
}

fn find_func_id(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let suffix = format!("_pub_{name}");
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| {
            let raw = unit.interner.resolve_or_empty(f.name);
            raw == name || (raw.starts_with("__zed_u") && raw.ends_with(&suffix))
        })
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func `{name}` in probe").into())
}

fn call_zero_arg(
    jit: &JitModule,
    unit: &CompiledUnit,
    name: &str,
) -> Result<Value, Box<dyn Error>> {
    let fid = find_func_id(unit, name)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_func_owned(fid, &mut ctx, &[])?;
    let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(
        (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
        (0, 0)
    );
    Ok(val)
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
        assert!(res.is_ok(), "setup failed for `{name}`");
        let arg = res.unwrap_or_else(|_| OwnedWord::int(0));
        PrebuiltArg {
            ctx: RefCell::new(ctx),
            arg,
            kept: RefCell::new(Vec::with_capacity(64)),
        }
    };
    let step = |pre: &PrebuiltArg| {
        let mut ctx = pre.ctx.borrow_mut();
        let res = jit.call_func_owned(bench, &mut ctx, &[&pre.arg]);
        assert!(res.is_ok(), "bench failed for `{name}`");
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
    min_w: Option<f64>,
    max_w: f64,
    bytes: BytesExpectation,
) -> TestRes {
    eprintln!(
        "[f7_pmu] {}: work={:.2}x bytes={:?}",
        rep.name, rep.work_ratio, rep.bytes_ratio
    );
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    if let Some(min_ratio) = min_w {
        rep.assert_work(WorkExpectation::Linear { min_ratio })?;
    }
    assert!(
        rep.work_ratio <= max_w,
        "{}: {:.2}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(bytes)?;
    if let BytesExpectation::MustAllocate = bytes {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(br <= HARD_LIMIT_RATIO, "{}: bytes {br:.2}x", rep.name);
    }
    Ok(())
}

/// 1. Full hygiene & canonical formatting gate across all 7 foundation selfhost directories.
#[test]
fn foundation7_hygiene_and_canon_fmt() -> TestRes {
    let root = repo_root().join("zed/selfhost");
    let excluded = root.join(EXCLUDED_REL);
    let mut files = Vec::new();
    for dir in FOUNDATION_DIRS {
        walk_zed(&root.join(dir), &mut files)?;
    }
    files.retain(|p| p != &excluded);
    assert!(files.len() >= 390, "found {} .zed files", files.len());
    let (mut o500, mut o110, mut sf, mut bm, mut fd) = (0usize, 0, 0, 0, 0);
    for path in &files {
        let text = fs::read_to_string(path)?;
        if text.lines().count() > 500 {
            o500 += 1;
        }
        for (idx, line) in text.lines().enumerate() {
            if line.chars().count() > 110 {
                o110 += 1;
            }
            if line_has_code_filter_call(line) {
                sf += 1;
            }
            if line.starts_with("//! Mirrors:") && (line.contains(',') || line.contains(" and ")) {
                bm += 1;
            }
            assert!(
                !line.contains(concat!("/", "home/"))
                    && !line.contains(concat!("/", "working_dir/")),
                "{}:{}",
                path.display(),
                idx + 1
            );
        }
        if format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?.formatted
            != text
        {
            fd += 1;
        }
    }
    assert_eq!((o500, o110, sf, bm, fd), (0, 0, 0, 0, 0));
    eprintln!(
        "[foundation7_hygiene] audited {} .zed files: 0 defects",
        files.len()
    );
    Ok(())
}

/// 2. Bit-exact Rust vs. pure-Zed parity across all 7 crates + 4-way stripped AOT ELF audit.
#[test]
fn foundation7_rust_vs_zed_parity_and_4way_elf() -> TestRes {
    let mut unit = compile_probe_unit()?;
    let jit = compile_probe_jit(&unit)?;

    // Rust ground truth vs. Zed probe for each of the 7 foundation crates:
    let rs_lc = LineIndex::new("ab\nαβγ\nxyz").line_col(BytePos(7));
    assert_eq!(
        call_zero_arg(&jit, &unit, "probe_span_line_col")?,
        Value::Tuple(vec![
            Value::Int((rs_lc.line as i64).into()),
            Value::Int((rs_lc.col as i64).into())
        ])
    );
    let mut rs_h = FramedHasher::new(Domain::Source);
    rs_h.write_str("zed-foundation-7");
    let rs_hex = rs_h.finish().to_short_hex();
    assert_eq!(
        call_zero_arg(&jit, &unit, "probe_hash_short_hex")?,
        Value::Str(rs_hex)
    );
    let mut rs_bs = BitSet::new();
    [3, 65, 130].into_iter().for_each(|b| {
        rs_bs.insert(b);
    });
    let mut rs_uf = UnionFind::with_len(6);
    rs_uf.union(0, 2);
    rs_uf.union(2, 4);
    let ds_exp = Value::Tuple(vec![
        Value::Int((rs_bs.count_ones() as i64).into()),
        Value::Bool(rs_uf.same_set(0, 4)),
    ]);
    assert_eq!(call_zero_arg(&jit, &unit, "probe_ds_bitset_uf")?, ds_exp);
    let mut ri = StringInterner::new();
    let (s0, s1, s2) = (ri.intern("alpha"), ri.intern("beta"), ri.intern("alpha"));
    let i_exp = Value::Tuple(vec![
        Value::Int((ri.len() as i64).into()),
        Value::Bool(s0 == s2 && s0 != s1),
    ]);
    assert_eq!(call_zero_arg(&jit, &unit, "probe_intern_dedup")?, i_exp);
    let sp = Span::new(FileId(0), BytePos(0), BytePos(0));
    let rs_rendered = render_plain(
        &DiagDoc::error("E_TEST", sp, "ok\u{001b}[31m!"),
        &SourceMap::new(),
    );
    let Value::Tuple(ref di) = call_zero_arg(&jit, &unit, "probe_diag_sanitize_and_width")? else {
        return Err("expected diag tuple".into());
    };
    let (Some(Value::Str(san)), Some(Value::Int(w))) = (di.first(), di.get(1)) else {
        return Err("diag parity mismatch".into());
    };
    assert_eq!(*w, 2i64.into());
    assert!(
        rs_rendered.contains(san.as_str()),
        "diag sanitize mismatch: {san}"
    );
    let rs_iv = Interval::from_i64(2, 5).add(&Interval::from_i64(10, 20));
    let rs_c = Congruence::new(4i64.into(), 2i64.into())
        .meet(&Congruence::new(6i64.into(), 0i64.into()), 1024)?
        .ok_or("expected nonempty congruence meet")?;
    let (ilo, ihi) = match (rs_iv.lo(), rs_iv.hi()) {
        (Some(Bound::Finite(l)), Some(Bound::Finite(h))) => (l.clone(), h.clone()),
        _ => ((-1i64).into(), (-1i64).into()),
    };
    assert_eq!(
        call_zero_arg(&jit, &unit, "probe_domains_iv_cong")?,
        Value::Tuple(vec![
            Value::Int(ilo),
            Value::Int(ihi),
            Value::Int(rs_c.modulus),
            Value::Int(rs_c.residue),
        ])
    );
    let rs_cis = CanonicalIntervalSet::from_intervals([
        ClosedInterval { lo: 10, hi: 12 },
        ClosedInterval { lo: 1, hi: 5 },
        ClosedInterval { lo: 6, hi: 9 },
    ]);
    assert_eq!(
        call_zero_arg(&jit, &unit, "probe_types_bimap_cis")?,
        Value::Tuple(vec![
            Value::Int((rs_cis.intervals().len() as i64).into()),
            Value::Bool(true),
        ])
    );

    // 4-way differential parity + stripped standalone AOT ELF (< 1 MB, 0 debug/compiler/RPATH).
    let rep = verify_unit_differential("f7_4way", &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        ],
        ["int:127"; 4]
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let elf_path = temp_elf_path("f7_elf");
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&elf_bytes), Ok(Vec::new()));
    let run = Command::new(&built.binary.path).output()?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(run.status.success() && String::from_utf8(run.stdout)?.trim() == "int:127");
    eprintln!(
        "[foundation7_4way] 4-way=int:127, stripped_elf={} B (< 1 MB), live_objects=0, poison=0",
        elf_bytes.len()
    );
    Ok(())
}

/// 3. Core-0 Hardware-PMU `1x -> 8x` scaling across O(1) and O(n) workloads + negative controls.
#[test]
fn foundation7_pmu_scaling_and_negative_controls() -> TestRes {
    let unit = compile_probe_unit()?;
    let jit = compile_probe_jit(&unit)?;
    let f = |name: &str| find_func_id(&unit, name);

    let (s0, b0) = (f("setup_line_index")?, f("bench_line_col_o1")?);
    let r_o1 = run_prebuilt(&jit, s0, b0, "span_line_col_o1", 256, false)?;
    check_pmu(&r_o1, None, 1.5, BytesExpectation::ExpectZero)?;
    let (s1, b1) = (f("setup_n")?, f("bench_ds_domains_linear")?);
    let r_ds = run_prebuilt(&jit, s1, b1, "ds_domains_linear", 256, true)?;
    check_pmu(
        &r_ds,
        Some(4.0),
        HARD_LIMIT_RATIO,
        BytesExpectation::MustAllocate,
    )?;
    let (s2, b2) = (f("setup_closed_intervals")?, f("bench_types_cis_build")?);
    let r_ty = run_prebuilt(&jit, s2, b2, "types_cis_build", 256, true)?;
    check_pmu(
        &r_ty,
        Some(4.0),
        HARD_LIMIT_RATIO,
        BytesExpectation::MustAllocate,
    )?;

    let nq = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut a = 0u64;
            for i in 0..n {
                for j in 0..n {
                    a = a.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(a);
        },
    );
    assert!(matches!(
        nq,
        Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > HARD_LIMIT_RATIO
    ));
    let na = check_scaling_allocating(
        "neg_alloc",
        64,
        3,
        |n| n,
        |&n| keep(&vec![black_box(1u8); n]),
    )?;
    assert!(matches!(
        na.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let nz = check_scaling(
        "neg_zero",
        64,
        3,
        |n| n,
        |&n| {
            black_box((0..n).fold(0usize, |a, i| a.wrapping_add(black_box(i))));
        },
    )?;
    assert!(nz.assert_bytes(BytesExpectation::MustAllocate).is_err());
    let nc = check_scaling(
        "neg_const",
        64,
        3,
        |n| n,
        |&_n| {
            black_box((0..64u64).fold(0u64, |a, i| a.wrapping_add(black_box(i))));
        },
    )?;
    assert!(
        nc.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_err()
    );
    Ok(())
}
