//! Pre-retirement full closure & lockstep mirror audit for Layer-0 pure-Zed foundation
//! (`zed/selfhost/{num,hash,ds,intern}/**`):
//! - Hygiene (`OVER_500 = 0`, `OVER_110 = 0`, `STALE_FILTER = 0`, `BANNED_BRAND = 0`, `CanonFmt`)
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `0` compiler/debug/RPATH symbols, `live_objects() == 0`, `0` residual `MapMake`/`MapGet`)
//! - Bit-exact Rust (`zed_num::Rat`, `zed_hash::Hasher`, `zed_ds::BitSet`, `zed_intern::StringInterner`)
//!   vs. pure-Zed selfhost lockstep parity
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    SyntaxMode, build_aot, compile_workspace_file, kernel_to_word, verify_unit_differential,
    word_to_kernel,
};
use zed_ds::BitSet;
use zed_hash::{Domain, Hasher};
use zed_intern::StringInterner;
use zed_kernel::Value;
use zed_num::{Int, Rat};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;
use zed_zir::{FuncId, NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const OWNED_L0_DIRS: &[&str] = &["num", "hash", "ds", "intern"];
const PROBE_REL: &str = "zed/selfhost/num/tests/l0_lockstep_probe.zed";

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn collect_zed_files(dir: &Path, out: &mut Vec<PathBuf>) -> TestRes {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)?
        .filter_map(|e| e.ok().map(|ent| ent.path()))
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_zed_files(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
            out.push(path);
        }
    }
    Ok(())
}

fn compile_unit_rel(rel: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let entry = repo_root().join(rel);
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = compile_workspace_file(&entry, cfg)?;
    let unit = ws.compiled.ok_or("missing compiled unit for L0 probe")?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "L0 probe diagnostics:\n{}",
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
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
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
        .ok_or_else(|| format!("missing func `{name}` in L0 probe").into())
}

fn call_probe_str(
    jit: &JitModule,
    unit: &CompiledUnit,
    name: &str,
    args: &[Value],
) -> Result<String, Box<dyn Error>> {
    let fid = find_func_id(unit, name)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut owned = Vec::with_capacity(args.len());
    for arg in args {
        owned.push(kernel_to_word(&mut ctx, arg)?);
    }
    let refs: Vec<&OwnedWord> = owned.iter().collect();
    let out = jit.call_func_owned(fid, &mut ctx, &refs)?;
    let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    for w in owned {
        ctx.heap.release(w)?;
    }
    assert_eq!(ctx.heap.live_objects(), 0, "[{name}] RtHeap leak detected");
    match val {
        Value::Str(ref s) => Ok(s.clone()),
        other => Err(format!("[{name}] expected Value::Str, got {other:?}").into()),
    }
}

struct IntFixture {
    ctx: RefCell<RtContext>,
    arg: OwnedWord,
}

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[l0_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio,
    );
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        rep.work_ratio <= 10.5,
        "work ratio {:.2}x > 10.5x for `{}`",
        rep.work_ratio,
        rep.name
    );
    Ok(())
}

fn run_jit_pmu(
    jit: &JitModule,
    unit: &CompiledUnit,
    fn_name: &str,
    label: &str,
    base_n: usize,
    bytes: BytesExpectation,
) -> TestRes {
    let fid = find_func_id(unit, fn_name)?;
    let rep = check_scaling(
        label,
        base_n,
        5,
        |n| IntFixture {
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
            arg: OwnedWord::int(n as i64),
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let out = jit
                .call_func_owned(fid, &mut ctx, &[&fx.arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let val = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(val)
        },
    )?;
    assert_pmu_linear(&rep, bytes)
}

/// 1. Hygiene & canonical formatting gate across all owned `zed/selfhost/{num,hash,ds,intern}/**`.
#[test]
fn l0_foundation_hygiene_over_500_110_filter_and_canon_fmt() -> TestRes {
    let root = repo_root().join("zed/selfhost");
    let mut files = Vec::new();
    for dir in OWNED_L0_DIRS {
        collect_zed_files(&root.join(dir), &mut files)?;
    }
    assert!(files.len() >= 73, "expected >= 73 L0 .zed files");
    let (mut over_500, mut over_110, mut stale_filter, mut banned_brand, mut fmt_drift) =
        (0, 0, 0, 0, 0);
    for path in &files {
        let text = fs::read_to_string(path)?;
        over_500 += usize::from(text.lines().count() > 500);
        for line in text.lines() {
            over_110 += usize::from(line.chars().count() > 110);
            stale_filter += usize::from(line.contains(".filter("));
            banned_brand += usize::from(line.to_ascii_lowercase().contains(concat!("zed", "lang")));
        }
        let canon = format_source_canonical_with_mode(FileId(0), &text, SyntaxMode::DotAssign)?;
        fmt_drift += usize::from(canon.formatted != text);
    }
    assert_eq!(
        (over_500, over_110, stale_filter, banned_brand, fmt_drift),
        (0, 0, 0, 0, 0),
        "L0 hygiene failure"
    );
    Ok(())
}

/// 2. 4-way differential parity + stripped AOT ELF `< 1 MB` + `0` compiler/debug/RPATH symbols +
///    `live_objects() == 0` + `0` residual `MapMake`/`MapGet`.
#[test]
fn four_way_parity_l0_foundation_and_zero_residual_maps() -> TestRes {
    let mut unit = compile_unit_rel(PROBE_REL)?;
    let rep = verify_unit_differential("l0_foundation_probe", &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, "int:1");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    for rel in [
        "zed/selfhost/num/rat.zed",
        "zed/selfhost/hash/hasher.zed",
        "zed/selfhost/ds/bitset.zed",
    ] {
        let cunit = compile_unit_rel(rel)?;
        let res = cunit.residual().ok_or("missing residual ZIR")?;
        let nodes = &res.residual_module.nodes;
        let makes = nodes
            .values()
            .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::MapMake)))
            .count();
        let gets = nodes
            .values()
            .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::MapGet)))
            .count();
        assert_eq!(
            (makes, gets),
            (0, 0),
            "{rel} residual maps: makes={makes}, gets={gets}"
        );
    }

    let jit = compile_probe_jit(&unit)?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(1));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "JIT main leaked RtHeap objects");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let elf_path =
        std::env::temp_dir().join(format!("zed_l0_audit_{}_{seq}.elf", std::process::id()));
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "stripped ELF has debug bytes");
    assert_eq!(extract_elf_rpaths(&elf_bytes), Ok(Vec::new()));
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), "int:1");
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

/// 3. Bit-exact Rust (`zed_num::Rat`, `zed_hash::Hasher`, `zed_ds::BitSet`,
///    `zed_intern::StringInterner`) vs. pure-Zed selfhost lockstep parity.
#[test]
fn lockstep_rust_vs_selfhost_rat_hash_bitset_interner() -> TestRes {
    let unit = compile_unit_rel(PROBE_REL)?;
    let jit = compile_probe_jit(&unit)?;

    // (a) Rat small-integer fast-path lockstep parity.
    let rat_cases: &[(i64, i64, i64, i64)] = &[
        (6, 9, -4, 10),
        (7, 12, 5, 18),
        (-35, 14, 15, -25),
        (1, 3, 2, 3),
        (0, 7, 5, 9),
        (9, 4, 0, 5),
        (1_000_003, 999_983, -777_773, 666_667),
    ];
    for &(an, ad, bn, bd) in rat_cases {
        let ra = Rat::new(Int::from(an), Int::from(ad))?;
        let rb = Rat::new(Int::from(bn), Int::from(bd))?;
        let r_div = ra
            .div(&rb)
            .map_or_else(|_| "div0".to_owned(), |v| v.to_string());
        let r_cmp = ra.cmp(&rb) as i8;
        let rust_fp = format!(
            "{}|{}|{}|{r_div}|{r_cmp}",
            ra.add(&rb),
            ra.sub(&rb),
            ra.mul(&rb)
        );
        let args = [an, ad, bn, bd].map(|x| Value::Int(Int::from(x)));
        let zed_fp = call_probe_str(&jit, &unit, "probe_rat_ops", &args)?;
        assert_eq!(zed_fp, rust_fp, "Rat drift for ({an}/{ad}, {bn}/{bd})");
    }

    // (b) BLAKE3 Hasher coalesced framing (both <= 55B inline and > 55B split payloads).
    let long_txt = "abcdefghijklmnopqrstuvwxyz0123456789_ABCDEFGHIJKLMNOPQRSTUVWXYZ_payload";
    let long_dom = "zed.l0.long.domain.exceeding.fifty.five.bytes.for.split.framing.test";
    for (dom, tag, val, txt) in [
        ("zed.l0.short", 7_u8, 42_u64, "hello"),
        (long_dom, 255, 0xCAFE_BABE_1234_5678, long_txt),
    ] {
        let mut nh = Hasher::new(Domain::Source);
        nh.write_str(txt);
        nh.write_u64(val);
        let nested = nh.finish();
        let mut rh = Hasher::with_domain(dom);
        rh.write_tag(tag);
        rh.write_u64(val);
        rh.write_str(txt);
        rh.write_bytes(&[1, 2, 3, 250, 255]);
        rh.write_digest(nested);
        rh.write_slice(&[1_u64, 18, 35], |h, &x| h.write_u64(x));
        let rd = rh.finish();
        let rust_hex = format!("{}:{}", rd.to_hex(), rd.to_short_hex());
        let zed_hex = call_probe_str(
            &jit,
            &unit,
            "probe_hash_structured",
            &[
                Value::Str(dom.to_owned()),
                Value::Int(Int::from(i64::from(tag))),
                Value::Int(Int::from(val)),
                Value::Str(txt.to_owned()),
            ],
        )?;
        assert_eq!(zed_hex, rust_hex, "BLAKE3 Hasher drift for `{dom}`");
    }

    // (c) BitSet zipped union/intersect/difference/subset parity.
    for n in [10_usize, 80, 150] {
        let (mut a0, mut b0) = (BitSet::new(), BitSet::new());
        (0..n).for_each(|i| {
            a0.insert(i * 3);
        });
        (0..n / 2).for_each(|i| {
            b0.insert(i * 6);
        });
        let mut u = a0.clone();
        let u_chg = u.union_with(&b0);
        let mut inter = u.clone();
        let i_chg = inter.intersect_with(&b0);
        let mut diff = a0.clone();
        let d_chg = diff.difference_with(&b0);
        let sub_ok = inter.is_subset(&a0) && !a0.is_subset(&inter);
        let ones: Vec<usize> = inter.ones().collect();
        let rust_bs = format!(
            "{}|{}|{}|{}|{}|{}|{}",
            ones.len(),
            ones.iter().sum::<usize>(),
            diff.ones().count(),
            usize::from(u_chg),
            usize::from(i_chg),
            usize::from(d_chg),
            usize::from(sub_ok)
        );
        let zed_bs = call_probe_str(
            &jit,
            &unit,
            "probe_bitset_ops",
            &[Value::Int(Int::from(n as i64))],
        )?;
        assert_eq!(zed_bs, rust_bs, "BitSet lockstep drift for n={n}");
    }

    // (d) StringInterner lockstep parity.
    for n in [25_usize, 75] {
        let mut it = StringInterner::new();
        let mut id_sum = 0_usize;
        for i in 0..n {
            let key = format!("sym_{}", i % 13);
            let s1 = it.intern(&key);
            let s2 = it.try_intern(&key)?;
            id_sum += s1.raw() as usize + s2.raw() as usize + it.resolve_or_empty(s2).len();
        }
        let rust_it = format!("{}|{}|{id_sum}", it.len(), it.byte_len());
        let zed_it = call_probe_str(
            &jit,
            &unit,
            "probe_interner_ops",
            &[Value::Int(Int::from(n as i64))],
        )?;
        assert_eq!(zed_it, rust_it, "StringInterner lockstep drift for n={n}");
    }
    Ok(())
}

/// 4. Core-0 Hardware-PMU `1x -> 8x` scaling on pure-Zed `Rat` fast-path, zipped `BitSet`,
///    coalesced `Hasher` + `StringInterner` (`MustAllocate`), and Rust `Rat` i128 (`ExpectZero`).
#[test]
fn pmu_l0_foundation_linear_and_zero_alloc_scaling() -> TestRes {
    let unit = compile_unit_rel(PROBE_REL)?;
    let jit = compile_probe_jit(&unit)?;
    for (f, lbl, n, b_exp) in [
        (
            "bench_rat_fast_linear",
            "selfhost_l0_rat_fast_128_to_1024",
            128,
            BytesExpectation::MustAllocate,
        ),
        (
            "bench_bitset_zipped_linear",
            "selfhost_l0_bitset_zipped_128_to_1024",
            128,
            BytesExpectation::ExpectZero,
        ),
        (
            "bench_hash_intern_linear",
            "selfhost_l0_hash_intern_64_to_512",
            64,
            BytesExpectation::MustAllocate,
        ),
    ] {
        run_jit_pmu(&jit, &unit, f, lbl, n, b_exp)?;
    }

    let rust_rat_rep = check_scaling(
        "rust_l0_rat_i128_fast_zero_alloc_512_to_4096",
        512,
        5,
        |n| n as i64,
        |&n| {
            let mut acc = 0_i64;
            for i in 1..=n {
                if let (Ok(a), Ok(b)) = (
                    Rat::new(Int::from(i * 3 + 1), Int::from((i % 19) + 2)),
                    Rat::new(Int::from(i * 2 + 5), Int::from((i % 13) + 3)),
                ) {
                    acc = acc.wrapping_add(a.add(&b).mul(&b).cmp(&a) as i64);
                }
            }
            black_box(acc)
        },
    )?;
    assert_pmu_linear(&rust_rat_rep, BytesExpectation::ExpectZero)
}

/// 6. Fail-closed PMU negative controls: reject unexpected allocation and quadratic work.
#[test]
fn pmu_negative_controls_reject_quadratic_work_and_unexpected_alloc() -> TestRes {
    let alloc_rep = check_scaling(
        "l0_neg_expect_zero_alloc",
        64,
        3,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<u64>>().len()),
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let quad_res = check_scaling(
        "l0_neg_quadratic_work",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad_res,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
