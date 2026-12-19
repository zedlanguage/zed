//! Pure-Zed Test Port Harness (`zed/tests/port_rust_suites/cryptosafe_taint_ffi/**`):
//! hygiene, `CanonFmt(DotAssign)`, 0-warning workspace tests, `expect-reject:`, 4-way `< 1 MB`
//! stripped ELF parity with `@fuel` & poisoned heap, and Core-0 PMU scaling + negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_check::ffi::{FfiTargetAbi, check_unit_ffi};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, FuelLimits, FuelSccPlan, JitConfig, JitModule, OptLevel,
    check_standalone_elf,
};
use zed_diag::Severity;
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::value_codec::format_word_canonical;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, build_aot, compile_source_with_mode, compile_workspace_file,
    discover_zed_files, inspect_elf64, run_tests_file_with_mode, verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, PortCaps, RtContext};
use zed_span::FileId;
use zed_syntax::{format_source_canonical_with_mode, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SUITE_REL: &str = "zed/tests/port_rust_suites/cryptosafe_taint_ffi";
const BENCH_FILE: &str = "pmu_scaling_kernels.zed";
const POSITIVE_PARITY_CASES: &[(&str, &str)] = &[
    ("cryptosafe_ct_test.zed", "int:9538"),
    ("taint_propagation_test.zed", "int:262"),
    ("port_caps_confinement_test.zed", "int:154"),
    ("fuel_budgets_test.zed", "int:299"),
    ("noalloc_stack_cost_test.zed", "int:624"),
    ("ffi_layout_test.zed", "int:215"),
    ("pmu_scaling_kernels.zed", "int:2364"),
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn suite_dir() -> PathBuf {
    repo_root().join(SUITE_REL)
}

fn temp_elf_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("zed_ctf_{tag}_{}_{seq}.elf", std::process::id()))
}

fn extract_expect_reject(src: &str) -> Option<String> {
    src.lines()
        .take(12)
        .find_map(|l| l.split("expect-reject:").nth(1))
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
}

fn verify_file_hygiene(root: &Path, path: &Path) -> TestRes {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let src = fs::read_to_string(path)?;
    assert!(!src.is_empty(), "empty: {}", rel.display());
    let lines: Vec<&str> = src.lines().collect();
    assert!(lines.len() <= 500, "OVER_500: {}", rel.display());
    for (idx, line) in lines.iter().enumerate() {
        let loc = format!("{}:{}", rel.display(), idx + 1);
        assert!(line.chars().count() <= 110, "OVER_110: {loc}");
        assert!(!line.contains(".filter("), "STALE_FILTER: {loc}");
        assert!(
            !line.to_ascii_lowercase().contains(concat!("zed", "lang")),
            "BRAND: {loc}"
        );
        assert!(!line.contains(concat!("/", "home/")), "HOST_PATH: {loc}");
    }
    let fmt = format_source_canonical_with_mode(FileId(0), &src, DotAssign)
        .map_err(|e| format!("{}: CanonFmt: {e:?}", rel.display()))?;
    assert_eq!(fmt.formatted, src, "CanonFmt drift: {}", rel.display());
    Ok(())
}

fn audit_four_way_elf_and_poison(label: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential_with_mode(label, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "{label}");
    assert_eq!(rep.kernel_canonical, want, "{label}: kernel");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{label}: pre-PE");
    assert_eq!(rep.jit_post_pe_canonical, want, "{label}: post-PE");
    assert_eq!(rep.aot_canonical, want, "{label}: AOT");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{label}: >= 1 MB"
    );

    let unit = compile_source_with_mode(label, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{label}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let elab = unit.elaborated().ok_or("missing elaborated")?;
    let res = unit.residual().ok_or("missing residual")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    let mut fuel_by_name = std::collections::BTreeMap::new();
    for &def_id in unit.staged.rec_effects.defs.keys() {
        if let Some(lim) = unit
            .staged
            .typed
            .termination_verdict(def_id)
            .and_then(|v| v.fuel_limit)
            && let Some(f) = elab
                .func_ids
                .get(def_id)
                .and_then(|&fid| elab.module.funcs.get(fid))
        {
            fuel_by_name.insert(f.name, lim);
        }
    }
    for (stage, m, rc) in [
        ("pre_pe", &elab.module, &elab.rc_plan),
        ("post_pe", &res.residual_module, &res.residual_rc_plan),
    ] {
        let mut fl = FuelLimits::new();
        for (fid, f) in m.funcs.iter_enumerated() {
            if let Some(&lim) = fuel_by_name.get(&f.name) {
                fl.insert(fid, lim);
            }
        }
        let jit = if fl.is_empty() {
            JitModule::compile(m, rc, jcfg)?
        } else {
            let scc = FuelSccPlan::build(m, &fl);
            let fl = fl.with_scc_plan(&scc);
            JitModule::compile_with_fuel(m, rc, jcfg, &fl)?
        };
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        rt.heap.set_assert_unique_poison(true);
        let out = jit.call_entry_owned(&mut rt)?;
        let canon = format_word_canonical(&rt, out.as_ref(&rt.heap)?);
        rt.heap.release(out)?;
        assert_eq!(canon, want, "{label} ({stage})");
        assert_eq!(
            rt.heap.unique_poison_trips(),
            0,
            "{label} ({stage}): poison"
        );
        assert_eq!(rt.heap.live_objects(), 0, "{label} ({stage}): live");
    }

    let mut bcfg = BuildConfig::new(temp_elf_path(label));
    bcfg.strip = true;
    let built = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty() && inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[port-ctf-4way] {label}: 4-way={want}, elf={} B, poison=0, live=0",
        audit.total_bytes
    );
    Ok(())
}

fn compile_bench_jit() -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let src = fs::read_to_string(suite_dir().join(BENCH_FILE))?;
    let unit = compile_source_with_mode("ctf_pmu", &src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit = {
        let res = unit.residual().ok_or("missing residual")?;
        let jcfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        };
        JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?
    };
    Ok((unit, jit))
}

fn call_i64_arg(jit: &JitModule, sym: SymId, rt: &mut RtContext, arg: &OwnedWord) -> i64 {
    let mut ans = 0_i64;
    if let Ok(out) = jit.call_by_name_owned(sym, rt, &[arg]) {
        ans = out
            .as_ref(&rt.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(0);
        let _ = rt.heap.release(out);
    }
    ans
}

fn assert_pmu(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    assert!(rep.assert_bytes(bytes).is_ok(), "{}: {rep:?}", rep.name);
    assert!(
        rep.work_ratio <= max_work,
        "{}: {:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_bytes, "{}: bytes {br:.2}x", rep.name);
    }
}

fn run_pmu_negative_controls(rep_zlin: &ScalingReport) -> TestRes {
    let quad = check_scaling(
        "port_ctf_neg_ctrl_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let bad_alloc = check_scaling_allocating(
        "port_ctf_neg_ctrl_unexpected_alloc",
        128,
        5,
        |n| n,
        |&n| keep(&vec![1_u64; n]),
    )?;
    assert!(matches!(
        bad_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        rep_zlin.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    assert!(
        rep_zlin.work_ratio > 1.5,
        "linear {:.2}x <= 1.5x",
        rep_zlin.work_ratio
    );
    Ok(())
}

#[test]
fn test_01_hygiene_canon_fmt_zedc_test_and_reject_fixtures() -> TestRes {
    let root = repo_root();
    let all_files = discover_zed_files(&suite_dir())?;
    assert_eq!(all_files.len(), 20, "expected 7 positive + 13 reject");

    let (mut pos, mut rej, mut cases) = (0usize, 0usize, 0usize);
    let pkg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    for path in &all_files {
        verify_file_hygiene(&root, path)?;
        let cw = compile_workspace_file(path, pkg)?;
        if path.components().any(|c| c.as_os_str() == "reject") {
            let want =
                extract_expect_reject(&fs::read_to_string(path)?).ok_or("missing expect-reject")?;
            assert!(cw.has_errors(), "{}: expected `{want}`", path.display());
            let codes: Vec<&str> = cw
                .diagnostics
                .as_slice()
                .iter()
                .map(|d| d.code.as_str())
                .collect();
            assert!(
                codes.contains(&want.as_str()),
                "{}: want `{want}`, got {codes:?}",
                path.display()
            );
            rej += 1;
        } else {
            assert!(
                !cw.has_errors(),
                "{}:\n{}",
                path.display(),
                cw.render_diagnostics(DiagFormat::Plain)
            );
            let warns = cw
                .diagnostics
                .as_slice()
                .iter()
                .filter(|d| d.severity == Severity::Warning)
                .count();
            assert_eq!(warns, 0, "{}: warnings", path.display());
            assert_eq!(cw.require_compiled()?.metrics().max_check_executions, 1);
            let rep = run_tests_file_with_mode(path, &RunConfig::default(), DotAssign)?;
            assert_eq!(rep.failed, 0, "{}: {:?}", path.display(), rep.cases);
            assert!(rep.passed >= 1);
            cases += rep.passed;
            pos += 1;
        }
    }
    assert_eq!((pos, rej), (POSITIVE_PARITY_CASES.len(), 13));
    assert!(cases >= 100, "expected >= 100 cases, got {cases}");
    eprintln!("[port-ctf-hygiene] pos={pos}, rej={rej}, cases={cases}, drift=0");
    Ok(())
}

#[test]
fn test_02_four_way_parity_under_1mb_elf_and_ffi_portcaps_audit() -> TestRes {
    let dir = suite_dir();
    for &(file, want) in POSITIVE_PARITY_CASES {
        let src = fs::read_to_string(dir.join(file))?;
        audit_four_way_elf_and_poison(file.trim_end_matches(".zed"), &src, want)?;
    }

    let deny = PortCaps::deny_all();
    assert!(!deny.stdin && !deny.stdout && !deny.stderr && !deny.clock && !deny.log && !deny.pmu);
    let stdio = PortCaps::stdio().with_clock(true).with_log(true);
    assert!(stdio.stdin && stdio.stdout && stdio.stderr && stdio.clock && stdio.log && !stdio.pmu);

    let ffi_src = fs::read_to_string(dir.join("ffi_layout_test.zed"))?;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &ffi_src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let rep = check_unit_ffi(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        FfiTargetAbi::SysVAmd64,
    );
    assert!(rep.is_ok(), "{:?}", rep.violations);
    let (plain, erased) = (
        interner.intern("PacketPlain"),
        interner.intern("PacketErased"),
    );
    assert_eq!(
        (rep.struct_size_align(plain), rep.struct_size_align(erased)),
        (Some((32, 8)), Some((32, 8)))
    );
    assert!(rep.is_struct_field_erased(erased, interner.intern("ghost")));
    assert_eq!(
        rep.struct_size_align(interner.intern("WiredHeader")),
        Some((16, 16))
    );
    assert_eq!(
        rep.struct_size_align(interner.intern("OuterRecord")),
        Some((16, 8))
    );
    let mut it2 = Interner::new();
    let swapped = ffi_src
        .replace("PacketPlain", "PacketOther")
        .replace("PacketErased", "PacketPlain");
    let p2 = parse_module(FileId(1), &swapped, &mut it2);
    let rep2 = check_unit_ffi(&p2.arena, &p2.top_decls, &it2, FfiTargetAbi::SysVAmd64);
    let d1 = rep
        .verified_structs
        .iter()
        .find(|s| s.name == plain)
        .map(|s| s.layout_digest);
    let d2 = rep2
        .verified_structs
        .iter()
        .find(|s| s.name == it2.intern("PacketPlain"))
        .map(|s| s.layout_digest);
    assert!(d1.is_some() && d1 == d2);
    assert!(rep.is_verified_export(interner.intern("ffi_add_i32")));
    assert!(rep.is_verified_export(interner.intern("ffi_pack_u16_pair")));
    Ok(())
}

#[test]
fn test_03_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let compile_rep = check_scaling_allocating(
        "port_ctf_compile_scaling",
        8,
        5,
        |n| {
            (0..n).map(|i| format!(
            "@cryptosafe\n@noalloc\n@stack(bytes: 128)\nct{i}(b: int[0..=1] with taint(#secret), x: int[0..=255] with taint(#secret)) -> int[0..=255] = if b == 1 then x else 0;\n"
        )).collect::<String>()
        },
        |src| {
            let u =
                compile_source_with_mode("pmu_ctf_c.zed", src, CompileConfig::default(), DotAssign);
            assert!(u.is_ok());
            if let Ok(unit) = u {
                assert!(!unit.has_errors());
                keep(&unit.metrics().max_check_executions);
            }
        },
    )?;
    assert_pmu(
        &compile_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        9.5,
    );
    let (unit, jit) = compile_bench_jit()?;
    let sym = |n: &str| unit.interner.get(n).ok_or_else(|| format!("missing `{n}`"));
    let rt_cell = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    rt_cell.borrow_mut().heap.set_assert_unique_poison(true);

    let s_o1 = sym("bench_o1_noalloc_crypto_select")?;
    let rep_o1 = check_scaling(
        "port_ctf_o1_noalloc_crypto_select",
        512,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| black_box(call_i64_arg(&jit, s_o1, &mut rt_cell.borrow_mut(), arg)),
    )?;
    assert_pmu(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.0);

    let mut rep_ct_opt = None;
    for fname in [
        "bench_linear_zero_cryptosafe_scan",
        "bench_linear_zero_fuel_loop",
        "bench_linear_zero_portcaps_narrow",
    ] {
        let s = sym(fname)?;
        let rep = check_scaling(
            fname,
            1_024,
            5,
            |n| OwnedWord::int(n as i64),
            |arg| black_box(call_i64_arg(&jit, s, &mut rt_cell.borrow_mut(), arg)),
        )?;
        assert_pmu(&rep, BytesExpectation::ExpectZero, PREFERRED_RATIO, 1.0);
        if fname == "bench_linear_zero_cryptosafe_scan" {
            rep_ct_opt = Some(rep);
        }
    }
    assert_eq!(
        (
            rt_cell.borrow().heap.live_objects(),
            rt_cell.borrow().heap.unique_poison_trips()
        ),
        (0, 0)
    );

    let s_ffi = sym("bench_linear_alloc_ffi_layout_pack")?;
    let rep_ffi = check_scaling_fresh(
        "port_ctf_linear_alloc_ffi_layout_pack",
        256,
        5,
        |n| {
            let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
            rt.heap.set_assert_unique_poison(true);
            (rt, OwnedWord::int(n as i64))
        },
        |(mut rt, arg)| {
            let v = call_i64_arg(&jit, s_ffi, &mut rt, &arg);
            debug_assert_eq!(
                (rt.heap.live_objects(), rt.heap.unique_poison_trips()),
                (0, 0)
            );
            black_box(v)
        },
    )?;
    assert_pmu(
        &rep_ffi,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        9.5,
    );
    run_pmu_negative_controls(&rep_ct_opt.ok_or("missing ct report")?)
}
