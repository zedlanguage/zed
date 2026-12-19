//! End-to-end verification, 4-way `< 1 MB` stripped ELF parity, and Core-0
//! hardware-PMU `1x -> 8x` scaling + fail-closed negative controls for the
//! extensible `@analyzer` plugin bridge & immutable `libzed.meta/v1` IR view
//! schema (`docs/TODO.md §10.3`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, keep,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_diag::{RepairOption, RepairSafety, Severity, TextEdit};
use zed_driver::{
    AnalyzerCache, AnalyzerError, AnalyzerFuelMeter, AnalyzerOutput, AnalyzerPlugin,
    AnalyzerSandboxConfig, AnalyzerSpec, BuildConfig, CompileConfig, LIBZED_META_SCHEMA_VERSION,
    MetaDeclKind, MetaIrView, OracleConfig, Rung8Certificate, SyntaxMode,
    analyzer_diagnostic_with_repair, build_aot, build_meta_ir_view, compile_source,
    run_analyzer_plugin, run_sandboxed_zed_analyzer, verify_differential_with_mode,
    verify_rung8_certificate,
};
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    FarkasCert, FarkasStep, LinearIneq, LinearProblem, LinearTerm, LinearWitness, ProofExpr,
    ProofTerm, VarDomain,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const TARGET_UNIT_SRC: &str = r#"
struct Packet { len: int, tag: int }
type ByteVal = int[0..=255];
@cryptosafe
hash_step(x: ByteVal, y: ByteVal) -> int = bitXor(x + y, 85);
sum_up(n: int[0..=256]) -> int = loop {
    initial .acc = 0;
    initial i = 0;
    while i < n;
    acc' = bitXor(acc + i, 7);
    i' = i + 1;
}.acc;
main() -> int = hash_step(12, 34) + sum_up(16);
"#;

const PURE_ZED_ANALYZER_SRC: &str = concat!(
    "analyze_metrics(d: int, f: int, a: int) -> int = { ",
    "s = d * 10 + f * 5 - a; if s < 0 { 0 } else { s } };\n",
    "main() -> int = analyze_metrics(4, 3, 1);\n",
);

fn lin_row(c: i64, b: i64) -> LinearIneq {
    LinearIneq {
        terms: vec![LinearTerm {
            var: 0,
            coeff: Int::from(c),
        }],
        bound: Int::from(b),
    }
}

fn build_farkas_chain_witness(n_steps: usize) -> LinearWitness {
    let mut steps = Vec::with_capacity(n_steps + 2);
    steps.push(FarkasStep::Premise(0));
    steps.push(FarkasStep::Premise(1));
    for _ in 0..n_steps {
        steps.push(FarkasStep::add_scaled(Int::from(1), 0, Int::from(1), 1));
    }
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![lin_row(1, 0), lin_row(-1, -1)],
            goal: None,
        },
        cert: FarkasCert { steps },
    }
}

#[derive(Clone, Copy)]
enum FaultMode {
    None,
    BadCert,
    OobRepair,
    OverlapRepair,
}

struct DemoAnalyzer {
    spec: AnalyzerSpec,
    fault: FaultMode,
    extra_fuel: u64,
}

impl AnalyzerPlugin for DemoAnalyzer {
    fn spec(&self) -> &AnalyzerSpec {
        &self.spec
    }

    fn analyze(
        &self,
        view: &MetaIrView,
        fuel: &mut AnalyzerFuelMeter,
    ) -> Result<AnalyzerOutput, AnalyzerError> {
        let steps = 1 + view.decls.len() as u64 + self.extra_fuel;
        let before = fuel.remaining();
        fuel.consume(&self.spec.name, steps)?;
        assert_eq!(fuel.remaining(), before - steps);
        let mut diagnostics = Vec::new();
        if let Some(d) = view.decls.first() {
            let s = d.span;
            let fid = view.file_id;
            let edit_span = match self.fault {
                FaultMode::OobRepair => {
                    let end = view.source_len as u32 + 10;
                    Span::new(fid, BytePos(end - 5), BytePos(end))
                }
                FaultMode::OverlapRepair => Span::new(fid, BytePos(0), BytePos(4)),
                _ => s,
            };
            let mut diag = analyzer_diagnostic_with_repair(
                Severity::Warning,
                "W_ANALYZER",
                s,
                "hint",
                edit_span,
                "x",
                "fix",
                RepairSafety::FormatOnly,
            );
            if matches!(self.fault, FaultMode::OverlapRepair) {
                diag.repairs.push(RepairOption::multi(
                    "ov",
                    vec![
                        TextEdit {
                            span: Span::new(fid, BytePos(0), BytePos(5)),
                            replacement: "a".into(),
                        },
                        TextEdit {
                            span: Span::new(fid, BytePos(3), BytePos(6)),
                            replacement: "b".into(),
                        },
                    ],
                ));
            }
            diagnostics.push(diag);
        }
        let witness = if matches!(self.fault, FaultMode::BadCert) {
            LinearWitness {
                problem: LinearProblem {
                    domains: vec![VarDomain::Int],
                    premises: vec![lin_row(1, 5)],
                    goal: None,
                },
                cert: FarkasCert {
                    steps: vec![FarkasStep::Premise(0)],
                },
            }
        } else {
            build_farkas_chain_witness(2)
        };
        let z = ProofExpr::int_lit(0);
        let certificates = vec![
            Rung8Certificate::Farkas {
                name: "lin_infeasible".to_owned(),
                witness,
                require_infeasible: true,
            },
            Rung8Certificate::ProofKernel {
                name: "refl_zero".to_owned(),
                proposition: ProofExpr::eq(z.clone(), z),
                proof_term: ProofTerm::Eval {
                    domains: vec![],
                    max_points: 1,
                },
            },
        ];
        Ok(AnalyzerOutput {
            diagnostics,
            certificates,
        })
    }
}

fn demo_plugin(name: &str, fuel: u64, fault: FaultMode) -> DemoAnalyzer {
    DemoAnalyzer {
        spec: AnalyzerSpec::pure(name, b"v1", fuel),
        fault,
        extra_fuel: 0,
    }
}

#[test]
fn meta_ir_view_and_sandbox_analyzer_end_to_end() -> TestRes {
    let unit = compile_source("target.zed", TARGET_UNIT_SRC, CompileConfig::default())?;
    let view = build_meta_ir_view(&unit);
    assert_eq!(view.schema_version, LIBZED_META_SCHEMA_VERSION);
    assert_eq!(view.file_id, FileId(0));
    assert!(view.source_len > 0);
    assert!(view.decls.iter().any(|d| d.kind == MetaDeclKind::Struct));
    assert!(view.decls.iter().any(|d| d.kind == MetaDeclKind::TypeAlias));
    assert!(view.decls.iter().any(|d| d.kind == MetaDeclKind::Function));
    assert!(!view.scope_entries.is_empty());
    assert!(view.zir_funcs.iter().any(|f| f.is_cryptosafe));
    assert!(view.zir_funcs.iter().any(|f| f.has_theta_loop));

    let plugin = demo_plugin("demo-check", 10_000, FaultMode::None);
    let mut cache = AnalyzerCache::new();
    assert!(cache.is_empty());
    let cfg = AnalyzerSandboxConfig::default();
    let first = run_analyzer_plugin(&plugin, &view, cfg, Some(&mut cache))?;
    assert!(!first.cache_hit && first.fuel_used > 0);
    assert_eq!(first.diagnostics.len(), 1);
    assert_eq!(first.verified_certs.len(), 2);
    assert_eq!(first.verified_certs[0].verdict, "farkas:infeasible");
    assert_eq!(first.verified_certs[1].verdict, "kernel:proved");
    assert_eq!(cache.len(), 1);

    let second = run_analyzer_plugin(&plugin, &view, cfg, Some(&mut cache))?;
    assert!(second.cache_hit && second.fuel_used == 0);
    assert_eq!(second.verified_certs, first.verified_certs);

    let zed_mod = compile_source("pa.zed", PURE_ZED_ANALYZER_SRC, CompileConfig::default())?;
    assert_eq!(run_sandboxed_zed_analyzer("pure-zed", &zed_mod)?, "54");
    Ok(())
}

#[test]
fn sandbox_rejects_caps_fuel_tampered_certs_and_bad_repairs() -> TestRes {
    let unit = compile_source("target.zed", TARGET_UNIT_SRC, CompileConfig::default())?;
    let view = build_meta_ir_view(&unit);
    let cfg = AnalyzerSandboxConfig::default();

    let mut cap = demo_plugin("cap", 1_000, FaultMode::None);
    cap.spec.requested_caps.stdout = true;
    let mut oom = demo_plugin("oom", 5, FaultMode::None);
    oom.extra_fuel = 100;
    let p = demo_plugin("lim", 1_000, FaultMode::None);
    let d0 = AnalyzerSandboxConfig {
        max_diagnostics: 0,
        ..cfg
    };
    let c1 = AnalyzerSandboxConfig {
        max_certificates: 1,
        ..cfg
    };
    let rej = |pl: &DemoAnalyzer, c: AnalyzerSandboxConfig, tag: &str| {
        let e = run_analyzer_plugin(pl, &view, c, None);
        assert!(format!("{e:?}").contains(tag), "got {e:?}");
    };
    rej(&cap, cfg, "NonEmptyPortCaps");
    rej(
        &demo_plugin("zf", 0, FaultMode::None),
        cfg,
        "ZeroFuelBudget",
    );
    rej(&oom, cfg, "FuelExhausted");
    rej(
        &demo_plugin("b", 1_000, FaultMode::BadCert),
        cfg,
        "CertificateRejected",
    );
    rej(
        &demo_plugin("o", 1_000, FaultMode::OobRepair),
        cfg,
        "InvalidRepairSpan",
    );
    rej(
        &demo_plugin("v", 1_000, FaultMode::OverlapRepair),
        cfg,
        "InvalidRepairSpan",
    );
    rej(&p, d0, "OutputLimitExceeded");
    rej(&p, c1, "OutputLimitExceeded");
    let entails_w = LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![lin_row(1, 0)],
            goal: Some(lin_row(1, 0)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::from(1), 0, Int::from(1), 1),
            ],
        },
    };
    let mk_e = |req| Rung8Certificate::Farkas {
        name: "ent".into(),
        witness: entails_w.clone(),
        require_infeasible: req,
    };
    assert!(verify_rung8_certificate("ent", &mk_e(false)).is_ok());
    assert!(verify_rung8_certificate("ent", &mk_e(true)).is_err());
    let bad_pk = Rung8Certificate::ProofKernel {
        name: "pk".into(),
        proposition: ProofExpr::eq(ProofExpr::int_lit(0), ProofExpr::int_lit(1)),
        proof_term: ProofTerm::Eval {
            domains: vec![],
            max_points: 1,
        },
    };
    assert!(verify_rung8_certificate("pk", &bad_pk).is_err());
    let rich_src = "import std.io;
interface M { s(self) -> int; }
struct B { v: int }
        B.g() -> int = 1;
law l(x: int) = x == x;
proof p = l;
        K = 7;
enum C { R, G }
main() -> int = K;
";
    let rich_view = build_meta_ir_view(&compile_source(
        "r.zed",
        rich_src,
        CompileConfig::default(),
    )?);
    for k in [
        MetaDeclKind::Import,
        MetaDeclKind::Interface,
        MetaDeclKind::Method,
        MetaDeclKind::Law,
        MetaDeclKind::Proof,
        MetaDeclKind::Binding,
    ] {
        assert!(rich_view.decls.iter().any(|d| d.kind == k), "missing {k:?}");
    }
    let bad_u = compile_source("b.zed", "main() -> int = ;", CompileConfig::default())?;
    assert!(run_sandboxed_zed_analyzer("b", &bad_u).is_err());
    assert!(build_meta_ir_view(&bad_u).zir_funcs.is_empty());

    Ok(())
}

#[test]
fn four_way_parity_and_slim_stripped_elf_under_1mb() -> TestRes {
    for (name, src) in [
        ("analyzer_target_unit", TARGET_UNIT_SRC),
        ("pure_zed_analyzer", PURE_ZED_ANALYZER_SRC),
    ] {
        let rep = verify_differential_with_mode(
            name,
            src,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert_eq!(rep.kernel_canonical, rep.aot_canonical);
        assert!(
            rep.aot_size_bytes < 1_048_576,
            "AOT ELF > 1 MB: {}",
            rep.aot_size_bytes
        );
    }
    let unit = compile_source("pa.zed", PURE_ZED_ANALYZER_SRC, CompileConfig::default())?;
    let out_dir = std::env::temp_dir().join("zed_feat_analyzer_plugin_elf");
    std::fs::create_dir_all(&out_dir)?;
    let build = build_aot(&unit, &BuildConfig::new(out_dir.join("pa_bin")))?;
    let elf = std::fs::read(&build.binary.path)?;
    eprintln!(
        "[feat_analyzer_plugin_pmu] standalone_aot_elf_bytes={}",
        elf.len()
    );
    assert!(elf.len() < 1_048_576, "ELF > 1 MB: {} B", elf.len());
    check_standalone_elf(&elf, COMPILER_SYMBOL_DENYLIST, Some(1_048_576))?;
    assert!(Command::new(&build.binary.path).output()?.status.success());
    let _ = std::fs::remove_dir_all(&out_dir);
    Ok(())
}

fn check_linear_report(r: &ScalingReport, bytes: BytesExpectation, cap: f64) -> TestRes {
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(r.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[pmu] {} ({:?}): {:.2}x ({}->{}) B={:?}",
        r.name, r.metric, r.work_ratio, r.work_small, r.work_large, r.bytes_ratio
    );
    r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    r.assert_bytes(bytes)?;
    assert!(r.work_ratio <= cap, "work {:.2}x > {cap:.2}x", r.work_ratio);
    Ok(())
}

#[test]
fn core0_pmu_scaling_and_negative_controls() -> TestRes {
    let rep_cert = check_scaling(
        "rung8_farkas_verify_1x_8x",
        64,
        5,
        |n| Rung8Certificate::Farkas {
            name: "s".to_owned(),
            witness: build_farkas_chain_witness(n),
            require_infeasible: true,
        },
        |cert| {
            let ok = verify_rung8_certificate("pmu", black_box(cert)).is_ok();
            keep(&ok);
            ok
        },
    )?;
    check_linear_report(&rep_cert, BytesExpectation::MustAllocate, WORK_CAP)?;

    let unit = compile_source("target.zed", TARGET_UNIT_SRC, CompileConfig::default())?;
    let view = build_meta_ir_view(&unit);
    let plugin = demo_plugin("cache-pmu", 10_000, FaultMode::None);
    let cfg = AnalyzerSandboxConfig::default();
    let mut cache = AnalyzerCache::new();
    let _ = run_analyzer_plugin(&plugin, &view, cfg, Some(&mut cache))?;
    let rep_cache = check_scaling(
        "analyzer_cache_hit_o1",
        64,
        10,
        |n| n,
        |_| {
            let ok = run_analyzer_plugin(&plugin, &view, cfg, Some(&mut cache)).is_ok();
            keep(&ok);
            ok
        },
    )?;
    eprintln!(
        "[feat_analyzer_plugin_pmu] {} ({:?}): work={:.2}x ({}->{})",
        rep_cache.name,
        rep_cache.metric,
        rep_cache.work_ratio,
        rep_cache.work_small,
        rep_cache.work_large
    );
    assert!(
        rep_cache.work_ratio <= O1_CAP,
        "cache {:.2}x > {O1_CAP:.2}x",
        rep_cache.work_ratio
    );

    let neg_quad = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut a = 0u64;
            for i in 0..n {
                for j in 0..n {
                    a = a.wrapping_add(black_box(i ^ j));
                }
            }
            keep(&a);
            a
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_sub = check_scaling(
        "neg_sub",
        64,
        10,
        |n| n,
        |_| {
            let v = black_box(1u64).wrapping_add(2);
            keep(&v);
            v
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
        Err(BenchError::WorkBelowMinimum { .. })
    ));
    let neg_alloc = check_scaling(
        "neg_alloc",
        4096,
        3,
        |n| n,
        |&n| {
            let len = black_box(vec![1u8; n].len());
            keep(&len);
            len
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
