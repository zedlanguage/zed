//! Measure source contract passes and cold subject replay on growing real units.
#![forbid(unsafe_code)]
use super::Subjects;
use std::fmt::Write;
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_check::{
    CheckInputs, FnSig, ParamSig, TypeEnv,
    contracts::{check_contracts, refine_signatures},
};
use zed_driver::{CompileConfig, CompiledUnit, compile_source};
use zed_syntax::ast::Decl;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn fixture(n: usize) -> CompiledUnit {
    let mut source = String::from("main() -> int = 1;\n");
    for i in 0..n {
        writeln!(
            source,
            "@require(x >= {i}) @ensure(x + 1 > {i}) f_{i}(x: int) -> int = x;"
        )
        .unwrap();
    }
    let unit = compile_source("scaling", &source, CompileConfig::default()).unwrap();
    assert!(!unit.has_errors());
    assert_eq!(unit.staged.typed.contracts.obligations.len(), n);
    unit
}

fn signatures(n: usize) -> (CompiledUnit, TypeEnv) {
    let mut unit = fixture(n);
    let staged = &unit.staged;
    let parsed = &staged.parsed;
    let mut env = TypeEnv::new(&staged.resolved, &mut unit.interner);
    let mut seeded = 0;
    for &id in &parsed.top_decls {
        if let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(id)
            && let Some(Decl::Function { name, params, .. }) = parsed.arena.decl(*decl)
        {
            let def_id = staged.resolved.decl_def(*decl).unwrap();
            let ty = env.arena.int_ty;
            let callable = env.arena.func(vec![ty; params.len()], ty);
            env.set_def_type(def_id, callable);
            seeded += 1;
            env.fn_sigs.insert(
                def_id,
                FnSig {
                    def_id,
                    name: *name,
                    params: params
                        .iter()
                        .map(|p| ParamSig {
                            name: p.name,
                            ty,
                            has_default: false,
                            span: p.span,
                        })
                        .collect(),
                    ret_ty: ty,
                    is_method: false,
                    is_prelude: false,
                    span: parsed.arena.decl_span(*decl).unwrap(),
                    ret_span: None,
                },
            );
        }
    }
    assert_eq!(seeded, n);
    (unit, env)
}

fn run_refine(unit: &CompiledUnit, env: &mut TypeEnv) {
    let parsed = &unit.staged.parsed;
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &unit.staged.resolved,
        interner: &unit.interner,
        source: None,
    };
    refine_signatures(env, &inputs, &parsed.top_decls);
}

fn run_check(unit: &mut CompiledUnit) {
    let parsed = &unit.staged.parsed;
    check_contracts(
        &mut unit.staged.typed,
        &parsed.arena,
        &parsed.top_decls,
        &unit.staged.resolved,
        &unit.interner,
        None,
    );
}

fn linear(report: zed_benchkit::ScalingReport) {
    eprintln!("{report:?}");
    report
        .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .unwrap();
    report.assert_bytes(BytesExpectation::MustAllocate).unwrap();
    assert!(report.work_ratio <= PREFERRED_RATIO && report.bytes_ratio.unwrap() <= PREFERRED_RATIO);
}

#[test]
fn contracts_pmu_refine_signatures() {
    linear(
        check_scaling_fresh(
            "refine_signatures",
            256,
            3,
            signatures,
            |(unit, mut env)| {
                run_refine(&unit, &mut env);
                (unit, env)
            },
        )
        .unwrap(),
    );
    let neg = check_scaling_fresh(
        "quadratic_refine_signatures",
        4,
        2,
        signatures,
        |(unit, mut env)| {
            for _ in 0..unit.staged.typed.contracts.obligations.len() {
                run_refine(&unit, black_box(&mut env));
            }
            (unit, env)
        },
    );
    rejected(neg);
}

#[test]
fn contracts_pmu_check_contracts() {
    linear(
        check_scaling_fresh("check_contracts", 32, 3, fixture, |mut unit| {
            run_check(&mut unit);
            unit
        })
        .unwrap(),
    );
    let neg = check_scaling_fresh("quadratic_check_contracts", 4, 2, fixture, |mut unit| {
        for _ in 0..unit.staged.typed.contracts.obligations.len() {
            run_check(black_box(&mut unit));
        }
        unit
    });
    rejected(neg);
}

#[test]
fn contracts_pmu_collect_replay() {
    let setup = |n| {
        let unit = fixture(n);
        let bundle = Subjects::collect(&unit).unwrap().issue(&unit).unwrap();
        assert!(bundle.subjects.len() > n);
        (unit, bundle)
    };
    let run = |(unit, bundle): &(CompiledUnit, zed_verify::ZedProofArtifact)| {
        let subjects = Subjects::collect(unit).unwrap();
        subjects.replay(unit, bundle).unwrap();
        subjects
    };
    linear(check_scaling("collect_replay", 24, 3, setup, run).unwrap());
    let neg = check_scaling("quadratic_collect_replay", 4, 2, setup, |fx| {
        for _ in 0..fx.0.staged.typed.contracts.obligations.len() {
            black_box(run(fx));
        }
    });
    rejected(neg);
}

fn rejected(result: Result<zed_benchkit::ScalingReport, BenchError>) {
    eprintln!("negative control: {result:?}");
    assert!(matches!(result, Err(BenchError::WorkLimitExceeded { .. })));
}
