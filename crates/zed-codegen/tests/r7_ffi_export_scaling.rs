//! Strict `1x -> 8x` hardware-PMU scaling suite for `zed_codegen::ffi_export`
//! (`R7-03a/dag-export`: `plan_c_exports` + `emit_c_header` + `emit_abi_dump_json`,
//! `O(1)` `TypeNamePlan::name_by_tid`, plus non-vacuous negative controls).

#![forbid(unsafe_code)]

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
    check_scaling_allocating,
};
use zed_codegen::c_abi::{
    AbiStandard, CAbiTarget, CFieldDef, CPrim, CTypeArena, CTypeId, LayoutAttr,
};
use zed_codegen::ffi_export::{
    ExportFnSpec, ExportKind, ExportModuleSpec, ExportParam, ExportParamContract, ExportReturnMode,
    emit_abi_dump_json, emit_c_header, plan_c_exports,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn build_module_n(n: usize) -> (CTypeArena, ExportModuleSpec, Vec<CTypeId>) {
    let mut arena = CTypeArena::new();
    let t_u8 = arena.prim(CPrim::U8);
    let t_i64 = arena.prim(CPrim::I64);
    let t_f64 = arena.prim(CPrim::F64);
    let t_str_ptr = arena.ptr(t_u8, true, true);

    let mut tids = Vec::with_capacity(n);
    let mut functions = Vec::with_capacity(n);
    for i in 0..n {
        let tid = arena.c_struct(
            format!("Rec_{i}"),
            vec![
                CFieldDef::new("tag", t_u8),
                CFieldDef::new("id", t_i64),
                CFieldDef::new("val", t_f64),
            ],
            LayoutAttr::DEFAULT,
        );
        tids.push(tid);
        functions.push(ExportFnSpec {
            c_symbol: format!("pkg_op_{i}"),
            zed_name: format!("op_{i}"),
            kind: ExportKind::C,
            params: vec![
                ExportParam::plain("label", t_str_ptr)
                    .with_contract(ExportParamContract::LentUtf8String),
                ExportParam::plain("rec", tid),
            ],
            ret_c_ty: tid,
            ret_mode: if i % 2 == 0 {
                ExportReturnMode::DirectValue
            } else {
                ExportReturnMode::ContiguousDagArena
            },
            monomorph_args: Vec::new(),
            failure_atoms: vec!["badInput".into()],
        });
    }
    let spec = ExportModuleSpec {
        prefix: "pkg".into(),
        version: "1.0.0".into(),
        target: CAbiTarget::SysVAmd64,
        standard: AbiStandard::C11,
        exported_types: tids.clone(),
        functions,
    };
    (arena, spec, tids)
}

#[test]
fn scale_plan_header_and_json_1x_8x() {
    let report = check_scaling_allocating(
        "r7_ffi_export_plan_header_json",
        64,
        5,
        build_module_n,
        |(arena, spec, _)| {
            let (cache, manifest) = plan_c_exports(arena, spec).expect("plan");
            let hdr = emit_c_header(arena, &cache, &manifest).expect("header");
            let json = emit_abi_dump_json(arena, &cache, &manifest).expect("json");
            (cache, manifest, hdr, json)
        },
    )
    .expect("plan + header + json scaling must pass");
    report
        .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
        .expect("linear work");
    eprintln!(
        "PASS {}: metric={:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large
    );
    assert!(
        report.work_ratio <= 9.0,
        "preferred work ceiling <= 9.0x exceeded: {:.2}x",
        report.work_ratio
    );
}

#[test]
fn scale_type_name_plan_o1_lookup_1x_8x() {
    let report = check_scaling(
        "r7_ffi_export_type_name_o1",
        64,
        5,
        |n| {
            let (arena, spec, tids) = build_module_n(n);
            let (_, manifest) = plan_c_exports(&arena, &spec).expect("plan");
            (manifest, tids)
        },
        |(manifest, tids)| {
            let mut acc = 0usize;
            for i in 0..256usize {
                let tid = tids[(i.wrapping_mul(13)) % tids.len()];
                if let Some(name) = manifest.type_plan.name_by_tid.get(&tid) {
                    acc = acc.wrapping_add(name.len());
                }
            }
            acc
        },
    )
    .expect("O(1) TypeNamePlan lookup must pass");
    report
        .assert_bytes(BytesExpectation::ExpectZero)
        .expect("zero allocation");
    report
        .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
        .expect("O(1) work ratio <= 1.5x");
    eprintln!(
        "PASS {}: metric={:?} work={:.2}x ({} -> {}) bytes={} -> {}",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_small,
        report.bytes_large
    );
}

#[test]
fn negative_control_quadratic_rejected() {
    let res = check_scaling(
        "r7_ffi_export_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            acc
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic control must fail with WorkLimitExceeded, got {res:?}"
    );
}

#[test]
fn negative_control_expect_zero_catches_allocation() {
    let report = check_scaling(
        "r7_ffi_export_neg_expect_zero",
        64,
        3,
        |n| n,
        |&n| vec![7u64; n],
    )
    .expect("linear allocation passes work ratio");
    assert!(
        matches!(
            report.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero must reject allocating workload"
    );
}
