//! Coverage-closure (`>= 95.00%` unrounded R/F/L across all 50 production files in
//! `crates/zed-resolve/src/`), soundness invariants (cycle-detection determinism,
//! import-span determinism, export-hash stability), and Core-0 Hardware-PMU `1x -> 8x`
//! scaling with fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    black_box, check_scaling, check_scaling_allocating,
};
use zed_intern::StringInterner;
use zed_resolve::{
    EMBEDDED_PRELUDE_EXPORT_NAMES, EMBEDDED_PRELUDE_STRUCT_NAMES, EMBEDDED_PRELUDE_TYPE_NAMES,
    ImportSpec, ImportTarget, PreludeConfig, UnitGraph, UnitId, WorkspaceUnitInput,
    canonical_import_cycles, compute_embedded_prelude_hash, compute_unit_export_address,
    embedded_prelude_unit_mask, is_embedded_prelude_export, is_embedded_prelude_unary_func,
    load_embedded_prelude, load_prelude_units, resolve_unit, resolve_workspace_with_prelude,
};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;
static SERIAL: std::sync::Mutex<()> = std::sync::Mutex::new(());

type TestRes = Result<(), Box<dyn Error>>;

const SCALE_SMALL_N: usize = 64;
const O1_SMALL_N: usize = 1_024;
const SAMPLES: usize = 5;
const O1_SAMPLES: usize = 7;
const O1_MAX_RATIO: f64 = 1.5;

fn assert_scaling_report(rep: &ScalingReport, expect_bytes: BytesExpectation, max_work: f64) {
    eprintln!(
        "[r10_resolve_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(expect_bytes).is_ok(),
        "{}: bytes expectation {expect_bytes:?} failed: {rep:?}",
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "{}: work ratio {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_work
    );
    if matches!(expect_bytes, BytesExpectation::MustAllocate)
        && let Some(br) = rep.bytes_ratio
    {
        assert!(
            br <= PREFERRED_RATIO,
            "{}: bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
}

#[test]
fn test_01_embedded_standard_and_prelude_tables_coverage() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut interner = StringInterner::new();
    let cfg = PreludeConfig::embedded_standard(&mut interner);
    assert_eq!(cfg.unit_types.len(), EMBEDDED_PRELUDE_TYPE_NAMES.len());
    assert_eq!(cfg.unit_structs.len(), EMBEDDED_PRELUDE_STRUCT_NAMES.len());
    let expected_vals = EMBEDDED_PRELUDE_EXPORT_NAMES.len()
        - EMBEDDED_PRELUDE_TYPE_NAMES.len()
        - EMBEDDED_PRELUDE_STRUCT_NAMES.len();
    assert_eq!(cfg.unit_values.len(), expected_vals);

    assert!(is_embedded_prelude_export("gzipWithLimit"));
    assert!(is_embedded_prelude_unary_func("gzipWithLimit"));
    assert_ne!(embedded_prelude_unit_mask(["gzipWithLimit"]), 0);

    let loaded = load_embedded_prelude(&mut interner, 10);
    let gz_sym = interner.intern("gzipWithLimit");
    let pair_sym = interner.intern("Pair");
    let ord_sym = interner.intern("Ordering");
    let missing_sym = interner.intern("definitely_not_in_prelude_xyz");
    assert!(loaded.contains_public_value(gz_sym));
    assert!(!loaded.contains_public_value(missing_sym));
    assert!(loaded.contains_public_type(ord_sym));
    assert!(loaded.contains_public_type(pair_sym));
    assert!(!loaded.contains_public_type(missing_sym));
    assert!(loaded.contains_public_struct(pair_sym));
    assert!(!loaded.contains_public_struct(ord_sym));

    let h1 = compute_embedded_prelude_hash();
    let h2 = compute_embedded_prelude_hash();
    assert_eq!(h1, h2);
    assert_eq!(h1, loaded.content_hash);
}

#[test]
fn test_02_prelude_load_local_struct_shadowing_and_explicit_reach() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut interner = StringInterner::new();
    let src_a = "local struct SecretBox { v: int }\n\
                 struct PubBox { v: int }\n\
                 type PubAlias = int;\n\
                 pub_fn(x: int) -> int = x + 1;\n";
    let loaded = load_prelude_units(&[(&["pre", "a"], "pre.a", src_a)], &mut interner, 50);
    assert_eq!(loaded.units[0].local_types.len(), 1);
    assert_eq!(loaded.units[0].public_structs.len(), 1);

    // Shadowing Tier-4 config prelude type, struct, and value in a single unit.
    let cfg = loaded.to_prelude_config(&mut interner);
    let user_shadow = "type PubAlias = bool;\n\
                       struct PubBox { k: int }\n\
                       pub_fn(x: int) -> int = x + 2;\n\
                       main() -> int = pub_fn(1);\n";
    let parsed = parse_module(FileId(99), user_shadow, &mut interner);
    assert!(parsed.errors.is_empty());
    let res = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &cfg);
    assert!(res.errors.is_empty(), "shadow errors: {:?}", res.errors);

    // Explicit prelude units with transitive dep, duplicate IDs, missing IDs, method export,
    // and user shadowing of explicit prelude value + type.
    let p_dep_src = "dep_val() -> int = 7;\n";
    let p_main_src = "import pre.dep;\n\
                      struct PreRec { n: int }\n\
                      type PreTy = int;\n\
                      pre_val(x: int) -> int = x + 1;\n\
                      PreRec.bump(self) -> int = self.n + 1;\n";
    let app_src = "type PreTy = bool;\n\
                   pre_val(x: int) -> int = x + 9;\n\
                   main(r: PreRec) -> int = pre_val(r.bump());\n";
    let p_dep = parse_module(FileId(1), p_dep_src, &mut interner);
    let p_main = parse_module(FileId(2), p_main_src, &mut interner);
    let app = parse_module(FileId(3), app_src, &mut interner);

    let mut graph = UnitGraph::new();
    let u_dep = graph.add_unit(vec![interner.intern("pre"), interner.intern("dep")]);
    let u_main = graph.add_unit(vec![interner.intern("pre"), interner.intern("main")]);
    let u_app = graph.add_unit(vec![interner.intern("app")]);
    graph.add_import(
        u_main,
        ImportSpec {
            path: vec![interner.intern("pre"), interner.intern("dep")],
            target: ImportTarget::Unit { alias: None },
            span: Span::synthetic(),
            pin: None,
        },
    );
    let inputs = vec![
        WorkspaceUnitInput {
            unit: u_dep,
            arena: &p_dep.arena,
            top_decls: &p_dep.top_decls,
        },
        WorkspaceUnitInput {
            unit: u_main,
            arena: &p_main.arena,
            top_decls: &p_main.top_decls,
        },
        WorkspaceUnitInput {
            unit: u_app,
            arena: &app.arena,
            top_decls: &app.top_decls,
        },
    ];
    let builtin = PreludeConfig::standard(&mut interner);
    let bogus = UnitId(9999);
    let ws = resolve_workspace_with_prelude(
        &mut graph,
        &inputs,
        &interner,
        &builtin,
        &[u_main, u_main, bogus],
    );
    assert!(ws.errors.is_empty(), "ws errors: {:?}", ws.errors);
    let pos_dep = ws.compile_order.iter().position(|&u| u == u_dep);
    let pos_app = ws.compile_order.iter().position(|&u| u == u_app);
    assert!(pos_dep < pos_app, "prelude reach must precede app");
}

#[test]
fn test_03_soundness_cycle_determinism_and_export_hash_stability() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let sp = |off: u32| Span::new(FileId(0), BytePos(off), BytePos(off + 4));
    let mut interner = StringInterner::new();
    let sa = interner.intern("a");
    let sb = interner.intern("b");
    let sc = interner.intern("c");
    let mk = |sym, off| ImportSpec {
        path: vec![sym],
        target: ImportTarget::Unit { alias: None },
        span: sp(off),
        pin: None,
    };

    let mut g1 = UnitGraph::new();
    let a1 = g1.add_unit(vec![sa]);
    let b1 = g1.add_unit(vec![sb]);
    let c1 = g1.add_unit(vec![sc]);
    g1.add_import(a1, mk(sb, 10));
    g1.add_import(b1, mk(sc, 20));
    g1.add_import(c1, mk(sa, 30));

    let mut g2 = UnitGraph::new();
    let c2 = g2.add_unit(vec![sc]);
    let a2 = g2.add_unit(vec![sa]);
    let b2 = g2.add_unit(vec![sb]);
    g2.add_import(a2, mk(sb, 10));
    g2.add_import(b2, mk(sc, 20));
    g2.add_import(c2, mk(sa, 30));

    let cyc1 = canonical_import_cycles(&g1, &interner);
    let cyc2 = canonical_import_cycles(&g2, &interner);
    assert_eq!(cyc1.len(), 1);
    assert_eq!(
        cyc1[0].paths, cyc2[0].paths,
        "canonical cycle paths must be insertion-order invariant"
    );
    assert_eq!(
        cyc1[0].edge_spans, cyc2[0].edge_spans,
        "canonical cycle spans must be insertion-order invariant"
    );
    assert_eq!(cyc1[0].is_self_import, cyc2[0].is_self_import);

    // Local-binder alpha-equivalence, public param-name sensitivity, & body sensitivity.
    let s1 = parse_module(
        FileId(20),
        "pub_f(x: int) -> int = { a = x + 1; a };\n",
        &mut interner,
    );
    let s2 = parse_module(
        FileId(21),
        "pub_f(x: int) -> int = { b = x + 1; b };\n",
        &mut interner,
    );
    let s3 = parse_module(
        FileId(22),
        "pub_f(y: int) -> int = { b = y + 1; b };\n",
        &mut interner,
    );
    let s4 = parse_module(
        FileId(23),
        "pub_f(x: int) -> int = { b = x + 2; b };\n",
        &mut interner,
    );
    let d1 = compute_unit_export_address(&s1.arena, &s1.top_decls, &interner);
    let d2 = compute_unit_export_address(&s2.arena, &s2.top_decls, &interner);
    let d3 = compute_unit_export_address(&s3.arena, &s3.top_decls, &interner);
    let d4 = compute_unit_export_address(&s4.arena, &s4.top_decls, &interner);
    assert_eq!(
        d1, d2,
        "export hash must be alpha-invariant over local binders"
    );
    assert_ne!(d1, d3, "export hash must preserve public named-param ABI");
    assert_ne!(d1, d4, "export hash must detect body change");
}

#[test]
fn test_04_core0_pmu_scaling() -> TestRes {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    // 1. O(n) export_hash scaling (64 -> 512 decls, MustAllocate)
    let rep_hash = check_scaling_allocating(
        "zed_resolve_export_hash_on",
        SCALE_SMALL_N,
        SAMPLES,
        |n| {
            let mut src = String::with_capacity(n * 32);
            for i in 0..n {
                src.push_str(&format!("f_{i}(x: int) -> int = x + {i};\n"));
            }
            let mut interner = StringInterner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            (parsed, interner)
        },
        |(parsed, interner)| {
            black_box(compute_unit_export_address(
                &parsed.arena,
                &parsed.top_decls,
                interner,
            ))
        },
    )?;
    assert_scaling_report(&rep_hash, BytesExpectation::MustAllocate, PREFERRED_RATIO);

    // 2. O(1) zero-allocation prelude table lookup (1024 -> 8192, ExpectZero <= 1.5x)
    let rep_o1 = check_scaling(
        "zed_resolve_prelude_lookup_o1",
        O1_SMALL_N,
        O1_SAMPLES,
        |n| n,
        |&_n| {
            let mut hits = 0u64;
            for _ in 0..2_048 {
                hits += u64::from(is_embedded_prelude_export("gzipWithLimit"));
                hits += u64::from(is_embedded_prelude_unary_func("gzipWithLimit"));
                hits += u64::from(embedded_prelude_unit_mask(["gzipWithLimit"]));
            }
            black_box(hits)
        },
    )?;
    assert_scaling_report(&rep_o1, BytesExpectation::ExpectZero, O1_MAX_RATIO);
    Ok(())
}

#[test]
fn test_05_fail_closed_pmu_negative_controls() -> TestRes {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    // Fail-closed negative controls: quadratic work, alloc in ExpectZero, zero in MustAllocate
    let quad_res = check_scaling(
        "neg_ctrl_quadratic",
        128,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    if let Ok(rep) = quad_res {
        assert!(
            rep.work_ratio > HARD_LIMIT_RATIO,
            "quadratic work_ratio {:.2}x <= {:.1}x",
            rep.work_ratio,
            HARD_LIMIT_RATIO
        );
    }

    let alloc_rep = check_scaling_allocating(
        "neg_ctrl_expect_zero_fails",
        1_024,
        SAMPLES,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );

    let zero_rep = check_scaling(
        "neg_ctrl_must_alloc_fails",
        2_048,
        SAMPLES,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                s = s.wrapping_add(black_box(i));
            }
            black_box(s)
        },
    )?;
    assert!(
        zero_rep
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    Ok(())
}
