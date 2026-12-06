//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R6-01b/approx-annot` and the combined five-pillar `R6-01b` safety-facet
//! checking pipeline (`design/04-04 §5 & §6`, `design/04-05 §3–§6`):
//! 1. `O(V + E)` generalized `@approx` annotation checking, secret/cryptosafe
//!    composition, and symbolic Taylor budget bridging (`<= 9.0x`, `MustAllocate`).
//! 2. `O(V + E)` combined five-pillar `R6-01b` pipeline (`taint` + `order_facet`
//!    + `inexact` + `quant` + `approx`, `<= 9.0x`, `MustAllocate`).
//! 3. `O(1)` steady-state report/table lookups across all five facets
//!    (`<= 1.5x` work, `ExpectZero` `0 -> 0 B`).
//! 4. Quadratic work negative control AND `ExpectZero` allocation negative control.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::approx::{ApproxSiteKind, check_unit_approx};
use zed_check::inexact::analyze_unit_precision;
use zed_check::order_facet::{OrderCapConfig, check_typed_unit_order_cap};
use zed_check::quant::check_unit_fixed_quant;
use zed_check::taint::{TaintLabelId, check_typed_unit_taint};
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{DefId, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{Decl, DeclId, ExprId};
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

fn gen_approx_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(190).saturating_add(256));
    for i in 0..n {
        match i % 4 {
            0 => {
                let _ = writeln!(
                    src,
                    "@approx(absErr: 1e-12, relErr: 1e-12)\nf_{i}(x: f64[-0.5..=0.5]) -> f64 = ((x + 0.5) * x - 0.25) * x + 1.0;"
                );
            }
            1 => {
                let _ = writeln!(
                    src,
                    "f_{i}(x: f32[-1.0..=1.0], a: f32[-2.0..=2.0], s: f32[-4.0..=4.0]) -> f32 = @approx(absErr: 1e-4, prefer: #fixed) (x - a * s);"
                );
            }
            2 => {
                let _ = writeln!(
                    src,
                    "@approx(relErr: 1e-6, strategy: #newton)\nf_{i}(x: f64[1.0..=2.0]) -> f64 = sqrt(x);"
                );
            }
            _ => {
                let _ = writeln!(
                    src,
                    "f_{i}(x: f64[1.0..=2.0]) -> f64 = if false {{ @approx(relErr: -1.0) (x * x) }} else {{ x + 0.5 }};"
                );
            }
        }
    }
    src
}

fn gen_combined_safety_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(260).saturating_add(512));
    src.push_str("type AudioSample = Fixed(intBits: 1, fracBits: 15);\n");
    src.push_str("type Accum32 = Fixed(intBits: 9, fracBits: 23);\n");
    src.push_str("@sanitizer\nclean_in(x: Utf8String) -> Utf8String with taint(#clean) = x;\n");
    for i in 0..n {
        match i % 4 {
            0 => {
                let _ = writeln!(
                    src,
                    "@approx(absErr: 1e-12, relErr: 1e-12)\nap_{i}(x: f64[-0.5..=0.5]) -> f64 = (x + 0.5) * x + 1.0;"
                );
            }
            1 => {
                let _ = writeln!(
                    src,
                    "@nonblocking\nnb_{i}(xs: [int] with order(#asc)) -> [int] = xs.where(x -> x > 0).take(8);"
                );
            }
            2 => {
                let _ = writeln!(
                    src,
                    "fx_{i}(a: AudioSample, b: AudioSample) -> Accum32 = a * b;"
                );
            }
            _ => {
                let _ = writeln!(
                    src,
                    "ts_{i}(u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery(\"SELECT $1\", clean_in(u));"
                );
            }
        }
    }
    src
}

fn prepare_unit(
    src: &str,
) -> (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
) {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
        CheckConfig::UNIFORM_BLOCKS,
    );
    (parsed, resolved, typed, interner)
}

fn collect_top_def_ids(
    parsed: &zed_syntax::ParseOutput,
    resolved: &zed_resolve::ResolvedUnit,
) -> Vec<DefId> {
    let mut out = Vec::new();
    for &raw in &parsed.top_decls {
        let mut did = raw;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(did) {
            did = *decl;
        }
        if let Some(def_id) = resolved.decl_def(did) {
            out.push(def_id);
        }
    }
    out
}

#[test]
fn r6_safety_facets_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. `O(V + E)` generalized `@approx` annotation checking & budget bridging (`128 -> 1024`).
    let approx_rep = check_scaling_fresh(
        "r6_approx_checking_128_to_1024",
        128,
        3,
        |n| prepare_unit(&gen_approx_source(n)),
        |(parsed, resolved, typed, interner)| {
            let report = check_unit_approx(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            );
            black_box((report, parsed, resolved, typed, interner))
        },
    )?;
    eprintln!("{approx_rep:?}");
    assert_linear(&approx_rep, BytesExpectation::MustAllocate)?;

    // 2. `O(V + E)` combined five-pillar R6-01b pipeline (`64 -> 512`).
    let oc_cfg = OrderCapConfig::default();
    let combined_rep = check_scaling_fresh(
        "r6_all_safety_facets_64_to_512",
        64,
        3,
        |n| prepare_unit(&gen_combined_safety_source(n)),
        |(parsed, resolved, typed, interner)| {
            let taint_tbl = check_typed_unit_taint(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            );
            let oc_tbl = check_typed_unit_order_cap(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
                &oc_cfg,
            );
            let prec_tbl = analyze_unit_precision(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            );
            let quant_rep = check_unit_fixed_quant(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            );
            let approx_tbl = check_unit_approx(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            );
            black_box((
                taint_tbl, oc_tbl, prec_tbl, quant_rep, approx_tbl, parsed, resolved, typed,
                interner,
            ))
        },
    )?;
    eprintln!("{combined_rep:?}");
    assert_linear(&combined_rep, BytesExpectation::MustAllocate)?;

    // 3. `O(1)` steady-state lookups across all five facet tables (`ExpectZero` `0 -> 0 B`, `<= 1.5x`).
    let query_rep = check_scaling(
        "r6_safety_facets_o1_lookup_128_to_1024",
        128,
        5,
        |n| {
            let (p, r, t, mut i) = prepare_unit(&gen_combined_safety_source(n));
            let taint_tbl = check_typed_unit_taint(&p.arena, &p.top_decls, &r, &t, &i);
            let oc_tbl = check_typed_unit_order_cap(&p.arena, &p.top_decls, &r, &t, &i, &oc_cfg);
            let prec_tbl = analyze_unit_precision(&p.arena, &p.top_decls, &r, &t, &i);
            let quant_rep = check_unit_fixed_quant(&p.arena, &p.top_decls, &r, &t, &i);
            let approx_tbl = check_unit_approx(&p.arena, &p.top_decls, &r, &t, &i);
            let defs: Vec<DefId> = collect_top_def_ids(&p, &r).into_iter().take(16).collect();
            let decl_keys: Vec<DeclId> = approx_tbl
                .sites
                .iter()
                .filter_map(|s| match s.kind {
                    ApproxSiteKind::Decl(d) => Some(d),
                    ApproxSiteKind::Expr(_) => None,
                })
                .take(16)
                .collect();
            let expr_keys: Vec<ExprId> = approx_tbl
                .sites
                .iter()
                .filter_map(|s| match s.kind {
                    ApproxSiteKind::Expr(e) => Some(e),
                    ApproxSiteKind::Decl(_) => None,
                })
                .take(16)
                .collect();
            let audio_sym = i.intern("AudioSample");
            (
                taint_tbl, oc_tbl, prec_tbl, quant_rep, approx_tbl, defs, decl_keys, expr_keys,
                audio_sym,
            )
        },
        |(
            taint_tbl,
            oc_tbl,
            prec_tbl,
            quant_rep,
            approx_tbl,
            defs,
            decl_keys,
            expr_keys,
            audio_sym,
        )| {
            let mut acc = 0u64;
            for _ in 0..64 {
                for &d in defs {
                    if taint_tbl.def_has_label(d, TaintLabelId::UNTRUSTED) {
                        acc += 1;
                    }
                    if !oc_tbl.def_order_facet(d).is_unordered() {
                        acc += 2;
                    }
                    acc += u64::from(prec_tbl.def_level(d).tier_rank());
                }
                for &dk in decl_keys {
                    if approx_tbl.site_for_decl(dk).is_some_and(|s| s.accepted) {
                        acc += 4;
                    }
                }
                for &ek in expr_keys {
                    if approx_tbl.site_for_expr(ek).is_some_and(|s| s.accepted) {
                        acc += 8;
                    }
                }
                if quant_rep.fixed_alias(*audio_sym).is_some() {
                    acc += 16;
                }
            }
            black_box(acc);
        },
    )?;
    eprintln!("{query_rep:?}");
    query_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    query_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // 4. Negative controls proving BOTH quadratic work and unexpected allocation fail loudly!
    let quad_res = check_scaling(
        "r6_safety_facets_neg_quadratic",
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
            black_box(acc);
        },
    );
    match quad_res {
        Err(BenchError::WorkLimitExceeded { .. }) => {}
        other => {
            return Err(
                format!("expected WorkLimitExceeded negative control, got {other:?}").into(),
            );
        }
    }

    let alloc_rep = check_scaling(
        "r6_safety_facets_neg_unexpected_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {}
        other => {
            return Err(
                format!("expected UnexpectedAllocation negative control, got {other:?}").into(),
            );
        }
    }
    Ok(())
}
