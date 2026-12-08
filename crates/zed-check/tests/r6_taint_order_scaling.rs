//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R6-01b/taint-facet`, `R6-01b/order-cap`, and `R6-R9-U4` (`design/04-04 §5 & §6`,
//! `design/05-02 §2.5 & §2.10`):
//! 1. `O(V + E)` taint propagation, top-down chains, deep nested `wrap^n` closures
//!    (`nest`), `n`-parameter sibling defaults (`params`), `n`-field closure records
//!    (`recfields`), and `n`-function wrapper chains (`wchain`) (`<= 9.0x`, `MustAllocate`).
//! 2. `O(V + E)` ordering-preservation, `@nonblocking`, and `CapabilitySummary`
//!    analysis (`<= 9.0x`, `MustAllocate`).
//! 3. `O(1)` steady-state summary lookup (`<= 1.5x`, `ExpectZero` `0 -> 0 B`).
//! 4. Quadratic work negative control AND `ExpectZero` allocation negative control.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::order_facet::{
    CapabilityPolicy, OrderCapConfig, analyze_unit_order_cap_with_config,
};
use zed_check::taint::{TaintConfig, TaintLabelId, analyze_unit_taint_with_config};
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{Capability, DefId, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::Decl;
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
type PreparedUnit = (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
);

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

fn prepare_unit(src: &str) -> PreparedUnit {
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

fn run_taint_scaling(name: &str, base_n: usize, make_src: fn(usize) -> String) -> TestRes {
    let taint_cfg = TaintConfig::standard();
    let rep = check_scaling_fresh(
        name,
        base_n,
        3,
        |n| prepare_unit(&make_src(n)),
        |(parsed, resolved, typed, interner)| {
            let table = analyze_unit_taint_with_config(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                Some(&typed.selected_calls),
                &typed.effects,
                &interner,
                &taint_cfg,
            );
            black_box((table, parsed, resolved, typed, interner))
        },
    )?;
    eprintln!("{rep:?}");
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

fn gen_taint_chain_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(220).saturating_add(256));
    src.push_str("@sanitizer\nclean_in(x: Utf8String) -> Utf8String with taint(#clean) = x;\n");
    src.push_str("step_0(x: Utf8String with taint(#untrusted)) -> Utf8String = x;\n");
    for i in 1..n {
        let prev = i - 1;
        let line = match i % 4 {
            0 => format!(
                "step_{i}(x: Utf8String) -> Utf8String = if false {{ sqlQuery(x) }} else {{ step_{prev}(x) }};"
            ),
            1 => format!(
                "step_{i}(x: Utf8String) -> Utf8String = sqlQuery(\"SELECT $1\", step_{prev}(x));"
            ),
            2 => format!("step_{i}(x: Utf8String) -> Utf8String = clean_in(step_{prev}(x));"),
            _ => {
                format!("step_{i}(x: Utf8String) -> Utf8String = \"<li>${{step_{prev}(x)}}</li>\";")
            }
        };
        let _ = writeln!(src, "{line}");
    }
    src
}

fn gen_taint_top_down_chain_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(110).saturating_add(128));
    for i in 0..n.saturating_sub(1) {
        let _ = writeln!(
            src,
            "td_{i}(x: Utf8String) -> Utf8String = td_{}(x);",
            i + 1
        );
    }
    let last = n.saturating_sub(1);
    let _ = writeln!(src, "td_{last}(x: Utf8String) -> Utf8String = x;");
    let _ = writeln!(
        src,
        "td_driver(u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery(\"SELECT $1\", td_0(u));"
    );
    src
}

fn gen_taint_nest_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(16).saturating_add(256));
    src.push_str("mysink(target: Utf8String) -> Utf8String = target;\n");
    src.push_str(
        "wrap(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = (x: Utf8String) -> g(x);\n",
    );
    src.push_str("bad(u: Utf8String with taint(#untrusted)) -> Utf8String = {\n    local w = ");
    for _ in 0..n {
        src.push_str("wrap(");
    }
    src.push_str("mysink");
    for _ in 0..n {
        src.push(')');
    }
    src.push_str(";\n    w(u)\n};\n");
    src
}

fn gen_taint_params_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(32).saturating_add(128));
    src.push_str("f(a0: int = 0");
    for i in 1..n {
        let _ = write!(src, ", a{i}: int = a{} + 1", i - 1);
    }
    let _ = writeln!(src, ") -> int = a{};", n.saturating_sub(1));
    src.push_str("driver() -> int = f();\n");
    src
}

fn gen_taint_recfields_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(48).saturating_add(256));
    src.push_str("pure_id(x: Utf8String) -> Utf8String = x;\n");
    src.push_str(
        "wrap(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = (x: Utf8String) -> g(x);\n",
    );
    src.push_str("driver(u: Utf8String) -> Utf8String = {\n    local r = { ");
    for i in 0..n {
        if i > 0 {
            src.push_str(", ");
        }
        let _ = write!(src, "f{i}: wrap(pure_id)");
    }
    src.push_str(" };\n");
    for i in 0..n {
        let _ = writeln!(src, "    local _v{i} = (r.f{i})(u);");
    }
    src.push_str("    u\n};\n");
    src
}

fn gen_taint_wchain_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(96).saturating_add(256));
    src.push_str("mysink(target: Utf8String) -> Utf8String = target;\n");
    src.push_str(
        "wrap(g: (Utf8String) -> Utf8String) -> ((Utf8String) -> Utf8String) = (x: Utf8String) -> g(x);\n",
    );
    src.push_str("w_0() -> ((Utf8String) -> Utf8String) = wrap(mysink);\n");
    for i in 1..n {
        let _ = writeln!(
            src,
            "w_{i}() -> ((Utf8String) -> Utf8String) = wrap(w_{}());",
            i - 1
        );
    }
    let _ = writeln!(
        src,
        "driver(u: Utf8String with taint(#untrusted)) -> Utf8String = {{ local f = w_{}(); f(u) }};",
        n.saturating_sub(1)
    );
    src
}

fn gen_order_cap_chain_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(240).saturating_add(256));
    src.push_str(
        "@nonblocking\nnb_0(xs: [int] with order(#asc)) -> [int] = xs.where(x -> x > 0);\n",
    );
    src.push_str("clk_0(xs: [int] with order(#asc)) -> [int] { local _t = now(); xs }\n");
    for i in 1..n {
        let prev = i - 1;
        let line = match i % 4 {
            0 => format!(
                "@nonblocking\nnb_{i}(xs: [int] with order(#asc)) -> [int] = if false {{ connect(\"x\"); xs }} else {{ nb_{prev}(xs) }};"
            ),
            1 => format!(
                "@nonblocking\nnb_{i}(xs: [int] with order(#asc)) -> [int] = nb_{prev}(xs).take(10);"
            ),
            2 => format!(
                "@nonblocking\nnb_{i}(xs: [int] with order(#asc)) -> [int] = join(nb_{prev}(xs), xs);"
            ),
            _ => format!(
                "@nonblocking\nnb_{i}(xs: [int] with order(#asc)) -> [int] = nb_{prev}(xs).where(x -> x >= 0);\n\
                 clk_{i}(xs: [int] with order(#asc)) -> [int] {{ local _t = now(); nb_{i}(xs) }}"
            ),
        };
        let _ = writeln!(src, "{line}");
    }
    src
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
fn r6_taint_linear_scaling_all_shapes() -> TestRes {
    run_taint_scaling(
        "r6_taint_propagation_128_to_1024",
        128,
        gen_taint_chain_source,
    )?;
    run_taint_scaling(
        "r6_taint_top_down_chain_128_to_1024",
        128,
        gen_taint_top_down_chain_source,
    )?;
    run_taint_scaling("r6_taint_nest_25_to_200", 25, gen_taint_nest_source)?;
    run_taint_scaling("r6_taint_params_100_to_800", 100, gen_taint_params_source)?;
    run_taint_scaling(
        "r6_taint_recfields_50_to_400",
        50,
        gen_taint_recfields_source,
    )?;
    run_taint_scaling("r6_taint_wchain_100_to_800", 100, gen_taint_wchain_source)
}

fn standard_order_cap_cfg() -> OrderCapConfig {
    OrderCapConfig {
        capability_policy: CapabilityPolicy::allow_only(
            "bench.mod",
            [Capability::Port("Clock".to_owned())],
        ),
        strict_nonblocking: false,
    }
}

#[test]
fn r6_order_cap_linear_scaling() -> TestRes {
    let oc_cfg = standard_order_cap_cfg();
    let oc_rep = check_scaling_fresh(
        "r6_order_cap_checking_128_to_1024",
        128,
        3,
        |n| prepare_unit(&gen_order_cap_chain_source(n)),
        |(parsed, resolved, typed, interner)| {
            let table = analyze_unit_order_cap_with_config(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                Some(&typed),
                &typed.effects,
                &interner,
                &oc_cfg,
            );
            black_box((table, parsed, resolved, typed, interner))
        },
    )?;
    eprintln!("{oc_rep:?}");
    assert_linear(&oc_rep, BytesExpectation::MustAllocate)
}

#[test]
fn r6_taint_order_cap_o1_lookup_scaling() -> TestRes {
    let taint_cfg = TaintConfig::standard();
    let oc_cfg = standard_order_cap_cfg();
    let query_rep = check_scaling(
        "r6_taint_order_cap_o1_summary_lookup_128_to_1024",
        128,
        5,
        |n| {
            let (tp, tr, tt, ti) = prepare_unit(&gen_taint_chain_source(n));
            let taint_tbl = analyze_unit_taint_with_config(
                &tp.arena,
                &tp.top_decls,
                &tr,
                Some(&tt.selected_calls),
                &tt.effects,
                &ti,
                &taint_cfg,
            );
            let t_defs: Vec<DefId> = collect_top_def_ids(&tp, &tr).into_iter().take(16).collect();
            let (op, or, ot, oi) = prepare_unit(&gen_order_cap_chain_source(n));
            let oc_tbl = analyze_unit_order_cap_with_config(
                &op.arena,
                &op.top_decls,
                &or,
                Some(&ot),
                &ot.effects,
                &oi,
                &oc_cfg,
            );
            let o_defs: Vec<DefId> = collect_top_def_ids(&op, &or).into_iter().take(16).collect();
            (
                taint_tbl,
                t_defs,
                oc_tbl,
                o_defs,
                Capability::Port("Clock".to_owned()),
            )
        },
        |(taint_tbl, t_defs, oc_tbl, o_defs, cap_clock)| {
            let mut acc = 0u64;
            for _ in 0..64 {
                for &d in t_defs {
                    acc += u64::from(taint_tbl.def_is_clean(d));
                    acc += u64::from(taint_tbl.def_has_label(d, TaintLabelId::UNTRUSTED)) * 2;
                    acc ^= u64::from(taint_tbl.def_digest(d).as_bytes()[0]);
                }
                for &d in o_defs {
                    acc += u64::from(!oc_tbl.def_is_blocking(d));
                    acc += u64::from(oc_tbl.def_has_capability(d, cap_clock)) * 2;
                    acc += u64::from(!oc_tbl.def_order_facet(d).is_unordered()) * 4;
                    acc ^= u64::from(oc_tbl.def_digest(d).as_bytes()[0]);
                }
            }
            black_box(acc);
        },
    )?;
    eprintln!("{query_rep:?}");
    query_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    query_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn r6_taint_order_cap_negative_controls() -> TestRes {
    let quad_res = check_scaling(
        "r6_taint_order_neg_quadratic",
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
        "r6_taint_order_neg_unexpected_alloc",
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
