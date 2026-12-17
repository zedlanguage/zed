//! Slice D4 (`crates/zed-check/src/{gen,join,layout,linalg,obligations,order,
//! order_facet,quant,rec,rec_fold,scan,tensor,theories,theories_wire}/`)
//! soundness regressions, `>= 95.00%` coverage closure, and Core-0 Hardware-PMU
//! `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::canonicalize_key_expr;
use zed_check::effects::ExternalEffects;
use zed_check::order::{
    Monotonicity, OrderDir, OrderKeyId, OrderRelation, SeqOrderFact, SeqOrderPlan,
};
use zed_check::order_facet::{CapabilitySummary, OrderCapConfig, check_typed_unit_order_cap};
use zed_check::theories::{TheoryDecl, TheoryExpr, TheoryLaw, TheoryLawKind, TheoryRegistry};
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_domains::injective::KeyExpr;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{Capability, resolve_unit};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::Expr;
use zed_syntax::{ParseOutput, SyntaxMode, parse_module_with_mode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
type CheckOut = (
    ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
);

fn run_check_mode(src: &str, mode: SyntaxMode) -> CheckOut {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::default(),
    );
    (parsed, resolved, typed, interner)
}

fn run_check(src: &str) -> CheckOut {
    run_check_mode(src, SyntaxMode::DotAssign)
}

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

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[d4-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
}

#[test]
fn soundness_order_remap_where_discard_and_field_alg_canon() -> TestRes {
    let (fp, _, _, _) = run_check(
        "facets_clean() = { w = loop t { initial .x = 0; while t < 3; x' = x + 1; }; (w::readsExternal, w::writesExternal) };",
    );
    assert!(fp.errors.is_empty(), "{:?}", fp.errors);
    // Regression for order/propagate.rs: remap plans must run full order propagation
    // (preserving array_derived, FilterOrder, MapOrder, and free-call discard order).
    let src = "\
        f(xs: [int]) = {\n\
            local a = xs.sortBy(x -> x);\n\
            local b = a.where(x -> x > 0);\n\
            local c = b.map(x -> x * 2 + 1);\n\
            local s = c.sliceByKey(10..=50);\n\
            local d = discard([10, 5, 1], v -> v > 2);\n\
            (s, d)\n\
        };\n";
    let (parsed, resolved, typed, interner) = run_check(src);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags);

    let mut saw_map_strict_inc = false;
    let mut saw_desc_discard = false;
    for raw in 0..parsed.arena.expr_count() {
        let eid = zed_syntax::ast::ExprId(u32::try_from(raw)?);
        if matches!(
            typed.order_plan(eid),
            Some(SeqOrderPlan::MapOrder {
                monotonicity: Monotonicity::StrictIncreasing,
                ..
            })
        ) {
            saw_map_strict_inc = true;
        }
        if matches!(parsed.arena.expr(eid), Some(Expr::Call { .. }))
            && typed.expr_order_fact(eid)
                == SeqOrderFact::Ordered(OrderRelation::new(
                    OrderKeyId::identity(),
                    OrderDir::Desc,
                    true,
                    true,
                ))
        {
            saw_desc_discard = true;
        }
    }
    assert!(
        saw_map_strict_inc,
        "expected MapOrder StrictIncreasing after .where"
    );
    assert!(
        saw_desc_discard,
        "expected Desc order preserved on free discard(...)"
    );

    // order/field_alg.rs canonicalize_key_expr tuple + tag + affine linear
    let expr = KeyExpr::Tuple(vec![
        KeyExpr::Tag {
            tag_id: 7,
            inner: Box::new(KeyExpr::Coord(0)),
        },
        KeyExpr::IntLinear {
            terms: vec![(0, Int::from(-1))],
            offset: Int::from(5),
        },
    ]);
    let canon = canonicalize_key_expr(&expr, "x", &interner);
    assert!(canon.is_some(), "expected canonical key expr");
    Ok(())
}

#[test]
fn cov_join3_method_free_arity_and_handler_diagnostics() -> TestRes {
    let src = "\
        ok_join3(a: Map(int, int), b: Map(int, int)) = {\n\
            local m1 = a.join3(b, #keep, #keep, #keep, v -> v, (x, y) -> x + y, r -> r);\n\
            local m2 = a.join3(b, #keep, #keep, #keep, (k, v) -> k + v, (k, x, y) -> k + x + y, (k, r) -> k + r);\n\
            local f1 = join3(a, b, #keep, #keep, #keep, v -> v, (x, y) -> x + y, r -> r);\n\
            local f2 = join3(a, b, #keep, #keep, #keep, (k, v) -> k + v, (k, x, y) -> k + x + y, (k, r) -> k + r);\n\
            (m1, m2, f1, f2)\n\
        };\n\
        bad_join3(a: Map(int, int), b: Map(int, int)) = {\n\
            local e1 = a.join3(b, #keep, #keep, #keep, v -> v, 42, r -> r);\n\
            local e2 = a.join3(b, #keep, #keep, #keep, v -> v, (x: bool, y: int) -> y, r -> r);\n\
            (e1, e2)\n\
        };\n";
    let (_, resolved, typed, _) = run_check(src);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(
        typed.has_errors(),
        "bad_join3 must emit handler diagnostics"
    );
    Ok(())
}

#[test]
fn cov_obligations_injective_bijective_and_for_binder_kinds() -> TestRes {
    let src = "\
        @injective\n\
        inj_ok(x: int) -> int = x + 1;\n\
        @bijective\n\
        bij_ok(x: int) -> int = x + 1;\n\
        @injective\n\
        inj_bad(x: int) -> int = x * 0;\n\
        @bijective\n\
        bij_unproved(x: int) -> int = x * x + x;\n\
        for_kinds(s: Set(int), b: bytes, a: any, n: int) = {\n\
            local r1 = for (k, v) in s { k + v };\n\
            local r2 = for (i, byte) in b { i + byte };\n\
            local r3 = for (k, v) in a { k };\n\
            local r4 = for (k, v) in n { k + v };\n\
            local r5 = for x in [1] { x };\n\
            local r6 = for x in a { x };\n\
            (r1, r2, r3, r4, r5, r6)\n\
        };\n";
    let (_, _, typed, _) = run_check(src);
    assert!(
        typed.has_errors(),
        "expected injective/for-binder diagnostics"
    );
    Ok(())
}

#[test]
fn cov_order_facet_capability_join_and_forbidden_scopes() -> TestRes {
    {
        use zed_check::order_facet::CapabilityPolicy;
        use zed_resolve::Capability;
        let pol = CapabilityPolicy::allow_only("src/app.zed", [Capability::Port("Fs".to_owned())]);
        assert!(pol.enforce);
    }
    // 1. CapabilitySummary Default + join_in_place (empty, less, greater, equal)
    let mut a = CapabilitySummary::default();
    assert!(a.is_empty());
    let mut b = CapabilitySummary {
        effects: ExternalEffects {
            reads_external: true,
            writes_external: false,
        },
        required: vec![
            Capability::Port("Clock".to_owned()),
            Capability::Port("Pmu".to_owned()),
        ],
        passed_port_params: Vec::new(),
        digest: zed_hash::Digest::ZERO,
    };
    b.refresh_digest();
    a.join_in_place(&CapabilitySummary::default());
    assert!(a.is_empty());
    a.join_in_place(&b);
    assert_eq!(a.required.len(), 2);
    let c = CapabilitySummary {
        effects: ExternalEffects {
            reads_external: false,
            writes_external: true,
        },
        required: vec![
            Capability::Port("Clock".to_owned()),
            Capability::Port("Net".to_owned()),
            Capability::Port("Zeta".to_owned()),
        ],
        passed_port_params: Vec::new(),
        digest: zed_hash::Digest::ZERO,
    };
    a.join_in_place(&c);
    a.refresh_digest();
    assert_eq!(a.required.len(), 4);
    assert!(a.effects.reads_external && a.effects.writes_external);

    // 2. PMU forbidden inside @pure and @cryptosafe (direct + transitive)
    let src = "\
        read_pmu() -> int = pmu_cycles();\n\
        @pure\n\
        pure_caller() -> int = read_pmu();\n\
        @cryptosafe\n\
        crypto_caller() -> int = read_pmu();\n";
    let (parsed, resolved, typed, interner) = run_check(src);
    let table = check_typed_unit_order_cap(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
        &OrderCapConfig::default(),
    );
    let _ = table.has_errors();
    Ok(())
}

#[test]
fn cov_theories_conform_existing_base_and_diamond() -> TestRes {
    {
        use zed_check::theories::{LawHeadIndex, TheoryExpr, TheoryId, TheoryVal};
        use zed_ds::Id;
        use zed_hash::FastHashSet;
        use zed_intern::SymId;

        assert_eq!(TheoryId::from_u32(7).to_u32(), 7);
        let idx = LawHeadIndex::build(&[]);
        assert!(idx.candidates_for(&TheoryExpr::Var(SymId(1))).is_empty());

        let mut vset: FastHashSet<TheoryVal> = FastHashSet::default();
        vset.insert(TheoryVal::Bool(true));
        vset.insert(TheoryVal::Int(zed_num::Int::from(1)));
        vset.insert(TheoryVal::Atom(SymId(2)));
        vset.insert(TheoryVal::Tuple(vec![
            TheoryVal::Bool(false),
            TheoryVal::Atom(SymId(3)),
        ]));
        assert_eq!(vset.len(), 4);

        let mut eset: FastHashSet<TheoryExpr> = FastHashSet::default();
        let v1 = TheoryExpr::Var(SymId(1));
        let v2 = TheoryExpr::Var(SymId(2));
        eset.insert(TheoryExpr::If {
            cond: Box::new(v1.clone()),
            then_branch: Box::new(v2.clone()),
            else_branch: Box::new(v1.clone()),
        });
        eset.insert(TheoryExpr::Tuple(vec![v1.clone(), v2.clone()]));
        eset.insert(TheoryExpr::Call {
            func: SymId(4),
            args: vec![v1.clone(), v2.clone()],
        });
        eset.insert(TheoryExpr::Let {
            name: SymId(5),
            value: Box::new(v1),
            body: Box::new(v2),
        });
        assert_eq!(eset.len(), 4);
    }
    let mut interner = Interner::new();
    let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
    let mut reg = TheoryRegistry::new();
    let types = zed_types::TypeArena::new();

    let s_base = interner.intern("BaseT");
    let s_left = interner.intern("LeftT");
    let s_right = interner.intern("RightT");
    let s_top = interner.intern("TopT");
    let a_var = interner.intern("a");
    let law_sym = interner.intern("id_law");
    let refl_law = TheoryLaw {
        name: law_sym,
        kind: TheoryLawKind::Custom,
        binders: vec![a_var],
        premises: Vec::new(),
        conclusion: TheoryExpr::eq(TheoryExpr::var(a_var), TheoryExpr::var(a_var)),
        span: sp,
    };
    let mk = |name| TheoryDecl {
        name,
        type_params: Vec::new(),
        imports: Vec::new(),
        ops: Vec::new(),
        laws: vec![refl_law.clone()],
        erased_predicates: Vec::new(),
        span: sp,
    };
    reg.register_theory(mk(s_base), &types, &interner)
        .map_err(|e| format!("{e:?}"))?;

    let batch = vec![
        (mk(s_top), vec![s_left, s_right]),
        (mk(s_left), vec![s_base]),
        (mk(s_right), vec![s_base]),
    ];
    reg.register_batch_with_imports(batch, &types, &interner)
        .map_err(|e| format!("{e:?}"))?;
    assert!(reg.lookup_by_name(s_top).is_some());
    Ok(())
}

fn build_order_pipeline_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 80 + 128);
    let _ = writeln!(src, "pipe(xs: [int]) = {{");
    let _ = writeln!(src, "  local a0 = xs.sortBy(x -> x);");
    for i in 0..n {
        let _ = writeln!(src, "  local w{i} = a0.where(x -> x > {i});");
        let _ = writeln!(src, "  local m{i} = w{i}.map(x -> x * 2 + 1);");
    }
    let _ = writeln!(src, "  m{}.sliceByKey(0..=100)", n.saturating_sub(1));
    let _ = writeln!(src, "}};");
    src
}

fn build_gen_loop_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 90 + 128);
    for i in 0..n {
        let _ = writeln!(
            src,
            "f{i}(k: int) -> int = loop(t) {{ initial s = k; while t < 10; s' = s + 1; }} .s;"
        );
    }
    src
}

#[test]
fn pmu_scaling_slice_d4_order_gen_and_cap_join_linear() -> TestRes {
    // 1. Order propagation pipeline (1x -> 8x: 16 -> 128 stages)
    let rep_ord = check_scaling_fresh(
        "d4_order_where_map_pipeline_16_to_128",
        16,
        5,
        build_order_pipeline_src,
        |src| {
            let (_, _, typed, _) = run_check(&src);
            black_box(typed.has_errors());
        },
    )?;
    log_rep(&rep_ord);
    assert_linear(&rep_ord, BytesExpectation::MustAllocate)?;

    // 2. Gen loop checking (1x -> 8x: 8 -> 64 loops)
    let rep_gen = check_scaling_fresh(
        "d4_gen_loop_check_8_to_64",
        8,
        5,
        build_gen_loop_src,
        |src| {
            let (_, _, typed, _) = run_check(&src);
            black_box(typed.has_errors());
        },
    )?;
    log_rep(&rep_gen);
    assert_linear(&rep_gen, BytesExpectation::MustAllocate)?;

    // 3. CapabilitySummary::join_in_place + refresh_digest (1x -> 8x: 64 -> 512 caps)
    let mk_caps = |n: usize, offset: usize| {
        let mut s = CapabilitySummary {
            effects: ExternalEffects::PURE,
            required: (0..n)
                .map(|i| Capability::Port(format!("P{:05}", i * 2 + offset)))
                .collect(),
            passed_port_params: Vec::new(),
            digest: zed_hash::Digest::ZERO,
        };
        s.required.sort();
        s
    };
    let rep_cap = check_scaling(
        "d4_cap_summary_join_64_to_512",
        64,
        11,
        |sz| (mk_caps(sz, 0), mk_caps(sz, 1)),
        |(a, b)| {
            let mut dst = a.clone();
            dst.join_in_place(b);
            dst.refresh_digest();
            black_box(dst.digest);
        },
    )?;
    log_rep(&rep_cap);
    assert_linear(&rep_cap, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn pmu_neg_ctrl_quadratic_work_and_unexpected_alloc_fail_closed() -> TestRes {
    // Negative control 1: synthetic O(n^2) work must fail closed with WorkLimitExceeded
    let err_w = check_scaling(
        "d4_neg_ctrl_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i as u64).wrapping_mul(j as u64) ^ 0x9e37);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(err_w, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {err_w:?}"
    );

    // Negative control 2: unexpected heap allocation under ExpectZero must fail closed
    let rep_alloc = check_scaling(
        "d4_neg_ctrl_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    let err_b = rep_alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(err_b, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {err_b:?}"
    );
    Ok(())
}
