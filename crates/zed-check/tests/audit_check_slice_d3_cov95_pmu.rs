//! Slice D3 soundness regressions, >=95% coverage closure, and Hardware-PMU 1x->8x scaling.

#![forbid(unsafe_code)]
#![allow(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::too_many_lines,
    reason = "tests"
)]

use std::{error::Error, fmt::Write as _};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, WorkExpectation,
    black_box, check_scaling,
};
use zed_check::{
    CheckConfig, TypedUnit,
    ad::{
        DiffClass, E_AD_ARITY_MISMATCH, E_AD_NON_DIFFERENTIABLE_CALLEE,
        E_AD_NON_DIFFERENTIABLE_TYPE, E_AD_TANGENT_MISMATCH, E_AD_UNIT_MISMATCH, JvpCheckRequest,
        JvpUnitMode, check_jvp_call, classify_differentiability, tangent_space_type,
        wire::AdSurfaceKind,
    },
    check_unit_with_config,
    descent::E_INVALID_FUEL,
    effects::{E_CRYPTOSAFE_SECRET_ALLOC, ExternalEffects},
    facet::{CheckerStageProfile, FiniteFacetSpec, ProofGrade},
    facet_wire::check_typed_unit_facets,
    taint::E_TAINT_SINK_VIOLATION,
    unit_check::{E_UNIT_USER_FACET_LAW, UserFacetChecker},
    witness::InjectivityCertificate,
};
use zed_domains::{
    CatalogEntry, Congruence, EdgeInvertibility, FacetProofGrade, INJECTIVITY_CATALOG_VERSION,
    InjectivityWitness, IntDomain, Interval, WitnessDetail,
};
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, ResolvedUnit, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::{ParseOutput, parse_module};
use zed_types::{
    FacetDef, FacetDefInput, FacetKind, FacetOpBinary, FacetOpUnary, FacetRegistry, FacetTarget,
    FiniteLattice, PrintedForm, ReductionDef, ReductionDefInput, TransferClass, TypeArena,
    TypeChangeKind, TypeNode,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn run_full_check(src: &str) -> TypedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse:\n{src}\n{:?}",
        parsed.errors
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::DOT_ASSIGN,
    );
    check_typed_unit_facets(
        &mut typed,
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
    );
    typed
}

fn assert_code(typed: &TypedUnit, code: &str) {
    let diags = typed.diags.as_slice();
    assert!(
        diags.iter().any(|d| d.code.as_str() == code),
        "missing {code}: {diags:?}"
    );
}

#[test]
fn d3_bimap_soundness_cryptosafe_taint_and_effects() {
    let u1 = run_full_check(
        "@cryptosafe\nf(k: int with taint(#secret)) -> int { m = { k <-> 1 }; 0 }\n",
    );
    assert_code(&u1, E_CRYPTOSAFE_SECRET_ALLOC);
    let u2 = run_full_check(
        "@cryptosafe\nf(v: int with taint(#secret)) -> int { m = { 1 <-> v }; 0 }\n",
    );
    assert_code(&u2, E_CRYPTOSAFE_SECRET_ALLOC);
    let u3 = run_full_check(
        "sqlQuery(q: Utf8String) -> Utf8String = q;\n\
         f(raw: Utf8String with taint(#untrusted)) -> Utf8String { \
         m = { 1 <-> raw }; sqlQuery(m[1] else #notFound -> \"ok\") }\n",
    );
    assert_code(&u3, E_TAINT_SINK_VIOLATION);
}

#[test]
fn d3_ad_surface_rules_units_shapes_and_morphism_tangent() {
    for (k, nm) in [
        (AdSurfaceKind::Jvp, "jvp"),
        (AdSurfaceKind::Vjp, "vjp"),
        (AdSurfaceKind::Grad, "grad"),
        (AdSurfaceKind::Hvp, "hvp"),
    ] {
        assert!(!k.is_symbolic() && k.name() == nm);
    }
    assert_eq!(AdSurfaceKind::SymNnf.name(), "nnf");
    assert_eq!(AdSurfaceKind::SymCnf.name(), "cnf");

    let u0 = run_full_check("main() -> f64 = jvp();\n");
    assert_code(&u0, E_AD_ARITY_MISMATCH);
    let u_nc = run_full_check("main() -> (f64, f64) = jvp(42, 1.0, 1.0);\n");
    assert_code(&u_nc, E_AD_NON_DIFFERENTIABLE_CALLEE);
    let ad_errs = "\
        f_ok(x: f64) -> f64 = x * x; f_vec(x: f64) -> (f64, f64) = (x, x);\n\
        f_set(s: Set(int)) -> f64 = 1.0; f_ret_set(x: f64) -> Set(int) = { 1 };\n\
        f_zero() -> f64 = 1.0; f_kink(x: f64) -> f64 = abs(x);\n\
        f_kink2(x: f64, y: f64) -> f64 = abs(x) + y;\n\
        m1() = jvp(f_ok, 1.0); m2() = jvp(f_set, { 1 }, { 1 });\n\
        m3() = jvp(f_ret_set, 1.0, 1.0); m4() = jvp(f_ok, 1.0, 1);\n\
        m5() = vjp(f_ok, 1.0, 2.0, 3.0); m6() = vjp(f_set, { 1 }, 1.0);\n\
        m7() = vjp(f_ret_set, 1.0, { 1 }); m8() = grad(f_ok, 1.0, 2.0);\n\
        m9() = grad(f_set, { 1 }); m10() = grad(f_vec, 1.0);\n\
        m11() = hvp(f_ok, 1.0); m12() = hvp(f_set, { 1 }, { 1 });\n\
        m13() = hvp(f_vec, 1.0, 1.0); m14() = hvp(f_ok, 1.0, 1);\n\
        m15() = (jvp(f_kink, 0.0, 1.0), vjp(f_kink2, 0.0, 1.0, 1.0), grad(f_kink2, 0.0, 1.0));\n\
        m16() = (vjp(f_ok), grad(f_ok), hvp(f_ok), vjp(f_zero), hvp(f_ok, 2.0, 1.0));\n";
    let ue = run_full_check(ad_errs);
    assert_code(&ue, E_AD_ARITY_MISMATCH);
    assert_code(&ue, E_AD_NON_DIFFERENTIABLE_TYPE);
    assert_code(&ue, E_AD_TANGENT_MISMATCH);
    let units_and_matmul = "\
        dist(t: f64 with units(\"s\")) -> f64 with units(\"m\") = t * 1.0;\n\
        bad_u(x: f64 with units(\"m\")) -> (f64, f64) = jvp(dist, 2.0 with units(\"s\"), x);\n\
        ok_u(dt: f64 with units(\"s\")) -> (f64, f64) = jvp(dist, 2.0, dt);\n\
        type MatA = [f32; r: 4, c: 4] with layout(r, c, swizzle(2, 0, 2, 4));\n\
        type MatB = [f32; r: 4, c: 4] with layout(r, c);\n\
        mm_lay(a: MatA, b: MatB) -> [f32; 4, 4] = matmul(a, b);\n\
        mm_mix(a: MatA, b: [f32; 4, 4]) -> [f32; 4, 4] = matmul(a, b);\n\
        mm_plain(a: [f64; 2, 3], b: [f64; 3, 4]) -> [f64; 2, 4] = matmul(a, b);\n";
    let uu = run_full_check(units_and_matmul);
    assert_code(&uu, E_AD_UNIT_MISMATCH);

    let mut arena = TypeArena::new();
    let idx_dom = arena.intern(TypeNode::Int(
        IntDomain::reduce(Interval::from_i64(0, 3), Congruence::top(), None)
            .unwrap_or_else(IntDomain::top),
    ));
    let vec4 = arena.intern(TypeNode::Morphism {
        guarantee: idx_dom,
        permission: idx_dom,
        val: arena.f64_ty,
        finite: true,
    });
    assert_eq!(
        classify_differentiability(&mut arena, vec4),
        DiffClass::Continuous
    );
    let tan_v4 = tangent_space_type(&mut arena, vec4).expect("tan_v4");
    let callee_ty = arena.intern(TypeNode::Fn {
        params: vec![vec4].into(),
        ret: vec4,
    });
    let interner = Interner::new();
    let jvp_ok = check_jvp_call(
        &mut arena,
        &JvpCheckRequest {
            callee_ty,
            callee_effects: ExternalEffects::PURE,
            primal_arg_tys: Some(&[vec4]),
            tangent_arg_tys: Some(&[tan_v4]),
            not_diff_atom: None,
            may_kink: false,
            unit_env: None,
            unit_mode: JvpUnitMode::StrictSameUnit,
            primal_units: &[],
            tangent_units: &[],
            return_unit: None,
            primal_shapes: &[],
            tangent_shapes: &[],
            return_shape: None,
            span: Span::synthetic(),
        },
        &interner,
    );
    assert!(jvp_ok.is_ok(), "{jvp_ok:?}");
}

fn clean_stage(name: &str) -> CheckerStageProfile {
    CheckerStageProfile {
        name: name.to_owned(),
        is_evidence: true,
        uses_fuel: false,
        has_unproved_cycle: false,
        reaches_ports: false,
        has_residual_dynamic_branch: false,
        claims_axiom: false,
        soundness_grade: ProofGrade::Proved,
        span: Span::synthetic(),
    }
}

#[test]
fn d3_user_facet_reductions_taint_remap_and_descent_edges() {
    let lat = FiniteLattice::chain(vec!["bot".into(), "top".into()]).expect("chain");
    let mk_def = |name: &str, removable: bool| {
        FacetDef::new(FacetDefInput {
            name: name.into(),
            kind: FacetKind::Evidence,
            transfer_class: TransferClass::EvidenceHint,
            lattice: lat.clone(),
            has_holds: true,
            printed_form: PrintedForm::With,
            targets: FacetTarget::VALUE,
            type_change: TypeChangeKind::Identity,
            removable,
            repeatable: false,
        })
        .expect("facet def")
    };
    let mk_spec = |name: &str| FiniteFacetSpec {
        def: mk_def(name, false),
        values: vec![false, true],
        domain_complete: true,
        holds: Some(Box::new(|e: u16, &b: &bool| e != 0 || !b)),
        eval_unary: Box::new(|op, &b| if op == FacetOpUnary::Not { !b } else { b }),
        eval_binary: Box::new(|op, &a, &b| match op {
            FacetOpBinary::And => a && b,
            FacetOpBinary::Or => a || b,
            _ => a,
        }),
        transfer_unary: Box::new(|op, a| if op == FacetOpUnary::Not { 1 } else { a }),
        transfer_binary: Box::new(|op, a, b| match op {
            FacetOpBinary::And if a == 0 || b == 0 => 0,
            FacetOpBinary::Or if a == 0 && b == 0 => 0,
            _ => 1,
        }),
        project1: None,
        project2: None,
        shares: None,
    };
    let (ev, req, req2) = (mk_spec("ev_d3"), mk_spec("req_d3"), mk_spec("req2_d3"));
    let mut reg = FacetRegistry::with_prelude();
    let mut checker = UserFacetChecker::with_prelude(&reg);
    let (st_ev, st_req) = (clean_stage("ev_d3"), clean_stage("req_d3"));
    let ev_id = checker
        .register_user_facet(&mut reg, &ev, &st_ev)
        .expect("ev")
        .id;
    let req_id = checker
        .register_user_facet(&mut reg, &req, &st_req)
        .expect("req")
        .id;
    let req2_id = req2.def.id;
    let mut ev_dup = mk_spec("ev_d3");
    ev_dup.def = mk_def("ev_d3", true);
    assert!(
        checker
            .register_user_facet(&mut reg, &ev_dup, &st_ev)
            .is_err()
    );
    let mk_red = |name: &str, from: zed_types::FacetId, table: Vec<u16>| {
        ReductionDef::new(ReductionDefInput {
            name: name.into(),
            of: ev_id,
            from,
            of_len: 2,
            from_len: 2,
            table,
        })
        .expect("red")
    };
    let r1 = checker.register_user_reduction(
        &mut reg,
        mk_red("red_ok", req_id, vec![0, 0, 0, 1]),
        &ev,
        &req,
        &st_ev,
    );
    assert!(r1.is_ok(), "{r1:?}");
    assert!(
        checker
            .register_user_reduction(
                &mut reg,
                mk_red("red_ok", req2_id, vec![0, 0, 0, 1]),
                &ev,
                &req2,
                &st_ev
            )
            .is_err()
    );
    let r_bad = checker.register_user_reduction(
        &mut reg,
        mk_red("red_bad", req_id, vec![0, 1, 1, 1]),
        &ev,
        &req,
        &st_ev,
    );
    assert_eq!(r_bad.unwrap_err()[0].code.as_str(), E_UNIT_USER_FACET_LAW);
    let r_nm = checker.register_user_reduction(
        &mut reg,
        mk_red("red_nonmono", req_id, vec![1, 0, 0, 0]),
        &ev,
        &req,
        &st_ev,
    );
    assert!(r_nm.is_err());

    let remap_src = "\
        comb(a: int, b: int) -> int = a + b;\n\
        f(xs: Map(int, int)) -> Map(int, int) = \
        (xs as k -> v into (k mod 2) -> v >< comb) else #empty -> xs;\n";
    let _ = run_full_check(remap_src);
    let fuel_src = "@fuel(10)\nspin(n: int) -> int = if n <= 0 { 0 } else { spin(n) };\n";
    let uf = run_full_check(fuel_src);
    assert_code(&uf, E_INVALID_FUEL);
    let descent_src = "\
        ma(x: int, y: int) -> int = if x <= 0 || y <= 0 { 0 } else { mb(x - 1, y - 1) };\n\
        mb(x: int, y: int) -> int = if x <= 0 || y <= 0 { 0 } else { ma(x - 1, y - 1) };\n\
        @measure(n)\n\
        bad_m(n: int) -> int = if n <= 0 { 0 } else { bad_m(n + 1) };\n\
        @measure(\"bad\")\n\
        bad_annot(n: int) -> int = if n <= 0 { 0 } else { bad_annot(n - 1) };\n\
        ov_rec(n: int) -> int {\n\
        \tloc(x: int) -> int = x;\n\
        \tloc(x: f64) -> int = 1;\n\
        \tif n <= 0 { loc(0) } else { ov_rec(n - 1) + loc(1.0) }\n\
        }\n\
        @cost(O(a))\n\
        wide10(a: int, b: int, c: int, d: int, e: int, f: int, g: int, h: int, i: int, j: int) -> int =\n\
        \tif a <= 0 { b + c + d + e + f + g + h + i + j }\n\
        \telse { wide10(a - 1, b: b, c: c, d: d, e: e, f: f, g: g, h: h, i: i, j: j) };\n";
    let _ = run_full_check(descent_src);
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[d3_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO, "{} bytes {:.2}x", rep.name, br);
    }
    Ok(())
}

type UnitFixture = (String, ParseOutput, ResolvedUnit, Interner);

fn build_d3_fixture(n: usize) -> UnitFixture {
    let mut src = String::from("@sink(taint: #sql)\nexec_sql(q: Utf8String) -> () = ();\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "f_{i}(x: f64, y: int) -> f64 = if y <= 0 {{ x * x }} else {{ f_{i}(x, y - 1) }};"
        );
    }
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    (src, parsed, resolved, interner)
}

fn build_witness_input(n: usize) -> (InjectivityWitness, Interner) {
    let interner = Interner::new();
    let subs = (0..n)
        .map(|i| InjectivityWitness {
            catalog_version: INJECTIVITY_CATALOG_VERSION,
            entry: CatalogEntry::Identity,
            invertibility: EdgeInvertibility::Injective,
            requires_collision_atom: false,
            detail: WitnessDetail::VerifiedCall {
                target_id: u32::try_from(i + 1).expect("u32"),
                grade: FacetProofGrade::Proved,
            },
            sub_witnesses: Vec::new(),
        })
        .collect();
    let root = InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::ComponentProduct,
        invertibility: EdgeInvertibility::Injective,
        requires_collision_atom: false,
        detail: WitnessDetail::Identity,
        sub_witnesses: subs,
    };
    (root, interner)
}

#[test]
fn d3_hardware_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let rep_wit = check_scaling(
        "d3_witness_cert_construct",
        128,
        3,
        build_witness_input,
        |(root, interner)| {
            black_box(
                InjectivityCertificate::from_witness_with_interner(root.clone(), interner).digest,
            )
        },
    )?;
    assert_linear(&rep_wit, BytesExpectation::MustAllocate)?;
    let rep_chk = check_scaling(
        "d3_check_unit_full",
        16,
        3,
        build_d3_fixture,
        |(src, p, r, i)| {
            let mut int = i.clone();
            let u = check_unit_with_config(
                &p.arena,
                &p.top_decls,
                r,
                &mut int,
                Some(src),
                CheckConfig::DOT_ASSIGN,
            );
            black_box(u.diags.as_slice().len())
        },
    )?;
    assert_linear(&rep_chk, BytesExpectation::MustAllocate)?;
    let kinds = [
        AdSurfaceKind::Jvp,
        AdSurfaceKind::Vjp,
        AdSurfaceKind::Grad,
        AdSurfaceKind::Hvp,
    ];
    let rep_zero = check_scaling(
        "d3_ad_surface_kind_zero_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                let k = kinds[i & 3];
                acc += k.name().len() + usize::from(!k.is_symbolic());
            }
            black_box(acc)
        },
    )?;
    assert_linear(&rep_zero, BytesExpectation::ExpectZero)?;
    let rep_quad = check_scaling(
        "d3_negative_control_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i as u64).wrapping_mul(j as u64) ^ 0x9e37_79b9);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        rep_quad.is_err()
            || rep_quad
                .unwrap()
                .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
                .is_err()
    );
    Ok(())
}
