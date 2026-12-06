//! Edge-case, boundary-limit, and defensive branch regression tests for
//! `R7-01/bta-graph` (`design/05-02 §3.1–§3.7`, `design/04-06 §8.1–§8.3`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::standard_prelude_with_collections;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_syntax::ast::ExprId;
use zed_types::{TypeArena, TypeNode};
use zed_zir::{
    ApplyTarget, Congruence, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval,
    ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionKind, ZirType,
};

use zed_stage::{
    BindingTime, BtaConfig, BtaError, BtaSeeds, HintFacetKind, HintFacetRead, NodeBta,
    ShapeReadKind, ShapeTrigger, SpecMask, StageError, StageLevel, StageLimits,
    SubtermCheckRequest, SubtermViolation, TrickConsumerKind, TrickRefusalReason, ValueBta,
    admit_finite_domain_tricks, analyze_bta, check_finite_subterm_instantiations,
    check_introspective_scc_subterms, collect_regular_subterms_iterative,
    collect_regular_subterms_readonly, compile_unit_interleaved, extract_staged_bta_seeds,
    scan_shape_triggers,
};

type TestRes = Result<(), Box<dyn Error>>;
const SP: Span = Span::synthetic();

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

#[test]
fn bta_defaults_param_hint_escape_all_shape_tags_and_invalid_zir() -> TestRes {
    let mut interner = Interner::new();
    let int_t = int_f();
    assert_eq!(NodeBta::default().bt, BindingTime::Static);
    let norm = ValueBta {
        bt: BindingTime::Dynamic,
        stage: StageLevel::COMPILE_TIME,
        ..ValueBta::STATIC
    }
    .normalized();
    assert_eq!(norm.stage, StageLevel::RUNTIME);

    // Dynamic function param seeded as hint -> RegionParam dynamic hint escape
    let mut b = ModuleBuilder::new();
    let (_, r, p) = b.begin_function(
        interner.intern("p_hint"),
        &[ParamSpec::new(int_t.clone())],
        false,
        SP,
    )?;
    let (c_nid, _) = b.emit_const(r, ConstVal::Int(Int::from(1)), int_t.clone(), SP)?;
    b.set_region_results(r, &[p[0]])?;
    let m = b.finish();
    let mut s = BtaSeeds::default();
    s.hint_values.insert(p[0]);
    assert!(matches!(
        analyze_bta(&m, &s, &interner, BtaConfig::default()),
        Err(BtaError::HintEscapesToDynamic { .. })
    ));

    // All 4 ShapeReadKind tags (Shape/Fields/Members/Values) hashed in digest + has_shape_triggers
    let x_sym = interner.intern("x");
    let mut s2 = BtaSeeds::default();
    for (idx, (kind, slot)) in [
        (ShapeReadKind::Shape, Some(0)),
        (ShapeReadKind::Fields, None),
        (ShapeReadKind::Members, Some(1)),
        (ShapeReadKind::Values, None),
    ]
    .into_iter()
    .enumerate()
    {
        s2.shape_triggers.push_trigger(ShapeTrigger {
            func_def: DefId(7),
            expr_id: ExprId(u32::try_from(idx)?),
            target_sym: Some(x_sym),
            param_slot: slot,
            kind,
            span: SP,
        });
    }
    let sum = analyze_bta(&m, &s2, &interner, BtaConfig::default())?;
    assert!(sum.has_shape_triggers(DefId(7)) && !sum.has_shape_triggers(DefId(8)));
    assert!(sum.trick_for_consumer(c_nid).is_none());
    let _ = sum.digest();

    // Invalid ZIR rejected by analyze_bta (duplicate Gamma branch region ownership)
    let mut bad = ModuleBuilder::new();
    let (_, br_m, _) = bad.begin_function(interner.intern("bad"), &[], false, SP)?;
    let (_, pred) = bad.emit_const(
        br_m,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        SP,
    )?;
    let (dup_r, _) = bad.create_region(RegionKind::GammaBranch, &[])?;
    let (_, dup_v) = bad.emit_const(dup_r, ConstVal::Int(Int::from(0)), int_t.clone(), SP)?;
    bad.set_region_results(dup_r, &[dup_v])?;
    let (_, go) = bad.emit_gamma(br_m, pred, &[], &[dup_r, dup_r], &[int_t], SP)?;
    bad.set_region_results(br_m, &go)?;
    assert!(matches!(
        analyze_bta(
            &bad.finish(),
            &BtaSeeds::default(),
            &interner,
            BtaConfig::default()
        ),
        Err(BtaError::Stage(StageError::InvalidZir(_)))
    ));
    Ok(())
}

#[test]
fn bta_reach_wire_mem_limit_scc_work_limit_else_empty_body_and_impure_port_region() -> TestRes {
    let mut interner = Interner::new();
    let port = interner.intern("io");
    let err_atom = interner.intern("fail");
    let int_t = int_f();
    let bool_t = EdgeFact::typed(ZirType::Bool);
    let st_t = EdgeFact::typed(ZirType::State(port));
    let fn_t = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    let mut b = ModuleBuilder::new();
    let (f_cal, r_cal, p_cal) = b.begin_function(
        interner.intern("cal"),
        &[ParamSpec::new(int_t.clone())],
        false,
        SP,
    )?;
    b.set_region_results(r_cal, &[p_cal[0]])?;

    let (_, r, p) = b.begin_function(
        interner.intern("edge"),
        &[
            ParamSpec::new(bool_t),
            ParamSpec::new(st_t.clone()),
            ParamSpec::new(fn_t.clone()),
            ParamSpec::new(int_t.clone()),
        ],
        false,
        SP,
    )?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(fn_t.clone())])?;
    b.set_region_results(tb, &[p[0], tp[0]])?;
    let (_, th_out) = b.emit_theta(r, tb, &[p[2]], &[fn_t], SP)?;
    let (_, c1) = b.emit_const(r, ConstVal::Int(Int::from(1)), int_t.clone(), SP)?;
    let one_int = std::slice::from_ref(&int_t);
    let _ = b.emit_apply(r, ApplyTarget::Indirect, &[th_out[0], c1], one_int, SP)?;
    let _ = b.emit_apply(r, ApplyTarget::Direct(f_cal), &[p[3]], one_int, SP)?;

    // Gamma branch with unpinned PortCall -> exercises region_local_pure PortCall branch
    let (br0, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(st_t.clone())])?;
    let (_, po) = b.emit_port_call(
        br0,
        port,
        PortOp::Read,
        &[bp0[0]],
        &[int_t.clone(), st_t.clone()],
        SP,
    )?;
    b.set_region_results(br0, &[po[0]])?;
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(st_t)])?;
    let (_, z1) = b.emit_const(br1, ConstVal::Int(Int::from(0)), int_t.clone(), SP)?;
    b.set_region_results(br1, &[z1])?;
    let (_, go) = b.emit_gamma(r, p[0], &[p[1]], &[br0, br1], one_int, SP)?;

    // Static Proof scrutinee Gamma -> exercises `sb.is_proof` in static_hint_guards
    let (pf_nid, pf_pred) =
        b.emit_const(r, ConstVal::Bool(true), EdgeFact::typed(ZirType::Bool), SP)?;
    let (pbr0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, pv0) = b.emit_const(pbr0, ConstVal::Int(Int::from(1)), int_t.clone(), SP)?;
    b.set_region_results(pbr0, &[pv0])?;
    let (pbr1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, pv1) = b.emit_const(pbr1, ConstVal::Int(Int::from(2)), int_t.clone(), SP)?;
    b.set_region_results(pbr1, &[pv1])?;
    let (pf_gamma, _) = b.emit_gamma(r, pf_pred, &[], &[pbr0, pbr1], one_int, SP)?;

    // ElseHandle with 0-result ElseBody -> exercises empty body_res fallback in wire_else
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_t.clone())])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(err_atom)))),
            ParamSpec::new(int_t.clone()),
        ],
    )?;
    let _ = b.emit_else_handle(
        r,
        eb,
        &[ElseArm {
            atom: err_atom,
            handler: eh,
        }],
        None,
        &[p[3]],
        &[],
        SP,
    )?;
    b.set_region_results(r, &go)?;
    let mut m = b.finish();

    // Sweep work_limit & mem_limit across wire_all_nodes, add_dep, and solve_value_sccs
    let (mut hit_w, mut hit_m) = (false, false);
    for lim in 1..=80 {
        let cw = BtaConfig {
            limits: StageLimits {
                work_limit: lim,
                ..StageLimits::default()
            },
            ..BtaConfig::default()
        };
        if matches!(
            analyze_bta(&m, &BtaSeeds::default(), &interner, cw),
            Err(BtaError::Stage(StageError::WorkLimitExceeded { .. }))
        ) {
            hit_w = true;
        }
    }
    for mem in (128..=4096).step_by(32) {
        let cm = BtaConfig {
            limits: StageLimits {
                mem_limit_bytes: mem,
                ..StageLimits::default()
            },
            ..BtaConfig::default()
        };
        if matches!(
            analyze_bta(&m, &BtaSeeds::default(), &interner, cm),
            Err(BtaError::Stage(StageError::MemoryLimitExceeded { .. }))
        ) {
            hit_m = true;
        }
    }
    assert!(hit_w && hit_m);

    // Direct admit_finite_domain_tricks: HintValue, empty SpecMask, and missing EdgeFact
    let mut seeds = BtaSeeds::default();
    seeds
        .spec_masks
        .insert(f_cal, SpecMask::from_indices(1, vec![]));
    seeds.proof_nodes.insert(pf_nid);
    let full = analyze_bta(&m, &seeds, &interner, BtaConfig::default())?;
    assert!(full.static_hint_guards.contains(&pf_gamma));
    let mut fake_vals = full.values.clone();
    fake_vals[p[0].0 as usize].is_hint = true;
    let tr = admit_finite_domain_tricks(
        &m,
        &fake_vals,
        &seeds,
        &interner,
        BtaConfig::default(),
        0,
        0,
    );
    assert!(
        tr.refused
            .iter()
            .any(|x| x.reason == TrickRefusalReason::HintValue)
    );

    m.edge_facts.clear();
    let tr_no_ef = admit_finite_domain_tricks(
        &m,
        &full.values,
        &seeds,
        &interner,
        BtaConfig::default(),
        0,
        0,
    );
    assert!(
        tr_no_ef
            .refused
            .iter()
            .any(|x| x.reason == TrickRefusalReason::NonFiniteDomain)
    );
    Ok(())
}

#[test]
fn bta_trick_domain_direct_edge_cases_via_admit() -> TestRes {
    let mut interner = Interner::new();
    let sym_a = interner.intern("a");
    let bool_t = EdgeFact::typed(ZirType::Bool);
    let int_dom = |dom| EdgeFact::typed(ZirType::Int).with_domain(dom);

    let facts = vec![
        EdgeFact::typed(ZirType::Bool), // 0: Bool (cap 1 -> err)
        EdgeFact::typed(ZirType::Union(vec![
            ZirType::Bool,
            ZirType::Atom(Some(sym_a)),
        ])), // 1: Union+Bool
        EdgeFact::typed(ZirType::Union(vec![ZirType::Str])), // 2: Union non-finite
        EdgeFact::typed(ZirType::Union(vec![])), // 3: Empty union
        int_dom(DomainSummary {
            interval: Some(IntInterval::closed(Int::from(0), Int::from(5))),
            congruence: Congruence::new(Int::from(0), Int::from(7)),
            finite_set: Some(vec![Int::from(1), Int::from(2)]),
            is_bottom: false,
        }), // 4: finite_set empty
        int_dom(DomainSummary {
            interval: None,
            congruence: Congruence::new(Int::from(1), Int::from(2)),
            finite_set: Some(vec![Int::from(1), Int::from(3), Int::from(5)]),
            is_bottom: false,
        }), // 5: finite_set > cap
        int_dom(DomainSummary {
            interval: Some(IntInterval::closed(Int::from(0), Int::from(3))),
            congruence: Congruence::new(Int::from(9), Int::from(0)),
            finite_set: None,
            is_bottom: false,
        }), // 6: singleton out
        int_dom(DomainSummary {
            interval: None,
            congruence: Congruence::new(Int::from(1), Int::from(3)),
            finite_set: None,
            is_bottom: false,
        }), // 7: interval None
        int_dom(DomainSummary {
            interval: Some(IntInterval {
                lo: Some(Int::from(0)),
                hi: None,
            }),
            congruence: None,
            finite_set: None,
            is_bottom: false,
        }), // 8: half-bounded
        int_dom(DomainSummary {
            interval: Some(IntInterval::closed(Int::from(10), Int::from(2))),
            congruence: None,
            finite_set: None,
            is_bottom: false,
        }), // 9: inverted lo>hi
        int_dom(DomainSummary {
            interval: Some(IntInterval::closed(Int::from(0), Int::from(5))),
            congruence: Congruence::new(Int::from(2), Int::from(3)),
            finite_set: None,
            is_bottom: false,
        }), // 10: rem >= lo_rem
    ];
    let params: Vec<ParamSpec> = facts.into_iter().map(ParamSpec::new).collect();
    let mut b = ModuleBuilder::new();
    let (_, r, p) = b.begin_function(interner.intern("dom_edges"), &params, false, SP)?;
    for &pv in &p {
        let _ = b.emit_prim(r, PrimOp::Eq, &[pv, pv], bool_t.clone(), SP)?;
    }
    b.set_region_results(r, &[p[0]])?;
    let m = b.finish();
    let vals = vec![ValueBta::DYNAMIC; m.values.len()];

    // Run with max_card = 4 (admits Bool, Union+Bool, rem>=lo_rem) and max_card = 1 (rejects Bool & Union)
    let out4 = admit_finite_domain_tricks(
        &m,
        &vals,
        &BtaSeeds::default(),
        &interner,
        BtaConfig {
            max_finite_domain_cardinality: 4,
            ..BtaConfig::default()
        },
        0,
        0,
    );
    assert!(out4.admitted.len() >= 3);
    assert!(
        out4.refused
            .iter()
            .any(|r| r.reason == TrickRefusalReason::EmptyDomain)
    );
    assert!(
        out4.refused
            .iter()
            .any(|r| r.reason == TrickRefusalReason::NonFiniteDomain)
    );

    let out1 = admit_finite_domain_tricks(
        &m,
        &vals,
        &BtaSeeds::default(),
        &interner,
        BtaConfig {
            max_finite_domain_cardinality: 1,
            ..BtaConfig::default()
        },
        0,
        0,
    );
    assert!(out1.refused.iter().any(|r| matches!(
        r.reason,
        TrickRefusalReason::CardinalityExceeded {
            cardinality: 2,
            max_cardinality: 1
        }
    )));
    assert!(out1.refused.iter().any(|r| matches!(
        r.reason,
        TrickRefusalReason::CardinalityExceeded {
            cardinality: 3,
            max_cardinality: 1
        }
    )));
    Ok(())
}

#[test]
fn bta_staged_and_subterm_edge_coverage() -> TestRes {
    let mut interner = Interner::new();
    // 1. StagedUnit with Method, compound types (Array, Tuple, Record, Arrow, Or), hint read, and error unit
    let err_u = compile_unit_interleaved(
        FileId(20),
        "bad(x: int) -> int = missing_sym;",
        &mut interner,
        StageLimits::default(),
    )?;
    assert!(
        extract_staged_bta_seeds(&err_u, &interner)
            .impure_funcs
            .is_empty()
    );

    let ok_src = r#"
struct BoxV { v: int }
BoxV.meth(
    a: [int],
    b: (int, { k: int }),
    c: int | bool,
    d: (int) -> int,
    k: int with taint("secret"),
) -> int = this.v + k;
@cryptosafe
cs_fn(x: int) -> int = x + 1;
main() -> int = cs_fn(1);
"#;
    let mut staged =
        compile_unit_interleaved(FileId(21), ok_src, &mut interner, StageLimits::default())?;
    assert!(
        staged.elaborated.is_some(),
        "diags: {:?}",
        staged.typed.diags
    );
    let seeds = extract_staged_bta_seeds(&staged, &interner);
    assert!(!seeds.cryptosafe_funcs.is_empty());
    assert!(!seeds.secret_params.is_empty());

    // Splice elaborated ZIR onto a rich AST containing @hash import, with cryptosafe(),
    // ::cost hint span match, Diff/Apply/direct secret()/non-taint facets, and TypeAlias decl.
    let rich_src = r#"
import cfg.schema @hash("sha256:abc");
type AliasInt = int;
rich_fn(
    a: int with secret(),
    b: Box<int>,
    c: int \ bool,
    d: int with custom_facet(),
    e: int with taint(123),
) -> int = { _ = rich_fn::cost; _ = a::shape; { 1 } with cryptosafe() };
"#;
    let mut rich =
        compile_unit_interleaved(FileId(23), rich_src, &mut interner, StageLimits::default())?;
    if let Some(mut elab) = staged.elaborated.take() {
        let rich_def = rich
            .parsed
            .top_decls
            .iter()
            .filter_map(|&d| rich.resolved.decl_def(d))
            .next_back();
        let first_fid = elab.func_ids.values().next().copied();
        if let (Some(def), Some(fid)) = (rich_def, first_fid) {
            elab.func_ids.insert(def, fid);
        }
        let hint_sp = scan_shape_triggers(
            &rich.parsed.arena,
            &rich.parsed.top_decls,
            &rich.resolved,
            &interner,
        )
        .hint_reads
        .first()
        .map(|h| h.span);
        if let Some(hsp) = hint_sp
            && let Some(first_sp) = elab.module.node_spans.first_mut()
        {
            *first_sp = hsp;
        }
        rich.elaborated = Some(elab);
    }
    let rich_seeds = extract_staged_bta_seeds(&rich, &interner);
    assert!(rich_seeds.pinned_ports.contains(&interner.intern("schema")));
    assert!(!rich_seeds.cryptosafe_funcs.is_empty());
    assert!(!rich_seeds.secret_params.is_empty());
    assert!(!rich_seeds.hint_nodes.is_empty());
    assert!(
        !rich_seeds.spec_masks.is_empty(),
        "P0-4D: T::shape trigger must populate spec_masks even without prior unit.spec.masks"
    );

    // Unknown facet hits None branches in ShapeReadKind & HintFacetKind scanners
    let u_p = zed_syntax::parse_module(
        FileId(22),
        "f(x: int) -> int = { local _u = x::other_facet; x };",
        &mut interner,
    );
    let prel = standard_prelude_with_collections(&mut interner);
    let u_r = zed_resolve::resolve_unit(&u_p.arena, &u_p.top_decls, &interner, &prel);
    assert!(
        scan_shape_triggers(&u_p.arena, &u_p.top_decls, &u_r, &interner)
            .triggers
            .is_empty()
    );

    // 2. Subterm WorkLimitExceeded on readonly, req loop, SCC loop, and manual TypeNode::Mu fallback
    let mut arena = TypeArena::new();
    let a1 = arena.intern(TypeNode::Array {
        elem: arena.int_ty,
        len: None,
    });
    let a2 = arena.intern(TypeNode::Array {
        elem: a1,
        len: None,
    });
    let raw_mu = arena.intern(TypeNode::Mu {
        name: None,
        body: arena.int_ty,
    });
    assert!(
        collect_regular_subterms_iterative(&mut arena, raw_mu, 100)?
            .0
            .contains(&arena.int_ty)
    );
    assert!(matches!(
        collect_regular_subterms_readonly(&arena, a2, 1),
        Err(BtaError::Stage(StageError::WorkLimitExceeded { limit: 1 }))
    ));
    let req = SubtermCheckRequest {
        func_name: "f",
        root_ty: a2,
        recursive_calls: &[(a1, SP), (arena.int_ty, SP)],
    };
    for lim in [1u64, 3u64] {
        assert!(matches!(
            check_finite_subterm_instantiations(
                &mut arena,
                &interner,
                &req,
                StageLimits {
                    work_limit: lim,
                    ..StageLimits::default()
                },
            ),
            Err(BtaError::Stage(StageError::WorkLimitExceeded { .. }))
        ));
    }
    let (d0, d1, d_ext) = (DefId(1), DefId(2), DefId(99));
    let rep = check_introspective_scc_subterms(
        &mut arena,
        &interner,
        d0,
        "f",
        a2,
        &[(d0, d1, a1, SP), (d1, d0, a2, SP), (d0, d_ext, a1, SP)],
        StageLimits::default(),
    )?;
    assert_eq!(rep.checked_calls, 3);
    for lim in [1u64, 3u64] {
        assert!(matches!(
            check_introspective_scc_subterms(
                &mut arena,
                &interner,
                d0,
                "f",
                a2,
                &[(d0, d1, a1, SP), (d1, d0, a2, SP)],
                StageLimits {
                    work_limit: lim,
                    ..StageLimits::default()
                },
            ),
            Err(BtaError::Stage(StageError::WorkLimitExceeded { .. }))
        ));
    }
    assert!(
        SubtermViolation::from_error(&BtaError::Stage(StageError::WorkLimitExceeded { limit: 1 }))
            .is_none()
    );
    Ok(())
}

#[test]
fn bta_r2_p0_1_impure_subregion_gamma_theta_else_dynamic_and_impure() -> TestRes {
    let mut interner = Interner::new();
    let int_t = int_f();
    let bool_t = EdgeFact::typed(ZirType::Bool);
    let one_int = std::slice::from_ref(&int_t);
    let err_atom = interner.intern("e");

    let mut b = ModuleBuilder::new();
    let (_, r, _) = b.begin_function(interner.intern("impure_subs"), &[], false, SP)?;
    let (_, c_true) = b.emit_const(r, ConstVal::Bool(true), bool_t.clone(), SP)?;
    let (_, c0) = b.emit_const(r, ConstVal::Int(Int::from(0)), int_t.clone(), SP)?;
    let (_, c1) = b.emit_const(r, ConstVal::Int(Int::from(1)), int_t.clone(), SP)?;
    let (_, c2) = b.emit_const(r, ConstVal::Int(Int::from(2)), int_t.clone(), SP)?;

    // Impure Gamma returning static Const(0)
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _trmc) = b.emit_prim(gb0, PrimOp::BoxAllocZeroed, &[c1, c1], int_t.clone(), SP)?;
    let (_, gv0) = b.emit_const(gb0, ConstVal::Int(Int::from(0)), int_t.clone(), SP)?;
    b.set_region_results(gb0, &[gv0])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, gv1) = b.emit_const(gb1, ConstVal::Int(Int::from(0)), int_t.clone(), SP)?;
    b.set_region_results(gb1, &[gv1])?;
    let (g_nid, g_out) = b.emit_gamma(r, c_true, &[], &[gb0, gb1], one_int, SP)?;

    // Impure Theta with static trip count returning static counter i
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_t.clone())])?;
    let (_, _t_imp) = b.emit_prim(tb, PrimOp::BoxAllocZeroed, &[c1, c1], int_t.clone(), SP)?;
    let (_, i_next) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], int_t.clone(), SP)?;
    let (_, cond) = b.emit_prim(tb, PrimOp::Lt, &[i_next, c2], bool_t, SP)?;
    b.set_region_results(tb, &[cond, i_next])?;
    let (th_nid, th_out) = b.emit_theta(r, tb, &[c0], one_int, SP)?;

    // Impure ElseHandle handler returning static Const(0)
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, eb_v) = b.emit_const(eb, ConstVal::Int(Int::from(0)), int_t.clone(), SP)?;
    b.set_region_results(eb, &[eb_v])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(
            err_atom,
        ))))],
    )?;
    let (_, _e_imp) = b.emit_prim(eh, PrimOp::BoxAllocZeroed, &[c1, c1], int_t.clone(), SP)?;
    let (_, eh_v) = b.emit_const(eh, ConstVal::Int(Int::from(0)), int_t.clone(), SP)?;
    b.set_region_results(eh, &[eh_v])?;
    let (eh_nid, eh_out) = b.emit_else_handle(
        r,
        eb,
        &[ElseArm {
            atom: err_atom,
            handler: eh,
        }],
        None,
        &[],
        one_int,
        SP,
    )?;
    b.set_region_results(r, &[g_out[0]])?;

    let sum = analyze_bta(
        &b.finish(),
        &BtaSeeds::default(),
        &interner,
        BtaConfig::default(),
    )?;
    for (nid, vid) in [(g_nid, g_out[0]), (th_nid, th_out[0]), (eh_nid, eh_out[0])] {
        assert!(!sum.is_static(vid));
        assert!(
            sum.node_bta(nid)
                .is_some_and(|n| !n.is_pure && n.bt == BindingTime::Dynamic)
        );
    }
    Ok(())
}

#[test]
fn bta_r2_p0_2_and_p0_3_settled_barrier_and_zero_capture_lambdas() -> TestRes {
    let mut interner = Interner::new();
    let int_t = int_f();
    let one_int = std::slice::from_ref(&int_t);
    let fn0_t = EdgeFact::typed(ZirType::Function {
        params: vec![],
        results: vec![ZirType::Int],
    });

    let mut b = ModuleBuilder::new();
    let (_, r, p) = b.begin_function(
        interner.intern("r2_p23"),
        &[ParamSpec::new(int_t.clone())],
        false,
        SP,
    )?;
    let (_, c1) = b.emit_const(r, ConstVal::Int(Int::from(1)), int_t.clone(), SP)?;
    let (_, s0) = b.emit_prim(r, PrimOp::Add, &[p[0], c1], int_t.clone(), SP)?;
    let (_, s2) = b.emit_prim(r, PrimOp::Add, &[p[0], c1], int_t.clone(), SP)?;
    let (_, s_sec) = b.emit_prim(r, PrimOp::Add, &[p[0], c1], int_t.clone(), SP)?;
    let (_, s_unt) = b.emit_prim(r, PrimOp::Add, &[p[0], c1], int_t.clone(), SP)?;

    // Zero-capture lambdas producing secret, untrusted, stage-lifted values inside body
    let (lr_sec, _) = b.create_region(RegionKind::Lambda, &[])?;
    let (_, v_sec) = b.emit_const(lr_sec, ConstVal::Int(Int::from(7)), int_t.clone(), SP)?;
    b.set_region_results(lr_sec, &[v_sec])?;
    let (_, lam_sec) = b.emit_lambda(r, lr_sec, 0, 1, &[], fn0_t.clone(), SP)?;
    let (_, call_sec) = b.emit_apply(r, ApplyTarget::Indirect, &[lam_sec], one_int, SP)?;

    let (lr_unt, _) = b.create_region(RegionKind::Lambda, &[])?;
    let (_, v_unt) = b.emit_const(lr_unt, ConstVal::Int(Int::from(8)), int_t.clone(), SP)?;
    b.set_region_results(lr_unt, &[v_unt])?;
    let (_, lam_unt) = b.emit_lambda(r, lr_unt, 0, 1, &[], fn0_t.clone(), SP)?;
    let (_, call_unt) = b.emit_apply(r, ApplyTarget::Indirect, &[lam_unt], one_int, SP)?;

    let (lr_st3, _) = b.create_region(RegionKind::Lambda, &[])?;
    let (n_st3, v_st3) = b.emit_const(lr_st3, ConstVal::Int(Int::from(9)), int_t.clone(), SP)?;
    b.set_region_results(lr_st3, &[v_st3])?;
    let (_, lam_st3) = b.emit_lambda(r, lr_st3, 0, 1, &[], fn0_t.clone(), SP)?;
    let (_, call_st3) = b.emit_apply(r, ApplyTarget::Indirect, &[lam_st3], one_int, SP)?;
    b.set_region_results(r, &[s0])?;
    let m = b.finish();

    let mut seeds = BtaSeeds::default();
    seeds.settled_values.insert(s0, StageLevel::COMPILE_TIME);
    seeds.settled_values.insert(s2, StageLevel(2));
    seeds.settled_values.insert(s_sec, StageLevel::COMPILE_TIME);
    seeds.settled_values.insert(s_unt, StageLevel::COMPILE_TIME);
    seeds.secret_values.insert(s_sec);
    seeds.untrusted_values.insert(s_unt);
    seeds.secret_values.insert(v_sec);
    seeds.untrusted_values.insert(v_unt);
    seeds.stage_lifts.insert(n_st3, StageLevel(3));

    let sum = analyze_bta(&m, &seeds, &interner, BtaConfig::default())?;
    assert!(sum.is_static(s0));
    assert!(!sum.is_static(s2) && sum.is_static_at(s2, StageLevel(2)));
    assert!(
        sum.value_bta(s_sec)
            .is_some_and(|v| v.bt == BindingTime::Dynamic && v.is_secret)
    );
    assert!(
        sum.value_bta(s_unt)
            .is_some_and(|v| v.bt == BindingTime::Dynamic && v.is_untrusted)
    );
    assert!(
        sum.value_bta(call_sec[0])
            .is_some_and(|v| v.bt == BindingTime::Dynamic && v.is_secret)
    );
    assert!(
        sum.value_bta(call_unt[0])
            .is_some_and(|v| v.bt == BindingTime::Dynamic && v.is_untrusted)
    );
    assert!(
        !sum.is_static_at(call_st3[0], StageLevel(2))
            && sum.is_static_at(call_st3[0], StageLevel(3))
    );

    // Zero-capture hint lambda flowing into Dynamic add -> HintEscapesToDynamic
    let mut bh = ModuleBuilder::new();
    let (_, rh, ph) = bh.begin_function(
        interner.intern("lam_hint_esc"),
        &[ParamSpec::new(int_t.clone())],
        false,
        SP,
    )?;
    let (lr_h, _) = bh.create_region(RegionKind::Lambda, &[])?;
    let (nh, vh) = bh.emit_const(lr_h, ConstVal::Int(Int::from(42)), int_t.clone(), SP)?;
    bh.set_region_results(lr_h, &[vh])?;
    let (_, lam_h) = bh.emit_lambda(rh, lr_h, 0, 1, &[], fn0_t, SP)?;
    let (_, ch) = bh.emit_apply(rh, ApplyTarget::Indirect, &[lam_h], one_int, SP)?;
    let (_, leaked) = bh.emit_prim(rh, PrimOp::Add, &[ph[0], ch[0]], int_t, SP)?;
    bh.set_region_results(rh, &[leaked])?;
    let mut sh = BtaSeeds::default();
    sh.hint_nodes.insert(nh);
    assert!(matches!(
        analyze_bta(&bh.finish(), &sh, &interner, BtaConfig::default()),
        Err(BtaError::HintEscapesToDynamic { .. })
    ));
    Ok(())
}

#[test]
fn bta_r2_p0_4_and_p1_cryptosafe_multislot_nested_cost_digest_and_atoms() -> TestRes {
    let mut interner = Interner::new();
    let int_t = int_f();
    let bool_t = EdgeFact::typed(ZirType::Bool);
    let one_int = std::slice::from_ref(&int_t);
    let b03 = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(3)),
    ));

    let mut b = ModuleBuilder::new();
    // f_cs: @cryptosafe function with dynamic bool gamma inside
    let (f_cs, r_cs, p_cs) = b.begin_function(
        interner.intern("cs"),
        &[ParamSpec::new(bool_t.clone())],
        false,
        SP,
    )?;
    let (cb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cv0) = b.emit_const(cb0, ConstVal::Int(Int::from(0)), int_t.clone(), SP)?;
    b.set_region_results(cb0, &[cv0])?;
    let (cb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cv1) = b.emit_const(cb1, ConstVal::Int(Int::from(1)), int_t.clone(), SP)?;
    b.set_region_results(cb1, &[cv1])?;
    let (_, cg_o) = b.emit_gamma(r_cs, p_cs[0], &[], &[cb0, cb1], one_int, SP)?;
    b.set_region_results(r_cs, &cg_o)?;

    // f_two: multi-slot callee (slot 0 static, slot 1 dynamic bool)
    let (f_two, r_two, p_two) = b.begin_function(
        interner.intern("two"),
        &[
            ParamSpec::new(int_t.clone()),
            ParamSpec::new(bool_t.clone()),
        ],
        false,
        SP,
    )?;
    b.set_region_results(r_two, &[p_two[0]])?;

    // main: calls f_cs, calls f_two(const, dyn_bool), Eq(const, dyn_b03), plus nested-40-node Theta inside Gamma!
    let (f_main, r_m, p_m) = b.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(bool_t.clone()), ParamSpec::new(b03)],
        true,
        SP,
    )?;
    let (_, c0) = b.emit_const(r_m, ConstVal::Int(Int::from(0)), int_t.clone(), SP)?;
    let (_, cs_call) = b.emit_apply(r_m, ApplyTarget::Direct(f_cs), &[p_m[0]], one_int, SP)?;
    let (two_nid, _) = b.emit_apply(r_m, ApplyTarget::Direct(f_two), &[c0, p_m[0]], one_int, SP)?;
    let (eq_nid, _) = b.emit_prim(r_m, PrimOp::Eq, &[c0, p_m[1]], bool_t.clone(), SP)?;

    // Gamma whose branch wraps a 40-node Theta -> cumulative cost must exceed 80!
    let (ng0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (ntb, ntp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_t.clone())])?;
    let mut cur = ntp[0];
    for _ in 0..40 {
        cur = b
            .emit_prim(ntb, PrimOp::Add, &[cur, c0], int_t.clone(), SP)?
            .1;
    }
    let (_, ncond) = b.emit_const(ntb, ConstVal::Bool(false), bool_t, SP)?;
    b.set_region_results(ntb, &[ncond, cur])?;
    let (_, nth_o) = b.emit_theta(ng0, ntb, &[c0], one_int, SP)?;
    b.set_region_results(ng0, &nth_o)?;
    let (ng1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ng1_v) = b.emit_const(ng1, ConstVal::Int(Int::from(1)), int_t.clone(), SP)?;
    b.set_region_results(ng1, &[ng1_v])?;
    let (nested_g, _) = b.emit_gamma(r_m, p_m[0], &[], &[ng0, ng1], one_int, SP)?;
    b.set_region_results(r_m, &[cs_call[0]])?;
    let m = b.finish();

    let mut seeds = BtaSeeds::default();
    seeds.cryptosafe_funcs.insert(f_cs);
    seeds
        .spec_masks
        .insert(f_cs, SpecMask::from_indices(1, vec![0]));
    seeds
        .spec_masks
        .insert(f_two, SpecMask::from_indices(2, vec![0, 1]));
    let sum = analyze_bta(&m, &seeds, &interner, BtaConfig::default())?;
    assert!(
        sum.value_bta(cs_call[0])
            .is_some_and(|v| v.is_secret && v.bt == BindingTime::Dynamic)
    );
    assert!(
        sum.refused_tricks
            .iter()
            .filter(|r| r.reason == TrickRefusalReason::CryptosafeSecret)
            .count()
            >= 2
    );
    assert!(matches!(
        sum.trick_for_consumer(two_nid).ok_or("slot1")?.consumer,
        TrickConsumerKind::ApplyStaticParam { param_index: 1, .. }
    ));
    assert_eq!(
        sum.trick_for_consumer(eq_nid)
            .ok_or("rhs")?
            .domain_values
            .len(),
        4
    );
    assert!(
        sum.trick_for_consumer(nested_g)
            .ok_or("nested")?
            .estimated_work
            >= 80
    );

    // P1: Digest distinguishes moving ShapeTrigger between structurally distinct functions & adding hint_reads
    let mut s_a = seeds.clone();
    s_a.func_defs.insert(f_two, DefId(100));
    s_a.func_defs.insert(f_main, DefId(200));
    s_a.shape_triggers.push_trigger(ShapeTrigger {
        func_def: DefId(100),
        expr_id: ExprId(0),
        target_sym: None,
        param_slot: Some(0),
        kind: ShapeReadKind::Shape,
        span: SP,
    });
    let mut s_b = seeds;
    s_b.func_defs.insert(f_two, DefId(100));
    s_b.func_defs.insert(f_main, DefId(200));
    s_b.shape_triggers.push_trigger(ShapeTrigger {
        func_def: DefId(200),
        expr_id: ExprId(0),
        target_sym: None,
        param_slot: Some(0),
        kind: ShapeReadKind::Shape,
        span: SP,
    });
    let da = analyze_bta(&m, &s_a, &interner, BtaConfig::default())?.digest();
    let db = analyze_bta(&m, &s_b, &interner, BtaConfig::default())?.digest();
    assert_ne!(
        da, db,
        "moving T::shape between functions must change BtaSummary digest"
    );
    s_b.shape_triggers.hint_reads.push(HintFacetRead {
        func_def: DefId(200),
        expr_id: ExprId(1),
        kind: HintFacetKind::Depth,
        span: SP,
    });
    let dc = analyze_bta(&m, &s_b, &interner, BtaConfig::default())?.digest();
    assert_ne!(db, dc, "adding hint_read must change BtaSummary digest");

    // P1: Two distinct unresolved SymIds in Union must NOT collapse
    let mut bu = ModuleBuilder::new();
    let u_fact = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Atom(Some(zed_intern::SymId(9990))),
        ZirType::Atom(Some(zed_intern::SymId(9991))),
    ]));
    let (_, ru, pu) = bu.begin_function(
        interner.intern("unres"),
        &[ParamSpec::new(u_fact)],
        false,
        SP,
    )?;
    let _ = bu.emit_prim(
        ru,
        PrimOp::Eq,
        &[pu[0], pu[0]],
        EdgeFact::typed(ZirType::Bool),
        SP,
    )?;
    bu.set_region_results(ru, &[pu[0]])?;
    let mu = bu.finish();
    let u_tr = admit_finite_domain_tricks(
        &mu,
        &vec![ValueBta::DYNAMIC; mu.values.len()],
        &BtaSeeds::default(),
        &interner,
        BtaConfig::default(),
        0,
        0,
    );
    assert_eq!(u_tr.admitted.first().ok_or("unres")?.domain_values.len(), 2);
    Ok(())
}
