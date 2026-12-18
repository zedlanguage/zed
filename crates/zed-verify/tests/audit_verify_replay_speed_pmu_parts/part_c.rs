use super::*;

#[test]
fn coverage_closure_termination_edges() -> Res {
    let sp = Span::synthetic();
    let fb = EdgeFact::typed(ZirType::Bool);
    let o3 = [i_f()];

    // A. LoadParam with i64-bounded param (termination_zir_walk) + Theta Eq (termination_zir_theta)
    let mut int_a = Interner::new();
    let mut b_a = ModuleBuilder::new();
    let mut p_f = i_f();
    p_f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::zero(),
        Int::from(50),
    )));
    let (fid_a, root_a, _ps_a) = b_a.begin_function(
        int_a.intern("lp_th"),
        &[ParamSpec::new(p_f.clone())],
        true,
        sp,
    )?;
    b_a.set_entry(fid_a);
    let (_, lp0) = b_a.emit_node(root_a, NodeKind::LoadParam { index: 0 }, &[], &[p_f], sp)?;
    let (treg, tps) = b_a.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (_, c0) = b_a.emit_const(treg, ConstVal::Int(Int::zero()), i_f(), sp)?;
    let (_, eq0) = b_a.emit_prim(treg, PrimOp::Eq, &[tps[0], c0], fb.clone(), sp)?;
    let (_, ne0) = b_a.emit_prim(treg, PrimOp::Not, &[eq0], fb.clone(), sp)?;
    let (_, cfalse) = b_a.emit_const(treg, ConstVal::Bool(false), fb.clone(), sp)?;
    let (_, cont) = b_a.emit_prim(treg, PrimOp::And, &[ne0, cfalse], fb.clone(), sp)?;
    b_a.set_region_results(treg, &[cont, tps[0]])?;
    let (_, tout) = b_a.emit_theta(root_a, treg, &[lp0[0]], &o3, sp)?;
    b_a.set_region_results(root_a, &[tout[0]])?;
    let mod_a = b_a.finish();
    let scc_a = TerminationSccCert {
        scc_id: 31,
        members: vec![mk_member("lp_th".to_owned(), 1)],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    };
    let _ = verify_termination_cert_against_zir(&TerminationCert::new(scc_a), &mod_a, &int_a);

    // B. Upper-bound full_entails (t.coeff == 1 with neq, without neq, and coeff == 2 fallback)
    //    plus check_slot_premises non-var0 term & ExplicitMeasure param-bound non-explicit path
    let mut int_b = Interner::new();
    let mut ub_f = i_f();
    ub_f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::zero(),
        Int::from(30),
    )));
    let mut b_b = ModuleBuilder::new();
    let (fid_b, root_b, ps_b) =
        b_b.begin_function(int_b.intern("ub_full"), &[ParamSpec::new(ub_f)], true, sp)?;
    b_b.set_entry(fid_b);
    let (_, c30) = b_b.emit_const(root_b, ConstVal::Int(Int::from(30)), i_f(), sp)?;
    let (_, ne30) = b_b.emit_prim(root_b, PrimOp::Ne, &[ps_b[0], c30], fb.clone(), sp)?;
    let (b_eq, _) = b_b.create_region(RegionKind::GammaBranch, &[])?;
    let (b_ne, _) = b_b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z0) = b_b.emit_const(b_eq, ConstVal::Int(Int::zero()), i_f(), sp)?;
    b_b.set_region_results(b_eq, &[z0])?;
    let (_, c1) = b_b.emit_const(b_ne, ConstVal::Int(Int::one()), i_f(), sp)?;
    let (_, ge1) = b_b.emit_prim(b_ne, PrimOp::Ge, &[ps_b[0], c1], fb.clone(), sp)?;
    let (b_lt1, _) = b_b.create_region(RegionKind::GammaBranch, &[])?;
    let (b_ge1, _) = b_b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z1) = b_b.emit_const(b_lt1, ConstVal::Int(Int::zero()), i_f(), sp)?;
    b_b.set_region_results(b_lt1, &[z1])?;
    let (_, c1b) = b_b.emit_const(b_ge1, ConstVal::Int(Int::one()), i_f(), sp)?;
    let (_, xm1) = b_b.emit_prim(b_ge1, PrimOp::Sub, &[ps_b[0], c1b], i_f(), sp)?;
    let (_, rec_b) = b_b.emit_apply(b_ge1, ApplyTarget::Direct(fid_b), &[xm1], &o3, sp)?;
    b_b.set_region_results(b_ge1, &[rec_b[0]])?;
    let (_, g_ge1) = b_b.emit_gamma(b_ne, ge1, &[], &[b_lt1, b_ge1], &o3, sp)?;
    b_b.set_region_results(b_ne, &[g_ge1[0]])?;
    let (_, g_b) = b_b.emit_gamma(root_b, ne30, &[], &[b_eq, b_ne], &o3, sp)?;
    b_b.set_region_results(root_b, &[g_b[0]])?;
    let mod_b = b_b.finish();

    let mk_floor_with_extra = |extra_prem: LinearIneq| -> LinearObligationWitness {
        let p0 = LinearIneq::from_pairs(&[(0, -1)], -1);
        LinearObligationWitness {
            problem: LinearProblem {
                domains: vec![VarDomain::Int],
                premises: vec![p0, extra_prem],
                goal: Some(LinearIneq::from_pairs(&[(0, -1)], 0)),
            },
            cert: FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::Premise(1),
                    FarkasStep::NegatedGoal,
                    FarkasStep::add_scaled(Int::one(), 0, Int::one(), 2),
                ],
            },
        }
    };
    let mk_dec = || -> LinearObligationWitness {
        match build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one()) {
            NumericEdgeWitness::LinearDecrease { decrease, .. } => decrease,
            _ => unreachable!(),
        }
    };
    // Case 1: extra_prem = (1*x <= 29) -> hits full_entails coeff == 1 with neq_contains == true!
    for (extra, expect_ok) in [
        (LinearIneq::from_pairs(&[(0, 1)], 29), true),
        (LinearIneq::from_pairs(&[(0, 2)], 60), false),
        (LinearIneq::from_pairs(&[(1, 1)], 30), false),
    ] {
        let w = NumericEdgeWitness::LinearDecrease {
            lower_bound: Int::zero(),
            floor: mk_floor_with_extra(extra),
            decrease: mk_dec(),
        };
        let (e, s) = mk_num_slot(0, TermSizeRel::Strict, w);
        let scc = TerminationSccCert {
            scc_id: 32,
            members: vec![mk_member("ub_full".to_owned(), 1)],
            call_edges: vec![TermCallEdge {
                caller: 0,
                callee: 0,
                edges: vec![e],
                is_tail_call: true,
                numeric_witnesses: vec![s],
            }],
            proof: TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::zero(),
            },
            claim_preallocated: true,
            claimed_static_bytes: Some(32),
        };
        let res = verify_termination_cert_against_zir(&TerminationCert::new(scc), &mod_b, &int_b);
        assert_eq!(res.is_ok(), expect_ok, "res={res:?}");
    }

    // Case 2: ExplicitMeasure on mod_b with param-bound floor (used_non_explicit = true)
    // and out-of-range call_edge_idx = 99
    let mw_ok = MeasureCallWitness {
        call_edge_idx: 0,
        floor: LinearObligationWitness {
            problem: LinearProblem {
                domains: vec![VarDomain::Int],
                premises: vec![
                    LinearIneq::from_pairs(&[(0, -1)], -1),
                    LinearIneq::from_pairs(&[(0, 1)], 29),
                ],
                goal: Some(LinearIneq::from_pairs(&[(0, -1)], 0)),
            },
            cert: FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::Premise(1),
                    FarkasStep::NegatedGoal,
                    FarkasStep::add_scaled(Int::one(), 0, Int::one(), 2),
                ],
            },
        },
        decrease: mk_dec(),
    };
    let scc_m = TerminationSccCert {
        scc_id: 33,
        members: vec![mk_member("ub_full".to_owned(), 1)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: Vec::new(),
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        }],
        proof: TerminationProofWitness::ExplicitMeasure {
            member_measures: vec![zed_verify::termination::AffineMeasure {
                terms: vec![(0, Int::one())],
                constant: Int::zero(),
            }],
            call_witnesses: vec![mw_ok.clone()],
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    };
    let _ = verify_termination_cert_against_zir(&TerminationCert::new(scc_m), &mod_b, &int_b);

    // Case 3: Upper-bound full_entails without neq (x <= 30 via hi0.clone())
    let mut int_c = Interner::new();
    let mut ub_c = i_f();
    ub_c.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::zero(),
        Int::from(30),
    )));
    let mut b_c = ModuleBuilder::new();
    let (fid_c, root_c, ps_c) =
        b_c.begin_function(int_c.intern("ub_plain"), &[ParamSpec::new(ub_c)], true, sp)?;
    b_c.set_entry(fid_c);
    let (_, c1c) = b_c.emit_const(root_c, ConstVal::Int(Int::one()), i_f(), sp)?;
    let (_, ge1c) = b_c.emit_prim(root_c, PrimOp::Ge, &[ps_c[0], c1c], fb.clone(), sp)?;
    let (bc0, _) = b_c.create_region(RegionKind::GammaBranch, &[])?;
    let (bc1, _) = b_c.create_region(RegionKind::GammaBranch, &[])?;
    let (_, zc) = b_c.emit_const(bc0, ConstVal::Int(Int::zero()), i_f(), sp)?;
    b_c.set_region_results(bc0, &[zc])?;
    let (_, c1c2) = b_c.emit_const(bc1, ConstVal::Int(Int::one()), i_f(), sp)?;
    let (_, xm1c) = b_c.emit_prim(bc1, PrimOp::Sub, &[ps_c[0], c1c2], i_f(), sp)?;
    let (_, rec_c) = b_c.emit_apply(bc1, ApplyTarget::Direct(fid_c), &[xm1c], &o3, sp)?;
    b_c.set_region_results(bc1, &[rec_c[0]])?;
    let (_, gc) = b_c.emit_gamma(root_c, ge1c, &[], &[bc0, bc1], &o3, sp)?;
    b_c.set_region_results(root_c, &[gc[0]])?;
    let mod_c = b_c.finish();
    let w_c = NumericEdgeWitness::LinearDecrease {
        lower_bound: Int::zero(),
        floor: mk_floor_with_extra(LinearIneq::from_pairs(&[(0, 1)], 30)),
        decrease: mk_dec(),
    };
    let (ec, sc) = mk_num_slot(0, TermSizeRel::Strict, w_c);
    let scc_c = TerminationSccCert {
        scc_id: 34,
        members: vec![mk_member("ub_plain".to_owned(), 1)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![ec],
            is_tail_call: true,
            numeric_witnesses: vec![sc],
        }],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::zero(),
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    };
    let _ = verify_termination_cert_against_zir(&TerminationCert::new(scc_c), &mod_c, &int_c);

    // Case 4: rung2_poly bilinear & poly_add/poly_sub limit branches via discharge_obligation
    let mut si_p = StringInterner::new();
    let (px, py, pz, pw) = (
        si_p.intern("px"),
        si_p.intern("py"),
        si_p.intern("pz"),
        si_p.intern("pw"),
    );
    let b_p = vec![
        ObligationBinder::new(px, BinderDomain::Int),
        ObligationBinder::new(py, BinderDomain::Int),
        ObligationBinder::new(pz, BinderDomain::Int),
        ObligationBinder::new(pw, BinderDomain::Int),
    ];
    let mut req_b1 = DischargeRequest::soundness(
        "bilin_lim",
        b_p.clone(),
        PE::binary(
            BinOp::Ge,
            PE::binary(
                BinOp::Add,
                PE::binary(
                    BinOp::Mul,
                    PE::var(px),
                    PE::binary(BinOp::Mul, PE::var(py), PE::var(pz)),
                ),
                PE::var(pw),
            ),
            PE::int_lit(0),
        ),
    );
    req_b1.premises = vec![
        PE::binary(BinOp::Ge, PE::var(px), PE::int_lit(0)),
        PE::binary(BinOp::Ge, PE::var(py), PE::int_lit(0)),
    ];
    for lim in [5u64, 10, 15, 16] {
        let cfg = DischargeConfig {
            expansion_work_bound: lim,
            ..Default::default()
        };
        let _ = discharge_obligation(&req_b1, &cfg);
    }
    // poly_mul None (line 288) & poly_add/poly_sub > limit (lines 136, 155)
    let mut req_b2 = req_b1.clone();
    req_b2.premises = vec![PE::binary(
        BinOp::Ge,
        PE::binary(
            BinOp::Add,
            PE::binary(BinOp::Add, PE::var(px), PE::var(py)),
            PE::var(pz),
        ),
        PE::int_lit(0),
    )];
    let cfg5 = DischargeConfig {
        expansion_work_bound: 5,
        ..Default::default()
    };
    let _ = discharge_obligation(&req_b2, &cfg5);
    let mut req_add = DischargeRequest::soundness(
        "poly_lim",
        b_p,
        PE::binary(
            BinOp::Ge,
            PE::binary(BinOp::Mul, PE::var(px), PE::var(py)),
            PE::int_lit(0),
        ),
    );
    req_add.premises = vec![
        PE::binary(
            BinOp::Ge,
            PE::binary(BinOp::Add, PE::var(px), PE::var(py)),
            PE::int_lit(0),
        ),
        PE::binary(
            BinOp::Ge,
            PE::binary(BinOp::Add, PE::var(pz), PE::var(pw)),
            PE::int_lit(0),
        ),
    ];
    let cfg1 = DischargeConfig {
        expansion_work_bound: 3,
        ..Default::default()
    };
    let _ = discharge_obligation(&req_add, &cfg1);

    // Case 5: first_two_var_delta returns None (two 1-var premises proving -x+y <= -1)
    // + opaque call arg (site.args[0] == None) hitting termination_zir_edges lines 232,267,269,333,352
    let mut int_d = Interner::new();
    let mut b_d = ModuleBuilder::new();
    let (fid_d, root_d, ps_d) = b_d.begin_function(
        int_d.intern("op_arg"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b_d.set_entry(fid_d);
    let (_, c1d) = b_d.emit_const(root_d, ConstVal::Int(Int::one()), i_f(), sp)?;
    let (_, ge1d) = b_d.emit_prim(root_d, PrimOp::Ge, &[ps_d[0], c1d], fb.clone(), sp)?;
    let (bd0, _) = b_d.create_region(RegionKind::GammaBranch, &[])?;
    let (bd1, _) = b_d.create_region(RegionKind::GammaBranch, &[])?;
    let (_, zd) = b_d.emit_const(bd0, ConstVal::Int(Int::zero()), i_f(), sp)?;
    b_d.set_region_results(bd0, &[zd])?;
    let (_, mul_op) = b_d.emit_prim(bd1, PrimOp::Mul, &[ps_d[0], ps_d[0]], i_f(), sp)?;
    let (_, rec_d) = b_d.emit_apply(bd1, ApplyTarget::Direct(fid_d), &[mul_op], &o3, sp)?;
    b_d.set_region_results(bd1, &[rec_d[0]])?;
    let (_, gd) = b_d.emit_gamma(root_d, ge1d, &[], &[bd0, bd1], &o3, sp)?;
    b_d.set_region_results(root_d, &[gd[0]])?;
    let mod_d = b_d.finish();

    let dec_1var = LinearObligationWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int, VarDomain::Int],
            premises: vec![
                LinearIneq::from_pairs(&[(0, -1)], -1),
                LinearIneq::from_pairs(&[(1, 1)], 0),
            ],
            goal: Some(LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1)),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::Premise(1),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
                FarkasStep::add_scaled(Int::one(), 3, Int::one(), 2),
            ],
        },
    };
    let w_d = NumericEdgeWitness::LinearDecrease {
        lower_bound: Int::zero(),
        floor: LinearObligationWitness {
            problem: LinearProblem {
                domains: vec![VarDomain::Int],
                premises: vec![LinearIneq::from_pairs(&[(0, -1)], -1)],
                goal: Some(LinearIneq::from_pairs(&[(0, -1)], 0)),
            },
            cert: FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::NegatedGoal,
                    FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
                ],
            },
        },
        decrease: dec_1var.clone(),
    };
    let (ed, sd) = mk_num_slot(0, TermSizeRel::Strict, w_d);
    let scc_d = TerminationSccCert {
        scc_id: 35,
        members: vec![mk_member("op_arg".to_owned(), 1)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![ed],
            is_tail_call: true,
            numeric_witnesses: vec![sd],
        }],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::zero(),
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    };
    assert!(
        verify_termination_cert_against_zir(&TerminationCert::new(scc_d), &mod_d, &int_d).is_err()
    );

    let scc_dm = TerminationSccCert {
        scc_id: 36,
        members: vec![mk_member("op_arg".to_owned(), 1)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: Vec::new(),
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        }],
        proof: TerminationProofWitness::ExplicitMeasure {
            member_measures: vec![zed_verify::termination::AffineMeasure {
                terms: vec![(0, Int::one())],
                constant: Int::zero(),
            }],
            call_witnesses: vec![MeasureCallWitness {
                call_edge_idx: 0,
                floor: LinearObligationWitness {
                    problem: LinearProblem {
                        domains: vec![VarDomain::Int],
                        premises: vec![LinearIneq::from_pairs(&[(0, -1)], -1)],
                        goal: Some(LinearIneq::from_pairs(&[(0, -1)], 0)),
                    },
                    cert: FarkasCert {
                        steps: vec![
                            FarkasStep::Premise(0),
                            FarkasStep::NegatedGoal,
                            FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
                        ],
                    },
                },
                decrease: dec_1var,
            }],
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    };
    assert!(
        verify_termination_cert_against_zir(&TerminationCert::new(scc_dm), &mod_d, &int_d).is_err()
    );
    Ok(())
}
