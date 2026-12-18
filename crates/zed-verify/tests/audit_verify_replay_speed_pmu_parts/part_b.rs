use super::*;

#[test]
fn coverage_edge_cases_alias_cycle_let_and_neq() -> Res {
    let mut si = StringInterner::new();
    let (a, b, c, d) = (
        si.intern("a"),
        si.intern("b"),
        si.intern("c"),
        si.intern("d"),
    );
    let binders = vec![
        ObligationBinder::new(a, BinderDomain::Int),
        ObligationBinder::new(b, BinderDomain::Int),
        ObligationBinder::new(c, BinderDomain::Int),
        ObligationBinder::new(d, BinderDomain::Int),
    ];
    // Chained variable aliases a == b, b == c, self-loop c == c, and duplicate a == d
    let mut req = DischargeRequest::soundness(
        "alias_chain",
        binders.clone(),
        PE::eq(PE::var(a), PE::var(c)),
    );
    req.premises = vec![
        PE::eq(PE::var(a), PE::var(b)),
        PE::eq(PE::var(b), PE::var(c)),
        PE::eq(PE::var(c), PE::var(c)),
        PE::eq(PE::var(a), PE::var(d)),
    ];
    assert!(discharge_obligation(&req, &DischargeConfig::default()).is_proved());
    // Hit SignedPoly Neg + small-to-large swap + opposite-sign merge in rung2_poly
    let neg_a = PE::unary(zed_verify::UnOp::Neg, PE::var(a));
    let sum_bcd = PE::binary(
        BinOp::Add,
        PE::var(b),
        PE::binary(BinOp::Add, PE::var(c), PE::var(d)),
    );
    let poly_lhs = PE::binary(BinOp::Add, neg_a, sum_bcd.clone());
    let poly_rhs = PE::binary(BinOp::Sub, sum_bcd, PE::var(a));
    let poly_req =
        DischargeRequest::soundness("poly_neg_swap", binders.clone(), PE::eq(poly_lhs, poly_rhs));
    assert!(discharge_obligation(&poly_req, &DischargeConfig::default()).is_proved());
    let tiny_cfg = DischargeConfig {
        expansion_work_bound: 2,
        ..Default::default()
    };
    let _ = discharge_obligation(&poly_req, &tiny_cfg);
    // Cyclic equality premises a == b + 1, b == a + 1 + Let capture-avoiding substitution
    let let_body = PE::binary(BinOp::Add, PE::var(a), PE::var(b));
    let let_expr = PE::Let {
        name: b,
        value: Box::new(PE::var(a)),
        body: Box::new(let_body),
    };
    let mut cyc = DischargeRequest::soundness("cyc_let", binders, PE::eq(let_expr, PE::var(a)));
    cyc.premises = vec![
        PE::eq(
            PE::var(a),
            PE::binary(BinOp::Add, PE::var(b), PE::int_lit(1)),
        ),
        PE::eq(
            PE::var(b),
            PE::binary(BinOp::Add, PE::var(a), PE::int_lit(1)),
        ),
    ];
    let _ = discharge_obligation(&cyc, &DischargeConfig::default());
    // Ascending + duplicate != guards in ZIR to hit ForbiddenIntervals left_adj, dup, and undo
    let (mut int, sp, fb) = (
        Interner::new(),
        Span::synthetic(),
        EdgeFact::typed(ZirType::Bool),
    );
    let mut nn = i_f();
    nn.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::zero(),
        Int::from(100),
    )));
    let mut mb = ModuleBuilder::new();
    let (fid, root, ps) = mb.begin_function(int.intern("asc"), &[ParamSpec::new(nn)], true, sp)?;
    mb.set_entry(fid);
    let (x, mut reg, outs) = (ps[0], root, [i_f()]);
    for val in [0i64, 1, 2, 1, 3] {
        let (_, ct) = mb.emit_const(reg, ConstVal::Int(Int::from(val)), i_f(), sp)?;
        let (_, ne) = mb.emit_prim(reg, PrimOp::Ne, &[x, ct], fb.clone(), sp)?;
        let (beq, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (bne, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
        let (_, z0) = mb.emit_const(beq, ConstVal::Int(Int::zero()), i_f(), sp)?;
        mb.set_region_results(beq, &[z0])?;
        let (_, go) = mb.emit_gamma(reg, ne, &[], &[beq, bne], &outs, sp)?;
        mb.set_region_results(reg, &[go[0]])?;
        reg = bne;
    }
    let (_, c1) = mb.emit_const(reg, ConstVal::Int(Int::one()), i_f(), sp)?;
    let (_, xm1) = mb.emit_prim(reg, PrimOp::Sub, &[x, c1], i_f(), sp)?;
    let (_, rec) = mb.emit_apply(reg, ApplyTarget::Direct(fid), &[xm1], &outs, sp)?;
    mb.set_region_results(reg, &[rec[0]])?;
    let w = build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one());
    let (e0, s0) = mk_num_slot(0, TermSizeRel::Strict, w);
    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 19,
        members: vec![mk_member("asc".to_owned(), 1)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![e0],
            is_tail_call: true,
            numeric_witnesses: vec![s0],
        }],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::zero(),
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    });
    let zmod = mb.finish();
    assert_eq!(
        verify_termination_cert_against_zir(&cert, &zmod, &int)?.grade,
        Grade::Proved
    );
    let mut si2 = StringInterner::new();
    let k = si2.intern("k");
    let mut crt_req = DischargeRequest::soundness(
        "crt_big",
        vec![ObligationBinder::new(k, BinderDomain::Int)],
        PE::eq(PE::var(k), PE::var(k)),
    );
    crt_req.premises = vec![
        PE::eq(
            PE::binary(BinOp::ModEuclid, PE::var(k), PE::int_lit(1_000_000_007)),
            PE::int_lit(1),
        ),
        PE::eq(
            PE::binary(BinOp::ModEuclid, PE::var(k), PE::int_lit(1_000_000_009)),
            PE::int_lit(2),
        ),
    ];
    let _ = discharge_obligation(&crt_req, &DischargeConfig::default());
    let mut int3 = Interner::new();
    let mut ub_fact = i_f();
    ub_fact.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::zero(),
        Int::from(50),
    )));
    let mut b3 = ModuleBuilder::new();
    let (fid3, root3, ps3) =
        b3.begin_function(int3.intern("ub_fn"), &[ParamSpec::new(ub_fact)], true, sp)?;
    b3.set_entry(fid3);
    let (x3, mut r3, o3) = (ps3[0], root3, [i_f()]);
    for (op, cval) in [
        (PrimOp::Ge, 1i64),
        (PrimOp::Ge, 3i64),
        (PrimOp::Le, 40i64),
        (PrimOp::Le, 30i64),
        (PrimOp::Ne, 30i64),
    ] {
        let (_, cv) = b3.emit_const(r3, ConstVal::Int(Int::from(cval)), i_f(), sp)?;
        let (_, cond) = b3.emit_prim(r3, op, &[x3, cv], fb.clone(), sp)?;
        let (bf, _) = b3.create_region(RegionKind::GammaBranch, &[])?;
        let (bt, _) = b3.create_region(RegionKind::GammaBranch, &[])?;
        let (_, z0) = b3.emit_const(bf, ConstVal::Int(Int::zero()), i_f(), sp)?;
        b3.set_region_results(bf, &[z0])?;
        let (_, go) = b3.emit_gamma(r3, cond, &[], &[bf, bt], &o3, sp)?;
        b3.set_region_results(r3, &[go[0]])?;
        r3 = bt;
    }
    let (_, c1) = b3.emit_const(r3, ConstVal::Int(Int::one()), i_f(), sp)?;
    let (_, xm1) = b3.emit_prim(r3, PrimOp::Sub, &[x3, c1], i_f(), sp)?;
    let (_, rec3) = b3.emit_apply(r3, ApplyTarget::Direct(fid3), &[xm1], &o3, sp)?;
    b3.set_region_results(r3, &[rec3[0]])?;
    let zmod3 = b3.finish();
    let mut cert3_scc = cert.scc.clone();
    cert3_scc.members[0].name = "ub_fn".to_owned();
    assert_eq!(
        verify_termination_cert_against_zir(
            &TerminationCert::new(cert3_scc.clone()),
            &zmod3,
            &int3
        )?
        .grade,
        Grade::Proved
    );
    cert3_scc.call_edges[0].caller = 99;
    assert!(
        verify_termination_cert_against_zir(&TerminationCert::new(cert3_scc), &zmod3, &int3)
            .is_err()
    );
    Ok(())
}

#[test]
fn coverage_closure_extra() -> Res {
    let sp = Span::synthetic();
    let fb = EdgeFact::typed(ZirType::Bool);
    let o3 = [i_f()];
    // 1. CRT modulus overflow (rung2_poly CrtMerge::TooLarge) with non-trivial goal
    let mut si = StringInterner::new();
    let k = si.intern("k");
    let g_crt = PE::eq(
        PE::binary(BinOp::Add, PE::var(k), PE::int_lit(1)),
        PE::binary(BinOp::Add, PE::int_lit(1), PE::var(k)),
    );
    let mut crt_req = DischargeRequest::soundness(
        "crt_overflow",
        vec![ObligationBinder::new(k, BinderDomain::Int)],
        g_crt,
    );
    crt_req.premises = vec![
        PE::eq(
            PE::binary(BinOp::ModEuclid, PE::var(k), PE::int_lit(1_000_000_007)),
            PE::int_lit(1),
        ),
        PE::eq(
            PE::binary(BinOp::ModEuclid, PE::var(k), PE::int_lit(1_000_000_009)),
            PE::int_lit(2),
        ),
    ];
    assert!(discharge_obligation(&crt_req, &DischargeConfig::default()).is_proved());
    // 2. 3-branch Gamma (termination_zir_walk) + Theta >16-path overflow
    let mut int4 = Interner::new();
    let mut b4 = ModuleBuilder::new();
    let p4 = [ParamSpec::typed(None, ZirType::Int)];
    let (fid4, root4, ps4) = b4.begin_function(int4.intern("g3_th"), &p4, true, sp)?;
    b4.set_entry(fid4);
    let (g0, _) = b4.create_region(RegionKind::GammaBranch, &[])?;
    let (g1, _) = b4.create_region(RegionKind::GammaBranch, &[])?;
    let (g2, _) = b4.create_region(RegionKind::GammaBranch, &[])?;
    for g in [g0, g1, g2] {
        let (_, z) = b4.emit_const(g, ConstVal::Int(Int::zero()), i_f(), sp)?;
        b4.set_region_results(g, &[z])?;
    }
    let (_, gm) = b4.emit_gamma(root4, ps4[0], &[], &[g0, g1, g2], &o3, sp)?;
    let (treg, tps) = b4.create_region(RegionKind::ThetaBody, &p4)?;
    let mut tval = tps[0];
    for k_i in 0..5i64 {
        let (_, ck) = b4.emit_const(treg, ConstVal::Int(Int::from(k_i)), i_f(), sp)?;
        let (_, gt) = b4.emit_prim(treg, PrimOp::Gt, &[tval, ck], fb.clone(), sp)?;
        let (ba, _) = b4.create_region(RegionKind::GammaBranch, &[])?;
        let (bb, _) = b4.create_region(RegionKind::GammaBranch, &[])?;
        let (_, za) = b4.emit_const(ba, ConstVal::Int(Int::zero()), i_f(), sp)?;
        let (_, zb) = b4.emit_const(bb, ConstVal::Int(Int::one()), i_f(), sp)?;
        b4.set_region_results(ba, &[za])?;
        b4.set_region_results(bb, &[zb])?;
        let (_, gres) = b4.emit_gamma(treg, gt, &[], &[ba, bb], &o3, sp)?;
        tval = gres[0];
    }
    let (_, cfalse) = b4.emit_const(treg, ConstVal::Bool(false), fb.clone(), sp)?;
    b4.set_region_results(treg, &[cfalse, tval])?;
    let (_, tout) = b4.emit_theta(root4, treg, &[gm[0]], &o3, sp)?;
    b4.set_region_results(root4, &[tout[0]])?;
    let scc4 = TerminationSccCert {
        scc_id: 23,
        members: vec![mk_member("g3_th".to_owned(), 1)],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::zero(),
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    };
    let _ = verify_termination_cert_against_zir(&TerminationCert::new(scc4), &b4.finish(), &int4);
    // 3. Upper-bound GuardTimeline::full_entails (x <= 30 && x != 30 => x <= 29) + non-matching site error
    let mut int5 = Interner::new();
    let mut ub_f = i_f();
    ub_f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::zero(),
        Int::from(30),
    )));
    let mut b5 = ModuleBuilder::new();
    let (fid5, root5, ps5) =
        b5.begin_function(int5.intern("ub_ne"), &[ParamSpec::new(ub_f)], true, sp)?;
    b5.set_entry(fid5);
    let (_, c30) = b5.emit_const(root5, ConstVal::Int(Int::from(30)), i_f(), sp)?;
    let (_, ne30) = b5.emit_prim(root5, PrimOp::Ne, &[ps5[0], c30], fb.clone(), sp)?;
    let (b_eq, _) = b5.create_region(RegionKind::GammaBranch, &[])?;
    let (b_ne, _) = b5.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z0) = b5.emit_const(b_eq, ConstVal::Int(Int::zero()), i_f(), sp)?;
    b5.set_region_results(b_eq, &[z0])?;
    let (_, c1) = b5.emit_const(b_ne, ConstVal::Int(Int::one()), i_f(), sp)?;
    let (_, xm1) = b5.emit_prim(b_ne, PrimOp::Sub, &[ps5[0], c1], i_f(), sp)?;
    let (_, rec5) = b5.emit_apply(b_ne, ApplyTarget::Direct(fid5), &[xm1], &o3, sp)?;
    b5.set_region_results(b_ne, &[rec5[0]])?;
    let (_, g5) = b5.emit_gamma(root5, ne30, &[], &[b_eq, b_ne], &o3, sp)?;
    b5.set_region_results(root5, &[g5[0]])?;
    let m5 = b5.finish();
    let bad_w = build_guarded_linear_decrease_witness(&Int::zero(), &Int::from(2), &Int::from(2));
    let (e5, s5) = mk_num_slot(0, TermSizeRel::Strict, bad_w);
    let scc5 = TerminationSccCert {
        scc_id: 25,
        members: vec![mk_member("ub_ne".to_owned(), 1)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![e5],
            is_tail_call: true,
            numeric_witnesses: vec![s5],
        }],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::zero(),
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    };
    assert!(verify_termination_cert_against_zir(&TerminationCert::new(scc5), &m5, &int5).is_err());
    Ok(())
}
