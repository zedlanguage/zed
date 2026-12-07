//! Comprehensive multi-spelling ZIR convergence, `@cryptosafe`/`Wipe` & strict
//! IEEE 754 float isolation, `TraceOrderCert` preservation, and `zir_bridge`
//! error-refusal tests (`R7-02a/egraph-scale`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_opt::egraph::cert::{
    CertEmitConfig, TraceOrderContext, emit_egraph_cert_for_extracted,
    emit_egraph_cert_with_trace_order, rule_to_verified_custom,
};
use zed_opt::egraph::zir_bridge::{ZirConvergeConfig, converge_zir_func, lower_zir_func_to_egraph};
use zed_opt::egraph::{
    BackoffScheduler, DefaultCostModel, EAcOp, EBinOp, EGraph, EGraphRewriteRule, ENode,
    EPatBuilder, EUnaryOp, ExtractConfig, ProofLawFlag, RewriteSafety, RuleGuard, SchedulerConfig,
    extract_acyclic, standard_algebraic_rules,
};
use zed_span::Span;
use zed_verify::egraph_verify::{
    CertLawFlags, EGraphVerifyError, VerifyPolicy, decode_egraph_cert, encode_egraph_cert,
    verify_egraph_cert, verify_egraph_cert_with_trace_order,
};
use zed_verify::{Grade, TraceOrderCert};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, ValueDdgRank,
    ValueId, VersionRank, ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn make_zir_fn(
    interner: &mut Interner,
    name: &str,
    param_tys: &[ZirType],
    build: impl FnOnce(
        &mut ModuleBuilder,
        zed_zir::RegionId,
        &[ValueId],
    ) -> Result<ValueId, Box<dyn Error>>,
) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let specs: Vec<ParamSpec> = param_tys
        .iter()
        .map(|ty| ParamSpec::new(EdgeFact::typed(ty.clone())))
        .collect();
    let (fid, body, params) = b.begin_function(interner.intern(name), &specs, false, sp)?;
    b.set_entry(fid);
    let out = build(&mut b, body, &params)?;
    b.set_region_results(body, &[out])?;
    Ok((b.finish(), fid))
}

#[test]
fn converge_ac_parenthesization_and_factoring_polynomials() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let i4 = [ZirType::Int, ZirType::Int, ZirType::Int, ZirType::Int];

    // Four distinct parenthesizations & reorderings of a + b + c + d.
    let (m1, f1) = make_zir_fn(&mut interner, "sum_ll", &i4, |b, r, p| {
        let ab = b
            .emit_prim(r, PrimOp::Add, &[p[0], p[1]], int_f.clone(), sp)?
            .1;
        let cd = b
            .emit_prim(r, PrimOp::Add, &[p[2], p[3]], int_f.clone(), sp)?
            .1;
        Ok(b.emit_prim(r, PrimOp::Add, &[ab, cd], int_f.clone(), sp)?.1)
    })?;
    let (m2, f2) = make_zir_fn(&mut interner, "sum_rr", &i4, |b, r, p| {
        let bc = b
            .emit_prim(r, PrimOp::Add, &[p[1], p[2]], int_f.clone(), sp)?
            .1;
        let bca = b
            .emit_prim(r, PrimOp::Add, &[bc, p[0]], int_f.clone(), sp)?
            .1;
        Ok(
            b.emit_prim(r, PrimOp::Add, &[p[3], bca], int_f.clone(), sp)?
                .1,
        )
    })?;
    let (m3, f3) = make_zir_fn(&mut interner, "sum_perm", &i4, |b, r, p| {
        let ca = b
            .emit_prim(r, PrimOp::Add, &[p[2], p[0]], int_f.clone(), sp)?
            .1;
        let cad = b
            .emit_prim(r, PrimOp::Add, &[ca, p[3]], int_f.clone(), sp)?
            .1;
        Ok(
            b.emit_prim(r, PrimOp::Add, &[cad, p[1]], int_f.clone(), sp)?
                .1,
        )
    })?;
    let (m4, f4) = make_zir_fn(&mut interner, "sum_ident", &i4, |b, r, p| {
        let z = b
            .emit_const(r, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
            .1;
        let one = b
            .emit_const(r, ConstVal::Int(Int::one()), int_f.clone(), sp)?
            .1;
        let bz = b
            .emit_prim(r, PrimOp::Add, &[p[1], z], int_f.clone(), sp)?
            .1;
        let d1 = b
            .emit_prim(r, PrimOp::Mul, &[p[3], one], int_f.clone(), sp)?
            .1;
        let ab = b
            .emit_prim(r, PrimOp::Add, &[p[0], bz], int_f.clone(), sp)?
            .1;
        let cd = b
            .emit_prim(r, PrimOp::Add, &[p[2], d1], int_f.clone(), sp)?
            .1;
        Ok(b.emit_prim(r, PrimOp::Add, &[ab, cd], int_f.clone(), sp)?.1)
    })?;

    let cfg = ZirConvergeConfig::default();
    let policy = VerifyPolicy::strict_default();
    let r1 = converge_zir_func(&m1, f1, &cfg, &interner)?;
    for (m, f) in [(&m2, f2), (&m3, f3), (&m4, f4)] {
        let r = converge_zir_func(m, f, &cfg, &interner)?;
        assert_eq!(r.canonical_digest, r1.canonical_digest);
        let decoded = decode_egraph_cert(&encode_egraph_cert(&r.cert))?;
        assert_eq!(verify_egraph_cert(&decoded, &policy)?.grade, Grade::Proved);
    }

    // Factored vs distributed integer polynomials: a*b + a*c == a*(b + c) == (c + b)*a == a*c + b*a.
    let i3 = [ZirType::Int, ZirType::Int, ZirType::Int];
    let (p1, pf1) = make_zir_fn(&mut interner, "poly_dist", &i3, |b, r, p| {
        let ab = b
            .emit_prim(r, PrimOp::Mul, &[p[0], p[1]], int_f.clone(), sp)?
            .1;
        let ac = b
            .emit_prim(r, PrimOp::Mul, &[p[0], p[2]], int_f.clone(), sp)?
            .1;
        Ok(b.emit_prim(r, PrimOp::Add, &[ab, ac], int_f.clone(), sp)?.1)
    })?;
    let (p2, pf2) = make_zir_fn(&mut interner, "poly_fact", &i3, |b, r, p| {
        let bc = b
            .emit_prim(r, PrimOp::Add, &[p[1], p[2]], int_f.clone(), sp)?
            .1;
        Ok(b.emit_prim(r, PrimOp::Mul, &[p[0], bc], int_f.clone(), sp)?
            .1)
    })?;
    let (p3, pf3) = make_zir_fn(&mut interner, "poly_comm", &i3, |b, r, p| {
        let cb = b
            .emit_prim(r, PrimOp::Add, &[p[2], p[1]], int_f.clone(), sp)?
            .1;
        Ok(b.emit_prim(r, PrimOp::Mul, &[cb, p[0]], int_f.clone(), sp)?
            .1)
    })?;
    let (p4, pf4) = make_zir_fn(&mut interner, "poly_swap", &i3, |b, r, p| {
        let ac = b
            .emit_prim(r, PrimOp::Mul, &[p[0], p[2]], int_f.clone(), sp)?
            .1;
        let ba = b
            .emit_prim(r, PrimOp::Mul, &[p[1], p[0]], int_f.clone(), sp)?
            .1;
        Ok(b.emit_prim(r, PrimOp::Add, &[ac, ba], int_f.clone(), sp)?.1)
    })?;
    let dist_cfg = ZirConvergeConfig {
        include_distributive: true,
        cert: CertEmitConfig {
            active_flags: CertLawFlags::EXACT_DEFAULT.with_bits(CertLawFlags::DISTRIBUTIVE_BIT),
            ..CertEmitConfig::default()
        },
        ..ZirConvergeConfig::default()
    };
    let dist_pol = VerifyPolicy::strict_default().allow_distributive();
    let pr1 = converge_zir_func(&p1, pf1, &dist_cfg, &interner)?;
    for (m, f) in [(&p2, pf2), (&p3, pf3), (&p4, pf4)] {
        let pr = converge_zir_func(m, f, &dist_cfg, &interner)?;
        assert_eq!(pr.canonical_digest, pr1.canonical_digest);
        assert_eq!(
            verify_egraph_cert(&pr.cert, &dist_pol)?.grade,
            Grade::Proved
        );
    }
    Ok(())
}

#[test]
fn converge_identities_strength_reduction_bitwise_boolean_and_folding() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let cfg = ZirConvergeConfig::default();
    let policy = VerifyPolicy::strict_default();

    // 1. Redundant identities & involutions: --((x + 0) * 1) + (y - y) == x.
    let i2 = [ZirType::Int, ZirType::Int];
    let (id_a, fa) = make_zir_fn(&mut interner, "id_a", &i2, |b, r, p| {
        let z = b
            .emit_const(r, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
            .1;
        let one = b
            .emit_const(r, ConstVal::Int(Int::one()), int_f.clone(), sp)?
            .1;
        let xz = b
            .emit_prim(r, PrimOp::Add, &[p[0], z], int_f.clone(), sp)?
            .1;
        let m1 = b
            .emit_prim(r, PrimOp::Mul, &[xz, one], int_f.clone(), sp)?
            .1;
        let n1 = b.emit_prim(r, PrimOp::Neg, &[m1], int_f.clone(), sp)?.1;
        let n2 = b.emit_prim(r, PrimOp::Neg, &[n1], int_f.clone(), sp)?.1;
        let yy = b
            .emit_prim(r, PrimOp::Sub, &[p[1], p[1]], int_f.clone(), sp)?
            .1;
        Ok(b.emit_prim(r, PrimOp::Add, &[n2, yy], int_f.clone(), sp)?.1)
    })?;
    let (id_b, fb) = make_zir_fn(&mut interner, "id_b", &i2, |_b, _r, p| Ok(p[0]))?;
    let ra = converge_zir_func(&id_a, fa, &cfg, &interner)?;
    let rb = converge_zir_func(&id_b, fb, &cfg, &interner)?;
    assert_eq!(ra.canonical_digest, rb.canonical_digest);
    assert_eq!(verify_egraph_cert(&ra.cert, &policy)?.grade, Grade::Proved);

    // 2. Strength reduction: x << 1 == x + x == 2 * x (with verified custom mul2-to-shl1 rule!).
    let mut lb = EPatBuilder::new();
    let p2 = lb.const_int(Int::from(2));
    let px = lb.var(0);
    let lroot = lb.ac_multi(EAcOp::Mul, vec![p2, px]);
    let mut rb_pat = EPatBuilder::new();
    let rx = rb_pat.var(0);
    let r1 = rb_pat.const_int(Int::one());
    let rroot = rb_pat.binary(EBinOp::Shl, rx, r1);
    let shl_rule = EGraphRewriteRule::new(
        501,
        "mul2_to_shl1",
        lb.finish(lroot)?,
        rb_pat.finish(rroot)?,
        RewriteSafety::SecretSafe,
        RuleGuard::NonFloatClass,
        Some(ProofLawFlag::ExactInteger),
    )?;
    let shl_cfg = ZirConvergeConfig {
        extra_rules: vec![shl_rule.clone()],
        ..ZirConvergeConfig::default()
    };
    let shl_pol =
        VerifyPolicy::strict_default().with_custom_rules(vec![rule_to_verified_custom(&shl_rule)]);

    let i1 = [ZirType::Int];
    let (s_shl, fs1) = make_zir_fn(&mut interner, "s_shl", &i1, |b, r, p| {
        let one = b
            .emit_const(r, ConstVal::Int(Int::one()), int_f.clone(), sp)?
            .1;
        Ok(
            b.emit_prim(r, PrimOp::Shl, &[p[0], one], int_f.clone(), sp)?
                .1,
        )
    })?;
    let (s_add, fs2) = make_zir_fn(&mut interner, "s_add", &i1, |b, r, p| {
        Ok(
            b.emit_prim(r, PrimOp::Add, &[p[0], p[0]], int_f.clone(), sp)?
                .1,
        )
    })?;
    let (s_mul, fs3) = make_zir_fn(&mut interner, "s_mul", &i1, |b, r, p| {
        let two = b
            .emit_const(r, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?
            .1;
        Ok(
            b.emit_prim(r, PrimOp::Mul, &[p[0], two], int_f.clone(), sp)?
                .1,
        )
    })?;
    let rs1 = converge_zir_func(&s_shl, fs1, &shl_cfg, &interner)?;
    let rs2 = converge_zir_func(&s_add, fs2, &shl_cfg, &interner)?;
    let rs3 = converge_zir_func(&s_mul, fs3, &shl_cfg, &interner)?;
    assert_eq!(rs1.canonical_digest, rs2.canonical_digest);
    assert_eq!(rs2.canonical_digest, rs3.canonical_digest);
    for r in [&rs1, &rs2, &rs3] {
        assert_eq!(verify_egraph_cert(&r.cert, &shl_pol)?.grade, Grade::Proved);
    }

    // 3. Bitwise & boolean equivalents + constant-folded vs algebraic spellings.
    let (bit_a, fba) = make_zir_fn(&mut interner, "bit_a", &i2, |b, r, p| {
        let aa = b
            .emit_prim(r, PrimOp::BitAnd, &[p[0], p[0]], int_f.clone(), sp)?
            .1;
        let bb = b
            .emit_prim(r, PrimOp::BitAnd, &[p[1], p[1]], int_f.clone(), sp)?
            .1;
        let xx = b
            .emit_prim(r, PrimOp::BitXor, &[p[0], p[0]], int_f.clone(), sp)?
            .1;
        let ab = b
            .emit_prim(r, PrimOp::BitOr, &[aa, bb], int_f.clone(), sp)?
            .1;
        Ok(b.emit_prim(r, PrimOp::Add, &[ab, xx], int_f.clone(), sp)?.1)
    })?;
    let (bit_b, fbb) = make_zir_fn(&mut interner, "bit_b", &i2, |b, r, p| {
        Ok(
            b.emit_prim(r, PrimOp::BitOr, &[p[1], p[0]], int_f.clone(), sp)?
                .1,
        )
    })?;
    let rba = converge_zir_func(&bit_a, fba, &cfg, &interner)?;
    let rbb = converge_zir_func(&bit_b, fbb, &cfg, &interner)?;
    assert_eq!(rba.canonical_digest, rbb.canonical_digest);
    assert_eq!(verify_egraph_cert(&rba.cert, &policy)?.grade, Grade::Proved);

    let b2 = [ZirType::Bool, ZirType::Bool];
    let (bool_a, fl1) = make_zir_fn(&mut interner, "bool_a", &b2, |b, r, p| {
        let t_lit = b.emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)?.1;
        let n1 = b.emit_prim(r, PrimOp::Not, &[p[0]], bool_f.clone(), sp)?.1;
        let n2 = b.emit_prim(r, PrimOp::Not, &[n1], bool_f.clone(), sp)?.1;
        let a1 = b
            .emit_prim(r, PrimOp::And, &[n2, p[1]], bool_f.clone(), sp)?
            .1;
        Ok(
            b.emit_prim(r, PrimOp::And, &[a1, t_lit], bool_f.clone(), sp)?
                .1,
        )
    })?;
    let (bool_b, fl2) = make_zir_fn(&mut interner, "bool_b", &b2, |b, r, p| {
        Ok(
            b.emit_prim(r, PrimOp::And, &[p[1], p[0]], bool_f.clone(), sp)?
                .1,
        )
    })?;
    let rla = converge_zir_func(&bool_a, fl1, &cfg, &interner)?;
    let rlb = converge_zir_func(&bool_b, fl2, &cfg, &interner)?;
    assert_eq!(rla.canonical_digest, rlb.canonical_digest);
    assert_eq!(verify_egraph_cert(&rla.cert, &policy)?.grade, Grade::Proved);

    let (bool_f1, ff1) = make_zir_fn(&mut interner, "bool_f1", &b2, |b, r, p| {
        let f_lit = b
            .emit_const(r, ConstVal::Bool(false), bool_f.clone(), sp)?
            .1;
        let n1 = b.emit_prim(r, PrimOp::Not, &[p[0]], bool_f.clone(), sp)?.1;
        let n2 = b.emit_prim(r, PrimOp::Not, &[n1], bool_f.clone(), sp)?.1;
        Ok(
            b.emit_prim(r, PrimOp::And, &[n2, f_lit], bool_f.clone(), sp)?
                .1,
        )
    })?;
    let (bool_f2, ff2) = make_zir_fn(&mut interner, "bool_f2", &b2, |b, r, _p| {
        Ok(b.emit_const(r, ConstVal::Bool(false), bool_f.clone(), sp)?
            .1)
    })?;
    let rf1 = converge_zir_func(&bool_f1, ff1, &cfg, &interner)?;
    let rf2 = converge_zir_func(&bool_f2, ff2, &cfg, &interner)?;
    assert_eq!(rf1.canonical_digest, rf2.canonical_digest);
    assert_eq!(verify_egraph_cert(&rf1.cert, &policy)?.grade, Grade::Proved);

    // Constant-folded vs algebraic: (2 + 3) * x == (10 - 5) * x == 5 * x.
    let (cf_a, fc1) = make_zir_fn(&mut interner, "cf_a", &i1, |b, r, p| {
        let c2 = b
            .emit_const(r, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?
            .1;
        let c3 = b
            .emit_const(r, ConstVal::Int(Int::from(3)), int_f.clone(), sp)?
            .1;
        let s = b.emit_prim(r, PrimOp::Add, &[c2, c3], int_f.clone(), sp)?.1;
        Ok(b.emit_prim(r, PrimOp::Mul, &[s, p[0]], int_f.clone(), sp)?
            .1)
    })?;
    let (cf_b, fc2) = make_zir_fn(&mut interner, "cf_b", &i1, |b, r, p| {
        let c10 = b
            .emit_const(r, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?
            .1;
        let c5 = b
            .emit_const(r, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?
            .1;
        let d = b
            .emit_prim(r, PrimOp::Sub, &[c10, c5], int_f.clone(), sp)?
            .1;
        Ok(b.emit_prim(r, PrimOp::Mul, &[p[0], d], int_f.clone(), sp)?
            .1)
    })?;
    let rca = converge_zir_func(&cf_a, fc1, &cfg, &interner)?;
    let rcb = converge_zir_func(&cf_b, fc2, &cfg, &interner)?;
    assert_eq!(rca.canonical_digest, rcb.canonical_digest);
    assert_eq!(verify_egraph_cert(&rca.cert, &policy)?.grade, Grade::Proved);
    Ok(())
}

#[test]
fn converge_cryptosafe_secrets_wipe_and_strict_ieee_float_isolation() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let i1 = [ZirType::Int];

    // 1. @cryptosafe secret parameter: SecretSafe (s + 0) * 1 == s converges with root_is_secret!
    let (sec_a, fs_a) = make_zir_fn(&mut interner, "sec_a", &i1, |b, r, p| {
        let z = b
            .emit_const(r, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
            .1;
        let one = b
            .emit_const(r, ConstVal::Int(Int::one()), int_f.clone(), sp)?
            .1;
        let sz = b
            .emit_prim(r, PrimOp::Add, &[p[0], z], int_f.clone(), sp)?
            .1;
        Ok(b.emit_prim(r, PrimOp::Mul, &[sz, one], int_f.clone(), sp)?
            .1)
    })?;
    let (sec_b, fs_b) = make_zir_fn(&mut interner, "sec_b", &i1, |_b, _r, p| Ok(p[0]))?;
    let (sec_mul0, fs_m0) = make_zir_fn(&mut interner, "sec_mul0", &i1, |b, r, p| {
        let z = b
            .emit_const(r, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
            .1;
        Ok(b.emit_prim(r, PrimOp::Mul, &[p[0], z], int_f.clone(), sp)?
            .1)
    })?;
    let (pub_zero, fp_z) = make_zir_fn(&mut interner, "pub_z", &i1, |b, r, _p| {
        Ok(
            b.emit_const(r, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
                .1,
        )
    })?;

    let sec_cfg = ZirConvergeConfig {
        secret_params: vec![0],
        ..ZirConvergeConfig::default()
    };
    let sec_pol = VerifyPolicy::strict_default().with_secret_vars(vec![0]);
    let rsa = converge_zir_func(&sec_a, fs_a, &sec_cfg, &interner)?;
    let rsb = converge_zir_func(&sec_b, fs_b, &sec_cfg, &interner)?;
    assert_eq!(rsa.canonical_digest, rsb.canonical_digest);
    let rep_sa = verify_egraph_cert(&rsa.cert, &sec_pol)?;
    assert_eq!(rep_sa.grade, Grade::Proved);
    assert!(rep_sa.root_is_secret);

    // PublicOnly rule (s * 0 -> 0) MUST NEVER merge secret s * 0 with 0!
    let r_m0 = converge_zir_func(&sec_mul0, fs_m0, &sec_cfg, &interner)?;
    let r_pz = converge_zir_func(&pub_zero, fp_z, &sec_cfg, &interner)?;
    assert_ne!(r_m0.canonical_digest, r_pz.canonical_digest);
    assert!(verify_egraph_cert(&r_m0.cert, &sec_pol)?.root_is_secret);

    // 2. Direct @cryptosafe ctselect & Wipe barrier preservation in EGraph.
    let mut eg_w = EGraph::new();
    let s = eg_w.add(ENode::Var(0))?;
    eg_w.mark_secret(s)?;
    let c = eg_w.add(ENode::Var(1))?;
    let z = eg_w.add(ENode::ConstInt(Int::zero()))?;
    let w = eg_w.add(ENode::Unary(EUnaryOp::Wipe, s))?;
    let wz = eg_w.add(ENode::AcMulti(EAcOp::Add, vec![w, z]))?;
    let cts_safe = eg_w.add(ENode::CtSelect {
        cond: c,
        then_val: s,
        else_val: s,
    })?;
    let cts_wipe_cond = eg_w.add(ENode::CtSelect {
        cond: w,
        then_val: s,
        else_val: s,
    })?;
    let rules = standard_algebraic_rules();
    let sched = BackoffScheduler::new(SchedulerConfig::default())?;
    let _ = sched.saturate(&mut eg_w, &rules)?;
    assert_eq!(eg_w.find_immutable(wz)?, eg_w.find_immutable(w)?);
    assert_eq!(eg_w.find_immutable(cts_safe)?, eg_w.find_immutable(s)?);
    // Wipe in discarded cond MUST NOT be elided!
    assert_ne!(eg_w.find_immutable(cts_wipe_cond)?, eg_w.find_immutable(s)?);
    for root in [wz, cts_safe] {
        let ext = extract_acyclic(
            &eg_w,
            root,
            &DefaultCostModel::default(),
            ExtractConfig::default(),
        )?;
        let cert =
            emit_egraph_cert_for_extracted(&eg_w, root, &ext, &rules, &CertEmitConfig::default())?;
        assert_eq!(verify_egraph_cert(&cert, &sec_pol)?.grade, Grade::Proved);
    }

    // 3. Strict IEEE 754 f64 isolation: (a + b) + c != a + (b + c), a + 0.0 != a, a - a != 0.0!
    let f3 = [ZirType::F64, ZirType::F64, ZirType::F64];
    let (fl_l, ffl) = make_zir_fn(&mut interner, "fl_l", &f3, |b, r, p| {
        let ab = b
            .emit_prim(r, PrimOp::Add, &[p[0], p[1]], f64_f.clone(), sp)?
            .1;
        Ok(b.emit_prim(r, PrimOp::Add, &[ab, p[2]], f64_f.clone(), sp)?
            .1)
    })?;
    let (fl_r, ffr) = make_zir_fn(&mut interner, "fl_r", &f3, |b, r, p| {
        let bc = b
            .emit_prim(r, PrimOp::Add, &[p[1], p[2]], f64_f.clone(), sp)?
            .1;
        Ok(b.emit_prim(r, PrimOp::Add, &[p[0], bc], f64_f.clone(), sp)?
            .1)
    })?;
    let (fl_z, ffz) = make_zir_fn(&mut interner, "fl_z", &f3, |b, r, p| {
        let z0 = b
            .emit_const(r, ConstVal::F64(CanonF64::new(0.0)), f64_f.clone(), sp)?
            .1;
        let add0 = b
            .emit_prim(r, PrimOp::Add, &[p[0], z0], f64_f.clone(), sp)?
            .1;
        let sub_s = b
            .emit_prim(r, PrimOp::Sub, &[p[1], p[1]], f64_f.clone(), sp)?
            .1;
        let prod = b
            .emit_prim(r, PrimOp::Mul, &[add0, p[2]], f64_f.clone(), sp)?
            .1;
        let quot = b
            .emit_prim(r, PrimOp::Div, &[prod, sub_s], f64_f.clone(), sp)?
            .1;
        let neg = b.emit_prim(r, PrimOp::Neg, &[quot], f64_f.clone(), sp)?.1;
        Ok(b.emit_prim(r, PrimOp::Abs, &[neg], f64_f.clone(), sp)?.1)
    })?;
    let (fl_a, ffa) = make_zir_fn(&mut interner, "fl_a", &f3, |_b, _r, p| Ok(p[0]))?;

    let cfg = ZirConvergeConfig::default();
    let policy = VerifyPolicy::strict_default();
    let rfl = converge_zir_func(&fl_l, ffl, &cfg, &interner)?;
    let rfr = converge_zir_func(&fl_r, ffr, &cfg, &interner)?;
    let rfz = converge_zir_func(&fl_z, ffz, &cfg, &interner)?;
    let rfa = converge_zir_func(&fl_a, ffa, &cfg, &interner)?;
    assert_ne!(rfl.canonical_digest, rfr.canonical_digest);
    assert_ne!(rfz.canonical_digest, rfa.canonical_digest);
    for r in [&rfl, &rfr, &rfz, &rfa] {
        assert_eq!(verify_egraph_cert(&r.cert, &policy)?.grade, Grade::Proved);
    }
    Ok(())
}

#[test]
fn converge_trace_order_preservation() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    // 1. DDG-ranked ZIR before/after convergence with verified TraceOrderCert preservation.
    let (mut b_mod, bf) = make_zir_fn(&mut interner, "tr_fn", &[ZirType::Int], |b, r, p| {
        let z = b
            .emit_const(r, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
            .1;
        Ok(b.emit_prim(r, PrimOp::Add, &[p[0], z], int_f.clone(), sp)?
            .1)
    })?;
    let bp0 = b_mod
        .regions
        .get(b_mod.funcs.get(bf).ok_or("fn")?.body)
        .ok_or("reg")?
        .params[0];
    b_mod.ddg_ranks = vec![ValueDdgRank::new(
        bp0,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    )];
    let b_trace = TraceOrderCert::new(
        alpha_hash_module(&b_mod, &interner)?,
        vec![],
        vec![],
        vec![],
    );

    let conv = converge_zir_func(&b_mod, bf, &ZirConvergeConfig::default(), &interner)?;
    let mut a_mod = conv.canonical_module;
    let af = a_mod.entry.ok_or("entry")?;
    let ap0 = a_mod
        .regions
        .get(a_mod.funcs.get(af).ok_or("fn")?.body)
        .ok_or("reg")?
        .params[0];
    a_mod.ddg_ranks = vec![ValueDdgRank::new(
        ap0,
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 0),
    )];
    let a_trace = TraceOrderCert::new(
        alpha_hash_module(&a_mod, &interner)?,
        vec![],
        vec![],
        vec![],
    );

    let mut eg = EGraph::new();
    let root = lower_zir_func_to_egraph(&b_mod, bf, &mut eg, &[])?;
    let _ = eg.rebuild()?;
    let rules = standard_algebraic_rules();
    let _ = BackoffScheduler::new(SchedulerConfig::default())?.saturate(&mut eg, &rules)?;
    let ext = extract_acyclic(
        &eg,
        root,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    let prov = [(ap0, bp0)];
    let tctx = TraceOrderContext {
        before_module: &b_mod,
        before_trace: &b_trace,
        after_module: &a_mod,
        after_trace: &a_trace,
        value_provenance: &prov,
        interner: &interner,
    };
    let cert_tr = emit_egraph_cert_with_trace_order(
        &eg,
        root,
        &ext,
        &rules,
        &CertEmitConfig::default(),
        &tctx,
    )?;
    let rep_tr = verify_egraph_cert_with_trace_order(
        &cert_tr,
        &VerifyPolicy::strict_default(),
        &b_mod,
        &b_trace,
        &a_mod,
        &a_trace,
        &interner,
    )?;
    assert_eq!(rep_tr.grade, Grade::Proved);
    assert_eq!(rep_tr.preserved_version_count, 1);

    // Tampered after_mod rank fails closed!
    let mut bad_a_mod = a_mod.clone();
    bad_a_mod.ddg_ranks[0].version_rank = VersionRank::new(9, 9);
    let bad_a_trace = TraceOrderCert::new(
        alpha_hash_module(&bad_a_mod, &interner)?,
        vec![],
        vec![],
        vec![],
    );
    assert!(matches!(
        verify_egraph_cert_with_trace_order(
            &cert_tr,
            &VerifyPolicy::strict_default(),
            &b_mod,
            &b_trace,
            &bad_a_mod,
            &bad_a_trace,
            &interner,
        ),
        Err(EGraphVerifyError::TraceDigestMismatch { .. })
    ));
    Ok(())
}

#[test]
fn u07_zir_bridge_rejects_negative_modulus_trap_erasure() -> TestRes {
    let mut interner = Interner::new();
    let (m_neg, f_neg) = make_zir_fn(&mut interner, "mod_neg", &[ZirType::Int], |b, r, p| {
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let neg2 = b
            .emit_const(r, ConstVal::Int(Int::from(-2)), int_f.clone(), sp)?
            .1;
        let zero = b
            .emit_const(r, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
            .1;
        let rem = b
            .emit_prim(r, PrimOp::Mod, &[p[0], neg2], int_f.clone(), sp)?
            .1;
        Ok(b.emit_prim(r, PrimOp::Mul, &[rem, zero], int_f, sp)?.1)
    })?;
    assert!(
        converge_zir_func(&m_neg, f_neg, &ZirConvergeConfig::default(), &interner).is_err(),
        "negative-divisor Mod must NOT lower into total ENode::Binary(Mod) where *0 erases #divByZero"
    );

    // Positive divisor Mod remains total and lowers cleanly.
    let (m_pos, f_pos) = make_zir_fn(&mut interner, "mod_pos", &[ZirType::Int], |b, r, p| {
        let sp = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let pos2 = b
            .emit_const(r, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?
            .1;
        let zero = b
            .emit_const(r, ConstVal::Int(Int::zero()), int_f.clone(), sp)?
            .1;
        let rem = b
            .emit_prim(r, PrimOp::Mod, &[p[0], pos2], int_f.clone(), sp)?
            .1;
        Ok(b.emit_prim(r, PrimOp::Mul, &[rem, zero], int_f, sp)?.1)
    })?;
    let res = converge_zir_func(&m_pos, f_pos, &ZirConvergeConfig::default(), &interner)?;
    let vrep = verify_egraph_cert(&res.cert, &VerifyPolicy::strict_default())?;
    assert_eq!(vrep.grade, Grade::Proved);
    Ok(())
}
