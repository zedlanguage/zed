//! Unit tests for `ElseHandle` byte-body interval joins in `int_interval_prop`.

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{ElseArm, ModuleBuilder, ParamSpec, RegionKind};

use super::*;

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

#[test]
fn else_handle_byte_body_is_bounded_but_gamma_and_arm_bytes_are_not() -> Res {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let params = [
        ParamSpec::new(EdgeFact::typed(ZirType::Str)),
        ParamSpec::new(int_fact()),
        ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
    ];
    let (fid, root, pv) = b.begin_function(interner.intern("f"), &params, true, sp())?;
    b.set_entry(fid);
    let (s, i, cond) = (pv[0], pv[1], pv[2]);

    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, byte) = b.emit_prim(eb, PrimOp::StrByteAt, &[s, i], int_fact(), sp())?;
    b.set_region_results(eb, &[byte])?;
    let atom_fact = EdgeFact::typed(ZirType::Atom(None));
    let (ea, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(atom_fact.clone())],
    )?;
    let (_, zero) = b.emit_const(ea, ConstVal::Int(Int::from(0)), int_fact(), sp())?;
    b.set_region_results(ea, &[zero])?;
    let atom = interner.intern("outOfBounds");
    let arms = [ElseArm { atom, handler: ea }];
    let (_, ok) = b.emit_else_handle(root, eb, &arms, None, &[], &[int_fact()], sp())?;

    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, one) = b.emit_const(eb2, ConstVal::Int(Int::from(1)), int_fact(), sp())?;
    b.set_region_results(eb2, &[one])?;
    let (ea2, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_fact)])?;
    let (_, arm_byte) = b.emit_prim(ea2, PrimOp::BytesGet, &[s, i], int_fact(), sp())?;
    b.set_region_results(ea2, &[arm_byte])?;
    let arms2 = [ElseArm { atom, handler: ea2 }];
    let (_, arm_out) = b.emit_else_handle(root, eb2, &arms2, None, &[], &[int_fact()], sp())?;

    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, gb) = b.emit_prim(br0, PrimOp::StrByteAt, &[s, i], int_fact(), sp())?;
    b.set_region_results(br0, &[gb])?;
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g1) = b.emit_const(br1, ConstVal::Int(Int::from(2)), int_fact(), sp())?;
    b.set_region_results(br1, &[g1])?;
    let (_, gouts) = b.emit_gamma(root, cond, &[], &[br0, br1], &[int_fact()], sp())?;

    b.set_region_results(root, &[ok[0]])?;
    let mut m = b.finish();
    let _ = propagate_int_intervals_validated(&mut m);
    assert_eq!(zir_int_closed_i128(&m, ok[0]), Some((0, 255)));
    assert_eq!(zir_int_closed_i128(&m, arm_out[0]), None);
    assert_eq!(zir_int_closed_i128(&m, gouts[0]), None);
    assert_eq!(hull_res(&m, &[eb], 0, None), None);
    assert_eq!(hull_res(&m, &[br0], 0, None), None);
    Ok(())
}

mod loop_record_sroa_extra_tests {
    use std::error::Error;

    use zed_intern::{Interner, SymId};
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, DomainSummary, EdgeFact, IdSpan, IntInterval, ModuleBuilder, NodeId, NodeKind,
        ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType,
    };

    use crate::loop_record_sroa::{
        count_uses_in_subtree, sroa_loop_records, sroa_loop_records_validated,
    };

    type Res = Result<(), Box<dyn Error>>;
    fn sp() -> Span {
        Span::synthetic()
    }
    fn iv(lo: i64, hi: i64) -> EdgeFact {
        EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
            IntInterval::closed(Int::from(lo), Int::from(hi)),
        ))
    }
    fn p(fact: EdgeFact) -> ParamSpec {
        ParamSpec { name: None, fact }
    }
    fn rec_fact(fields: Vec<(SymId, ZirType)>) -> EdgeFact {
        EdgeFact::typed(ZirType::Record(fields))
    }

    #[test]
    fn nested_region_consumers_and_non_prim_int_bounds_covered() -> Res {
        let mut interner = Interner::new();
        let kx = interner.intern("x");
        let mut b = ModuleBuilder::new();
        let params = [
            p(EdgeFact::typed(ZirType::Bool)),
            p(EdgeFact::typed(ZirType::Int)),
        ];
        let (fid, root, pv) = b.begin_function(interner.intern("nest"), &params, true, sp())?;
        b.set_entry(fid);
        let (_, kx_v) = b.emit_const(
            root,
            ConstVal::Atom(kx),
            EdgeFact::typed(ZirType::Atom(None)),
            sp(),
        )?;
        let rf = rec_fact(vec![(kx, ZirType::Int)]);

        let (_, drec) = b.emit_prim(root, PrimOp::RecordMake, &[kx_v, pv[1]], rf.clone(), sp())?;
        let (nb0, nbp0) = b.create_region(RegionKind::GammaBranch, &[p(rf.clone())])?;
        let (_, ng0) = b.emit_prim(
            nb0,
            PrimOp::RecordGet(kx),
            &[nbp0[0]],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        b.set_region_results(nb0, &[ng0])?;
        let (nb1, _nbp1) = b.create_region(RegionKind::GammaBranch, &[p(rf.clone())])?;
        let (_, ng1) = b.emit_prim(
            nb1,
            PrimOp::RecordGet(kx),
            &[drec],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        b.set_region_results(nb1, &[ng1])?;
        let (_, nout) = b.emit_gamma(
            root,
            pv[0],
            &[drec],
            &[nb0, nb1],
            &[EdgeFact::typed(ZirType::Int)],
            sp(),
        )?;

        let (gb0, _gbp0) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, gkx0) = b.emit_const(
            gb0,
            ConstVal::Atom(kx),
            EdgeFact::typed(ZirType::Atom(None)),
            sp(),
        )?;
        let (_, gr0) = b.emit_prim(gb0, PrimOp::RecordMake, &[gkx0, nout[0]], rf.clone(), sp())?;
        b.set_region_results(gb0, &[gr0])?;
        let (gb1, _gbp1) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, gkx1) = b.emit_const(
            gb1,
            ConstVal::Atom(kx),
            EdgeFact::typed(ZirType::Atom(None)),
            sp(),
        )?;
        let (_, gr1) = b.emit_prim(gb1, PrimOp::RecordMake, &[gkx1, nout[0]], rf.clone(), sp())?;
        b.set_region_results(gb1, &[gr1])?;
        let (_, grec) = b.emit_gamma(root, pv[0], &[], &[gb0, gb1], &[rf], sp())?;

        let (cb0, _cbp0) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, cg0) = b.emit_prim(
            cb0,
            PrimOp::RecordGet(kx),
            &[grec[0]],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        b.set_region_results(cb0, &[cg0])?;
        let (cb1, _cbp1) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, cg1) = b.emit_prim(
            cb1,
            PrimOp::RecordGet(kx),
            &[grec[0]],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        b.set_region_results(cb1, &[cg1])?;
        let (_, final_out) = b.emit_gamma(
            root,
            pv[0],
            &[],
            &[cb0, cb1],
            &[EdgeFact::typed(ZirType::Int)],
            sp(),
        )?;
        b.set_region_results(root, &[final_out[0]])?;

        let mut m = b.finish();
        let rep = sroa_loop_records(&mut m)?;
        assert_eq!(rep.gammas_split, 1);
        assert!(rep.record_gets_folded >= 2);
        Ok(())
    }

    #[test]
    fn defensive_malformed_and_slot_repr_conflict_paths() -> Res {
        let mut interner = Interner::new();
        let kx = interner.intern("x");
        let mut b = ModuleBuilder::new();
        let (fid, root, pv) = b.begin_function(
            interner.intern("sroa_def"),
            &[p(EdgeFact::typed(ZirType::Bool)), p(iv(1, 5))],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let rf = rec_fact(vec![(kx, ZirType::Int)]);
        let mut brs = Vec::new();
        for _ in 0..2 {
            let (br, bp) = b.create_region(RegionKind::GammaBranch, &[p(iv(1, 5))])?;
            let (_, kx_v) = b.emit_const(
                br,
                ConstVal::Atom(kx),
                EdgeFact::typed(ZirType::Atom(None)),
                sp(),
            )?;
            let (_, sum) = b.emit_prim(
                br,
                PrimOp::Add,
                &[bp[0], bp[0]],
                EdgeFact::typed(ZirType::Int),
                sp(),
            )?;
            let (_, r) = b.emit_prim(br, PrimOp::RecordMake, &[kx_v, sum], rf.clone(), sp())?;
            b.set_region_results(br, &[r])?;
            brs.push(br);
        }
        let (_, g1) = b.emit_gamma(root, pv[0], &[pv[1]], &brs, std::slice::from_ref(&rf), sp())?;
        let (_, gx1) = b.emit_prim(
            root,
            PrimOp::RecordGet(kx),
            &[g1[0]],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        let (b2a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, kx2) = b.emit_const(
            b2a,
            ConstVal::Atom(kx),
            EdgeFact::typed(ZirType::Atom(None)),
            sp(),
        )?;
        let (_, r2) = b.emit_prim(b2a, PrimOp::RecordMake, &[kx2, pv[1]], rf.clone(), sp())?;
        b.set_region_results(b2a, &[r2, r2])?;
        let (_, g2) = b.emit_gamma(root, pv[0], &[], &[b2a], &[rf], sp())?;
        let (_, gx2) = b.emit_prim(
            root,
            PrimOp::RecordGet(kx),
            &[g2[0]],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        let (_, out) = b.emit_prim(
            root,
            PrimOp::Add,
            &[gx1, gx2],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        b.set_region_results(root, &[out])?;
        let mut m = b.finish();
        let rep = sroa_loop_records_validated(&mut m);
        assert_eq!(rep.gammas_split, 1);
        let mut b2 = ModuleBuilder::new();
        let (f2, r2, pv2) = b2.begin_function(interner.intern("d2"), &[p(iv(1, 5))], true, sp())?;
        b2.set_entry(f2);
        let (_, kx_v) = b2.emit_const(
            r2,
            ConstVal::Atom(kx),
            EdgeFact::typed(ZirType::Atom(None)),
            sp(),
        )?;
        let rf2 = rec_fact(vec![(kx, ZirType::Int)]);
        let (_, rec) = b2.emit_prim(r2, PrimOp::RecordMake, &[kx_v, pv2[0]], rf2, sp())?;
        let (g_bad, _) = b2.emit_gamma(r2, pv2[0], &[], &[], &[], sp())?;
        b2.set_region_results(r2, &[rec])?;
        let mut m2 = b2.finish();
        m2.regions.get_mut(r2).expect("r2").nodes.push(NodeId(999));
        let span_idx = u32::try_from(m2.region_pool.len()).unwrap_or(0);
        m2.region_pool.push(RegionId(999));
        m2.nodes.get_mut(g_bad).expect("g_bad").kind = NodeKind::Gamma {
            branches: IdSpan::new(span_idx, 1),
        };
        let rep2 = sroa_loop_records_validated(&mut m2);
        assert!(!rep2.changed());
        assert_eq!(count_uses_in_subtree(&m2, RegionId(999), ValueId(0)), 0);
        assert_eq!(count_uses_in_subtree(&m2, r2, ValueId(0)), 2);
        Ok(())
    }
}

mod o3_f32_and_intrinsic_vec_tests {
    use crate::{
        AccumulatorSide, AlgebraicProps, CanonicalF32Tree, FoldCarrier, FoldIdentity, FoldPlan,
        FoldPlanError, FoldPolicy, MonoidOp, MonoidSpec, fold_f32,
    };
    use std::error::Error;
    type TestRes = Result<(), Box<dyn Error>>;
    #[test]
    fn cov_fold_plan_f32_full_matrix() -> TestRes {
        let mut tree = CanonicalF32Tree::new(|a, b| a + b);
        assert!(tree.is_empty() && tree.finish().is_none());
        for i in 1..=7 {
            tree.push(i as f32);
        }
        assert!(!tree.is_empty() && tree.len() == 7 && tree.finish() == Some(28.0));

        let mk = |op, carrier, policy| FoldPlan {
            spec: MonoidSpec {
                op,
                carrier,
                identity: FoldIdentity::IntZero,
                props: AlgebraicProps {
                    associative: false,
                    commutative: true,
                    idempotent: false,
                    exact: false,
                },
            },
            policy,
            side: AccumulatorSide::Left,
            init_is_identity: false,
        };
        assert!(matches!(
            fold_f32(
                &mk(MonoidOp::Add, FoldCarrier::F64, FoldPolicy::CanonicalTree),
                &[],
                None
            ),
            Err(FoldPlanError::CarrierMismatch { .. })
        ));
        assert!(matches!(
            fold_f32(
                &mk(
                    MonoidOp::BitXor,
                    FoldCarrier::F32,
                    FoldPolicy::CanonicalTree
                ),
                &[],
                None
            ),
            Err(FoldPlanError::UnsupportedCombiner { .. })
        ));
        for pol in [FoldPolicy::ExactAccumulator, FoldPolicy::CompensatedFloat] {
            assert!(matches!(
                fold_f32(&mk(MonoidOp::Add, FoldCarrier::F32, pol), &[1.0], None),
                Err(FoldPlanError::PolicyRejected { .. })
            ));
        }
        for pol in [
            FoldPolicy::LeftToRight,
            FoldPolicy::CanonicalTree,
            FoldPolicy::UnorderedAssociative,
        ] {
            assert_eq!(
                fold_f32(
                    &mk(MonoidOp::Add, FoldCarrier::F32, pol),
                    &[1.0, 2.0, 3.0],
                    Some(4.0)
                )?,
                Some(10.0)
            );
            assert_eq!(
                fold_f32(&mk(MonoidOp::Add, FoldCarrier::F32, pol), &[], None)?.map(f32::to_bits),
                Some((-0.0_f32).to_bits())
            );
            let f = |op, xs: &[f32], init| fold_f32(&mk(op, FoldCarrier::F32, pol), xs, init);
            assert_eq!(f(MonoidOp::Add, &[], Some(5.0))?, Some(5.0));
            assert_eq!(f(MonoidOp::Mul, &[2.0, 3.0], None)?, Some(6.0));
            assert_eq!(f(MonoidOp::Mul, &[], None)?, Some(1.0));
            assert_eq!(f(MonoidOp::Min, &[], None)?, None);
            assert_eq!(f(MonoidOp::Max, &[], None)?, None);
            assert_eq!(f(MonoidOp::Min, &[0.0, -0.0, 2.0, -1.0], None)?, Some(-1.0));
            assert_eq!(
                f(MonoidOp::Min, &[0.0, -0.0], None)?.map(f32::to_bits),
                Some((-0.0_f32).to_bits())
            );
            assert!(f(MonoidOp::Min, &[1.0, f32::NAN], None)?.is_some_and(f32::is_nan));
            assert_eq!(f(MonoidOp::Max, &[-0.0, 0.0, -2.0, 3.0], None)?, Some(3.0));
            assert_eq!(
                f(MonoidOp::Max, &[-0.0, 0.0], None)?.map(f32::to_bits),
                Some(0.0_f32.to_bits())
            );
            assert!(f(MonoidOp::Max, &[f32::NAN, 1.0], None)?.is_some_and(f32::is_nan));
        }
        Ok(())
    }
}

#[test]
fn bv_peephole_bit_bound_helpers_and_edges() {
    use crate::bv_peephole as bv;
    assert_eq!(bv::is_low_bit_mask(0), Some(0));
    assert_eq!(bv::is_low_bit_mask(0x7f), Some(7));
    assert_eq!(bv::is_low_bit_mask(i64::MAX), Some(63));
    assert_eq!(bv::is_low_bit_mask(-1), None);
    assert_eq!(bv::is_low_bit_mask(6), None);
    assert_eq!(bv::pow2_shift_nonneg(1), Some(0));
    assert_eq!(bv::pow2_shift_nonneg(1 << 62), Some(62));
    assert_eq!(bv::pow2_shift_nonneg(0), None);
    assert_eq!(bv::pow2_shift_nonneg(i64::MIN), None);
    assert_eq!(bv::nonneg_interval_bit_bounds(8, 11), Some((8, 11)));
    assert_eq!(bv::nonneg_interval_bit_bounds(5, 5), Some((5, 5)));
    assert_eq!(bv::nonneg_interval_bit_bounds(-1, 5), None);
    assert_eq!(bv::nonneg_interval_bit_bounds(5, 4), None);
    assert!(bv::can_elide_nonneg_mask(0, 255, 0xff));
    assert!(!bv::can_elide_nonneg_mask(0, 256, 0xff));
    assert!(!bv::can_elide_nonneg_mask(-1, 7, 0xff));
    assert!(!bv::can_elide_nonneg_mask(0, 7, -1));
    assert_eq!(bv::combine_shift_amounts(3, 4), Some(7));
    assert_eq!(bv::combine_shift_amounts(32, 32), None);
    assert_eq!(bv::combine_shift_amounts(-1, 4), None);
    assert_eq!(bv::bitand_zero_static(0, 0x7f, 0x80), Some(true));
    assert_eq!(bv::bitand_zero_static(0x80, 0xff, 0x80), Some(false));
    assert_eq!(bv::bitand_zero_static(0, 0xff, 0x80), None);
    assert_eq!(bv::bitand_zero_static(0, 10, 0), Some(true));
    assert_eq!(bv::bitand_zero_static(0, 10, -1), None);
}

#[test]
fn bv_peephole_rewrites_and_negative_soundness() -> Res {
    let (mut it, mut b) = (Interner::new(), ModuleBuilder::new());
    let iv = |l: i64, h: i64| {
        int_fact().with_domain(DomainSummary::from_interval(IntInterval::closed(
            l.into(),
            h.into(),
        )))
    };
    let ps = [
        ParamSpec::new(iv(0, 1000)),
        ParamSpec::new(iv(-50, 50)),
        ParamSpec::new(iv(0, 255)),
        ParamSpec::new(iv(0, 0x7f)),
    ];
    let (fid, r, pv) = b.begin_function(it.intern("peep"), &ps, true, sp())?;
    b.set_entry(fid);
    let (x, neg, byte, lo7) = (pv[0], pv[1], pv[2], pv[3]);
    let mut kc = |k: i64| {
        b.emit_const(r, ConstVal::Int(k.into()), int_fact(), sp())
            .map(|(_, v)| v)
    };
    let (c0, c1, c3, c4, c16) = (kc(0)?, kc(1)?, kc(3)?, kc(4)?, kc(16)?);
    let (c55, cff, c0f, c80, c7f) = (kc(0x55)?, kc(0xff)?, kc(0x0f)?, kc(0x80)?, kc(0x7f)?);
    let (n_mod, _) = b.emit_prim(r, PrimOp::Mod, &[x, c16], int_fact(), sp())?;
    let (n_div, _) = b.emit_prim(r, PrimOp::Div, &[x, c16], int_fact(), sp())?;
    let (n_nmod, _) = b.emit_prim(r, PrimOp::Mod, &[neg, c16], int_fact(), sp())?;
    let (n_ndiv, _) = b.emit_prim(r, PrimOp::Div, &[neg, c16], int_fact(), sp())?;
    let eff = int_fact().with_purity(Purity::Impure);
    let (n_div0, _) = b.emit_prim(r, PrimOp::Div, &[x, c0], eff, sp())?;
    let (_, v_dead) = b.emit_prim(r, PrimOp::BitAnd, &[byte, cff], int_fact(), sp())?;
    let (_, v_m1) = b.emit_prim(r, PrimOp::BitAnd, &[x, cff], int_fact(), sp())?;
    let (n_m2, _) = b.emit_prim(r, PrimOp::BitAnd, &[v_m1, c0f], int_fact(), sp())?;
    let (_, v_x1) = b.emit_prim(r, PrimOp::BitXor, &[x, c55], int_fact(), sp())?;
    let (_, v_x2) = b.emit_prim(r, PrimOp::BitXor, &[v_x1, c55], int_fact(), sp())?;
    let (_, v_s1) = b.emit_prim(r, PrimOp::Shr, &[x, c3], int_fact(), sp())?;
    let (n_s2, _) = b.emit_prim(r, PrimOp::Shr, &[v_s1, c4], int_fact(), sp())?;
    let (_, v_disj) = b.emit_prim(r, PrimOp::BitAnd, &[byte, c7f], int_fact(), sp())?;
    let (n_zero, _) = b.emit_prim(r, PrimOp::BitAnd, &[v_disj, c80], int_fact(), sp())?;
    let (_, v_mask) = b.emit_prim(r, PrimOp::BitAnd, &[lo7, c80], int_fact(), sp())?;
    let bf = EdgeFact::typed(ZirType::Bool);
    let (n_eqz, _) = b.emit_prim(r, PrimOp::Eq, &[v_mask, c0], bf, sp())?;
    let (_, v_not) = b.emit_prim(r, PrimOp::BitNot, &[byte], int_fact(), sp())?;
    let (_, v_nshr) = b.emit_prim(r, PrimOp::Shr, &[neg, c1], int_fact(), sp())?;
    b.set_region_results(r, &[v_dead, v_x2, v_not, v_nshr])?;
    let mut m = b.finish();
    assert!(propagate_int_intervals_validated(&mut m) >= 10);
    let k = |nid| m.nodes.get(nid).map(|n| n.kind);
    assert_eq!(k(n_mod), Some(NodeKind::Prim(PrimOp::BitAnd)));
    assert_eq!(k(n_div), Some(NodeKind::Prim(PrimOp::Shr)));
    assert_eq!(k(n_nmod), Some(NodeKind::Prim(PrimOp::Mod)));
    assert_eq!(k(n_ndiv), Some(NodeKind::Prim(PrimOp::Div)));
    assert_eq!(k(n_div0), Some(NodeKind::Prim(PrimOp::Div)));
    assert_eq!(k(n_m2), Some(NodeKind::Prim(PrimOp::BitAnd)));
    assert_eq!(k(n_s2), Some(NodeKind::Prim(PrimOp::Shr)));
    assert!(matches!(k(n_zero), Some(NodeKind::Const(_))));
    assert!(matches!(k(n_eqz), Some(NodeKind::Const(_))));
    assert_eq!(
        m.regions.get(r).map(|rg| (rg.results[0], rg.results[1])),
        Some((byte, x))
    );
    assert_eq!(zir_int_closed_i128(&m, v_not), Some((-256, -1)));
    assert_eq!(zir_int_closed_i128(&m, v_nshr), Some((-25, 25)));
    Ok(())
}
