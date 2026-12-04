#![forbid(unsafe_code)]
//! `#1077` soundness regression suite for ZIR-bound termination verification (`R4-R2-T2`):
//! 1. `@preallocated` forged output `EdgeFact` (`1a`), `Shl`/bitwise `BigInt` (`1b`),
//!    and forged `finite_set`/`congruence` skipping inductive GFP (`1c`).
//! 2. `Theta` `FiniteFix` join-chain/`MapSet`/unbound-`FixEq`/global-invariance (`2a`),
//!    `FiniteFor`/`FiniteCombinator` cross-path oscillation (`2b`), `ArraySet`->`ArrayGet`
//!    aliasing & dynamic-index clobber (`2c`), multi-`Gamma` output conflation & 3-branch
//!    `Gamma` guards (`2d`).
//! 3. Structural `is_verified_euler_driver` (`3a`) and `@preallocated` Euler-driver
//!    non-exemption (`3b`).

use std::error::Error;

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::termination::build_guarded_linear_decrease_witness;
use zed_verify::{
    CombinatorSiteWitness, FixHeightWitness, LoopWitnessKind, SlotNumericWitness, TermCallEdge,
    TermEdgeOrigin, TermSizeEdge, TermSizeRel, TerminationCert, TerminationMemberSpec,
    TerminationProofWitness, TerminationSccCert, TerminationVerifyError, VerifiedCalleeContext,
    ZirTerminationContext, verify_termination_cert_against_zir,
};
use zed_zir::{
    ApplyTarget, Congruence, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder,
    ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;
type VRes = Result<ValueId, Box<dyn Error>>;

fn member(name: &str, param_count: u32) -> TerminationMemberSpec {
    TerminationMemberSpec {
        name: name.to_owned(),
        param_count,
        own_frame_bytes: 32,
        has_heap_alloc: false,
        has_combinator_alloc: false,
        has_negative_mu_call: false,
        has_indirect_call: false,
        external_callees: Vec::new(),
    }
}

fn cert(
    name: &str,
    params: u32,
    edges: Vec<TermCallEdge>,
    proof: TerminationProofWitness,
    prealloc: bool,
) -> TerminationCert {
    TerminationCert::new(TerminationSccCert {
        scc_id: 100,
        members: vec![member(name, params)],
        call_edges: edges,
        proof,
        claim_preallocated: prealloc,
        claimed_static_bytes: prealloc.then_some(32),
    })
}

fn pspecs(fs: &[&EdgeFact]) -> Vec<ParamSpec> {
    fs.iter().map(|&f| ParamSpec::new(f.clone())).collect()
}

fn ap1(b: &mut ModuleBuilder, r: RegionId, t: ApplyTarget, i: &[ValueId], f: &EdgeFact) -> VRes {
    Ok(
        b.emit_apply(r, t, i, std::slice::from_ref(f), Span::synthetic())?
            .1[0],
    )
}
fn prim(b: &mut ModuleBuilder, r: RegionId, op: PrimOp, i: &[ValueId], f: &EdgeFact) -> VRes {
    Ok(b.emit_prim(r, op, i, f.clone(), Span::synthetic())?.1)
}
fn ci_v(b: &mut ModuleBuilder, r: RegionId, n: i64) -> VRes {
    let f = EdgeFact::typed(ZirType::Int);
    Ok(
        b.emit_const(r, ConstVal::Int(Int::from(n)), f, Span::synthetic())?
            .1,
    )
}

fn ci(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::from_interval(IntInterval::closed(
            Int::from(lo),
            Int::from(hi),
        ))),
        ..EdgeFact::default()
    }
}

fn assert_mismatch(c: &TerminationCert, m: &ZirModule, int: &Interner) {
    let err = verify_termination_cert_against_zir(c, m, int).err();
    assert!(
        matches!(err, Some(TerminationVerifyError::ZirBindingMismatch { .. })),
        "expected ZirBindingMismatch, got {err:?}"
    );
}

#[test]
fn preallocated_rejects_forged_output_ty_shl_bitwise_and_forged_finite_set_gfp() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut int = Interner::new();

    // 1a. Forged F64 output EdgeFact on Int*Int and Str+Str MUST be rejected; F64^Int accepted.
    for (nm, in_f, op, out_f, expect_ok) in [
        ("forged_mul_f64", &int_f, PrimOp::Mul, &f64_f, false),
        ("forged_str_add_f64", &str_f, PrimOp::Add, &f64_f, false),
        ("ok_f64_pow_int", &f64_f, PrimOp::Pow, &f64_f, true),
    ] {
        let mut b = ModuleBuilder::new();
        let ps = if matches!(op, PrimOp::Pow) {
            pspecs(&[in_f, &int_f])
        } else {
            pspecs(&[in_f, in_f])
        };
        let (_, bd, p) = b.begin_function(int.intern(nm), &ps, true, sp)?;
        let (_, v) = b.emit_prim(bd, op, &[p[0], p[1]], out_f.clone(), sp)?;
        b.set_region_results(bd, &[v])?;
        let c = cert(nm, 2, Vec::new(), TerminationProofWitness::Acyclic, true);
        if expect_ok {
            assert!(
                verify_termination_cert_against_zir(&c, &b.finish(), &int)?.verified_preallocated
            );
        } else {
            assert_mismatch(&c, &b.finish(), &int);
        }
    }

    // 1b. Shl overflow (`1 << 2000`, `2 << 62`), negative Shr, unbounded bitwise MUST fail;
    //     proved i64 Shl/Shr/BitAnd/BitOr/BitXor/BitNot MUST pass.
    for (nm, a_f, b_f, op, expect_ok) in [
        ("shl_2000", ci(1, 1), ci(2000, 2000), PrimOp::Shl, false),
        ("shl_ovf62", ci(2, 2), ci(62, 62), PrimOp::Shl, false),
        ("shl_neg", ci(1, 1), ci(-1, 1), PrimOp::Shl, false),
        ("shl_ok", ci(-1, 1), ci(0, 62), PrimOp::Shl, true),
        ("shr_neg", ci(8, 16), ci(-1, 2), PrimOp::Shr, false),
        ("shr_ok", ci(8, 16), ci(1, 2), PrimOp::Shr, true),
        (
            "bitand_unb",
            int_f.clone(),
            ci(0, 255),
            PrimOp::BitAnd,
            false,
        ),
        (
            "bitor_unb",
            int_f.clone(),
            int_f.clone(),
            PrimOp::BitOr,
            false,
        ),
        (
            "bitxor_unb",
            int_f.clone(),
            int_f.clone(),
            PrimOp::BitXor,
            false,
        ),
        ("bitand_ok", ci(0, 255), ci(0, 255), PrimOp::BitAnd, true),
        ("bitor_ok", ci(0, 255), ci(0, 255), PrimOp::BitOr, true),
        ("bitxor_ok", ci(-10, 10), ci(0, 15), PrimOp::BitXor, true),
    ] {
        let mut b = ModuleBuilder::new();
        let ps = [ParamSpec::new(a_f), ParamSpec::new(b_f)];
        let (_, bd, p) = b.begin_function(int.intern(nm), &ps, true, sp)?;
        let (_, v) = b.emit_prim(bd, op, &[p[0], p[1]], int_f.clone(), sp)?;
        b.set_region_results(bd, &[v])?;
        let c = cert(nm, 2, Vec::new(), TerminationProofWitness::Acyclic, true);
        if expect_ok {
            assert!(
                verify_termination_cert_against_zir(&c, &b.finish(), &int)?.verified_preallocated
            );
        } else {
            assert_mismatch(&c, &b.finish(), &int);
        }
    }
    for (nm, a_f, expect_ok) in [
        ("bitnot_unb", int_f.clone(), false),
        ("bitnot_ok", ci(i64::MIN, i64::MAX), true),
    ] {
        let mut b = ModuleBuilder::new();
        let (_, bd, p) = b.begin_function(int.intern(nm), &[ParamSpec::new(a_f)], true, sp)?;
        let (_, v) = b.emit_prim(bd, PrimOp::BitNot, &[p[0]], int_f.clone(), sp)?;
        b.set_region_results(bd, &[v])?;
        let c = cert(nm, 1, Vec::new(), TerminationProofWitness::Acyclic, true);
        assert_eq!(
            verify_termination_cert_against_zir(&c, &b.finish(), &int).is_ok(),
            expect_ok
        );
    }

    // 1c. Forged finite_set & forged singleton congruence on recursive `f(x)` calling `f(x * x)`
    //     MUST NOT skip inductive GFP and MUST be rejected under @preallocated!
    let fs_f = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            finite_set: Some(vec![Int::from(0), Int::from(10)]),
            ..DomainSummary::default()
        }),
        ..EdgeFact::default()
    };
    let cg_f = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            congruence: Some(Congruence {
                rem: Int::from(3),
                modulus: Int::zero(),
            }),
            ..DomainSummary::default()
        }),
        ..EdgeFact::default()
    };
    for (nm, p_f) in [("forged_fs_rec", fs_f), ("forged_cg_rec", cg_f)] {
        let mut b = ModuleBuilder::new();
        let (fid, bd, p) = b.begin_function(int.intern(nm), &[ParamSpec::new(p_f)], true, sp)?;
        let (_, z0) = b.emit_const(bd, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let (_, le0) = b.emit_prim(bd, PrimOp::Le, &[p[0], z0], bool_f.clone(), sp)?;
        let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, ret0) = b.emit_const(bt, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        b.set_region_results(bt, &[ret0])?;
        let (bf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let sq = prim(&mut b, bf, PrimOp::Mul, &[p[0], p[0]], &int_f)?;
        let ao = ap1(&mut b, bf, ApplyTarget::Direct(fid), &[sq], &int_f)?;
        b.set_region_results(bf, &[ao])?;
        let (_, go) = b.emit_gamma(bd, le0, &[], &[bf, bt], std::slice::from_ref(&int_f), sp)?;
        b.set_region_results(bd, &[go[0]])?;
        let c = cert(
            nm,
            1,
            vec![TermCallEdge {
                caller: 0,
                callee: 0,
                edges: Vec::new(),
                is_tail_call: true,
                numeric_witnesses: Vec::new(),
            }],
            TerminationProofWitness::FuelBounded {
                fuel: 8,
                exhaust_atom: "fuelExhausted".to_owned(),
            },
            true,
        );
        assert_mismatch(&c, &b.finish(), &int);
    }
    Ok(())
}

fn fix_cert(name: &str, params: u32) -> TerminationCert {
    cert(
        name,
        params,
        Vec::new(),
        TerminationProofWitness::BoundedLoop {
            loops: vec![LoopWitnessKind::FiniteFix {
                height: FixHeightWitness::InvariantJoin {
                    invariant_operands: 1,
                },
            }],
        },
        false,
    )
}

#[test]
fn theta_finite_fix_rejects_chained_non_inv_mapset_unbound_fixeq_and_cross_path_reset() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let any_f = EdgeFact::unknown();
    let mut int = Interner::new();

    // 2a(i). Chained join `s1 = SetInsert(s, i); s2 = SetInsert(s1, 0)` with growing `i' = i + 1`
    //        AND non-invariant local expression `i * i` MUST fail!
    for (nm, use_local_expr) in [("fix_chain_bad", false), ("fix_local_dep_bad", true)] {
        let mut b = ModuleBuilder::new();
        let ps = [ParamSpec::new(any_f.clone()), ParamSpec::new(int_f.clone())];
        let (_, bd, p) = b.begin_function(int.intern(nm), &ps, true, sp)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &ps)?;
        let (_, c0) = b.emit_const(tb, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let elem = if use_local_expr {
            prim(&mut b, tb, PrimOp::Mul, &[tp[1], tp[1]], &int_f)?
        } else {
            tp[1]
        };
        let (_, s1) = b.emit_prim(tb, PrimOp::SetInsert, &[tp[0], elem], any_f.clone(), sp)?;
        let (_, s2) = b.emit_prim(tb, PrimOp::SetInsert, &[s1, c0], any_f.clone(), sp)?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[1], c1], int_f.clone(), sp)?;
        let (_, ne) = b.emit_prim(tb, PrimOp::Ne, &[s2, tp[0]], bool_f.clone(), sp)?;
        b.set_region_results(tb, &[ne, s2, ni])?;
        let (_, to) = b.emit_theta(bd, tb, &p, &[any_f.clone(), int_f.clone()], sp)?;
        b.set_region_results(bd, &[to[0]])?;
        assert_mismatch(&fix_cert(nm, 2), &b.finish(), &int);
    }

    // 2a(ii). `MapSet(m, Const(0), i)` with growing value `i' = i + 1` MUST fail; invariant `k,v` passes.
    for (nm, inv_val, expect_ok) in [("fix_map_bad", false, false), ("fix_map_ok", true, true)] {
        let mut b = ModuleBuilder::new();
        let ps = [ParamSpec::new(any_f.clone()), ParamSpec::new(int_f.clone())];
        let (_, bd, p) = b.begin_function(int.intern(nm), &ps, true, sp)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &ps)?;
        let (_, c0) = b.emit_const(tb, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let (_, m1) = b.emit_prim(tb, PrimOp::MapSet, &[tp[0], c0, tp[1]], any_f.clone(), sp)?;
        let ni = if inv_val {
            tp[1]
        } else {
            prim(&mut b, tb, PrimOp::Add, &[tp[1], c1], &int_f)?
        };
        let (_, ne) = b.emit_prim(tb, PrimOp::Ne, &[m1, tp[0]], bool_f.clone(), sp)?;
        b.set_region_results(tb, &[ne, m1, ni])?;
        let (_, to) = b.emit_theta(bd, tb, &p, &[any_f.clone(), int_f.clone()], sp)?;
        b.set_region_results(bd, &[to[0]])?;
        assert_eq!(
            verify_termination_cert_against_zir(&fix_cert(nm, 2), &b.finish(), &int).is_ok(),
            expect_ok
        );
    }

    // 2a(iii). `FixEq` comparing unused temp `s_tmp = SetInsert(s, 1)` while returning unchanged `s`!
    {
        let mut b = ModuleBuilder::new();
        let ps = [ParamSpec::new(any_f.clone()), ParamSpec::new(any_f.clone())];
        let (_, bd, p) = b.begin_function(int.intern("fix_unbound_eq"), &ps, true, sp)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &ps)?;
        let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let (_, s_tmp) = b.emit_prim(tb, PrimOp::SetInsert, &[tp[0], c1], any_f.clone(), sp)?;
        let (_, o_upd) = b.emit_prim(tb, PrimOp::SetInsert, &[tp[1], c1], any_f.clone(), sp)?;
        let (_, ne) = b.emit_prim(tb, PrimOp::Ne, &[s_tmp, tp[0]], bool_f.clone(), sp)?;
        b.set_region_results(tb, &[ne, tp[0], o_upd])?;
        let (_, to) = b.emit_theta(bd, tb, &p, &[any_f.clone(), any_f.clone()], sp)?;
        b.set_region_results(bd, &[to[0]])?;
        assert_mismatch(&fix_cert("fix_unbound_eq", 2), &b.finish(), &int);
    }

    // 2a(iv). Per-path `inv_params` mismatch: Path 0 joins `x` (invariant on Path 0), Path 1 increments `x`!
    {
        let mut b = ModuleBuilder::new();
        let ps = pspecs(&[&any_f, &int_f, &bool_f]);
        let (_, bd, p) = b.begin_function(int.intern("fix_per_path_inv"), &ps, true, sp)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &ps)?;
        let out_f = [bool_f.clone(), any_f.clone(), int_f.clone(), bool_f.clone()];
        let (b0, p0) = b.create_region(RegionKind::GammaBranch, &ps)?;
        let (_, s0) = b.emit_prim(b0, PrimOp::SetInsert, &[p0[0], p0[1]], any_f.clone(), sp)?;
        let (_, ne0) = b.emit_prim(b0, PrimOp::Ne, &[s0, p0[0]], bool_f.clone(), sp)?;
        b.set_region_results(b0, &[ne0, s0, p0[1], p0[2]])?;
        let (b1, p1) = b.create_region(RegionKind::GammaBranch, &ps)?;
        let (_, c0) = b.emit_const(b1, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let (_, c1) = b.emit_const(b1, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let (_, s1) = b.emit_prim(b1, PrimOp::SetInsert, &[p1[0], c0], any_f.clone(), sp)?;
        let (_, x1) = b.emit_prim(b1, PrimOp::Add, &[p1[1], c1], int_f.clone(), sp)?;
        let (_, ne1) = b.emit_prim(b1, PrimOp::Ne, &[s1, p1[0]], bool_f.clone(), sp)?;
        b.set_region_results(b1, &[ne1, s1, x1, p1[2]])?;
        let (_, go) = b.emit_gamma(tb, tp[2], &tp, &[b0, b1], &out_f, sp)?;
        b.set_region_results(tb, &go)?;
        let (_, to) = b.emit_theta(bd, tb, &p, &out_f[1..], sp)?;
        b.set_region_results(bd, &[to[0]])?;
        assert_mismatch(&fix_cert("fix_per_path_inv", 3), &b.finish(), &int);
    }

    // 2a(v). Cross-path carrier reset (Path 0 grows `s`/resets `t`, Path 1 grows `t`/resets `s`) rejected,
    //        whereas valid product-lattice monotone join (never resets) passes!
    for (nm, reset_other, expect_ok) in [
        ("fix_reset_bad", true, false),
        ("fix_product_ok", false, true),
    ] {
        let mut b = ModuleBuilder::new();
        let ps = pspecs(&[&any_f, &any_f, &bool_f]);
        let (_, bd, p) = b.begin_function(int.intern(nm), &ps, true, sp)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &ps)?;
        let out_f = [bool_f.clone(), any_f.clone(), any_f.clone(), bool_f.clone()];
        let mut brs = Vec::new();
        for (idx, val) in [(0_usize, 0_i64), (1, 1)] {
            let (br, bp) = b.create_region(RegionKind::GammaBranch, &ps)?;
            let c = ci_v(&mut b, br, val)?;
            let grow = prim(&mut b, br, PrimOp::SetInsert, &[bp[idx], c], &any_f)?;
            let oth = if reset_other {
                prim(&mut b, br, PrimOp::SetMake, &[], &any_f)?
            } else {
                bp[1 - idx]
            };
            let ne = prim(&mut b, br, PrimOp::Ne, &[grow, bp[idx]], &bool_f)?;
            let (s, t) = if idx == 0 { (grow, oth) } else { (oth, grow) };
            b.set_region_results(br, &[ne, s, t, bp[2]])?;
            brs.push(br);
        }
        let (_, go) = b.emit_gamma(tb, tp[2], &tp, &brs, &out_f, sp)?;
        b.set_region_results(tb, &go)?;
        let (_, to) = b.emit_theta(bd, tb, &p, &out_f[1..], sp)?;
        b.set_region_results(bd, &[to[0]])?;
        assert_eq!(
            verify_termination_cert_against_zir(&fix_cert(nm, 3), &b.finish(), &int).is_ok(),
            expect_ok
        );
    }

    // 2a(vi). Positive control: monotone join computed before Gamma and forwarded via Gamma params
    //         preserves `monotone_vals` + `val_alias` across branch entry and passes FiniteFix.
    {
        let mut b = ModuleBuilder::new();
        let ps = pspecs(&[&any_f, &bool_f]);
        let (_, bd, p) = b.begin_function(int.intern("fix_gamma_fwd_ok"), &ps, true, sp)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &ps)?;
        let c0 = ci_v(&mut b, tb, 0)?;
        let s1 = prim(&mut b, tb, PrimOp::SetInsert, &[tp[0], c0], &any_f)?;
        let ne = prim(&mut b, tb, PrimOp::Ne, &[s1, tp[0]], &bool_f)?;
        let gps = pspecs(&[&bool_f, &any_f, &bool_f]);
        let (b0, p0) = b.create_region(RegionKind::GammaBranch, &gps)?;
        b.set_region_results(b0, &[p0[0], p0[1], p0[2]])?;
        let (b1, p1) = b.create_region(RegionKind::GammaBranch, &gps)?;
        let (_, cf) = b.emit_const(b1, ConstVal::Bool(false), bool_f.clone(), sp)?;
        b.set_region_results(b1, &[cf, p1[1], p1[2]])?;
        let out_f = [bool_f.clone(), any_f.clone(), bool_f.clone()];
        let (_, go) = b.emit_gamma(tb, tp[1], &[ne, s1, tp[1]], &[b0, b1], &out_f, sp)?;
        b.set_region_results(tb, &go)?;
        let (_, to) = b.emit_theta(bd, tb, &p, &out_f[1..], sp)?;
        b.set_region_results(bd, &[to[0]])?;
        let fc = fix_cert("fix_gamma_fwd_ok", 2);
        assert!(verify_termination_cert_against_zir(&fc, &b.finish(), &int).is_ok());
    }

    // 2a(vii). `#1495` Residual 2a: ArraySlot ping-pong resetting arr[0]/arr[1] with `SetMake()`
    //          MUST fail `FiniteFix` (unknown write != Invariant); untouched sibling slot passes!
    for (nm, reset_other, expect_ok) in [
        ("fix_arr_pingpong_bad", true, false),
        ("fix_arr_product_ok", false, true),
    ] {
        let mut b = ModuleBuilder::new();
        let ps = pspecs(&[&any_f, &bool_f]);
        let (_, bd, p) = b.begin_function(int.intern(nm), &ps, true, sp)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &ps)?;
        let out_f = [bool_f.clone(), any_f.clone(), bool_f.clone()];
        let mut brs = Vec::new();
        for (grow_i, rst_i, next_fl) in [(0_i64, 1_i64, true), (1, 0, false)] {
            let (br, bp) = b.create_region(RegionKind::GammaBranch, &ps)?;
            let (_, ig) = b.emit_const(br, ConstVal::Int(Int::from(grow_i)), int_f.clone(), sp)?;
            let (_, ir) = b.emit_const(br, ConstVal::Int(Int::from(rst_i)), int_f.clone(), sp)?;
            let s0 = prim(&mut b, br, PrimOp::ArrayGet, &[bp[0], ig], &any_f)?;
            let s1 = prim(&mut b, br, PrimOp::SetInsert, &[s0, ig], &any_f)?;
            let a0 = prim(&mut b, br, PrimOp::ArraySet, &[bp[0], ig, s1], &any_f)?;
            let af = if reset_other {
                let emp = prim(&mut b, br, PrimOp::SetMake, &[], &any_f)?;
                prim(&mut b, br, PrimOp::ArraySet, &[a0, ir, emp], &any_f)?
            } else {
                a0
            };
            let ne = prim(&mut b, br, PrimOp::Ne, &[s1, s0], &bool_f)?;
            let (_, fl) = b.emit_const(br, ConstVal::Bool(next_fl), bool_f.clone(), sp)?;
            b.set_region_results(br, &[ne, af, fl])?;
            brs.push(br);
        }
        let (_, go) = b.emit_gamma(tb, tp[1], &tp, &brs, &out_f, sp)?;
        b.set_region_results(tb, &go)?;
        let (_, to) = b.emit_theta(bd, tb, &p, &[any_f.clone(), bool_f.clone()], sp)?;
        b.set_region_results(bd, &[to[0]])?;
        assert_eq!(
            verify_termination_cert_against_zir(&fix_cert(nm, 2), &b.finish(), &int).is_ok(),
            expect_ok
        );
    }
    Ok(())
}

#[test]
fn theta_rejects_oscillation_array_aliasing_dynamic_clobber_and_gamma_conflation() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let any_f = EdgeFact::unknown();
    let mut int = Interner::new();

    // 2b. 2-branch oscillating Theta (`i + 1` when flag==0 & i<10, `i - 1` when flag!=0 & i>0)
    //     MUST fail BOTH FiniteFor AND FiniteCombinator!
    {
        let mut b = ModuleBuilder::new();
        let ps = pspecs(&[&int_f, &bool_f]);
        let (_, bd, p) = b.begin_function(int.intern("osc_theta"), &ps, true, sp)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &ps)?;
        let out_f = [bool_f.clone(), int_f.clone(), bool_f.clone()];
        let (b0, p0) = b.create_region(RegionKind::GammaBranch, &ps)?;
        let (_, c10) = b.emit_const(b0, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
        let (_, c1) = b.emit_const(b0, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let (_, lt10) = b.emit_prim(b0, PrimOp::Lt, &[p0[0], c10], bool_f.clone(), sp)?;
        let (_, inc) = b.emit_prim(b0, PrimOp::Add, &[p0[0], c1], int_f.clone(), sp)?;
        let (_, fl_t) = b.emit_const(b0, ConstVal::Bool(true), bool_f.clone(), sp)?;
        b.set_region_results(b0, &[lt10, inc, fl_t])?;
        let (b1, p1) = b.create_region(RegionKind::GammaBranch, &ps)?;
        let (_, c0) = b.emit_const(b1, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let (_, c1b) = b.emit_const(b1, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let (_, gt0) = b.emit_prim(b1, PrimOp::Gt, &[p1[0], c0], bool_f.clone(), sp)?;
        let (_, dec) = b.emit_prim(b1, PrimOp::Sub, &[p1[0], c1b], int_f.clone(), sp)?;
        let (_, fl_f) = b.emit_const(b1, ConstVal::Bool(false), bool_f.clone(), sp)?;
        b.set_region_results(b1, &[gt0, dec, fl_f])?;
        let (_, go) = b.emit_gamma(tb, tp[1], &tp, &[b0, b1], &out_f, sp)?;
        b.set_region_results(tb, &go)?;
        let (_, to) = b.emit_theta(bd, tb, &p, &[int_f.clone(), bool_f.clone()], sp)?;
        b.set_region_results(bd, &[to[0]])?;
        let m = b.finish();
        let c_for = cert(
            "osc_theta",
            2,
            Vec::new(),
            TerminationProofWitness::BoundedLoop {
                loops: vec![LoopWitnessKind::FiniteFor {
                    domain_is_finite: true,
                }],
            },
            false,
        );
        let c_comb = cert(
            "osc_theta",
            2,
            Vec::new(),
            TerminationProofWitness::FiniteCombinator {
                sites: vec![CombinatorSiteWitness {
                    is_finite_receiver: true,
                    body_is_total: true,
                }],
            },
            false,
        );
        assert_mismatch(&c_for, &m, &int);
        assert_mismatch(&c_comb, &m, &int);
    }

    // 2c(i). `ArraySet(arr, 0, x + 100); v = ArrayGet(arr1, 0); ArraySet(arr1, 0, v - 1)` -> x + 99 (MUST fail!).
    // 2c(ii). `ArraySet(arr, 0, x - 1); ArraySet(arr1, dyn_k, x + 100)` dynamic-index clobber (MUST fail!).
    let num_loop_cert = |nm: &str, params: u32| {
        cert(
            nm,
            params,
            Vec::new(),
            TerminationProofWitness::BoundedLoop {
                loops: vec![LoopWitnessKind::NumericVariant {
                    initialized: true,
                    not_shadowed: true,
                    floor_bound: Int::zero(),
                    witness: Box::new(build_guarded_linear_decrease_witness(
                        &Int::zero(),
                        &Int::one(),
                        &Int::one(),
                    )),
                }],
            },
            false,
        )
    };
    {
        let mut b = ModuleBuilder::new();
        let (_, bd, p) =
            b.begin_function(int.intern("arr_stale_get"), &pspecs(&[&any_f]), true, sp)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &pspecs(&[&any_f]))?;
        let (i0, c100, c1) = (
            ci_v(&mut b, tb, 0)?,
            ci_v(&mut b, tb, 100)?,
            ci_v(&mut b, tb, 1)?,
        );
        let x = prim(&mut b, tb, PrimOp::ArrayGet, &[tp[0], i0], &int_f)?;
        let gt0 = prim(&mut b, tb, PrimOp::Gt, &[x, i0], &bool_f)?;
        let xp100 = prim(&mut b, tb, PrimOp::Add, &[x, c100], &int_f)?;
        let a1 = prim(&mut b, tb, PrimOp::ArraySet, &[tp[0], i0, xp100], &any_f)?;
        let v = prim(&mut b, tb, PrimOp::ArrayGet, &[a1, i0], &int_f)?;
        let vm1 = prim(&mut b, tb, PrimOp::Sub, &[v, c1], &int_f)?;
        let a2 = prim(&mut b, tb, PrimOp::ArraySet, &[a1, i0, vm1], &any_f)?;
        b.set_region_results(tb, &[gt0, a2])?;
        let (_, to) = b.emit_theta(bd, tb, &p, std::slice::from_ref(&any_f), sp)?;
        b.set_region_results(bd, &[to[0]])?;
        assert_mismatch(&num_loop_cert("arr_stale_get", 1), &b.finish(), &int);
    }
    {
        let mut b = ModuleBuilder::new();
        let ps = pspecs(&[&any_f, &int_f]);
        let (_, bd, p) = b.begin_function(int.intern("arr_dyn_clobber"), &ps, true, sp)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &ps)?;
        let (i0, c1, c100) = (
            ci_v(&mut b, tb, 0)?,
            ci_v(&mut b, tb, 1)?,
            ci_v(&mut b, tb, 100)?,
        );
        let x = prim(&mut b, tb, PrimOp::ArrayGet, &[tp[0], i0], &int_f)?;
        let gt0 = prim(&mut b, tb, PrimOp::Gt, &[x, i0], &bool_f)?;
        let xm1 = prim(&mut b, tb, PrimOp::Sub, &[x, c1], &int_f)?;
        let xp100 = prim(&mut b, tb, PrimOp::Add, &[x, c100], &int_f)?;
        let a1 = prim(&mut b, tb, PrimOp::ArraySet, &[tp[0], i0, xm1], &any_f)?;
        let a2 = prim(&mut b, tb, PrimOp::ArraySet, &[a1, tp[1], xp100], &any_f)?;
        b.set_region_results(tb, &[gt0, a2, tp[1]])?;
        let (_, to) = b.emit_theta(bd, tb, &p, &[any_f.clone(), int_f.clone()], sp)?;
        b.set_region_results(bd, &[to[0]])?;
        assert_mismatch(&num_loop_cert("arr_dyn_clobber", 2), &b.finish(), &int);
    }
    // 2c(iii). `#1495` Residual 2c: `ArraySet(arr, 0, x + 100)` -> Gamma -> `LoadParam(0)` -> `ArrayGet(0)`
    //          MUST preserve `arr_writes` through `copy_val_state` so `v - 1` is `x + 99`, NOT `x - 1`!
    {
        let mut b = ModuleBuilder::new();
        let ap = pspecs(&[&any_f]);
        let (_, bd, p) = b.begin_function(int.intern("arr_lp_stale_get"), &ap, true, sp)?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &ap)?;
        let (i0, c100) = (ci_v(&mut b, tb, 0)?, ci_v(&mut b, tb, 100)?);
        let x = prim(&mut b, tb, PrimOp::ArrayGet, &[tp[0], i0], &int_f)?;
        let gt0 = prim(&mut b, tb, PrimOp::Gt, &[x, i0], &bool_f)?;
        let xp100 = prim(&mut b, tb, PrimOp::Add, &[x, c100], &int_f)?;
        let a1 = prim(&mut b, tb, PrimOp::ArraySet, &[tp[0], i0, xp100], &any_f)?;
        let (b0, p0) = b.create_region(RegionKind::GammaBranch, &ap)?;
        let (_, cf) = b.emit_const(b0, ConstVal::Bool(false), bool_f.clone(), sp)?;
        b.set_region_results(b0, &[cf, p0[0]])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &ap)?;
        let (_, arr_lp) = b.emit_load_param(b1, 0, any_f.clone(), sp)?;
        let (j0, c1) = (ci_v(&mut b, b1, 0)?, ci_v(&mut b, b1, 1)?);
        let v = prim(&mut b, b1, PrimOp::ArrayGet, &[arr_lp, j0], &int_f)?;
        let vm1 = prim(&mut b, b1, PrimOp::Sub, &[v, c1], &int_f)?;
        let a2 = prim(&mut b, b1, PrimOp::ArraySet, &[arr_lp, j0, vm1], &any_f)?;
        let (_, ct) = b.emit_const(b1, ConstVal::Bool(true), bool_f.clone(), sp)?;
        b.set_region_results(b1, &[ct, a2])?;
        let (_, go) = b.emit_gamma(
            tb,
            gt0,
            &[a1],
            &[b0, b1],
            &[bool_f.clone(), any_f.clone()],
            sp,
        )?;
        b.set_region_results(tb, &go)?;
        let (_, to) = b.emit_theta(bd, tb, &p, std::slice::from_ref(&any_f), sp)?;
        b.set_region_results(bd, &[to[0]])?;
        assert_mismatch(&num_loop_cert("arr_lp_stale_get", 1), &b.finish(), &int);
    }

    // 2d(i). Multi-Gamma output conflation (`results[0]` from G1, `results[1]` from G2 -> G2 increments!).
    {
        let mut b = ModuleBuilder::new();
        let ip = pspecs(&[&int_f]);
        let (_, bd, p) = b.begin_function(
            int.intern("gamma_conflate"),
            &pspecs(&[&int_f, &bool_f]),
            true,
            sp,
        )?;
        let (tb, tp) = b.create_region(RegionKind::ThetaBody, &ip)?;
        let (_, c0) = b.emit_const(tb, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let gt0 = prim(&mut b, tb, PrimOp::Gt, &[tp[0], c0], &bool_f)?;
        let (g1_0, gp1_0) = b.create_region(RegionKind::GammaBranch, &ip)?;
        let (_, c1a) = b.emit_const(g1_0, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let dec1 = prim(&mut b, g1_0, PrimOp::Sub, &[gp1_0[0], c1a], &int_f)?;
        let (_, t1) = b.emit_const(g1_0, ConstVal::Bool(true), bool_f.clone(), sp)?;
        b.set_region_results(g1_0, &[t1, dec1])?;
        let (g1_1, gp1_1) = b.create_region(RegionKind::GammaBranch, &ip)?;
        let (_, f1) = b.emit_const(g1_1, ConstVal::Bool(false), bool_f.clone(), sp)?;
        b.set_region_results(g1_1, &[f1, gp1_1[0]])?;
        let (_, g1_o) = b.emit_gamma(
            tb,
            gt0,
            &[tp[0]],
            &[g1_1, g1_0],
            &[bool_f.clone(), int_f.clone()],
            sp,
        )?;
        let (g2_0, gp2_0) = b.create_region(RegionKind::GammaBranch, &ip)?;
        let (_, c1b) = b.emit_const(g2_0, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let inc2 = prim(&mut b, g2_0, PrimOp::Add, &[gp2_0[0], c1b], &int_f)?;
        b.set_region_results(g2_0, &[inc2])?;
        let (g2_1, gp2_1) = b.create_region(RegionKind::GammaBranch, &ip)?;
        b.set_region_results(g2_1, &[gp2_1[0]])?;
        let (_, g2_o) = b.emit_gamma(
            tb,
            p[1],
            &[tp[0]],
            &[g2_0, g2_1],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(tb, &[g1_o[0], g2_o[0]])?;
        let (_, to) = b.emit_theta(bd, tb, &[p[0]], std::slice::from_ref(&int_f), sp)?;
        b.set_region_results(bd, &[to[0]])?;
        assert_mismatch(&num_loop_cert("gamma_conflate", 2), &b.finish(), &int);
    }

    // 2d(ii). 3-branch Gamma in recursive function MUST NOT apply binary boolean guard to branch 0/1!
    {
        let mut b = ModuleBuilder::new();
        let (fid, bd, p) =
            b.begin_function(int.intern("gamma3_rec"), &pspecs(&[&int_f]), true, sp)?;
        let (_, c0) = b.emit_const(bd, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let gt0 = prim(&mut b, bd, PrimOp::Gt, &[p[0], c0], &bool_f)?;
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(b0, &[c0])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c1) = b.emit_const(b1, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
        let dec = prim(&mut b, b1, PrimOp::Sub, &[p[0], c1], &int_f)?;
        let ao = ap1(&mut b, b1, ApplyTarget::Direct(fid), &[dec], &int_f)?;
        b.set_region_results(b1, &[ao])?;
        let (b2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(b2, &[c0])?;
        let (_, go) = b.emit_gamma(
            bd,
            gt0,
            &[],
            &[b0, b1, b2],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(bd, &[go[0]])?;
        let edge = TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::NumericDiff,
            }],
            is_tail_call: true,
            numeric_witnesses: vec![SlotNumericWitness {
                src_param: 0,
                dst_param: 0,
                witness: build_guarded_linear_decrease_witness(
                    &Int::zero(),
                    &Int::one(),
                    &Int::one(),
                ),
            }],
        };
        let c = cert(
            "gamma3_rec",
            1,
            vec![edge],
            TerminationProofWitness::NumericDescent {
                member_param: 0,
                lower_bound: Int::zero(),
            },
            false,
        );
        assert_mismatch(&c, &b.finish(), &int);
    }
    Ok(())
}

fn build_euler_module(
    int: &mut Interner,
    mode: &str,
) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let any_f = EdgeFact::unknown();
    let mut b = ModuleBuilder::new();

    // Helper 1: enter_fn(work, node) — real 2-branch Gamma pushing exit + subterm enter frames.
    let ep_s = pspecs(&[&any_f, &any_f]);
    let (enter_fid, eb, ep) =
        b.begin_function(int.intern("fold"), &ep_s, mode == "enter_exported", sp)?;
    // Helper 2: exit_fn(res, cb) — non-exported, acyclic; indirect callback allowed.
    let (exit_fid, xb, xp) = b.begin_function(int.intern("fold"), &ep_s, false, sp)?;
    if mode == "mutual_rec" || mode == "enter_indirect" {
        let tgt = if mode == "mutual_rec" {
            ApplyTarget::Direct(exit_fid)
        } else {
            ApplyTarget::Indirect
        };
        let ao = ap1(&mut b, eb, tgt, &[ep[0], ep[1]], &any_f)?;
        b.set_region_results(eb, &[ao])?;
    } else if mode == "bad_enter_push_grow" {
        let (_, c0) = b.emit_const(eb, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let w1 = prim(&mut b, eb, PrimOp::ArrayPush, &[ep[0], c0], &any_f)?;
        let w2 = prim(&mut b, eb, PrimOp::ArrayPush, &[w1, c0], &any_f)?;
        b.set_region_results(eb, &[w2])?;
    } else if mode == "bad_enter_non_subterm" {
        let (_, c0) = b.emit_const(eb, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
        let fr = prim(&mut b, eb, PrimOp::TupleMake, &[c0, c0, ep[1], c0], &any_f)?;
        let w1 = prim(&mut b, eb, PrimOp::ArrayPush, &[ep[0], fr], &any_f)?;
        b.set_region_results(eb, &[w1])?;
    } else {
        let c0 = ci_v(&mut b, eb, 0)?;
        let c1 = ci_v(&mut b, eb, 1)?;
        let pay0 = prim(&mut b, eb, PrimOp::AtomPayload, &[ep[1]], &any_f)?;
        let ex0 = prim(&mut b, eb, PrimOp::TupleMake, &[c1, c0, ep[1], c0], &any_f)?;
        let eg_s = pspecs(&[&any_f, &any_f, &any_f, &int_f, &any_f]);
        let (eg0, gp0) = b.create_region(RegionKind::GammaBranch, &eg_s)?;
        let (_, lw) = b.emit_load_param(eg0, 0, any_f.clone(), sp)?;
        let (_, ln) = b.emit_load_param(eg0, 1, any_f.clone(), sp)?;
        let w1 = prim(&mut b, eg0, PrimOp::ArrayPush, &[lw, gp0[4]], &any_f)?;
        let pay = prim(&mut b, eg0, PrimOp::AtomPayload, &[ln], &any_f)?;
        let ch = prim(&mut b, eg0, PrimOp::TupleGet(0), &[pay], &any_f)?;
        let en = prim(
            &mut b,
            eg0,
            PrimOp::TupleMake,
            &[gp0[3], c0, ch, c0],
            &any_f,
        )?;
        let w2 = prim(&mut b, eg0, PrimOp::ArrayPush, &[w1, en], &any_f)?;
        b.set_region_results(eg0, &[w2])?;
        let (eg1, gp1) = b.create_region(RegionKind::GammaBranch, &eg_s)?;
        let (p1, n1) = if mode == "bad_enter_gamma_grow" {
            (c0, gp1[1])
        } else {
            (c1, gp1[2])
        };
        let f1 = prim(&mut b, eg1, PrimOp::TupleMake, &[p1, c0, n1, c0], &any_f)?;
        let w3 = prim(&mut b, eg1, PrimOp::ArrayPush, &[gp1[0], f1], &any_f)?;
        b.set_region_results(eg1, &[w3])?;
        let fwd = [ep[0], ep[1], pay0, c0, ex0];
        let (_, go) = b.emit_gamma(eb, c0, &fwd, &[eg0, eg1], std::slice::from_ref(&any_f), sp)?;
        b.set_region_results(eb, &[go[0]])?;
    }
    let x_tgt = if mode == "exit_direct_rec" {
        ApplyTarget::Direct(enter_fid)
    } else {
        ApplyTarget::Indirect
    };
    let ind_out = ap1(&mut b, xb, x_tgt, &[xp[1], xp[0]], &any_f)?;
    b.set_region_results(xb, &[ind_out])?;

    // Driver: non-exported 2-param "fold" with 1 Theta matching emit.rs (or forged in bad modes).
    let (drv_fid, db, dp) = b.begin_function(int.intern("fold"), &ep_s, false, sp)?;
    let t_ps = if mode == "theta_short" {
        pspecs(&[&any_f, &any_f])
    } else {
        pspecs(&[&any_f, &any_f, &any_f, &any_f])
    };
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &t_ps)?;
    let (_, z0) = b.emit_const(tb, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    if mode == "theta_short" {
        let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f, sp)?;
        b.set_region_results(tb, &[cf, tp[0], tp[1]])?;
    } else if mode == "dead_len_inf" || mode == "theta_apply" {
        let _ = prim(&mut b, tb, PrimOp::ArrayLen, &[tp[0]], &int_f)?;
        if mode == "theta_apply" {
            let _ = ap1(
                &mut b,
                tb,
                ApplyTarget::Direct(enter_fid),
                &[tp[0], tp[1]],
                &any_f,
            )?;
        }
        let (_, ct) = b.emit_const(tb, ConstVal::Bool(true), bool_f, sp)?;
        b.set_region_results(tb, &[ct, tp[0], tp[1], tp[2], tp[3]])?;
    } else {
        let popped = prim(&mut b, tb, PrimOp::ArrayPop, &[tp[0]], &any_f)?;
        let wrest = prim(&mut b, tb, PrimOp::TupleGet(0), &[popped], &any_f)?;
        let frame = prim(&mut b, tb, PrimOp::TupleGet(1), &[popped], &any_f)?;
        let phase = prim(&mut b, tb, PrimOp::TupleGet(0), &[frame], &int_f)?;
        let node = prim(&mut b, tb, PrimOp::TupleGet(2), &[frame], &any_f)?;
        let is_exit = match mode {
            "const_false_pred" => {
                b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?
                    .1
            }
            "valid_rev_ne" => prim(&mut b, tb, PrimOp::Ne, &[z0, phase], &bool_f)?,
            _ => prim(&mut b, tb, PrimOp::Ne, &[phase, z0], &bool_f)?,
        };
        let g_ps = pspecs(&[&any_f, &any_f, &any_f, &any_f]);
        let (br_e, pe) = b.create_region(RegionKind::GammaBranch, &g_ps)?;
        let e_target = match mode {
            "branch_self_rec" => ApplyTarget::Direct(drv_fid),
            "branch_indirect" => ApplyTarget::Indirect,
            _ => ApplyTarget::Direct(enter_fid),
        };
        let e_args = if mode == "bad_enter_args" {
            [pe[0], pe[1]]
        } else {
            [pe[0], pe[2]]
        };
        let ew = ap1(&mut b, br_e, e_target, &e_args, &any_f)?;
        b.set_region_results(br_e, &[ew, pe[1]])?;
        let (br_x, px) = b.create_region(RegionKind::GammaBranch, &g_ps)?;
        let xr = ap1(
            &mut b,
            br_x,
            ApplyTarget::Direct(exit_fid),
            &[px[1], px[3]],
            &any_f,
        )?;
        b.set_region_results(br_x, &[px[0], xr])?;
        let mut brs = vec![br_e, br_x];
        if mode == "gamma3" {
            let (br_z, pz) = b.create_region(RegionKind::GammaBranch, &g_ps)?;
            b.set_region_results(br_z, &[pz[0], pz[1]])?;
            brs.push(br_z);
        }
        let fwd_nd = if mode == "bad_fwd_node" { tp[2] } else { node };
        let (_, so) = b.emit_gamma(
            tb,
            is_exit,
            &[wrest, tp[1], fwd_nd, tp[3]],
            &brs,
            &[any_f.clone(), any_f.clone()],
            sp,
        )?;
        let wlen = prim(&mut b, tb, PrimOp::ArrayLen, &[so[0]], &int_f)?;
        let gt = prim(&mut b, tb, PrimOp::Gt, &[wlen, z0], &bool_f)?;
        let cont = if mode == "bad_cont" { is_exit } else { gt };
        let next_w = if mode == "wrong_work_res" {
            tp[0]
        } else {
            so[0]
        };
        b.set_region_results(tb, &[cont, next_w, so[1], tp[2], tp[3]])?;
    }
    let t_init = if mode == "theta_short" {
        vec![dp[0], dp[1]]
    } else {
        vec![dp[0], dp[0], dp[0], dp[1]]
    };
    let t_out_f: Vec<_> = (0..t_init.len()).map(|_| any_f.clone()).collect();
    let (_, to) = b.emit_theta(db, tb, &t_init, &t_out_f, sp)?;
    if mode == "two_thetas" {
        let (tb2, tp2) = b.create_region(RegionKind::ThetaBody, &pspecs(&[&any_f]))?;
        let (_, cf) = b.emit_const(
            tb2,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        b.set_region_results(tb2, &[cf, tp2[0]])?;
        let _ = b.emit_theta(db, tb2, &[dp[0]], std::slice::from_ref(&any_f), sp)?;
    }
    b.set_region_results(db, &[to[1]])?;

    let (ufid, ub, up) = b.begin_function(int.intern("user_fold"), &ep_s, true, sp)?;
    let ao = ap1(&mut b, ub, ApplyTarget::Direct(drv_fid), &up, &any_f)?;
    b.set_region_results(ub, &[ao])?;
    Ok((b.finish(), ufid))
}

#[test]
fn euler_driver_structural_verification_and_preallocated_non_exemption() -> TestRes {
    let mut int = Interner::new();
    let proof = TerminationProofWitness::FiniteCombinator {
        sites: vec![CombinatorSiteWitness {
            is_finite_receiver: true,
            body_is_total: true,
        }],
    };
    let empty_c = VerifiedCalleeContext::new();

    // 3a. Valid structural Euler driver (with Ne(phase, 0) & Ne(0, phase) + subterm enter_fn) passes;
    //     all forged predicates, unchecked enter pushes, non-subterm frames, wrong args, and bad shapes FAIL!
    for (mode, prealloc, expect_ok) in [
        ("valid", false, true),
        ("valid_rev_ne", false, true),
        ("const_false_pred", false, false),
        ("bad_enter_push_grow", false, false),
        ("bad_enter_non_subterm", false, false),
        ("bad_enter_gamma_grow", false, false),
        ("bad_enter_args", false, false),
        ("bad_fwd_node", false, false),
        ("dead_len_inf", false, false),
        ("theta_short", false, false),
        ("theta_apply", false, false),
        ("gamma3", false, false),
        ("bad_cont", false, false),
        ("branch_self_rec", false, false),
        ("branch_indirect", false, false),
        ("mutual_rec", false, false),
        ("enter_indirect", false, false),
        ("enter_exported", false, false),
        ("exit_direct_rec", false, false),
        ("wrong_work_res", false, false),
        ("two_thetas", false, false),
        // 3b. @preallocated FiniteCombinator calling valid Euler driver MUST FAIL!
        ("valid", true, false),
    ] {
        let (m, ufid) = build_euler_module(&mut int, mode)?;
        let ctx = ZirTerminationContext::new(&m, &int)?;
        let mut known: FastHashSet<FuncId> = [ufid].into_iter().collect();
        let c = cert("user_fold", 2, Vec::new(), proof.clone(), prealloc);
        assert_eq!(
            ctx.verify_cert_for_funcs(&c, &[ufid], &empty_c, &known)
                .is_ok(),
            expect_ok,
            "euler mode={mode} prealloc={prealloc}"
        );
        if mode == "valid" && !prealloc {
            known.insert(FuncId(2));
            assert!(
                ctx.verify_cert_for_funcs(&c, &[ufid], &empty_c, &known)
                    .is_err()
            );
        }
    }
    Ok(())
}
