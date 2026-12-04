//! Targeted non-vacuous regression tests for `zed-opt` audit backfill items:
//! - `R3-13`: Law 24 `(MapGet, Lambda)` rejects atom/atom-admitting keys.
//! - `R3-12`: Law 7 (`EmptyFold`) rejects atom `step_fn` and atom `init`.
//! - `R3-14`: Law 4 (`DiscardIdentityFusion`) and Law 20 (`DiscardFamFusion`) reject `Array` carrier changes.
//! - `R3-18`: Law 18 sunk external atom operand (`extra_ok`) and Law 19 singleton/len/empty-map atom guards.
//! - `R3-19`: Law 27 (`RankPassBijection`) rejects carrier-changing `Reindex(Reindex)` and `Rev(Rev)`.
//! - `R3-20`: Law 23 (`PortCommutationBarrier`) keypath guards isolated independently (`source`, `origin`, `Widen`, mixed step kinds).
//! - `R3-21`: Laws 6, 9, 12, 22 `AliasClass::Unique` -> `Shared` downgrades & `VecMerger` `acc`-escape refusal.
//! - `R3-02`: Forged `[1, 1]` interval on `Const(0)` and `ArrayLen(ArrayMake([]))` refused by `fuse_module` & `DeadPruning`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::{LawConfig, PortCommutativity, apply_law};
use zed_span::Span;
use zed_verify::{AlgebraLawId, LawReplayContext, PortCommutePolicy, replay_law_cert};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeRemapInfo, OriginDescriptor, ParamSpec, PortOp, PrimOp, Purity, RegionId,
    RegionKind, RemapMoveKind, ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirRemapOp, ZirType,
    ZirWitnessDetail, alpha_hash_cert, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unit() -> EdgeFact {
    EdgeFact::typed(ZirType::Unit)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_rng_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_set_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}
fn f_atom(sym: SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Atom(Some(sym)))
}
fn f_int_or_atom() -> EdgeFact {
    EdgeFact::typed(ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]))
}
fn f_unique(mut fact: EdgeFact) -> EdgeFact {
    fact.alias = AliasClass::Unique;
    fact
}

fn affine_cert(interner: &Interner, slope: i64, offset: i64) -> ZirInjectivityCert {
    let (entry, detail) = if slope == 1 && offset == 0 {
        (ZirCatalogEntry::Identity, ZirWitnessDetail::Identity)
    } else {
        (
            ZirCatalogEntry::StrictMonotone,
            ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(slope),
                offset: Int::from(offset),
            },
        )
    };
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn emit_const_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    param_ty: ZirType,
    ret: ConstVal,
    ret_fact: EdgeFact,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, _) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(EdgeFact::typed(param_ty.clone()))],
    )?;
    let (_, cv) = b.emit_const(lr, ret, ret_fact.clone(), sp())?;
    b.set_region_results(lr, &[cv])?;
    Ok(b.emit_lambda(
        rid,
        lr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![param_ty],
            results: vec![ret_fact.ty],
        }),
        sp(),
    )?
    .1)
}

fn emit_add_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    unique: bool,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, s) = b.emit_prim(lr, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?;
    b.set_region_results(lr, &[s])?;
    let fact = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int, ZirType::Int],
        results: vec![ZirType::Int],
    });
    let fact = if unique { f_unique(fact) } else { fact };
    Ok(b.emit_lambda(rid, lr, 2, 1, &[], fact, sp())?.1)
}

fn emit_affine_lambda(
    b: &mut ModuleBuilder,
    rid: RegionId,
    offset: i64,
    unique: bool,
) -> Result<ValueId, Box<dyn Error>> {
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c) = b.emit_const(lr, ConstVal::Int(Int::from(offset)), f_int(), sp())?;
    let (_, res) = b.emit_prim(lr, PrimOp::Add, &[lp[0], c], f_int(), sp())?;
    b.set_region_results(lr, &[res])?;
    let fact = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let fact = if unique { f_unique(fact) } else { fact };
    Ok(b.emit_lambda(rid, lr, 1, 1, &[], fact, sp())?.1)
}

#[test]
fn r3_13_law24_map_get_lambda_atom_key_refused_and_int_key_allowed() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("law24_lam_key");
    let err = interner.intern("myErr");
    let cfg = LawConfig::release();
    let ctx = LawReplayContext::strict();

    // (a) Atom literal key MapGet(λ_.42, #myErr) must be refused.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let lam = emit_const_lambda(
            &mut b,
            rid,
            ZirType::Unknown,
            ConstVal::Int(Int::from(42)),
            f_int(),
        )?;
        let (_, k_err) = b.emit_const(rid, ConstVal::Atom(err), f_atom(err), sp())?;
        let (_, mg) = b.emit_prim(rid, PrimOp::MapGet, &[lam, k_err], f_int_or_atom(), sp())?;
        b.set_region_results(rid, &[mg])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::LookupThroughFam, &cfg)?;
        assert!(
            res.cert.steps.is_empty(),
            "atom key must not rewrite MapGet(Lambda, #myErr)"
        );
    }

    // (b) Atom-admitting param key MapGet(λ_.42, p: Int | Atom) must be refused.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int_or_atom())], true, sp())?;
        b.set_entry(fid);
        let lam = emit_const_lambda(
            &mut b,
            rid,
            ZirType::Unknown,
            ConstVal::Int(Int::from(42)),
            f_int(),
        )?;
        let (_, mg) = b.emit_prim(rid, PrimOp::MapGet, &[lam, ps[0]], f_int_or_atom(), sp())?;
        b.set_region_results(rid, &[mg])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::LookupThroughFam, &cfg)?;
        assert!(
            res.cert.steps.is_empty(),
            "atom-admitting param key must not rewrite MapGet(Lambda, p)"
        );
    }

    // (c) Positive control: pure Int key MapGet(λ_.42, 7) fires and passes verifier replay.
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let lam = emit_const_lambda(
            &mut b,
            rid,
            ZirType::Int,
            ConstVal::Int(Int::from(42)),
            f_int(),
        )?;
        let (_, k7) = b.emit_const(rid, ConstVal::Int(Int::from(7)), f_int(), sp())?;
        let (_, mg) = b.emit_prim(rid, PrimOp::MapGet, &[lam, k7], f_int(), sp())?;
        b.set_region_results(rid, &[mg])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::LookupThroughFam, &cfg)?;
        assert_eq!(res.cert.steps.len(), 1);
        validate_module(&res.module)?;
        replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
    }
    Ok(())
}

#[test]
fn r3_12_law7_empty_fold_atom_step_fn_and_atom_init_refused() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("law7_atom_guards");
    let err = interner.intern("myErr");
    let cfg = LawConfig::release();
    let ctx = LawReplayContext::strict();

    // (a) Atom step_fn / atom init / scalar output all refused; pure collection scan fires.
    for (flags, coll_out, atom_step, atom_init, expect_fire) in [
        (8i64, true, true, false, false),
        (16i64, false, true, false, false),
        (24i64, true, false, true, false),
        (16i64, false, false, true, false),
        (16i64, false, false, false, false),
        (16i64, true, false, false, true),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, empty) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(flags)), f_int(), sp())?;
        let step_v = if atom_step {
            b.emit_const(rid, ConstVal::Atom(err), f_atom(err), sp())?.1
        } else {
            emit_add_lambda(&mut b, rid, false)?
        };
        let init_v = if atom_init {
            b.emit_const(rid, ConstVal::Atom(err), f_atom(err), sp())?.1
        } else if flags == 8 {
            b.emit_const(rid, ConstVal::Unit, f_unit(), sp())?.1
        } else {
            b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?
                .1
        };
        let out_fact = if coll_out { f_arr_int() } else { f_int() };
        let (_, ps_out) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[empty, fl, step_v, init_v],
            out_fact,
            sp(),
        )?;
        b.set_region_results(rid, &[ps_out])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::EmptyFold, &cfg)?;
        assert_eq!(
            !res.cert.steps.is_empty(),
            expect_fire,
            "Law 7 mismatch for flags={flags} coll_out={coll_out} atom_step={atom_step} atom_init={atom_init}"
        );
        if expect_fire {
            replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        }
    }
    Ok(())
}

#[test]
fn r3_14_law4_and_law20_array_carrier_refused_by_opt() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("law4_20_array");
    let cfg = LawConfig::release();
    let ctx = LawReplayContext::strict();

    // Law 4: Discard(Array, λ_.true) refused for both Array and Map output; Map->Map allowed.
    for (in_fact, out_fact, expect_fire) in [
        (f_arr_int(), f_arr_int(), false),
        (f_arr_int(), f_map_int(), false),
        (f_map_int(), f_map_int(), true),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(in_fact)], true, sp())?;
        b.set_entry(fid);
        let p_true = emit_const_lambda(&mut b, rid, ZirType::Int, ConstVal::Bool(true), f_bool())?;
        let (dn, d) = b.emit_prim(rid, PrimOp::Discard, &[ps[0], p_true], out_fact, sp())?;
        b.set_region_results(rid, &[d])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = apply_law(&m, &interner, AlgebraLawId::DiscardIdentityFusion, &cfg)?;
        assert_eq!(!res.cert.steps.is_empty(), expect_fire);
        if expect_fire {
            replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        }
    }

    // Law 20: Discard(ArrayMake([1, 2]), λx. x > 0) refused for Array output; Map output allowed.
    for (out_fact, expect_fire) in [(f_arr_int(), false), (f_map_int(), true)] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c1, c2], f_arr_int(), sp())?;
        let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, z) = b.emit_const(lr, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, gt) = b.emit_prim(lr, PrimOp::Gt, &[lp[0], z], f_bool(), sp())?;
        b.set_region_results(lr, &[gt])?;
        let (_, pred) = b.emit_lambda(
            rid,
            lr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            }),
            sp(),
        )?;
        let (dn, d) = b.emit_prim(rid, PrimOp::Discard, &[arr, pred], out_fact, sp())?;
        b.set_region_results(rid, &[d])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let res = apply_law(&m, &interner, AlgebraLawId::DiscardFamFusion, &cfg)?;
        assert_eq!(!res.cert.steps.is_empty(), expect_fire);
        if expect_fire {
            replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        }
    }
    Ok(())
}

#[test]
fn r3_18_law18_sunk_atom_and_law19_singleton_len_empty_map_atom_refused() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("law18_19_atoms");
    let err = interner.intern("errLhs");
    let nf = interner.intern("notFound");
    let mut cfg = LawConfig::release();
    cfg.not_found_atom = Some(nf);
    let mut ctx = LawReplayContext::strict();
    ctx.not_found_atom = Some(nf);

    // (a) Law 18: Add(lhs, Gamma(sel, [1, 2])) — atom literal lhs AND atom-admitting param lhs refused; pure Int 5 fires.
    for mode in 0u8..3 {
        let mut b = ModuleBuilder::new();
        let params = if mode == 1 {
            vec![ParamSpec::new(f_bool()), ParamSpec::new(f_int_or_atom())]
        } else {
            vec![ParamSpec::new(f_bool())]
        };
        let (fid, rid, ps) = b.begin_function(f, &params, true, sp())?;
        b.set_entry(fid);
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, v1) = b.emit_const(b0, ConstVal::Int(Int::one()), f_int(), sp())?;
        b.set_region_results(b0, &[v1])?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, v2) = b.emit_const(b1, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        b.set_region_results(b1, &[v2])?;
        let (_, g) = b.emit_gamma(rid, ps[0], &[], &[b0, b1], &[f_int()], sp())?;
        let lhs = match mode {
            0 => b.emit_const(rid, ConstVal::Atom(err), f_atom(err), sp())?.1,
            1 => ps[1],
            _ => {
                b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?
                    .1
            }
        };
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[lhs, g[0]], f_int(), sp())?;
        b.set_region_results(rid, &[sum])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::ConditionalCommuting, &cfg)?;
        let expect_fire = mode == 2;
        assert_eq!(
            !res.cert.steps.is_empty(),
            expect_fire,
            "Law 18 mode={mode}"
        );
        if expect_fire {
            replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        }
    }

    // (b1) Law 19 singleton {(k): 42}[k] with atom k or atom-admitting param k refused; Int 1 fires.
    for mode in 0u8..3 {
        let mut b = ModuleBuilder::new();
        let params = if mode == 1 {
            vec![ParamSpec::new(f_int_or_atom())]
        } else {
            vec![]
        };
        let (fid, rid, ps) = b.begin_function(f, &params, true, sp())?;
        b.set_entry(fid);
        let key = match mode {
            0 => b.emit_const(rid, ConstVal::Atom(err), f_atom(err), sp())?.1,
            1 => ps[0],
            _ => {
                b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?
                    .1
            }
        };
        let (_, v42) = b.emit_const(rid, ConstVal::Int(Int::from(42)), f_int(), sp())?;
        let (_, mm) = b.emit_prim(rid, PrimOp::MapMake, &[key, v42], f_map_int(), sp())?;
        let (_, mg) = b.emit_prim(rid, PrimOp::MapGet, &[mm, key], f_int_or_atom(), sp())?;
        b.set_region_results(rid, &[mg])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::EmptySingletonFam, &cfg)?;
        let expect_fire = mode == 2;
        assert_eq!(
            !res.cert.steps.is_empty(),
            expect_fire,
            "Law 19 singleton mode={mode}"
        );
        if expect_fire {
            replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        }
    }

    // (b2) Law 19 ArrayLen(ArrayMake(#err)), SetLen(SetMake(#err)), MapLen(MapMake(#err, 1)) refused.
    for (make_op, len_op, coll_fact, atom_elem, expect_fire) in [
        (
            PrimOp::ArrayMake,
            PrimOp::ArrayLen,
            f_arr_int(),
            true,
            false,
        ),
        (PrimOp::SetMake, PrimOp::SetLen, f_set_int(), true, false),
        (PrimOp::MapMake, PrimOp::MapLen, f_map_int(), true, false),
        (
            PrimOp::ArrayMake,
            PrimOp::ArrayLen,
            f_arr_int(),
            false,
            true,
        ),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let elem = if atom_elem {
            b.emit_const(rid, ConstVal::Atom(err), f_atom(err), sp())?.1
        } else {
            b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?
                .1
        };
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let args: &[ValueId] = if make_op == PrimOp::MapMake {
            &[elem, v1]
        } else {
            &[elem]
        };
        let (_, coll) = b.emit_prim(rid, make_op, args, coll_fact, sp())?;
        let (_, len) = b.emit_prim(rid, len_op, &[coll], f_int(), sp())?;
        b.set_region_results(rid, &[len])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::EmptySingletonFam, &cfg)?;
        assert_eq!(!res.cert.steps.is_empty(), expect_fire);
        if expect_fire {
            replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        }
    }

    // (b3) Law 19 empty MapMake()[#myErr] refused; MapMake()[1] fires.
    for (atom_key, expect_fire) in [(true, false), (false, true)] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, empty_m) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?;
        let k = if atom_key {
            b.emit_const(rid, ConstVal::Atom(err), f_atom(err), sp())?.1
        } else {
            b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?
                .1
        };
        let (_, mg) = b.emit_prim(rid, PrimOp::MapGet, &[empty_m, k], f_int_or_atom(), sp())?;
        b.set_region_results(rid, &[mg])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::EmptySingletonFam, &cfg)?;
        assert_eq!(!res.cert.steps.is_empty(), expect_fire);
        if expect_fire {
            replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        }
    }
    Ok(())
}

#[test]
fn r3_19_law27_rank_pass_bijection_refuses_carrier_changing_reindex_and_rev() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("law27_carriers");
    let cfg = LawConfig::release();
    let ctx = LawReplayContext::strict();

    // (a) Reindex(Reindex(src, +1), -1): Array <-> Map refused; Map <-> Map allowed.
    for (in_fact, out_fact, expect_fire) in [
        (f_arr_int(), f_map_int(), false),
        (f_map_int(), f_arr_int(), false),
        (f_map_int(), f_map_int(), true),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(in_fact)], true, sp())?;
        b.set_entry(fid);
        let k_plus = emit_affine_lambda(&mut b, rid, 1, false)?;
        let k_minus = emit_affine_lambda(&mut b, rid, -1, false)?;
        let (n1, r1) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], k_plus], f_map_int(), sp())?;
        let (n2, r2) = b.emit_prim(rid, PrimOp::Reindex, &[r1, k_minus], out_fact, sp())?;
        b.set_region_results(rid, &[r2])?;
        let mut m = b.finish();
        for (node, off) in [(n1, 1i64), (n2, -1i64)] {
            m.remaps.push(NodeRemapInfo {
                node,
                op: ZirRemapOp::Reindex {
                    move_kind: RemapMoveKind::Repack,
                    has_val_fn: false,
                },
                cert: Some(affine_cert(&interner, 1, off)),
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }
        let res = apply_law(&m, &interner, AlgebraLawId::RankPassBijection, &cfg)?;
        assert_eq!(!res.cert.steps.is_empty(), expect_fire);
        if expect_fire {
            replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        }
    }

    // (b) Rev(Rev(src)) via SeqSort(REVERSE_ONLY=2): Range <-> Array refused; Array <-> Array allowed.
    for (in_fact, out_fact, expect_fire) in [
        (f_rng_int(), f_arr_int(), false),
        (f_arr_int(), f_rng_int(), false),
        (f_arr_int(), f_arr_int(), true),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(in_fact)], true, sp())?;
        b.set_entry(fid);
        let (_, rev_fl) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, s1) = b.emit_prim(rid, PrimOp::SeqSort, &[ps[0], rev_fl], f_arr_int(), sp())?;
        let (_, s2) = b.emit_prim(rid, PrimOp::SeqSort, &[s1, rev_fl], out_fact, sp())?;
        b.set_region_results(rid, &[s2])?;
        let m = b.finish();
        let res = apply_law(&m, &interner, AlgebraLawId::RankPassBijection, &cfg)?;
        assert_eq!(!res.cert.steps.is_empty(), expect_fire);
        if expect_fire {
            replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
        }
    }
    Ok(())
}

#[test]
fn r3_20_law23_keypath_isolated_negative_guards() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("law23_isolated");
    let port_sym = interner.intern("store");
    let fld_a = interner.intern("a");
    let fld_b = interner.intern("b");
    let root0 = OriginDescriptor::new(Some(interner.intern("orig_0")), sp());
    let root1 = OriginDescriptor::new(Some(interner.intern("orig_1")), sp());
    let mut cfg = LawConfig::release();
    cfg.port_commutativity
        .insert(port_sym, PortCommutativity::Keypath);
    let mut ctx = LawReplayContext::strict();
    ctx.port_commutativity
        .insert(port_sym, PortCommutePolicy::Keypath);

    let run = |src1: Option<usize>,
               src2: Option<usize>,
               o1: OriginDescriptor,
               o2: OriginDescriptor,
               t1: LineageTransform,
               t2: LineageTransform,
               st1: KeyStep,
               st2: KeyStep|
     -> Result<bool, Box<dyn Error>> {
        let st_fact = EdgeFact::typed(ZirType::State(port_sym));
        let st_imp = EdgeFact {
            purity: Purity::Impure,
            ..st_fact.clone()
        };
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(st_fact),
                ParamSpec::new(f_int()),
                ParamSpec::new(f_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, k1) = b.emit_const(rid, ConstVal::Int(Int::from(20)), f_int(), sp())?;
        let (_, k2) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, p1) = b.emit_port_call(
            rid,
            port_sym,
            PortOp::Push,
            &[ps[0], k1],
            std::slice::from_ref(&st_imp),
            sp(),
        )?;
        let (_, p2) =
            b.emit_port_call(rid, port_sym, PortOp::Push, &[p1[0], k2], &[st_imp], sp())?;
        b.set_region_results(rid, &[p2[0]])?;
        let mut m = b.finish();
        m.keypaths.push(ValueKeyPath {
            value: k1,
            source: src1.map(|idx| ps[idx]),
            transform: t1,
            keypath: KeyPath::from_steps(vec![st1]),
            origin: o1,
        });
        m.keypaths.push(ValueKeyPath {
            value: k2,
            source: src2.map(|idx| ps[idx]),
            transform: t2,
            keypath: KeyPath::from_steps(vec![st2]),
            origin: o2,
        });
        let res = apply_law(&m, &interner, AlgebraLawId::PortCommutationBarrier, &cfg)?;
        if !res.cert.steps.is_empty() {
            replay_law_cert(&m, &res.module, &res.cert, &interner, &ctx)?;
            Ok(true)
        } else {
            Ok(false)
        }
    };

    // Base positive controls.
    assert!(run(
        Some(1),
        Some(1),
        root0,
        root0,
        LineageTransform::Preserve,
        LineageTransform::Preserve,
        KeyStep::Field(fld_a),
        KeyStep::Field(fld_b),
    )?);
    assert!(run(
        None,
        None,
        root0,
        root0,
        LineageTransform::Preserve,
        LineageTransform::Preserve,
        KeyStep::Field(fld_a),
        KeyStep::Field(fld_b),
    )?);

    // 1. Isolate distinct non-None `source` (Some(ps[1]) vs Some(ps[2]), everything else identical!).
    assert!(!run(
        Some(1),
        Some(2),
        root0,
        root0,
        LineageTransform::Preserve,
        LineageTransform::Preserve,
        KeyStep::Field(fld_a),
        KeyStep::Field(fld_b),
    )?);

    // 2. Isolate distinct `origin` on (None, None).
    assert!(!run(
        None,
        None,
        root0,
        root1,
        LineageTransform::Preserve,
        LineageTransform::Preserve,
        KeyStep::Field(fld_a),
        KeyStep::Field(fld_b),
    )?);

    // 3. Isolate `LineageTransform::Widen` on k1 and on k2 independently.
    assert!(!run(
        Some(1),
        Some(1),
        root0,
        root0,
        LineageTransform::Widen,
        LineageTransform::Preserve,
        KeyStep::Field(fld_a),
        KeyStep::Field(fld_b),
    )?);
    assert!(!run(
        Some(1),
        Some(1),
        root0,
        root0,
        LineageTransform::Preserve,
        LineageTransform::Widen,
        KeyStep::Field(fld_a),
        KeyStep::Field(fld_b),
    )?);

    // 4. Isolate mixed step kinds (`Field` vs `Rank`).
    assert!(!run(
        Some(1),
        Some(1),
        root0,
        root0,
        LineageTransform::Preserve,
        LineageTransform::Preserve,
        KeyStep::Field(fld_a),
        KeyStep::Rank(0),
    )?);
    Ok(())
}
