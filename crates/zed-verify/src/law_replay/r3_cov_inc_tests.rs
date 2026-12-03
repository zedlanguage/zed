//! Targeted unit tests sealing `>= 95%` R/F/L coverage on incremental replay
//! `RegionNodeTree`/`Fenwick`, `incremental_validate`, and `incremental_hash`.

use std::collections::BTreeMap;
use std::error::Error;

use zed_ds::Id;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{
    AliasClass, Congruence, ConstVal, CostHint, DomainSummary, EdgeFact, EmptyLevelPolicy,
    IntInterval, LineageTransform, ModuleBuilder, NodeId, NodeRemapInfo, ParamSpec, PrimOp, Purity,
    RegionId, RegionKind, RemapMoveKind, ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirClassesMode, ZirEdgeInvertibility, ZirInjectivityCert, ZirRemapOp, ZirType,
    ZirWitnessDetail, alpha_hash_cert,
};

use super::btree_seq::{Fenwick, RegionNodeTree};
use super::incremental_hash::{
    finalize_region_digest, hash_node_and_outputs, hash_param_digest, is_order_sensitive,
};
use super::incremental_validate::{
    validate_def_dominates_node, validate_def_dominates_result, validate_emitted_node_local,
};
use super::index::ReplayIndex;

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

#[test]
fn cov_btree_seq_and_fenwick_full_operations() -> Res {
    let mut fw = Fenwick::build(&[3, 0, 5, 2]);
    assert_eq!(fw.find(0), Some((0, 0)));
    assert_eq!(fw.find(3), Some((2, 0)));
    assert_eq!(fw.find(9), Some((3, 1)));
    assert_eq!(fw.find(10), None);
    fw.add(1, 4);
    assert_eq!(fw.find(4), Some((1, 1)));
    fw.add(1, -2);
    assert_eq!(fw.find(4), Some((1, 1)));
    assert_eq!(fw.find(5), Some((2, 0)));

    // Build a 128-node region then insert 2,200 nodes before nids[0] (69 leaf splits > MAX_BRANCH=64)
    // to force multi-level leaf, branch, and root splits plus multi-level empty-branch pruning!
    let mut interner = Interner::new();
    let f = interner.intern("bt");
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
    b.set_entry(fid);
    let mut nids = Vec::new();
    let mut last_v = ValueId(0);
    for i in 0..128i64 {
        let (n, v) = b.emit_const(rid, ConstVal::Int(Int::from(i)), f_int(), sp())?;
        nids.push(n);
        last_v = v;
    }
    let (empty_r, ep) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(empty_r, &[ep[0]])?;
    b.set_region_results(rid, &[last_v])?;
    let m = b.finish();
    let mut tree = RegionNodeTree::build(&m, &[rid]);
    assert_eq!(tree.nth(empty_r, 0), None);
    assert!(tree.collect_region(empty_r).is_empty());
    assert_eq!(tree.region_len(rid), 128);
    assert_eq!(tree.nth(rid, 0), Some(nids[0]));
    assert_eq!(tree.nth(rid, 127), Some(nids[127]));
    assert_eq!(tree.nth(rid, 9999), None);
    assert_eq!(tree.nth(RegionId(99), 0), None);
    assert_eq!(tree.rank_of(nids[75]), Some(75));
    assert_eq!(tree.rank_of(NodeId(9999)), None);
    assert!(!tree.insert_before(rid, NodeId(9999), NodeId(500)));
    assert!(!tree.insert_before(RegionId(99), nids[0], NodeId(500)));
    assert!(!tree.remove(rid, NodeId(9999)));
    assert!(!tree.remove(RegionId(99), nids[0]));
    assert!(tree.collect_region(RegionId(99)).is_empty());

    assert!(tree.insert_before(rid, nids[0], NodeId(500)));
    assert!(tree.remove(rid, NodeId(500)));
    // Re-insert within existing leaf_of_node capacity (no resize branch -> line 225).
    for k in 0..2200u32 {
        assert!(tree.insert_before(rid, nids[0], NodeId(500 + k)));
    }
    assert_eq!(tree.region_len(rid), 2328);
    assert_eq!(tree.rank_of(NodeId(500)), Some(0));
    assert_eq!(tree.rank_of(nids[127]), Some(2327));
    assert_eq!(tree.nth(rid, 1500), Some(NodeId(2000)));
    assert_eq!(tree.collect_region(rid).len(), 2328);

    // Delete the trailing 128-node tail first (so a non-root branch empties while left siblings stay live!),
    // then delete the first 2,200 nodes to empty the whole tree.
    for &n in &nids[..64] {
        assert!(tree.remove(rid, n));
    }
    for &n in &nids[64..] {
        assert!(tree.remove(rid, n));
    }
    assert_eq!(tree.region_len(rid), 2200);
    assert_eq!(tree.nth(rid, 0), Some(NodeId(500)));
    for k in 0..2200u32 {
        assert!(tree.remove(rid, NodeId(500 + k)));
    }
    assert_eq!(tree.region_len(rid), 0);
    assert!(tree.collect_region(rid).is_empty());
    assert_eq!(tree.nth(rid, 0), None);
    // Removed node (NO_PARENT) returns None/false cleanly.
    assert_eq!(tree.rank_of(nids[0]), None);
    assert!(!tree.insert_before(rid, nids[0], NodeId(9000)));
    assert!(!tree.remove(rid, nids[0]));
    Ok(())
}

#[test]
fn cov_incremental_validate_all_error_paths() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("val");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (n0, v0) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (n1, v1) = b.emit_prim(rid, PrimOp::Add, &[ps[0], v0], f_int(), sp())?;
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr, &[lp[0]])?;
    let (n2, _) = b.emit_lambda(
        rid,
        lr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    b.set_region_results(rid, &[v1])?;
    let mut m = b.finish();
    let mut tree = RegionNodeTree::build(&m, &[rid, lr]);

    // Valid paths + Lambda wildcard arm.
    assert!(validate_emitted_node_local(&m, &tree, rid, n0).is_ok());
    assert!(validate_emitted_node_local(&m, &tree, rid, n1).is_ok());
    assert!(validate_emitted_node_local(&m, &tree, rid, n2).is_ok());
    assert!(validate_def_dominates_result(&m, &tree, rid, ps[0]).is_ok());
    assert!(validate_def_dominates_result(&m, &tree, rid, v1).is_ok());

    // Error paths: OOB node/value, wrong region, dominance inversion, dead node, bad arity.
    assert!(validate_emitted_node_local(&m, &tree, rid, NodeId(999)).is_err());
    assert!(validate_def_dominates_node(&m, &tree, rid, n1, ValueId(999)).is_err());
    assert!(validate_def_dominates_node(&m, &tree, rid, n1, lp[0]).is_err());
    assert!(validate_def_dominates_node(&m, &tree, rid, n0, v1).is_err());
    assert!(validate_def_dominates_node(&m, &tree, rid, NodeId(999), v0).is_err());
    assert!(validate_def_dominates_result(&m, &tree, rid, ValueId(999)).is_err());
    assert!(validate_def_dominates_result(&m, &tree, rid, lp[0]).is_err());
    assert!(tree.remove(rid, n0));
    assert!(validate_def_dominates_node(&m, &tree, rid, n1, v0).is_err());
    assert!(validate_def_dominates_result(&m, &tree, rid, v0).is_err());

    // Mutate Const & Prim input span length to hit ArityMismatch arms.
    if let Some(node) = m.nodes.get_mut(n0) {
        node.inputs.len = 1;
    }
    assert!(validate_emitted_node_local(&m, &tree, rid, n0).is_err());
    if let Some(node) = m.nodes.get_mut(n1) {
        node.inputs.len = 0;
    }
    assert!(validate_emitted_node_local(&m, &tree, rid, n1).is_err());
    Ok(())
}

#[test]
fn cov_incremental_hash_all_const_type_fact_and_remap_variants() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("h");
    let sym = interner.intern("tag");
    let fld = interner.intern("fld");

    // hash_param_digest with AliasClass::Region returns None; rich EdgeFact returns Some.
    let mut reg_alias = f_int();
    reg_alias.alias = AliasClass::Region(RegionId(0));
    assert!(hash_param_digest(0, 0, &reg_alias, &interner).is_none());

    let rich_types = [
        ZirType::Unknown,
        ZirType::Unit,
        ZirType::Bool,
        ZirType::Int,
        ZirType::Rat,
        ZirType::F64,
        ZirType::F32,
        ZirType::Str,
        ZirType::Bytes,
        ZirType::Atom(Some(sym)),
        ZirType::State(sym),
        ZirType::Tuple(vec![ZirType::Int, ZirType::Bool]),
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Set(Box::new(ZirType::Int)),
        ZirType::Range(Box::new(ZirType::Int)),
        ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        },
        ZirType::Union(vec![ZirType::Int, ZirType::Bool]),
        ZirType::Record(vec![(fld, ZirType::Int), (sym, ZirType::Bool)]),
        ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Str)),
    ];
    let aliases = [
        AliasClass::Unknown,
        AliasClass::Unique,
        AliasClass::Shared,
        AliasClass::Borrowed,
    ];
    let purities = [Purity::Pure, Purity::ReadOnly, Purity::Impure];
    let costs = [
        CostHint::Unknown,
        CostHint::Constant(3),
        CostHint::Linear,
        CostHint::LinearLog,
        CostHint::Bounded {
            work: 4,
            alloc_bytes: 8,
        },
    ];
    for (i, ty) in rich_types.iter().enumerate() {
        let mut ef = EdgeFact::typed(ty.clone());
        ef.alias = aliases[i % aliases.len()];
        ef.purity = purities[i % purities.len()];
        ef.cost = costs[i % costs.len()];
        if i == 0 {
            ef.fact_addr = Some(zed_zir::FactAddress(Digest::ZERO));
        }
        ef.domain = Some(DomainSummary {
            is_bottom: false,
            interval: Some(IntInterval::closed(Int::from(-3), Int::from(5))),
            congruence: Some(Congruence {
                rem: Int::one(),
                modulus: Int::from(2),
            }),
            finite_set: Some(vec![Int::zero(), Int::one()]),
        });
        assert!(hash_param_digest(0, i as u32, &ef, &interner).is_some());
    }

    // Build module containing all ConstVal kinds, payload PrimOps, LoadParam, Return, and Remaps.
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let consts = [
        ConstVal::Unit,
        ConstVal::Bool(true),
        ConstVal::Int(Int::zero()),
        ConstVal::Int(Int::from(-7)),
        ConstVal::Int(Int::from(1000)),
        ConstVal::Int(Int::from(i64::MAX).mul(&Int::from(4))),
        ConstVal::Rat(Rat::new(Int::from(3), Int::from(4)).unwrap_or_else(|_| Rat::zero())),
        ConstVal::F64(CanonF64::new(1.5)),
        ConstVal::F32(CanonF32::new(2.5)),
        ConstVal::Str("hi".into()),
        ConstVal::Bytes(vec![1, 2]),
        ConstVal::Atom(sym),
    ];
    let mut c_nids = Vec::new();
    let mut c_vals = Vec::new();
    for c in consts {
        let (n, v) = b.emit_const(rid, c, f_int(), sp())?;
        c_nids.push(n);
        c_vals.push(v);
    }
    let (n_tg, _) = b.emit_prim(rid, PrimOp::TupleGet(0), &[ps[0]], f_int(), sp())?;
    let (n_aw, _) = b.emit_prim(rid, PrimOp::AtomWrap(sym), &[ps[0]], f_int(), sp())?;
    let (n_ai, _) = b.emit_prim(rid, PrimOp::AtomIs(sym), &[ps[0]], f_bool(), sp())?;
    let (n_rg, _) = b.emit_prim(rid, PrimOp::RecordGet(fld), &[ps[0]], f_int(), sp())?;
    let (n_rw, _) = b.emit_prim(
        rid,
        PrimOp::RecordWith(fld),
        &[ps[0], c_vals[2]],
        f_int(),
        sp(),
    )?;
    let (n_lp, _) = b.emit_load_param(rid, 0, f_int(), sp())?;
    let n_ret = b.emit_return(rid, &[ps[0]], sp())?;
    let (n_imp, _) = b.emit_prim(
        rid,
        PrimOp::Add,
        &[ps[0], c_vals[2]],
        EdgeFact {
            purity: Purity::Impure,
            ..f_int()
        },
        sp(),
    )?;
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lr, &[lp[0]])?;
    let (n_lam, _) = b.emit_lambda(
        rid,
        lr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (gb0, gp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    b.set_region_results(gb0, &[gp0[0]])?;
    let (gb1, gp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    b.set_region_results(gb1, &[gp1[0]])?;
    let (n_gam, _) = b.emit_gamma(rid, c_vals[1], &[ps[0]], &[gb0, gb1], &[f_int()], sp())?;
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, tb_f) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(tb, &[tb_f, tp[0]])?;
    let (n_th, _) = b.emit_theta(rid, tb, &[ps[0]], &[f_int()], sp())?;
    b.set_region_results(rid, &[ps[0]])?;
    let mut m = b.finish();
    let idx = ReplayIndex::build(&m);
    assert!(is_order_sensitive(&m, n_ret));
    assert!(is_order_sensitive(&m, n_imp));
    assert!(!is_order_sensitive(&m, NodeId(9999)));

    let mut vds = vec![Some(Digest::ZERO); m.values.len()];
    let rds = vec![Some(Digest::ZERO); m.regions.len()];
    let mut nds = vec![None; m.nodes.len()];
    for &n in c_nids.iter().chain(&[
        n_tg, n_aw, n_ai, n_rg, n_rw, n_lp, n_ret, n_imp, n_lam, n_gam, n_th,
    ]) {
        let (nd, outs) = hash_node_and_outputs(&m, &idx, n, &vds, &rds, &interner)
            .ok_or("hash_node_and_outputs failed")?;
        nds[n.index()] = Some(nd);
        for (&ov, d) in m.node_outputs(n).unwrap_or(&[]).iter().zip(outs) {
            vds[ov.index()] = Some(d);
        }
    }
    assert!(hash_node_and_outputs(&m, &idx, NodeId(9999), &vds, &rds, &interner).is_none());
    let empty_vds: Vec<Option<Digest>> = vec![None; m.values.len()];
    let empty_rds: Vec<Option<Digest>> = vec![None; m.regions.len()];
    assert!(hash_node_and_outputs(&m, &idx, n_tg, &empty_vds, &rds, &interner).is_none());
    assert!(hash_node_and_outputs(&m, &idx, n_lam, &vds, &empty_rds, &interner).is_none());
    assert!(hash_node_and_outputs(&m, &idx, n_gam, &vds, &empty_rds, &interner).is_none());
    assert!(hash_node_and_outputs(&m, &idx, n_th, &vds, &empty_rds, &interner).is_none());
    let mut unreached = BTreeMap::new();
    unreached.insert(Digest::ZERO, 2u32);
    assert!(finalize_region_digest(&m, rid, &vds, &nds, &[n_imp], &unreached, &interner).is_some());
    assert!(
        finalize_region_digest(
            &m,
            RegionId(99),
            &vds,
            &nds,
            &[n_imp],
            &unreached,
            &interner
        )
        .is_none()
    );
    assert!(
        finalize_region_digest(&m, rid, &empty_vds, &nds, &[n_imp], &unreached, &interner)
            .is_none()
    );

    // Cover all ZirRemapOp, LineageTransform, EmptyLevelPolicy, and cert variants on n_tg.
    let ops = [
        ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Widen,
            has_val_fn: true,
        },
        ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Truncate { reduced: true },
            has_val_fn: false,
        },
        ZirRemapOp::Group,
        ZirRemapOp::Discard { top_down: true },
        ZirRemapOp::Inverse,
        ZirRemapOp::Image,
        ZirRemapOp::Classes(ZirClassesMode::PairSeq),
        ZirRemapOp::Classes(ZirClassesMode::PairSet),
        ZirRemapOp::Classes(ZirClassesMode::LinkMap),
        ZirRemapOp::Classes(ZirClassesMode::AdjMap),
    ];
    let lineages = [
        LineageTransform::Root,
        LineageTransform::Preserve,
        LineageTransform::Widen,
        LineageTransform::Repack(vec![0]),
        LineageTransform::Truncate { kept_levels: 1 },
        LineageTransform::GenStep,
    ];
    let invs = [
        ZirEdgeInvertibility::Bijective,
        ZirEdgeInvertibility::Injective,
        ZirEdgeInvertibility::FinitelyInvertible,
        ZirEdgeInvertibility::Backlinked,
    ];
    for (i, op) in ops.into_iter().enumerate() {
        let cert = match i % 4 {
            0 => None,
            1 => {
                let mut c = ZirInjectivityCert {
                    catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
                    entry: ZirCatalogEntry::Identity,
                    invertibility: invs[i % 4],
                    requires_collision_atom: false,
                    digest: Digest::ZERO,
                    detail: ZirWitnessDetail::Identity,
                    sub_witnesses: Vec::new(),
                };
                c.digest = alpha_hash_cert(&c, &interner);
                Some(c)
            }
            2 => {
                let mut c = ZirInjectivityCert {
                    catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
                    entry: ZirCatalogEntry::StrictMonotone,
                    invertibility: invs[i % 4],
                    requires_collision_atom: false,
                    digest: Digest::ZERO,
                    detail: ZirWitnessDetail::MonotoneIntAffine {
                        slope: Int::from(2),
                        offset: Int::one(),
                    },
                    sub_witnesses: Vec::new(),
                };
                c.digest = alpha_hash_cert(&c, &interner);
                Some(c)
            }
            _ => Some(ZirInjectivityCert {
                catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
                entry: ZirCatalogEntry::Identity,
                invertibility: invs[i % 4],
                requires_collision_atom: false,
                digest: Digest::ZERO,
                detail: ZirWitnessDetail::Tagged(sym),
                sub_witnesses: Vec::new(),
            }),
        };
        m.remaps = vec![NodeRemapInfo {
            node: n_tg,
            op,
            cert,
            lineage: lineages[i % lineages.len()].clone(),
            empty_level_policy: if i % 2 == 0 {
                EmptyLevelPolicy::PreserveEmpty
            } else {
                EmptyLevelPolicy::DropExplicit
            },
            may_collide: false,
        }];
        let idx2 = ReplayIndex::build(&m);
        let got = hash_node_and_outputs(&m, &idx2, n_tg, &vds, &rds, &interner);
        assert_eq!(got.is_some(), i % 4 != 3);
    }
    let sub_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: vec![ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::Identity,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: Digest::ZERO,
            detail: ZirWitnessDetail::Identity,
            sub_witnesses: Vec::new(),
        }],
    };
    m.remaps = vec![NodeRemapInfo {
        node: n_tg,
        op: ZirRemapOp::Group,
        cert: Some(sub_cert),
        lineage: LineageTransform::Root,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    }];
    let idx_sub = ReplayIndex::build(&m);
    assert!(hash_node_and_outputs(&m, &idx_sub, n_tg, &vds, &rds, &interner).is_none());
    Ok(())
}
