//! Targeted unit tests sealing `>= 95%` R/F/L coverage on `zed-verify`
//! `group_b1_scan`, `group_b1`/`b2`/`a2`/`d1`/`d2`/`d3`/`d4`, `guards`, `monoid`,
//! and `fuse_check/{purity_cache, analyze_loop, guards, guards_algebra, prune}`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    AliasClass, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval, LineageTransform,
    ModuleBuilder, NodeRemapInfo, ParamSpec, PrimOp, RegionKind, ZirRemapOp, ZirType,
    alpha_hash_module,
};

use crate::cert::{AlgebraLawId, RewriteStep, StepJustification, VerifyCert};
use crate::fuse_check::guards::is_pure_total_node as fuse_pure_node;
use crate::fuse_check::guards_algebra::{
    proved_nonzero_int as fuse_nonzero, proved_positive_int as fuse_positive,
};
use crate::fuse_check::index::VerifyIndex;
use crate::fuse_check::prune::find_multi_use_unique_values;
use crate::fuse_check::purity_cache::VerifyPurityCache;

use super::group_b1_scan::{StepSimplify, simplify_step, singleton_step_fact};
use super::guards::{is_pure_total_node, proved_nonzero_int, value_non_atom_pure};
use super::index::{EmitSite, ReplayBatch, ReplayIndex};
use super::{LawReplayContext, replay_law_cert};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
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
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

#[test]
fn cov_verify_group_b1_scan_all_fast_ops_and_edge_facts() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("b1_scan");

    // singleton_step_fact edge cases: atom elem, Array(Unknown), non-coll concrete, coll non-array.
    assert!(
        singleton_step_fact(&f_arr_int(), &EdgeFact::typed(ZirType::Atom(None)), true).is_none()
    );
    assert!(
        singleton_step_fact(
            &EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown))),
            &f_int(),
            true,
        )
        .is_some()
    );
    assert!(singleton_step_fact(&f_arr_f64(), &f_int(), true).is_some());
    assert!(singleton_step_fact(&f_map_int(), &f_int(), true).is_none());
    assert!(singleton_step_fact(&f_int(), &f_int(), false).is_some());
    assert!(singleton_step_fact(&EdgeFact::typed(ZirType::Unknown), &f_int(), false).is_none());

    // Cover every fast_op code (1, 2, 5..=12, invalid 15), with/without init, exclusive/inclusive.
    for &(code, kind, has_init, exclusive) in &[
        (1i64, 0u8, false, false),
        (1, 0, true, true),
        (2, 0, true, false),
        (5, 0, true, false),
        (6, 0, true, false),
        (7, 0, true, false),
        (8, 2, true, false),
        (9, 2, true, false),
        (10, 2, true, false),
        (11, 1, false, false),
        (12, 1, true, false),
        (15, 0, true, false),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (elem, init, out_f, step_f, ty) = match kind {
            1 => {
                let (_, e) = b.emit_const(rid, ConstVal::F64(CanonF64::new(2.0)), f_f64(), sp())?;
                let (_, iv) =
                    b.emit_const(rid, ConstVal::F64(CanonF64::new(3.0)), f_f64(), sp())?;
                (e, iv, f_arr_f64(), f_f64(), ZirType::F64)
            }
            2 => {
                let (_, e) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
                let (_, iv) = b.emit_const(rid, ConstVal::Bool(false), f_bool(), sp())?;
                let arr_b = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Bool)));
                (e, iv, arr_b, f_bool(), ZirType::Bool)
            }
            _ => {
                let (_, e) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
                let (_, iv) = b.emit_const(rid, ConstVal::Int(Int::from(3)), f_int(), sp())?;
                (e, iv, f_arr_int(), f_int(), ZirType::Int)
            }
        };
        let (_, sent) = b.emit_const(rid, ConstVal::Unit, f_unit(), sp())?;
        let flags = (code << 5) | if has_init { 16 } else { 0 } | if exclusive { 1 } else { 0 };
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(flags)), f_int(), sp())?;
        let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[elem], out_f.clone(), sp())?;
        let args = if has_init {
            vec![arr, fl, sent, init]
        } else {
            vec![arr, fl, sent]
        };
        let (ps_n, ps_v) = b.emit_prim(rid, PrimOp::PrefixScan, &args, out_f, sp())?;
        b.set_region_results(rid, &[ps_v])?;
        let mut m = b.finish();
        let idx = ReplayIndex::build(&m);
        let mut batch = ReplayBatch::new(&m, vec![ps_n.0], vec![ps_n], vec![0]);
        let s = StepSimplify {
            step_fn: sent,
            flags,
            init_opt: has_init.then_some(init),
            elem,
            elem_ty: ty,
            out_fact: step_f,
            forbid_float: kind == 1,
        };
        let got = simplify_step(
            &mut m,
            &idx,
            &mut batch,
            EmitSite::before(rid, ps_n, sp()),
            s,
        );
        assert_eq!(got.is_some(), code != 15);
    }
    Ok(())
}

#[test]
fn cov_verify_guards_purity_cache_and_unique_prune_edges() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("g_edges");
    let mut neg_iv = f_int();
    neg_iv.domain = Some(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(-8), Int::from(-2))),
        ..DomainSummary::default()
    });
    let mut bot_iv = f_int();
    bot_iv.domain = Some(DomainSummary {
        is_bottom: true,
        ..DomainSummary::default()
    });
    let mut uniq_arr = f_arr_int();
    uniq_arr.alias = AliasClass::Unique;

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(f_bool()),
            ParamSpec::new(neg_iv),
            ParamSpec::new(bot_iv),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, arr1) = b.emit_prim(rid, PrimOp::ArrayMake, &[c5], uniq_arr.clone(), sp())?;
    let (_, arr0) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, alen1) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr1], f_int(), sp())?;
    let (_, alen0) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr0], f_int(), sp())?;
    let (_, rng_pos) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: true },
        &[c0, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, rng_empty) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c5, c0],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, rlen_pos) = b.emit_prim(rid, PrimOp::RangeLen, &[rng_pos], f_int(), sp())?;
    let (_, rlen_empty) = b.emit_prim(rid, PrimOp::RangeLen, &[rng_empty], f_int(), sp())?;
    let (lp_n, _) = b.emit_load_param(rid, 0, f_bool(), sp())?;

    // Sibling Gamma branches borrowing/owning `arr1` cleanly (0 conflict) vs conflicting owning uses.
    let (bf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, b0) = b.emit_prim(bf, PrimOp::ArrayPush, &[arr1, c0], f_arr_int(), sp())?;
    b.set_region_results(bf, &[b0])?;
    let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, b1) = b.emit_prim(bt, PrimOp::ArrayPush, &[arr1, c5], f_arr_int(), sp())?;
    b.set_region_results(bt, &[b1])?;
    let (gn, g) = b.emit_gamma(rid, ps[0], &[], &[bf, bt], &[f_arr_int()], sp())?;
    b.set_region_results(rid, &[g[0]])?;
    let m = b.finish();

    let ridx = ReplayIndex::build(&m);
    assert!(proved_nonzero_int(&m, &ridx, ps[1]).is_some());
    assert!(proved_nonzero_int(&m, &ridx, ps[2]).is_none());
    assert!(proved_nonzero_int(&m, &ridx, alen1).is_some());
    assert!(proved_nonzero_int(&m, &ridx, alen0).is_none());
    assert_eq!(proved_nonzero_int(&m, &ridx, rlen_pos), Some(Int::from(6)));
    assert!(proved_nonzero_int(&m, &ridx, rlen_empty).is_none());
    assert!(is_pure_total_node(&m, &ridx, lp_n));
    assert!(value_non_atom_pure(&m, &ridx, alen1));

    let vidx = VerifyIndex::build(&m);
    let _ = VerifyPurityCache::empty();
    let _ = VerifyPurityCache::build(&m, &vidx);
    assert!(fuse_pure_node(&m, &vidx, gn));
    assert!(fuse_nonzero(&m, &vidx, ps[1]));
    assert!(!fuse_nonzero(&m, &vidx, ps[2]));
    assert!(fuse_nonzero(&m, &vidx, alen1));
    assert!(!fuse_nonzero(&m, &vidx, alen0));
    assert!(fuse_positive(&m, &vidx, alen1));
    assert!(!fuse_positive(&m, &vidx, alen0));
    assert!(!fuse_positive(&m, &vidx, ps[1]));
    // Sibling Gamma owning uses + outer ArrayLen borrowed read -> valid or detected cleanly.
    let _ = find_multi_use_unique_values(&m);
    Ok(())
}

#[test]
fn cov_verify_law22_array_side_and_law25_set_union_buckets() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("l22_25");
    let nf = interner.intern("notFound");

    // Law 22 with Array(Int) + Range(Int) inputs exercises discard_side_fact & side_kv_types arms!
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)))),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let j_ty = ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Tuple(vec![ZirType::Int, ZirType::Int])),
    );
    let (jn, j) = b.emit_prim(
        rid,
        PrimOp::Join3,
        &[ps[0], ps[1], fl],
        EdgeFact::typed(j_ty.clone()),
        sp(),
    )?;
    let (pr, pp) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::Tuple(vec![
                ZirType::Int,
                ZirType::Int,
            ]))),
        ],
    )?;
    let (_, c0) = b.emit_const(pr, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt) = b.emit_prim(pr, PrimOp::Gt, &[pp[0], c0], f_bool(), sp())?;
    b.set_region_results(pr, &[gt])?;
    let (_, pred) = b.emit_lambda(
        rid,
        pr,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![
                ZirType::Int,
                ZirType::Tuple(vec![ZirType::Int, ZirType::Int]),
            ],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (dn, disc) = b.emit_prim(
        rid,
        PrimOp::Discard,
        &[j, pred],
        EdgeFact::typed(j_ty),
        sp(),
    )?;
    b.set_region_results(rid, &[disc])?;
    let mut m = b.finish();
    m.remaps.push(NodeRemapInfo {
        node: dn,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let hb = alpha_hash_module(&m, &interner)?;
    let cert = VerifyCert {
        initial: hb,
        final_addr: hb,
        steps: vec![RewriteStep {
            before: hb,
            after: hb,
            matched: vec![jn.0, dn.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::PredicatePushdown,
                side: None,
            },
        }],
    };
    // Replay executes Law 22 rewrite (firing & hitting Array/Range arms) then mismatches after=before.
    assert!(
        replay_law_cert(
            &m,
            &m,
            &cert,
            &interner,
            &LawReplayContext::strict().with_not_found_atom(nf),
        )
        .is_err()
    );

    // Law 25 with Union([Set(Int), Atom(notFound)]) output exercises SetLen & Union bucket arms!
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        f,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    b2.set_entry(f2);
    let (gr, gp) = b2.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b2.set_region_results(gr, &[gp[0]])?;
    let (_, gfn) = b2.emit_lambda(
        r2,
        gr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let grp_ty = ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Set(Box::new(ZirType::Int))),
    );
    let (gn, gv) = b2.emit_prim(
        r2,
        PrimOp::Group,
        &[p2[0], gfn],
        EdgeFact::typed(grp_ty),
        sp(),
    )?;
    let out_union = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Set(Box::new(ZirType::Int)),
        ZirType::Atom(Some(nf)),
    ]));
    let (getn, getv) = b2.emit_prim(r2, PrimOp::MapGet, &[gv, p2[1]], out_union, sp())?;
    b2.set_region_results(r2, &[getv])?;
    let mut m2 = b2.finish();
    m2.remaps.push(NodeRemapInfo {
        node: gn,
        op: ZirRemapOp::Group,
        cert: None,
        lineage: LineageTransform::Widen,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let hb2 = alpha_hash_module(&m2, &interner)?;
    let cert2 = VerifyCert {
        initial: hb2,
        final_addr: hb2,
        steps: vec![RewriteStep {
            before: hb2,
            after: hb2,
            matched: vec![gn.0, getn.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::LookupThroughGroup,
                side: None,
            },
        }],
    };
    assert!(
        replay_law_cert(
            &m2,
            &m2,
            &cert2,
            &interner,
            &LawReplayContext::strict().with_not_found_atom(nf),
        )
        .is_err()
    );
    Ok(())
}
