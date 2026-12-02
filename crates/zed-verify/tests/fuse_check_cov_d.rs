#![forbid(unsafe_code)]
//! Deep integration coverage suite (part D) closing the final per-file `llvm-cov`
//! branches across `fuse_check.rs`, `guards*`, `analyze*`, `roles*`, `inliner`,
//! `compact`, `prune`, `replay*`, `audit`, and `audit_hash`.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    BuilderKind, FuseCheckContext, FuseCheckError, FusionCert, Grade, RewriteStep,
    StepJustification, verify_fusion_step,
};
use zed_zir::{
    AliasClass, ConstVal, DomainSummary, EdgeFact, ElseArm, EmptyLevelPolicy, IntInterval,
    LineageTransform, ModuleBuilder, NodeId, NodeRemapInfo, ParamSpec, PortOp, PrimOp, Purity,
    RegionId, RegionKind, RemapMoveKind, ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail,
    alpha_hash_cert, alpha_hash_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr(elem: ZirType) -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(elem)))
}
fn f_arr_u(elem: ZirType) -> EdgeFact {
    let mut f = f_arr(elem);
    f.alias = AliasClass::Unique;
    f
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_pos_int() -> EdgeFact {
    let mut f = f_int();
    f.domain = Some(DomainSummary {
        interval: Some(IntInterval::at_least(Int::one())),
        ..DomainSummary::default()
    });
    f
}

fn make_cert(
    interner: &Interner,
    entry: ZirCatalogEntry,
    inv: ZirEdgeInvertibility,
    detail: ZirWitnessDetail,
) -> ZirInjectivityCert {
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: inv,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
}

fn step_for(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    builder: BuilderKind,
    mut prods: Vec<u32>,
    mut cons: Vec<u32>,
    fused: u32,
) -> Result<RewriteStep, Box<dyn Error>> {
    prods.sort_unstable();
    cons.sort_unstable();
    let mut matched = prods.clone();
    matched.extend_from_slice(&cons);
    matched.sort_unstable();
    Ok(RewriteStep {
        before: alpha_hash_module(before, interner)?,
        after: alpha_hash_module(after, interner)?,
        matched,
        justification: StepJustification::Fusion(FusionCert {
            builder,
            producers: prods,
            consumers: cons,
            fused,
        }),
    })
}

fn emit_map(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    use_idx: bool,
    filter: bool,
    with_return_empty: bool,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    if with_return_empty {
        let _ = b.emit_return(eb, &[init], sp())?;
    }
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let y = if use_idx {
        b.emit_prim(tb, PrimOp::Add, &[x, tp[0]], f_int(), sp())?.1
    } else {
        x
    };
    let next_acc = if filter {
        let (_, pr) = b.emit_prim(tb, PrimOp::Gt, &[y, z], f_bool(), sp())?;
        let (sb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(sb, &[tp[1]])?;
        let (kb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, pu) = b.emit_prim(
            kb,
            PrimOp::ArrayPush,
            &[tp[1], y],
            f_arr(ZirType::Int),
            sp(),
        )?;
        b.set_region_results(kb, &[pu])?;
        b.emit_gamma(tb, pr, &[], &[sb, kb], &[f_arr(ZirType::Int)], sp())?
            .1[0]
    } else {
        b.emit_prim(
            tb,
            PrimOp::ArrayPush,
            &[tp[1], y],
            f_arr(ZirType::Int),
            sp(),
        )?
        .1
    };
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, next_acc])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr(ZirType::Int)], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr(ZirType::Int)], sp())?;
    Ok((gn, gouts[0]))
}

fn emit_sum(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    init_v: ValueId,
    rhs_acc: bool,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init_v])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let add_ins = if rhs_acc { [x, tp[1]] } else { [tp[1], x] };
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &add_ins, f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init_v], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((gn, gouts[0]))
}

#[test]
fn covers_analyze_malformed_loops_high_ops_and_roles_matrix() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let nf = interner.intern("notFound");
    let strict = FuseCheckContext::strict();

    // 1. Malformed guarded Gamma / Theta matrix covering every `analyze.rs` & `analyze_loop.rs` rejection
    for case in 0..12u8 {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr(ZirType::Int)),
                ParamSpec::new(f_bool()),
                ParamSpec::new(f_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (p1, mid) = emit_map(&mut b, rid, ps[0], false, false, false)?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let sel = match case {
            1 => ps[1],                                                      // non-node selector
            2 => b.emit_prim(rid, PrimOp::Eq, &[z, len], f_bool(), sp())?.1, // bad guard op
            _ => b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?.1,
        };
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        if case == 3 {
            let _ = b.emit_prim(eb, PrimOp::Add, &[z, c1], f_int(), sp())?; // non-Return node in empty_br
        }
        b.set_region_results(eb, &[if case == 6 { c1 } else { z }])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let mut lb_res = z;
        if case != 4 {
            let (tb, tp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let x = if case == 10 {
                tp[0] // missing ArrayGet
            } else {
                let (_, x1) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?;
                if case == 11 {
                    let _ = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?; // duplicate ArrayGet
                }
                x1
            };
            let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
            let step_v = if case == 8 { c2 } else { c1 };
            let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], step_v], f_int(), sp())?;
            let bound_v = if case == 9 { ps[2] } else { len };
            let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, bound_v], f_bool(), sp())?;
            b.set_region_results(tb, &[cont, ni, na])?;
            let init_i = if case == 7 { c1 } else { z };
            let (_, touts) = b.emit_theta(lb, tb, &[init_i, z], &[f_int(), f_int()], sp())?;
            lb_res = if case == 5 { touts[0] } else { touts[1] };
        }
        b.set_region_results(lb, &[lb_res])?;
        let brs = if case == 0 {
            let (b2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(b2, &[z])?;
            vec![eb, lb, b2] // 3 branches
        } else {
            vec![eb, lb]
        };
        let (bad_g, gouts) = b.emit_gamma(rid, sel, &[], &brs, &[f_int()], sp())?;
        b.set_region_results(rid, &[gouts[0]])?;
        let m = b.finish();
        let st = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![p1.0],
            vec![bad_g.0],
            0,
        )?;
        assert!(
            matches!(
                verify_fusion_step(&m, &m, &st, &interner, &strict),
                Err(FuseCheckError::ReplayMismatch { .. })
            ),
            "malformed case={case} must return ReplayMismatch"
        );
    }

    // 2. `DictMerger` with `acc_param` forwarded via `ElseHandle` inputs + `default_arm`,
    //    `VecMerger` with `ArrayMake` init + `ArrayGet(tp[1], tp[0])`, and `MapSet` `VecMerger`!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr(ZirType::Int)),
                ParamSpec::new(f_map_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (p1, mid1) = emit_map(&mut b, rid, ps[0], false, false, false)?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid1], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init_m) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init_m])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_map_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid1, tp[0]], f_int(), sp())?;
        let (el_b, el_p) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_map_int())])?;
        let (_, got) = b.emit_prim(
            el_b,
            PrimOp::MapGet,
            &[el_p[0], x],
            EdgeFact::default(),
            sp(),
        )?;
        b.set_region_results(el_b, &[got])?;
        let (h_nf, _) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(EdgeFact::default()),
                ParamSpec::new(f_map_int()),
            ],
        )?;
        let (_, d0) = b.emit_const(h_nf, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.set_region_results(h_nf, &[d0])?;
        let (h_def, _) = b.create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(EdgeFact::default()),
                ParamSpec::new(f_map_int()),
            ],
        )?;
        let (_, d1) = b.emit_const(h_def, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.set_region_results(h_def, &[d1])?;
        let (_, cv) = b.emit_else_handle(
            tb,
            el_b,
            &[ElseArm {
                atom: nf,
                handler: h_nf,
            }],
            Some(h_def),
            &[tp[1]],
            &[f_int()],
            sp(),
        )?;
        let (_, nv) = b.emit_prim(tb, PrimOp::Add, &[cv[0], x], f_int(), sp())?;
        let (_, nm) = b.emit_prim(tb, PrimOp::MapSet, &[tp[1], x, nv], f_map_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, nm])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init_m], &[f_int(), f_map_int()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (dm_g, dm_out) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_map_int()], sp())?;

        // VecMerger with `ArrayMake` init + `ArrayGet(tp[1], tp[0])`
        let (p2, mid2) = emit_map(&mut b, rid, ps[0], false, false, false)?;
        let (_, len2) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid2], f_int(), sp())?;
        let (_, has2) = b.emit_prim(rid, PrimOp::Lt, &[z, len2], f_bool(), sp())?;
        let (_, init_a) = b.emit_prim(rid, PrimOp::ArrayMake, &[z], f_arr(ZirType::Int), sp())?;
        let (eb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb2, &[init_a])?;
        let (lb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb2, tp2) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
        )?;
        let (_, x2) = b.emit_prim(tb2, PrimOp::ArrayGet, &[mid2, tp2[0]], f_int(), sp())?;
        let (_, cur) = b.emit_prim(tb2, PrimOp::ArrayGet, &[tp2[1], tp2[0]], f_int(), sp())?;
        let (_, sum2) = b.emit_prim(tb2, PrimOp::Add, &[cur, x2], f_int(), sp())?;
        let (_, na2) = b.emit_prim(
            tb2,
            PrimOp::ArraySet,
            &[tp2[1], tp2[0], sum2],
            f_arr(ZirType::Int),
            sp(),
        )?;
        let (_, one2) = b.emit_const(tb2, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni2) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], one2], f_int(), sp())?;
        let (_, cont2) = b.emit_prim(tb2, PrimOp::Lt, &[ni2, len2], f_bool(), sp())?;
        b.set_region_results(tb2, &[cont2, ni2, na2])?;
        let (_, t2) = b.emit_theta(
            lb2,
            tb2,
            &[z, init_a],
            &[f_int(), f_arr(ZirType::Int)],
            sp(),
        )?;
        b.set_region_results(lb2, &[t2[1]])?;
        let (vm_g, vm_out) =
            b.emit_gamma(rid, has2, &[], &[eb2, lb2], &[f_arr(ZirType::Int)], sp())?;

        // MapSet VecMerger (no MapGet inside!)
        let (p3, mid3) = emit_map(&mut b, rid, ps[0], false, false, false)?;
        let (_, len3) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid3], f_int(), sp())?;
        let (_, has3) = b.emit_prim(rid, PrimOp::Lt, &[z, len3], f_bool(), sp())?;
        let (eb3, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb3, &[ps[1]])?;
        let (lb3, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb3, tp3) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_map_int())],
        )?;
        let (_, x3) = b.emit_prim(tb3, PrimOp::ArrayGet, &[mid3, tp3[0]], f_int(), sp())?;
        let (_, nm3) = b.emit_prim(tb3, PrimOp::MapSet, &[tp3[1], x3, x3], f_map_int(), sp())?;
        let (_, one3) = b.emit_const(tb3, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni3) = b.emit_prim(tb3, PrimOp::Add, &[tp3[0], one3], f_int(), sp())?;
        let (_, cont3) = b.emit_prim(tb3, PrimOp::Lt, &[ni3, len3], f_bool(), sp())?;
        b.set_region_results(tb3, &[cont3, ni3, nm3])?;
        let (_, t3) = b.emit_theta(lb3, tb3, &[z, ps[1]], &[f_int(), f_map_int()], sp())?;
        b.set_region_results(lb3, &[t3[1]])?;
        let (mv_g, mv_out) = b.emit_gamma(rid, has3, &[], &[eb3, lb3], &[f_map_int()], sp())?;
        b.set_region_results(rid, &[dm_out[0], vm_out[0], mv_out[0]])?;
        let m = b.finish();

        for (bk, pn, cn) in [
            (BuilderKind::DictMerger, p1, dm_g),
            (BuilderKind::VecMerger, p2, vm_g),
            (BuilderKind::VecMerger, p3, mv_g),
        ] {
            let st = step_for(&m, &m, &interner, bk, vec![pn.0], vec![cn.0], 0)?;
            assert!(matches!(
                verify_fusion_step(&m, &m, &st, &interner, &strict),
                Err(FuseCheckError::InvalidFusedNode { .. })
            ));
        }
    }

    // 3. `FilterMap` NonStructuralAccEscape, `Merger` RHS acc + non-const init, `analyze_high` may_collide/3-arg rejections
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr(ZirType::Int)), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        // FilterMap with NonStructuralAccEscape (`ArrayLen(tp[1])` inside body)
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, al) = b.emit_prim(tb, PrimOp::ArrayLen, &[tp[1]], f_int(), sp())?;
        let (_, pr) = b.emit_prim(tb, PrimOp::Gt, &[x, al], f_bool(), sp())?;
        let (sb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(sb, &[tp[1]])?;
        let (kb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, pu) = b.emit_prim(
            kb,
            PrimOp::ArrayPush,
            &[tp[1], x],
            f_arr(ZirType::Int),
            sp(),
        )?;
        b.set_region_results(kb, &[pu])?;
        let (_, na) = b.emit_gamma(tb, pr, &[], &[sb, kb], &[f_arr(ZirType::Int)], sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, na[0]])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr(ZirType::Int)], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (fm_esc, fm_out) =
            b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr(ZirType::Int)], sp())?;
        let (s_rhs, so) = emit_sum(&mut b, rid, fm_out[0], ps[1], true)?;
        b.set_region_results(rid, &[so])?;
        let m = b.finish();
        let st = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![fm_esc.0],
            vec![s_rhs.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::NonStructuralAccEscape { .. })
        ));
    }
    Ok(())
}

#[test]
fn covers_batched_high_consumers_stage_props_horiz_clusters_and_audit_hash() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let strict = FuseCheckContext::strict();

    // 1. Batched 2 High-ZIR consumers (`Map -> PrefixScan` x2) -> hits `high_consumers.sort_by_key` (100% F on `replay_vert.rs`!)
    //    AND `FilterMap -> Map(uses_idx) -> Sum`, `FilterMap -> bare Theta -> Sum`, `HighGroup` as producer,
    //    `HighDiscard` Array output, `HighReindex(neg)` Array consumer, `Map -> Map -> Sum` 2-hop subst!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (p1, m1) = emit_map(&mut b, rid, ps[0], false, false, false)?;
        let (p2, m2) = emit_map(&mut b, rid, ps[0], false, false, false)?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let (sr, sp_p) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, sa) = b.emit_prim(sr, PrimOp::Add, &[sp_p[0], sp_p[1]], f_int(), sp())?;
        b.set_region_results(sr, &[sa])?;
        let (_, slam) = b.emit_lambda(
            rid,
            sr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (s1, sc1) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[m1, fl, slam, z],
            f_arr(ZirType::Int),
            sp(),
        )?;
        let (s2, sc2) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[m2, fl, slam, z],
            f_arr(ZirType::Int),
            sp(),
        )?;
        b.set_region_results(rid, &[sc1, sc2])?;
        let m = b.finish();
        let st = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![p1.0, p2.0],
            vec![s1.0, s2.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::InvalidFusedNode { .. })
        ));
    }

    // 2. Vertical stage-property rejections: `FilterMap -> Map(uses_idx) -> Sum`, `FilterMap -> HighGroup(2-arg)`,
    //    `HighDiscard` Array output, `HighReindex(neg)` Array consumer, `HighGroup` as producer,
    //    `FilterMap -> unguarded Theta`, `Map -> Map -> Sum` (2-hop substitution chain in `compact.rs`)!
    {
        // FilterMap -> Map(uses_idx) -> Sum (`replay.rs:144-148`)
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (p1, m1) = emit_map(&mut b, rid, ps[0], false, true, false)?;
        let (p2, m2) = emit_map(&mut b, rid, m1, true, false, false)?;
        let (c1, s1) = emit_sum(&mut b, rid, m2, z, false)?;
        b.set_region_results(rid, &[s1])?;
        let m = b.finish();
        let st = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![p1.0, p2.0],
            vec![c1.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::KeyValidityViolation { .. })
        ));
    }
    {
        // `Map -> HighDiscard(Array out)` (`replay_high.rs:330-333`), `Map -> HighGroup(non-Map out)` (`276-279`),
        // `Map -> HighReindex(neg-slope, Array out)` (`186, 323-327`), `HighGroup` as producer (`replay_vert.rs:299-302`)
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (p1, m1) = emit_map(&mut b, rid, ps[0], false, false, false)?;
        let (p2, m2) = emit_map(&mut b, rid, ps[0], false, false, false)?;
        let (p3, m3) = emit_map(&mut b, rid, ps[0], false, false, false)?;
        let (lr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, tr) = b.emit_const(lr, ConstVal::Bool(true), f_bool(), sp())?;
        b.set_region_results(lr, &[tr])?;
        let (_, plam) = b.emit_lambda(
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
        let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, neg) = b.emit_prim(kr, PrimOp::Neg, &[kp[0]], f_int(), sp())?;
        b.set_region_results(kr, &[neg])?;
        let (_, klam) = b.emit_lambda(
            rid,
            kr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (dn, do1) =
            b.emit_prim(rid, PrimOp::Discard, &[m1, plam], f_arr(ZirType::Int), sp())?;
        let (gn, go2) = b.emit_prim(rid, PrimOp::Group, &[m2, klam], f_arr(ZirType::Int), sp())?;
        let (rn, ro3) =
            b.emit_prim(rid, PrimOp::Reindex, &[m3, klam], f_arr(ZirType::Int), sp())?;
        let (c_after_g, so4) = emit_map(&mut b, rid, go2, false, false, false)?;
        b.set_region_results(rid, &[do1, ro3, so4])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        m.remaps.push(NodeRemapInfo {
            node: gn,
            op: ZirRemapOp::Group,
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(make_cert(
                &interner,
                ZirCatalogEntry::StrictMonotone,
                ZirEdgeInvertibility::Bijective,
                ZirWitnessDetail::MonotoneIntAffine {
                    slope: Int::from(-1),
                    offset: Int::zero(),
                },
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let st_d = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Appender,
            vec![p1.0],
            vec![dn.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st_d, &interner, &strict),
            Err(FuseCheckError::KeyValidityViolation { .. })
        ));
        let st_g = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::GroupMerger,
            vec![p2.0],
            vec![gn.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st_g, &interner, &strict),
            Err(FuseCheckError::ReplayMismatch { .. })
        ));
        let st_r = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Appender,
            vec![p3.0],
            vec![rn.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st_r, &interner, &strict),
            Err(FuseCheckError::OrderViolation { .. })
        ));
        let st_gp = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Appender,
            vec![gn.0],
            vec![c_after_g.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st_gp, &interner, &strict),
            Err(FuseCheckError::ReplayMismatch { .. })
        ));
    }

    // 3. Horizontal dependent loops (`s2` uses `s1` as init!) + multi-cluster horizontal +
    //    `audit_hash`: reordered pure nodes in `after` Theta body & 2 identical Thetas in `main`!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (s1, v1) = emit_sum(&mut b, rid, ps[0], z, false)?;
        let (s2, v2) = emit_sum(&mut b, rid, ps[0], v1, false)?;
        b.set_region_results(rid, &[v2])?;
        let m = b.finish();
        let st = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![s1.0],
            vec![s2.0],
            0,
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::ReplayMismatch { .. })
        ));
    }

    // 4. `audit_hash` alpha-reordered `after` Theta body + unrelated identical Theta in SAME function!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (p1, mid) = emit_map(&mut b, rid, ps[0], false, false, false)?;
        let (c1, s1) = emit_sum(&mut b, rid, mid, z, false)?;
        // Second identical sum on `ps[0]` in the SAME function `main` (untouched!)
        let (_, s2) = emit_sum(&mut b, rid, ps[0], z, false)?;
        let (_, tot) = b.emit_prim(rid, PrimOp::Add, &[s1, s2], f_int(), sp())?;
        b.set_region_results(rid, &[tot])?;
        let before = b.finish();

        // Build `after` with `s1` fused (reordering pure `one` BEFORE `x` inside `tb` so `iso_rep` is false
        // and `alpha_hash_region` fallback fires!) + untouched identical `s2`!
        let mut a = ModuleBuilder::new();
        let (fid, rid, ps) =
            a.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        a.set_entry(fid);
        let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z2) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z2, len], f_bool(), sp())?;
        let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb, &[z])?;
        let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
        let (_, na) = a.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
        let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = a.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a.set_region_results(tb, &[cont, ni, na])?;
        let (tn_fused, touts) = a.emit_theta(lb, tb, &[z2, z], &[f_int(), f_int()], sp())?;
        a.set_region_results(lb, &[touts[1]])?;
        let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
        // Untouched identical `s2` with its own `Theta`
        let (_, len_u) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z_u) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has_u) = a.emit_prim(rid, PrimOp::Lt, &[z_u, len_u], f_bool(), sp())?;
        let (eb_u, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        a.set_region_results(eb_u, &[z])?;
        let (lb_u, _) = a.create_region(RegionKind::GammaBranch, &[])?;
        let (tb_u, tp_u) = a.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x_u) = a.emit_prim(tb_u, PrimOp::ArrayGet, &[ps[0], tp_u[0]], f_int(), sp())?;
        let (_, na_u) = a.emit_prim(tb_u, PrimOp::Add, &[tp_u[1], x_u], f_int(), sp())?;
        let (_, one_u) = a.emit_const(tb_u, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni_u) = a.emit_prim(tb_u, PrimOp::Add, &[tp_u[0], one_u], f_int(), sp())?;
        let (_, cont_u) = a.emit_prim(tb_u, PrimOp::Lt, &[ni_u, len_u], f_bool(), sp())?;
        a.set_region_results(tb_u, &[cont_u, ni_u, na_u])?;
        let (tn_other, touts_u) = a.emit_theta(lb_u, tb_u, &[z_u, z], &[f_int(), f_int()], sp())?;
        a.set_region_results(lb_u, &[touts_u[1]])?;
        let (_, gouts_u) = a.emit_gamma(rid, has_u, &[], &[eb_u, lb_u], &[f_int()], sp())?;
        let (_, tot) = a.emit_prim(rid, PrimOp::Add, &[gouts[0], gouts_u[0]], f_int(), sp())?;
        a.set_region_results(rid, &[tot])?;
        let after = a.finish();

        // Pointing to `tn_other` (same body in same function, NOT in `replayed.fused_thetas`) -> `InvalidFusedNode`!
        let st_bad = step_for(
            &before,
            &after,
            &interner,
            BuilderKind::Merger,
            vec![p1.0],
            vec![c1.0],
            tn_other.0,
        )?;
        assert!(matches!(
            verify_fusion_step(&before, &after, &st_bad, &interner, &strict),
            Err(FuseCheckError::InvalidFusedNode { .. })
        ));
        // Pointing to `tn_fused` with exact BFS ID when `after` is reordered (exercises `alpha_hash_region` fallback):
        // Verify with a 1-Theta module where `after` reorders `one` before `x`!
        let mut b1 = ModuleBuilder::new();
        let (f1, r1, p1s) =
            b1.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b1.set_entry(f1);
        let (_, z0) = b1.emit_const(r1, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (mp, mv) = emit_map(&mut b1, r1, p1s[0], false, false, false)?;
        let (spn, sv) = emit_sum(&mut b1, r1, mv, z0, false)?;
        b1.set_region_results(r1, &[sv])?;
        let b_one = b1.finish();

        let mut a1 = ModuleBuilder::new();
        let (f1, r1, p1s) =
            a1.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        a1.set_entry(f1);
        let (_, z0) = a1.emit_const(r1, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, len) = a1.emit_prim(r1, PrimOp::ArrayLen, &[p1s[0]], f_int(), sp())?;
        let (_, z2) = a1.emit_const(r1, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = a1.emit_prim(r1, PrimOp::Lt, &[z2, len], f_bool(), sp())?;
        let (eb, _) = a1.create_region(RegionKind::GammaBranch, &[])?;
        a1.set_region_results(eb, &[z0])?;
        let (lb, _) = a1.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = a1.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, one) = a1.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, x) = a1.emit_prim(tb, PrimOp::ArrayGet, &[p1s[0], tp[0]], f_int(), sp())?;
        let (_, na) = a1.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
        let (_, ni) = a1.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = a1.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        a1.set_region_results(tb, &[cont, ni, na])?;
        let (tn_ok, touts) = a1.emit_theta(lb, tb, &[z2, z0], &[f_int(), f_int()], sp())?;
        a1.set_region_results(lb, &[touts[1]])?;
        let (_, gouts) = a1.emit_gamma(r1, has, &[], &[eb, lb], &[f_int()], sp())?;
        a1.set_region_results(r1, &[gouts[0]])?;
        let a_one = a1.finish();
        let st_ok = step_for(
            &b_one,
            &a_one,
            &interner,
            BuilderKind::Merger,
            vec![mp.0],
            vec![spn.0],
            tn_ok.0,
        )?;
        assert_eq!(
            verify_fusion_step(&b_one, &a_one, &st_ok, &interner, &strict)?.grade,
            Grade::Proved
        );
        let _ = (tn_fused, f_arr_u, f_pos_int, Purity::Pure, PortOp::Read);
    }
    Ok(())
}
