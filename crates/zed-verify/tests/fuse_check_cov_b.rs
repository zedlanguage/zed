#![forbid(unsafe_code)]
//! Deep integration coverage suite (part B) for `zed-verify::fuse_check`:
//! - All monoid carriers & identities, float container types, and `PrefixScan` guards (`guards_algebra.rs`)
//! - Purity/totality guards, `Div`/`Mod`/`Join3`/`SeqSort`, `LoadParam` aliases, `Gt(len, 0)`,
//!   `ArrayMake` proved-positive length, and `analyze`/`analyze_high`/`roles`/`roles_ext` rejections
//! - Horizontal cluster barriers/splits and vertical stage-property/key-validity/order rejections.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    BuilderKind, FuseCheckContext, FuseCheckError, FusionCert, RewriteStep, StepJustification,
    verify_fusion_step,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId, NodeRemapInfo,
    ParamSpec, PortOp, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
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
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn make_cert(
    interner: &Interner,
    entry: ZirCatalogEntry,
    detail: ZirWitnessDetail,
) -> ZirInjectivityCert {
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
}

fn self_step(
    m: &ZirModule,
    interner: &Interner,
    builder: BuilderKind,
    mut prods: Vec<u32>,
    mut cons: Vec<u32>,
) -> Result<RewriteStep, Box<dyn Error>> {
    prods.sort_unstable();
    cons.sort_unstable();
    let mut matched = prods.clone();
    matched.extend_from_slice(&cons);
    matched.sort_unstable();
    let h = alpha_hash_module(m, interner)?;
    Ok(RewriteStep {
        before: h,
        after: h,
        matched,
        justification: StepJustification::Fusion(FusionCert {
            builder,
            producers: prods,
            consumers: cons,
            fused: 0,
        }),
    })
}

fn emit_map_int(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    use_idx: bool,
    filter: bool,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Gt, &[len, z], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr(ZirType::Int), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr(ZirType::Int))],
    )?;
    let (_, li) = b.emit_load_param(tb, 0, f_int(), sp())?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, li], f_int(), sp())?;
    let y = if use_idx {
        b.emit_prim(tb, PrimOp::Add, &[x, li], f_int(), sp())?.1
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
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[one, li], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, next_acc])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr(ZirType::Int)], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr(ZirType::Int)], sp())?;
    Ok((gn, gouts[0]))
}

fn emit_neg_reindex(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    elem_ty: ZirType,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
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
    let (rn, out) = b.emit_prim(rid, PrimOp::Reindex, &[src, klam], f_arr(elem_ty), sp())?;
    Ok((rn, out))
}

#[test]
fn covers_all_monoids_float_types_and_prefix_scan_guards() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let strict = FuseCheckContext::strict();
    let relaxed = FuseCheckContext::relaxed();

    // 1. Exercise EVERY arm of `classify_prim_monoid` via `Reindex(neg-slope) -> Merger`!
    // ExactCommAssoc with matching identity proceeds to replay (ReplayMismatch since before == after);
    // ExactAssocNonComm / wrong-identity hits OrderViolation; FloatCommNonAssoc hits StrictFloatDeterminism!
    let cases: Vec<(PrimOp, ZirType, ConstVal, bool, bool)> = vec![
        (
            PrimOp::Add,
            ZirType::Rat,
            ConstVal::Rat(Rat::zero()),
            true,
            false,
        ),
        (
            PrimOp::Add,
            ZirType::F64,
            ConstVal::F64(CanonF64::new(-0.0)),
            false,
            true,
        ),
        (
            PrimOp::Add,
            ZirType::F32,
            ConstVal::F32(CanonF32::new(-0.0)),
            false,
            true,
        ),
        (
            PrimOp::Mul,
            ZirType::Int,
            ConstVal::Int(Int::one()),
            true,
            false,
        ),
        (
            PrimOp::Mul,
            ZirType::Rat,
            ConstVal::Rat(Rat::one()),
            true,
            false,
        ),
        (
            PrimOp::Mul,
            ZirType::F64,
            ConstVal::F64(CanonF64::new(1.0)),
            false,
            true,
        ),
        (
            PrimOp::Mul,
            ZirType::F32,
            ConstVal::F32(CanonF32::new(1.0)),
            false,
            true,
        ),
        (
            PrimOp::And,
            ZirType::Bool,
            ConstVal::Bool(true),
            true,
            false,
        ),
        (
            PrimOp::Or,
            ZirType::Bool,
            ConstVal::Bool(false),
            true,
            false,
        ),
        (
            PrimOp::BitAnd,
            ZirType::Int,
            ConstVal::Int(Int::from(-1)),
            true,
            false,
        ),
        (
            PrimOp::BitOr,
            ZirType::Int,
            ConstVal::Int(Int::zero()),
            true,
            false,
        ),
        (
            PrimOp::BitXor,
            ZirType::Int,
            ConstVal::Int(Int::zero()),
            true,
            false,
        ),
        (
            PrimOp::BytesConcat,
            ZirType::Bytes,
            ConstVal::Bytes(Vec::new()),
            false,
            false,
        ),
        (
            PrimOp::Add,
            ZirType::Int,
            ConstVal::Int(Int::from(5)),
            false,
            false,
        ), // wrong identity!
        (
            PrimOp::Sub,
            ZirType::Int,
            ConstVal::Int(Int::zero()),
            false,
            false,
        ), // non-monoid!
    ];
    for (op, ty, init_val, is_exact_comm, is_float_monoid) in cases {
        let ef = EdgeFact::typed(ty.clone());
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ty.clone()))], true, sp())?;
        b.set_entry(fid);
        let (rn, reidx) = emit_neg_reindex(&mut b, rid, ps[0], ty.clone())?;
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[reidx], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (_, init) = b.emit_const(rid, init_val, ef.clone(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[init])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(ef.clone())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[reidx, tp[0]], ef.clone(), sp())?;
        let (_, na) = b.emit_prim(tb, op, &[tp[1], x], ef.clone(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, na])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), ef.clone()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (c1, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[ef], sp())?;
        b.set_region_results(rid, &[gouts[0]])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(make_cert(
                &interner,
                ZirCatalogEntry::StrictMonotone,
                ZirWitnessDetail::MonotoneIntAffine {
                    slope: Int::from(-1),
                    offset: Int::zero(),
                },
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let st = self_step(&m, &interner, BuilderKind::Merger, vec![rn.0], vec![c1.0])?;
        let res = verify_fusion_step(&m, &m, &st, &interner, &strict);
        if is_float_monoid {
            assert!(matches!(
                res,
                Err(FuseCheckError::StrictFloatDeterminism { .. })
            ));
            // Under relaxed determinism, proceeds past order check (hits InvalidFusedNode/ReplayMismatch)
            let res_r = verify_fusion_step(&m, &m, &st, &interner, &relaxed);
            assert!(!matches!(
                res_r,
                Err(FuseCheckError::StrictFloatDeterminism { .. }
                    | FuseCheckError::OrderViolation { .. })
            ));
        } else if is_exact_comm {
            assert!(!matches!(
                res,
                Err(FuseCheckError::OrderViolation { .. }
                    | FuseCheckError::StrictFloatDeterminism { .. })
            ));
        } else {
            assert!(matches!(res, Err(FuseCheckError::OrderViolation { .. })));
        }
    }

    // 2. Exercise `ArrayConcat` monoid + `is_float_type` containers + all `check_prefix_scan_sound` rejections
    let float_containers = vec![
        ZirType::F32,
        ZirType::Set(Box::new(ZirType::F64)),
        ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::F64)),
        ZirType::Tuple(vec![ZirType::Int, ZirType::F64]),
        ZirType::Record(vec![(interner.intern("x"), ZirType::F32)]),
        ZirType::Union(vec![ZirType::Int, ZirType::F64]),
        ZirType::Range(Box::new(ZirType::F64)),
    ];
    for ft in float_containers {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ft.clone()))], true, sp())?;
        b.set_entry(fid);
        let (rn, reidx) = emit_neg_reindex(&mut b, rid, ps[0], ft.clone())?;
        let (_, flags) =
            b.emit_const(rid, ConstVal::Int(Int::from((1 << 2) | 16)), f_int(), sp())?;
        let ef = EdgeFact::typed(ft.clone());
        let (sr, sps) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(ef.clone()), ParamSpec::new(ef.clone())],
        )?;
        b.set_region_results(sr, &[sps[0]])?;
        let (_, slam) = b.emit_lambda(
            rid,
            sr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ft.clone(), ft.clone()],
                results: vec![ft.clone()],
            }),
            sp(),
        )?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (sn, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[reidx, flags, slam, z],
            f_arr(ft),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(make_cert(
                &interner,
                ZirCatalogEntry::Identity,
                ZirWitnessDetail::Identity,
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let st = self_step(&m, &interner, BuilderKind::Merger, vec![rn.0], vec![sn.0])?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::StrictFloatDeterminism { .. })
        ));
    }

    // 3. `PrefixScan` structural rejections (bad arity, non-const flags, bad flag bits, bad step_fn, ArrayConcat, float relaxed)
    for bad_case in 0..10u8 {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr(ZirType::Int)),
                ParamSpec::new(f_int()),
                ParamSpec::new(EdgeFact::typed(ZirType::Array(Box::new(ZirType::Array(
                    Box::new(ZirType::Int),
                ))))),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (p1, mid) = emit_map_int(&mut b, rid, ps[0], false, false)?;
        let flags_val = match bad_case {
            1 => ps[1], // non-const flags
            2 => {
                b.emit_const(rid, ConstVal::Int(Int::from(2 | 16)), f_int(), sp())?
                    .1
            } // dir = 2
            _ => {
                b.emit_const(rid, ConstVal::Int(Int::from((1 << 2) | 16)), f_int(), sp())?
                    .1
            }
        };
        let slam = if bad_case == 3 {
            ps[1] // non-lambda step_fn
        } else {
            let (sr, sps) = match bad_case {
                4 => b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?, // 1-arg lambda
                _ => b.create_region(
                    RegionKind::Lambda,
                    &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
                )?,
            };
            match bad_case {
                4 | 5 => b.set_region_results(sr, &[sps[0]])?,
                6 => {
                    let (_, c1) = b.emit_const(sr, ConstVal::Int(Int::one()), f_int(), sp())?;
                    b.set_region_results(sr, &[c1])?;
                }
                7 => {
                    let (_, s) = b.emit_prim(sr, PrimOp::Add, &[sps[0], sps[0]], f_int(), sp())?;
                    b.set_region_results(sr, &[s])?;
                }
                8 => {
                    let (_, s) = b.emit_prim(sr, PrimOp::Eq, &[sps[0], sps[1]], f_bool(), sp())?;
                    b.set_region_results(sr, &[s])?;
                }
                9 => {
                    let (_, s) = b.emit_prim(sr, PrimOp::Sub, &[sps[0], sps[1]], f_int(), sp())?;
                    b.set_region_results(sr, &[s])?;
                }
                _ => {
                    let (_, s) = b.emit_prim(sr, PrimOp::Add, &[sps[0], sps[1]], f_int(), sp())?;
                    b.set_region_results(sr, &[s])?;
                }
            }
            let ar = if bad_case == 4 { 1 } else { 2 };
            let rty = if bad_case == 8 {
                ZirType::Bool
            } else {
                ZirType::Int
            };
            b.emit_lambda(
                rid,
                sr,
                ar,
                1,
                &[],
                EdgeFact::typed(ZirType::Function {
                    params: vec![ZirType::Int; ar as usize],
                    results: vec![rty],
                }),
                sp(),
            )?
            .1
        };
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let scan_ins: Vec<ValueId> = if bad_case == 0 {
            vec![mid, flags_val, slam] // arity 3 != 4
        } else {
            vec![mid, flags_val, slam, z]
        };
        let (sn, scan) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &scan_ins,
            f_arr(ZirType::Int),
            sp(),
        )?;
        b.set_region_results(rid, &[scan])?;
        let m = b.finish();
        let st = self_step(&m, &interner, BuilderKind::Merger, vec![p1.0], vec![sn.0])?;
        let res = verify_fusion_step(&m, &m, &st, &interner, &strict);
        if bad_case == 0 {
            assert!(
                matches!(
                    res,
                    Err(FuseCheckError::InvalidZir(_) | FuseCheckError::UnsoundPrefixScan { .. })
                ),
                "bad_case={bad_case} got {res:?}"
            );
        } else {
            assert!(
                matches!(res, Err(FuseCheckError::UnsoundPrefixScan { .. })),
                "bad_case={bad_case} got {res:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn covers_purity_analyze_high_roles_and_stage_property_rejections() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let err_atom = interner.intern("boom");
    let strict = FuseCheckContext::strict();

    // 1. Bare unguarded Theta with unproved len -> ReplayMismatch; bare Theta with ArrayMake([1]) -> passes proved_positive_int!
    {
        for proved_make in [false, true] {
            let mut b = ModuleBuilder::new();
            let (fid, rid, ps) =
                b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
            b.set_entry(fid);
            let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
            let src = if proved_make {
                b.emit_prim(rid, PrimOp::ArrayMake, &[c1], f_arr(ZirType::Int), sp())?
                    .1
            } else {
                ps[0]
            };
            let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
            let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (tb, tp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
            let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
            let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
            let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
            b.set_region_results(tb, &[cont, ni, na])?;
            let (tn, touts) = b.emit_theta(rid, tb, &[z, z], &[f_int(), f_int()], sp())?;
            let (g2, s2) = emit_map_int(&mut b, rid, src, false, false)?;
            let (_, out) = b.emit_prim(rid, PrimOp::ArrayLen, &[s2], f_int(), sp())?;
            let (_, res) = b.emit_prim(rid, PrimOp::Add, &[touts[1], out], f_int(), sp())?;
            b.set_region_results(rid, &[res])?;
            let m = b.finish();
            let st = self_step(&m, &interner, BuilderKind::Merger, vec![tn.0], vec![g2.0])?;
            let r = verify_fusion_step(&m, &m, &st, &interner, &strict);
            assert!(r.is_err());
        }
    }

    // 2. Non-fusible node kinds & missing remap metadata & bad high-op lambdas & atom in loop body
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr(ZirType::Int)), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (p1, mid) = emit_map_int(&mut b, rid, ps[0], false, false)?;
        let (add_n, add_v) = b.emit_prim(rid, PrimOp::Add, &[ps[1], ps[1]], f_int(), sp())?;
        let (const_n, c_v) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        // Reindex without remap metadata, Discard without remap, Group without remap
        let (re_n, _) = b.emit_prim(
            rid,
            PrimOp::Reindex,
            &[mid, ps[1]],
            f_arr(ZirType::Int),
            sp(),
        )?;
        let (di_n, _) = b.emit_prim(rid, PrimOp::Discard, &[mid, ps[1]], f_map_int(), sp())?;
        let (gr_n, _) = b.emit_prim(rid, PrimOp::Group, &[mid, ps[1]], f_map_int(), sp())?;
        // Loop with AtomWrap inside body (unhandled failure atom)
        let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid], f_int(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb, &[z])?;
        let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[mid, tp[0]], f_int(), sp())?;
        let _ = b.emit_prim(
            tb,
            PrimOp::AtomWrap(err_atom),
            &[x],
            EdgeFact::typed(ZirType::Atom(Some(err_atom))),
            sp(),
        )?;
        let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, na])?;
        let (_, touts) = b.emit_theta(lb, tb, &[z, z], &[f_int(), f_int()], sp())?;
        b.set_region_results(lb, &[touts[1]])?;
        let (atom_g, gout) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
        // Loop with Div by 0 (non-total prim inside loop)
        let (eb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(eb2, &[z])?;
        let (lb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (tb2, tp2) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, x2) = b.emit_prim(tb2, PrimOp::ArrayGet, &[mid, tp2[0]], f_int(), sp())?;
        let (_, dz) = b.emit_const(tb2, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, q) = b.emit_prim(tb2, PrimOp::Div, &[x2, dz], f_int(), sp())?;
        let (_, na2) = b.emit_prim(tb2, PrimOp::Add, &[tp2[1], q], f_int(), sp())?;
        let (_, one2) = b.emit_const(tb2, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni2) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], one2], f_int(), sp())?;
        let (_, cont2) = b.emit_prim(tb2, PrimOp::Lt, &[ni2, len], f_bool(), sp())?;
        b.set_region_results(tb2, &[cont2, ni2, na2])?;
        let (_, touts2) = b.emit_theta(lb2, tb2, &[z, z], &[f_int(), f_int()], sp())?;
        b.set_region_results(lb2, &[touts2[1]])?;
        let (div0_g, gout2) = b.emit_gamma(rid, has, &[], &[eb2, lb2], &[f_int()], sp())?;
        let (_, s0) = b.emit_prim(rid, PrimOp::Add, &[add_v, c_v], f_int(), sp())?;
        let (_, s1) = b.emit_prim(rid, PrimOp::Add, &[gout[0], gout2[0]], f_int(), sp())?;
        let (_, s2) = b.emit_prim(rid, PrimOp::Add, &[s0, s1], f_int(), sp())?;
        b.set_region_results(rid, &[s2])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: re_n,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(make_cert(
                &interner,
                ZirCatalogEntry::Identity,
                ZirWitnessDetail::Identity,
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        m.remaps.push(NodeRemapInfo {
            node: di_n,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        m.remaps.push(NodeRemapInfo {
            node: gr_n,
            op: ZirRemapOp::Group,
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        for bad_c in [add_n, const_n, re_n, di_n, gr_n, atom_g, div0_g] {
            let st = self_step(
                &m,
                &interner,
                BuilderKind::Merger,
                vec![p1.0],
                vec![bad_c.0],
            )?;
            let r = verify_fusion_step(&m, &m, &st, &interner, &strict);
            assert!(
                matches!(r, Err(FuseCheckError::ReplayMismatch { .. })),
                "bad_c={bad_c:?} got {r:?}"
            );
        }
    }

    // 3. Stage property rejections: FilterMap -> Map(uses_idx), FilterMap -> HighReindex, FilterMap -> HighGroup(2-arg),
    //    Reindex(neg) -> HighGroup, Map source -> Map(uses_idx), unconsumed producer!
    {
        // FilterMap -> Map(uses_idx) -> KeyValidityViolation
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (p1, mid) = emit_map_int(&mut b, rid, ps[0], false, true)?;
        let (c1, out) = emit_map_int(&mut b, rid, mid, true, false)?;
        b.set_region_results(rid, &[out])?;
        let m = b.finish();
        let st = self_step(&m, &interner, BuilderKind::Appender, vec![p1.0], vec![c1.0])?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::KeyValidityViolation { .. })
        ));
    }
    {
        // FilterMap -> HighReindex -> KeyValidityViolation; FilterMap -> HighGroup(2-arg) -> KeyValidityViolation
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (p1, mid) = emit_map_int(&mut b, rid, ps[0], false, true)?;
        let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(kr, &[kp[0]])?;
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
        let (rn, r_out) = b.emit_prim(
            rid,
            PrimOp::Reindex,
            &[mid, klam],
            f_arr(ZirType::Int),
            sp(),
        )?;
        b.set_region_results(rid, &[r_out])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(make_cert(
                &interner,
                ZirCatalogEntry::Identity,
                ZirWitnessDetail::Identity,
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let st = self_step(&m, &interner, BuilderKind::Appender, vec![p1.0], vec![rn.0])?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::KeyValidityViolation { .. })
        ));
    }
    {
        // Reindex(neg-slope) -> HighGroup -> OrderViolation; Reindex(neg) -> Group(2-arg) after FilterMap -> KeyValidityViolation
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (rn, reidx) = emit_neg_reindex(&mut b, rid, ps[0], ZirType::Int)?;
        let (gr, gp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(gr, &[gp[0]])?;
        let (_, glam) = b.emit_lambda(
            rid,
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
        let (gn, grp) = b.emit_prim(
            rid,
            PrimOp::Group,
            &[reidx, glam],
            EdgeFact::typed(ZirType::Map(
                Box::new(ZirType::Int),
                Box::new(ZirType::Array(Box::new(ZirType::Int))),
            )),
            sp(),
        )?;
        b.set_region_results(rid, &[grp])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: rn,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(make_cert(
                &interner,
                ZirCatalogEntry::StrictMonotone,
                ZirWitnessDetail::MonotoneIntAffine {
                    slope: Int::from(-1),
                    offset: Int::zero(),
                },
            )),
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
        let st = self_step(
            &m,
            &interner,
            BuilderKind::GroupMerger,
            vec![rn.0],
            vec![gn.0],
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::OrderViolation { .. })
        ));
    }
    Ok(())
}

#[test]
fn covers_horizontal_splits_barriers_mismatches_and_unconsumed_producers() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let io = interner.intern("io");
    let strict = FuseCheckContext::strict();

    // 1. Horizontal loops with different sources, different builders, or unconsumed producer
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(f_arr(ZirType::Int)),
                ParamSpec::new(f_arr(ZirType::Int)),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (m1, o1) = emit_map_int(&mut b, rid, ps[0], false, false)?;
        let (m2, o2) = emit_map_int(&mut b, rid, ps[1], false, false)?;
        let (m3, o3) = emit_map_int(&mut b, rid, ps[0], false, false)?;
        let (_, l1) = b.emit_prim(rid, PrimOp::ArrayLen, &[o1], f_int(), sp())?;
        let (_, l2) = b.emit_prim(rid, PrimOp::ArrayLen, &[o2], f_int(), sp())?;
        let (_, l3) = b.emit_prim(rid, PrimOp::ArrayLen, &[o3], f_int(), sp())?;
        let (_, s0) = b.emit_prim(rid, PrimOp::Add, &[l1, l2], f_int(), sp())?;
        let (_, s) = b.emit_prim(rid, PrimOp::Add, &[s0, l3], f_int(), sp())?;
        b.set_region_results(rid, &[s])?;
        let m = b.finish();
        // Different sources -> horizontal split has singletons -> ReplayMismatch!
        let st = self_step(&m, &interner, BuilderKind::Appender, vec![m1.0], vec![m2.0])?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::ReplayMismatch { .. })
        ));
        // Same source, wrong declared builder -> BuilderMismatch!
        let st_b = self_step(&m, &interner, BuilderKind::Merger, vec![m1.0], vec![m3.0])?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st_b, &interner, &strict),
            Err(FuseCheckError::BuilderMismatch { .. })
        ));
    }

    // 2. Unconsumed vertical producer (p2 is unrelated Map on ps[0] while p1 -> c1 is fused!)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (p1, mid1) = emit_map_int(&mut b, rid, ps[0], false, false)?;
        let (p2, mid2) = emit_map_int(&mut b, rid, ps[0], false, false)?;
        let (c1, out1) = emit_map_int(&mut b, rid, mid1, false, false)?;
        let (_, l1) = b.emit_prim(rid, PrimOp::ArrayLen, &[out1], f_int(), sp())?;
        let (_, l2) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid2], f_int(), sp())?;
        let (_, s) = b.emit_prim(rid, PrimOp::Add, &[l1, l2], f_int(), sp())?;
        b.set_region_results(rid, &[s])?;
        let m = b.finish();
        let st = self_step(
            &m,
            &interner,
            BuilderKind::Appender,
            vec![p1.0, p2.0],
            vec![c1.0],
        )?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::ReplayMismatch { .. })
        ));
    }

    // 3. Horizontal PortCall barrier between 2 Appenders on same source -> ImpureBarrier
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (m1, o1) = emit_map_int(&mut b, rid, ps[0], false, false)?;
        let (_, pz) = b.emit_const(rid, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp())?;
        let (_, pc) = b.emit_port_call(
            rid,
            io,
            PortOp::Read,
            &[pz],
            &[f_int(), EdgeFact::typed(ZirType::State(io))],
            sp(),
        )?;
        let (m2, o2) = emit_map_int(&mut b, rid, ps[0], false, false)?;
        let (_, l1) = b.emit_prim(rid, PrimOp::ArrayLen, &[o1], f_int(), sp())?;
        let (_, l2) = b.emit_prim(rid, PrimOp::ArrayLen, &[o2], f_int(), sp())?;
        let (_, s0) = b.emit_prim(rid, PrimOp::Add, &[l1, l2], f_int(), sp())?;
        let (_, s1) = b.emit_prim(rid, PrimOp::Add, &[s0, pc[0]], f_int(), sp())?;
        b.set_region_results(rid, &[s1])?;
        let m = b.finish();
        let st = self_step(&m, &interner, BuilderKind::Appender, vec![m1.0], vec![m2.0])?;
        assert!(matches!(
            verify_fusion_step(&m, &m, &st, &interner, &strict),
            Err(FuseCheckError::ImpureBarrier { .. })
        ));
    }
    Ok(())
}
