#![forbid(unsafe_code)]
//! Deep integration coverage suite (part G) closing remaining branches across
//! `analyze_loop.rs`, `replay.rs`, `replay_vert.rs`, `replay_horiz.rs`,
//! `prune.rs`, `compact.rs`, `audit.rs`, `audit_hash.rs`, and `fuse_check.rs`.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    BuilderKind, FuseCheckContext, FuseCheckError, FusionCert, Grade, RewriteStep,
    StepJustification, VerifyCert, verify_fusion_cert, verify_fusion_step, verify_fusion_trace,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ElseArm, EmptyLevelPolicy, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeId, NodeKind, NodeRemapInfo, OriginDescriptor, ParamSpec, PrimOp, RegionId,
    RegionKind, RemapMoveKind, ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION,
    ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType,
    ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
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
    filter: bool,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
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
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let na = if filter {
        let (_, pr) = b.emit_prim(tb, PrimOp::Gt, &[x, z], f_bool(), sp())?;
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
        b.emit_gamma(tb, pr, &[], &[sb, kb], &[f_arr(ZirType::Int)], sp())?
            .1[0]
    } else {
        b.emit_prim(
            tb,
            PrimOp::ArrayPush,
            &[tp[1], x],
            f_arr(ZirType::Int),
            sp(),
        )?
        .1
    };
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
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
    use_idx: bool,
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
    let v = if use_idx {
        // Nested Gamma returning `tp[0]` -> hits `analyze_loop.rs:228`!
        let (_, tr) = b.emit_const(tb, ConstVal::Bool(true), f_bool(), sp())?;
        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(g0, &[tp[0]])?;
        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(g1, &[tp[0]])?;
        let (_, iv) = b.emit_gamma(tb, tr, &[], &[g0, g1], &[f_int()], sp())?;
        b.emit_prim(tb, PrimOp::Add, &[x, iv[0]], f_int(), sp())?.1
    } else {
        x
    };
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], v], f_int(), sp())?;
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
fn covers_prune_compact_audit_audit_hash_and_fuse_check_errors() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let u = interner.intern("uninvolved");
    let a1 = interner.intern("errA");
    let a2 = interner.intern("errB");
    let strict = FuseCheckContext::strict();

    // 1. `prune.rs` (lambda w/ nested Gamma `170-172`, kp.source `102`, non-prunable dead node `216`)
    //    & `compact.rs` (dead kp.source `382`, dead DynamicKey `393-394`)!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, dk) = b.emit_const(rid, ConstVal::Int(Int::from(7)), f_int(), sp())?;
        let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, tr) = b.emit_const(kr, ConstVal::Bool(true), f_bool(), sp())?;
        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(g0, &[kp[0]])?;
        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(g1, &[kp[0]])?;
        let (_, gv) = b.emit_gamma(kr, tr, &[], &[g0, g1], &[f_int()], sp())?;
        let (_, ka) = b.emit_prim(kr, PrimOp::Add, &[gv[0], kp[0]], f_int(), sp())?;
        b.set_region_results(kr, &[ka])?;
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
        let (rn, rv) = b.emit_prim(
            rid,
            PrimOp::Reindex,
            &[ps[0], klam],
            f_arr(ZirType::Int),
            sp(),
        )?;
        let (cn, sv) = emit_sum(&mut b, rid, rv, z, false)?;
        b.set_region_results(rid, &[sv])?;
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
                ZirEdgeInvertibility::Bijective,
                ZirWitnessDetail::Identity,
            )),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        // Add keypaths: one with live source `ps[0]` (`prune.rs:102`, `compact.rs:381`)
        // and one with `source: None` + `DynamicKey(dk)` (`compact.rs:384, 391`)!
        m.keypaths.push(ValueKeyPath::derived(
            z,
            ps[0],
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::Rank(0)]),
            OriginDescriptor::synthetic(),
        ));
        m.keypaths.push(ValueKeyPath {
            value: sv,
            source: None,
            transform: LineageTransform::Preserve,
            keypath: KeyPath::from_steps(vec![KeyStep::DynamicKey(dk)]),
            origin: OriginDescriptor::synthetic(),
        });
        let st = step_for(
            &m,
            &m,
            &interner,
            BuilderKind::Merger,
            vec![rn.0],
            vec![cn.0],
            0,
        )?;
        let res = verify_fusion_step(&m, &m, &st, &interner, &strict);
        assert!(
            matches!(res, Err(FuseCheckError::InvalidFusedNode { .. })),
            "cov_g block1 got {res:?}"
        );
    }

    // 2. `audit.rs` (`165` impure fused_nid, `239` renumbered `.or_else`, `247` 2nd batched Theta forged Unique,
    //    `269` func result forged Unique, `303` Theta out forged Unique, `309` Gamma out forged Unique, `361` Entry-10 BitXor ok)
    //    & `audit_hash.rs` (`118-121` unrelated different-body Theta when replayed == after, uninvolved tampering matrix)!
    {
        type ModPair = (ZirModule, ZirModule, NodeId, NodeId, NodeId, NodeId);
        let build_map_sum_and_mul = |forged_mode: u8| -> Result<ModPair, Box<dyn Error>> {
            let mut b = ModuleBuilder::new();
            let (fid, rid, ps) =
                b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
            b.set_entry(fid);
            let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, one_r) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (p1, m1) = emit_map(&mut b, rid, ps[0], false)?;
            let (c1, s1) = emit_sum(&mut b, rid, m1, z, false)?;
            // Different-body untouched Mul loop
            let (_, lm) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
            let (_, hm) = b.emit_prim(rid, PrimOp::Lt, &[z, lm], f_bool(), sp())?;
            let (ebm, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            b.set_region_results(ebm, &[one_r])?;
            let (lbm, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (tbm, tpm) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (_, xm) = b.emit_prim(tbm, PrimOp::ArrayGet, &[ps[0], tpm[0]], f_int(), sp())?;
            let (_, nam) = b.emit_prim(tbm, PrimOp::Mul, &[tpm[1], xm], f_int(), sp())?;
            let (_, om) = b.emit_const(tbm, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, nim) = b.emit_prim(tbm, PrimOp::Add, &[tpm[0], om], f_int(), sp())?;
            let (_, com) = b.emit_prim(tbm, PrimOp::Lt, &[nim, lm], f_bool(), sp())?;
            b.set_region_results(tbm, &[com, nim, nam])?;
            let (_, tom) = b.emit_theta(lbm, tbm, &[z, one_r], &[f_int(), f_int()], sp())?;
            b.set_region_results(lbm, &[tom[1]])?;
            let (_, gvm) = b.emit_gamma(rid, hm, &[], &[ebm, lbm], &[f_int()], sp())?;
            let (_, tot) = b.emit_prim(rid, PrimOp::Add, &[s1, gvm[0]], f_int(), sp())?;
            b.set_region_results(rid, &[tot])?;
            let before = b.finish();

            let mut a = ModuleBuilder::new();
            let (fid, rid, ps) =
                a.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
            a.set_entry(fid);
            let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, one_r) = a.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, l1) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
            let (_, z2) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, h1) = a.emit_prim(rid, PrimOp::Lt, &[z2, l1], f_bool(), sp())?;
            let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
            a.set_region_results(eb, &[z])?;
            let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
            let (tb, tp) = a.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (_, x) = a.emit_prim(tb, PrimOp::ArrayGet, &[ps[0], tp[0]], f_int(), sp())?;
            let mut na_f = f_int();
            if forged_mode == 1 {
                na_f.purity = zed_zir::Purity::Impure;
            }
            let (_, na) = a.emit_prim(tb, PrimOp::Add, &[tp[1], x], na_f, sp())?;
            let (_, one) = a.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ni) = a.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
            let (_, co) = a.emit_prim(tb, PrimOp::Lt, &[ni, l1], f_bool(), sp())?;
            a.set_region_results(tb, &[co, ni, na])?;
            let mut to_f = f_int();
            if forged_mode == 2 {
                to_f.alias = AliasClass::Unique;
            }
            let (tn_fused, to) = a.emit_theta(lb, tb, &[z2, z], &[f_int(), to_f], sp())?;
            a.set_region_results(lb, &[to[1]])?;
            let mut go_f = f_int();
            if forged_mode == 3 {
                go_f.alias = AliasClass::Unique;
            }
            let (_, gv) = a.emit_gamma(rid, h1, &[], &[eb, lb], &[go_f], sp())?;
            // Untouched Mul loop
            let (_, lm) = a.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
            let (_, hm) = a.emit_prim(rid, PrimOp::Lt, &[z, lm], f_bool(), sp())?;
            let (ebm, _) = a.create_region(RegionKind::GammaBranch, &[])?;
            a.set_region_results(ebm, &[one_r])?;
            let (lbm, _) = a.create_region(RegionKind::GammaBranch, &[])?;
            let (tbm, tpm) = a.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (_, xm) = a.emit_prim(tbm, PrimOp::ArrayGet, &[ps[0], tpm[0]], f_int(), sp())?;
            let (_, nam) = a.emit_prim(tbm, PrimOp::Mul, &[tpm[1], xm], f_int(), sp())?;
            let (_, om) = a.emit_const(tbm, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, nim) = a.emit_prim(tbm, PrimOp::Add, &[tpm[0], om], f_int(), sp())?;
            let (_, com) = a.emit_prim(tbm, PrimOp::Lt, &[nim, lm], f_bool(), sp())?;
            a.set_region_results(tbm, &[com, nim, nam])?;
            let (tn_mul, tom) = a.emit_theta(lbm, tbm, &[z, one_r], &[f_int(), f_int()], sp())?;
            a.set_region_results(lbm, &[tom[1]])?;
            let (_, gvm) = a.emit_gamma(rid, hm, &[], &[ebm, lbm], &[f_int()], sp())?;
            let mut tot_f = f_int();
            if forged_mode == 4 {
                tot_f.alias = AliasClass::Unique;
            }
            let (_, tot) = a.emit_prim(rid, PrimOp::Add, &[gv[0], gvm[0]], tot_f, sp())?;
            a.set_region_results(rid, &[tot])?;
            Ok((before, a.finish(), p1, c1, tn_fused, tn_mul))
        };

        // mode 0: pointing `fusion.fused` to `tn_mul` (unrelated different-body Theta, replayed_hash == after_hash!)
        // -> hits `audit.rs:239` (100% F!) AND `audit_hash.rs:97-122` (`InvalidFusedNode`)!
        let (b0, a0, p1, c1, tn_f, tn_mul) = build_map_sum_and_mul(0)?;
        let st_ok = step_for(
            &b0,
            &a0,
            &interner,
            BuilderKind::Merger,
            vec![p1.0],
            vec![c1.0],
            tn_f.0,
        )?;
        assert_eq!(
            verify_fusion_step(&b0, &a0, &st_ok, &interner, &strict)?.grade,
            Grade::Proved
        );
        let st_mul = step_for(
            &b0,
            &a0,
            &interner,
            BuilderKind::Merger,
            vec![p1.0],
            vec![c1.0],
            tn_mul.0,
        )?;
        assert!(matches!(
            verify_fusion_step(&b0, &a0, &st_mul, &interner, &strict),
            Err(FuseCheckError::InvalidFusedNode { .. })
        ));
        // mode 1: impure PortCall inside `after`'s fused Theta -> `audit.rs:165` (`ImpureBarrier`)
        let (b1, a1, p1, c1, tn_f, _) = build_map_sum_and_mul(1)?;
        let st1 = step_for(
            &b1,
            &a1,
            &interner,
            BuilderKind::Merger,
            vec![p1.0],
            vec![c1.0],
            tn_f.0,
        )?;
        assert!(matches!(
            verify_fusion_step(&b1, &a1, &st1, &interner, &strict),
            Err(FuseCheckError::ImpureBarrier { .. })
        ));
        // modes 2, 3, 4: forged Unique on Theta out (`303`), Gamma out (`309`), func result (`269`)
        for mode in 2..=4u8 {
            let (bm, am, p1, c1, tn_f, _) = build_map_sum_and_mul(mode)?;
            let stm = step_for(
                &bm,
                &am,
                &interner,
                BuilderKind::Merger,
                vec![p1.0],
                vec![c1.0],
                tn_f.0,
            )?;
            assert!(matches!(
                verify_fusion_step(&bm, &am, &stm, &interner, &strict),
                Err(FuseCheckError::ForgedUniqueAlias { .. })
            ));
        }

        // `fuse_check.rs`: error paths on `verify_fusion_step` (`113`), `verify_fusion_cert` (`152, 162, 163, 174, 288, 306`),
        // `verify_fusion_trace` (`218, 219, 220, 223, 227`)!
        let mut invalid_mod = a0.clone();
        invalid_mod
            .funcs
            .get_mut(zed_zir::FuncId(0))
            .ok_or("missing func")?
            .body = RegionId(999);
        assert!(matches!(
            verify_fusion_step(&b0, &invalid_mod, &st_ok, &interner, &strict),
            Err(FuseCheckError::InvalidZir(_))
        ));
        let h_b0 = alpha_hash_module(&b0, &interner)?;
        let h_a0 = alpha_hash_module(&a0, &interner)?;
        // Empty cert with signature mismatch (`fuse_check.rs:152`)
        let mut a_sig = b0.clone();
        a_sig
            .funcs
            .get_mut(zed_zir::FuncId(0))
            .ok_or("missing func")?
            .exported = false;
        let cert_empty = VerifyCert {
            initial: h_b0,
            final_addr: alpha_hash_module(&a_sig, &interner)?,
            steps: Vec::new(),
        };
        assert!(matches!(
            verify_fusion_cert(&b0, &a_sig, &cert_empty, &interner, &strict),
            Err(FuseCheckError::InvalidCert(_))
        ));
        // Non-fusion justification on cert (`162`) & trace (`219`)
        let bad_just = RewriteStep {
            before: h_b0,
            after: h_a0,
            matched: vec![p1.0, c1.0],
            justification: StepJustification::Law {
                law: zed_verify::AlgebraLawId::IdentityReindex,
                side: None,
            },
        };
        let cert_bj = VerifyCert {
            initial: h_b0,
            final_addr: h_a0,
            steps: vec![bad_just.clone()],
        };
        assert!(matches!(
            verify_fusion_cert(&b0, &a0, &cert_bj, &interner, &strict),
            Err(FuseCheckError::UnsupportedJustification { .. })
        ));
        assert!(matches!(
            verify_fusion_trace(&b0, &[&a0], &cert_bj, &interner, &strict),
            Err(FuseCheckError::UnsupportedJustification { .. })
        ));
        // Invalid `next_state` (`218`), bad step sets (`163, 220`), bad step.after (`223`), failing verify_step_body (`174, 227`)
        let cert_ok = VerifyCert {
            initial: h_b0,
            final_addr: h_a0,
            steps: vec![st_ok.clone()],
        };
        assert!(matches!(
            verify_fusion_trace(&b0, &[&invalid_mod], &cert_ok, &interner, &strict),
            Err(FuseCheckError::InvalidZir(_))
        ));
        assert!(matches!(
            verify_fusion_trace(&b0, &[&b0], &cert_ok, &interner, &strict),
            Err(FuseCheckError::AfterHashMismatch)
        ));
        let mut bad_sets = st_ok.clone();
        bad_sets.matched = vec![9999, 10000];
        bad_sets.justification = StepJustification::Fusion(FusionCert {
            builder: BuilderKind::Merger,
            producers: vec![9999],
            consumers: vec![10000],
            fused: tn_f.0,
        });
        let cert_bs = VerifyCert {
            initial: h_b0,
            final_addr: h_a0,
            steps: vec![bad_sets],
        };
        assert!(matches!(
            verify_fusion_cert(&b0, &a0, &cert_bs, &interner, &strict),
            Err(FuseCheckError::NodeOutOfBounds { .. })
        ));
        assert!(matches!(
            verify_fusion_trace(&b0, &[&a0], &cert_bs, &interner, &strict),
            Err(FuseCheckError::NodeOutOfBounds { .. })
        ));
        let cert_fail_body = VerifyCert {
            initial: h_b0,
            final_addr: h_a0,
            steps: vec![st_mul.clone()],
        };
        assert!(matches!(
            verify_fusion_cert(&b0, &a0, &cert_fail_body, &interner, &strict),
            Err(FuseCheckError::InvalidFusedNode { .. })
        ));
        assert!(matches!(
            verify_fusion_trace(&b0, &[&a0], &cert_fail_body, &interner, &strict),
            Err(FuseCheckError::InvalidFusedNode { .. })
        ));
        // 2-step cert where step 0 fails replay (`178, 288`) & where step 0 replays ok but `fused` is invalid (`306`)!
        let mut st1_tail = st_ok.clone();
        st1_tail.before = h_a0;
        let mut st0_bad_rep = st_ok.clone();
        st0_bad_rep.justification = StepJustification::Fusion(FusionCert {
            builder: BuilderKind::Appender,
            producers: vec![p1.0],
            consumers: vec![c1.0],
            fused: tn_f.0,
        });
        let cert_2_rep = VerifyCert {
            initial: h_b0,
            final_addr: h_a0,
            steps: vec![st0_bad_rep, st1_tail.clone()],
        };
        assert!(matches!(
            verify_fusion_cert(&b0, &a0, &cert_2_rep, &interner, &strict),
            Err(FuseCheckError::BuilderMismatch { .. })
        ));
        let mut st0_bad_fused = st_ok;
        st0_bad_fused.justification = StepJustification::Fusion(FusionCert {
            builder: BuilderKind::Merger,
            producers: vec![p1.0],
            consumers: vec![c1.0],
            fused: 0,
        });
        let cert_2_aud = VerifyCert {
            initial: h_b0,
            final_addr: h_a0,
            steps: vec![st0_bad_fused, st1_tail],
        };
        assert!(matches!(
            verify_fusion_cert(&b0, &a0, &cert_2_aud, &interner, &strict),
            Err(FuseCheckError::InvalidFusedNode { .. })
        ));
    }

    // 3. `audit_hash.rs` uninvolved-function structural diff matrix (`281, 285, 289, 310, 358, 373, 409, 423, 468, 474, 486`)
    for diff_case in 0..8u8 {
        let build_u =
            |tampered: bool| -> Result<(ZirModule, NodeId, NodeId, NodeId), Box<dyn Error>> {
                let mut b = ModuleBuilder::new();
                let (fid, rid, ps) =
                    b.begin_function(f, &[ParamSpec::new(f_arr(ZirType::Int))], true, sp())?;
                b.set_entry(fid);
                let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
                let (p1, m1) = emit_map(&mut b, rid, ps[0], false)?;
                let (c1, s1) = emit_sum(&mut b, rid, m1, z, false)?;
                b.set_region_results(rid, &[s1])?;
                // Uninvolved function `u`
                let mut up0 = f_int();
                if tampered && diff_case == 0 {
                    up0.purity = zed_zir::Purity::Impure;
                }
                let (_, ur, ups) = b.begin_function(
                    u,
                    &[ParamSpec::new(up0), ParamSpec::new(f_arr(ZirType::Int))],
                    false,
                    sp(),
                )?;
                let (_, uz) = b.emit_const(ur, ConstVal::Int(Int::zero()), f_int(), sp())?;
                let mut u_remap = None;
                let u_res = match diff_case {
                    0 => ups[0],
                    1 => {
                        // Gamma branch count diff (`423`)
                        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                        b.set_region_results(g0, &[ups[0]])?;
                        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                        b.set_region_results(g1, &[uz])?;
                        if tampered {
                            let (g2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
                            b.set_region_results(g2, &[uz])?;
                            b.emit_gamma(ur, ups[0], &[], &[g0, g1, g2], &[f_int()], sp())?
                                .1[0]
                        } else {
                            b.emit_gamma(ur, ups[0], &[], &[g0, g1], &[f_int()], sp())?
                                .1[0]
                        }
                    }
                    2..=4 => {
                        // ElseHandle arm count (`468`), arm atom (`474`), default Some vs None (`486`)
                        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
                        b.set_region_results(eb, &[ups[0]])?;
                        let (h1, _) =
                            b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(f_int())])?;
                        b.set_region_results(h1, &[uz])?;
                        let (arms, def) = match (diff_case, tampered) {
                            (2, true) => {
                                let (h2, _) = b.create_region(
                                    RegionKind::ElseHandler,
                                    &[ParamSpec::new(f_int())],
                                )?;
                                b.set_region_results(h2, &[ups[0]])?;
                                (
                                    vec![
                                        ElseArm {
                                            atom: a1,
                                            handler: h1,
                                        },
                                        ElseArm {
                                            atom: a2,
                                            handler: h2,
                                        },
                                    ],
                                    None,
                                )
                            }
                            (3, true) => (
                                vec![ElseArm {
                                    atom: a2,
                                    handler: h1,
                                }],
                                None,
                            ),
                            (4, true) => {
                                let (dh, _) = b.create_region(
                                    RegionKind::ElseHandler,
                                    &[ParamSpec::new(f_int())],
                                )?;
                                b.set_region_results(dh, &[uz])?;
                                (
                                    vec![ElseArm {
                                        atom: a1,
                                        handler: h1,
                                    }],
                                    Some(dh),
                                )
                            }
                            _ => (
                                vec![ElseArm {
                                    atom: a1,
                                    handler: h1,
                                }],
                                None,
                            ),
                        };
                        b.emit_else_handle(ur, eb, &arms, def, &[], &[f_int()], sp())?
                            .1[0]
                    }
                    5 => {
                        // Lambda arity diff (`409`)
                        if tampered {
                            let (lr, lp) = b.create_region(
                                RegionKind::Lambda,
                                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
                            )?;
                            b.set_region_results(lr, &[lp[0]])?;
                            let _ = b.emit_lambda(
                                ur,
                                lr,
                                2,
                                1,
                                &[],
                                EdgeFact::typed(ZirType::Function {
                                    params: vec![ZirType::Int, ZirType::Int],
                                    results: vec![ZirType::Int],
                                }),
                                sp(),
                            )?;
                        } else {
                            let (lr, lp) =
                                b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
                            b.set_region_results(lr, &[lp[0]])?;
                            let _ = b.emit_lambda(
                                ur,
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
                        }
                        ups[0]
                    }
                    6 => {
                        // Result value mismatch (`373`) & edge fact diff (`289`)
                        let mut af = f_int();
                        if tampered {
                            af.alias = AliasClass::Unique;
                        }
                        let (_, s) = b.emit_prim(ur, PrimOp::Add, &[ups[0], uz], af, sp())?;
                        if tampered { uz } else { s }
                    }
                    _ => {
                        // NodeRemapInfo diff (`310`): `Discard` vs `ArrayPush` or `may_collide` diff
                        let (pr, _) =
                            b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
                        let (_, ut_in) = b.emit_const(pr, ConstVal::Bool(true), f_bool(), sp())?;
                        b.set_region_results(pr, &[ut_in])?;
                        let (_, pl) = b.emit_lambda(
                            ur,
                            pr,
                            1,
                            1,
                            &[],
                            EdgeFact::typed(ZirType::Function {
                                params: vec![ZirType::Int],
                                results: vec![ZirType::Bool],
                            }),
                            sp(),
                        )?;
                        let (dn, dv) = b.emit_prim(
                            ur,
                            PrimOp::Discard,
                            &[ups[1], pl],
                            f_arr(ZirType::Int),
                            sp(),
                        )?;
                        u_remap = Some(NodeRemapInfo {
                            node: dn,
                            op: ZirRemapOp::Discard { top_down: false },
                            cert: None,
                            lineage: LineageTransform::Preserve,
                            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                            may_collide: tampered,
                        });
                        b.emit_prim(ur, PrimOp::ArrayLen, &[dv], f_int(), sp())?.1
                    }
                };
                b.set_region_results(ur, &[u_res])?;
                let mut m = b.finish();
                if let Some(info) = u_remap {
                    m.remaps.push(info);
                }
                let tn = m
                    .nodes
                    .iter_enumerated()
                    .find_map(|(n, nd)| matches!(nd.kind, NodeKind::Theta { .. }).then_some(n))
                    .ok_or("missing theta")?;
                Ok((m, p1, c1, tn))
            };
        let (bm, p1, c1, tn) = build_u(false)?;
        let (am, _, _, _) = build_u(true)?;
        let st = step_for(
            &bm,
            &am,
            &interner,
            BuilderKind::Merger,
            vec![p1.0],
            vec![c1.0],
            tn.0,
        )?;
        let res = verify_fusion_step(&bm, &am, &st, &interner, &strict);
        assert!(
            matches!(res, Err(FuseCheckError::UninvolvedTampering { .. })),
            "diff_case={diff_case} got {res:?}"
        );
    }
    Ok(())
}
