//! Focused branch, closure, and refusal coverage tests for `affine_solve`,
//! `affine_wf`, `guard`, and `analyze`.

use zed_ds::DenseMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_zir::{
    ApplyTarget, Congruence, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntrinsicId,
    IntrinsicTag, ModuleBuilder, ParamSpec, PrimOp, RegionKind, TierVariantEntry, ValueId,
    ZirAdKind, ZirAdSite, ZirCExport, ZirFfiPrim, ZirForeignImport, ZirLinalgOp, ZirLinalgTag,
    ZirType,
};

use super::affine_wf::{
    AffineWavefrontError, AffineWavefrontShape, skew_shear, solve_affine_wavefront,
    unimodular_completion, verify_affine_wavefront_shape,
};
use super::analyze::{Reject, analyze_func, resolve_value};
use super::guard::{CmpOp, DimRange, GuardArena, GuardCtx, GuardNode, const_int_of};
use super::lower_tests::{Res, b_f, call_self, i_f, int_c, shift, sp};
use super::special_func_mask;
use super::{RecDpConfig, rec_dp_module};

#[test]
fn affine_wavefront_verifiers_overflows_and_slices_cover_all_arms() {
    let sh_cone = solve_affine_wavefront(2, &[vec![0, 1], vec![1, 1], vec![1, -1]])
        .expect("2d cone expansion");
    assert_eq!(sh_cone.normal, vec![2, 1]);

    let sh12 = solve_affine_wavefront(2, &[vec![1, 0], vec![-1, 1]]).expect("2d [1, 2]");
    assert_eq!(sh12.normal, vec![1, 2]);
    assert_eq!(sh12.slice_points(&[3, 3], 1), vec![vec![1, 0]]);
    assert_eq!(sh12.wave_bounds(&[3]), None);
    assert!(sh12.slice_points(&[3], 0).is_empty());

    let huge = AffineWavefrontShape {
        dims: 1,
        normal: vec![i64::MAX],
        min_wave_step: 1,
        max_wave_lag: 1,
        is_axis_nonneg: true,
        unimodular_shear: vec![vec![1]],
    };
    assert_eq!(huge.wave_bounds(&[10]), None);

    let deps2 = vec![vec![1, 0], vec![0, 1]];
    let ok2 = solve_affine_wavefront(2, &deps2).expect("2d unit");
    assert_eq!(
        verify_affine_wavefront_shape(&ok2, &[]),
        Err(AffineWavefrontError::NoDependences)
    );
    let mut bad_len = ok2.clone();
    bad_len.normal = vec![1];
    assert_eq!(
        verify_affine_wavefront_shape(&bad_len, &deps2),
        Err(AffineWavefrontError::BadNormal)
    );
    let mut bad_step = ok2.clone();
    bad_step.min_wave_step += 1;
    assert_eq!(
        verify_affine_wavefront_shape(&bad_step, &deps2),
        Err(AffineWavefrontError::BadSummary)
    );
    let mut bad_axis = ok2.clone();
    bad_axis.is_axis_nonneg = false;
    assert_eq!(
        verify_affine_wavefront_shape(&bad_axis, &deps2),
        Err(AffineWavefrontError::BadSummary)
    );
    let mut bad_row = ok2.clone();
    bad_row.unimodular_shear = vec![vec![1, 0], vec![1]];
    assert_eq!(
        verify_affine_wavefront_shape(&bad_row, &deps2),
        Err(AffineWavefrontError::NotUnimodular)
    );
    let mut swap_shear = ok2;
    swap_shear.unimodular_shear = vec![vec![0, 1], vec![1, 0]];
    assert!(verify_affine_wavefront_shape(&swap_shear, &deps2).is_ok());

    assert_wavefront_overflow_errors();
}

fn assert_wavefront_overflow_errors() {
    let det_ovf = AffineWavefrontShape {
        dims: 4,
        normal: vec![1, 0, 0, 0],
        min_wave_step: 1,
        max_wave_lag: 1,
        is_axis_nonneg: true,
        unimodular_shear: vec![
            vec![i64::MAX, i64::MAX, 0, 0],
            vec![1, i64::MIN, i64::MAX, 0],
            vec![0, i64::MAX, 1, i64::MAX],
            vec![0, 0, i64::MAX, 1],
        ],
    };
    assert_eq!(
        verify_affine_wavefront_shape(&det_ovf, &[vec![1, 0, 0, 0]]),
        Err(AffineWavefrontError::Overflow)
    );
    let dot_ovf = AffineWavefrontShape {
        dims: 3,
        normal: vec![1, 0, 0],
        min_wave_step: 1,
        max_wave_lag: 1,
        is_axis_nonneg: false,
        unimodular_shear: vec![vec![1, i64::MIN, i64::MIN], vec![0, 1, 0], vec![0, 0, 1]],
    };
    assert_eq!(
        verify_affine_wavefront_shape(&dot_ovf, &[vec![1, i64::MIN, i64::MIN]]),
        Err(AffineWavefrontError::Overflow)
    );
    assert_eq!(
        unimodular_completion(&[]),
        Err(AffineWavefrontError::BadNormal)
    );
    assert_eq!(
        unimodular_completion(&[2, 4]),
        Err(AffineWavefrontError::BadNormal)
    );
    assert_eq!(
        skew_shear(&[1, 0], &[vec![1, i64::MIN]]),
        Err(AffineWavefrontError::Overflow)
    );
}

#[test]
fn guard_parser_and_quantifier_edge_branches() -> Res {
    let mut ovf = GuardArena::default();
    let mut g = ovf.push(GuardNode::Const(true));
    for dim in 0..30 {
        for c in [0, 2, 4] {
            let at = ovf.push(GuardNode::Atom {
                dim,
                op: CmpOp::Lt,
                c,
            });
            g = ovf.and(g, at);
        }
    }
    assert_eq!(ovf.forall_not(g, &[DimRange::FULL; 30]), None);

    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let specs = [ParamSpec::named(it.intern("x"), i_f())];
    let (fid, body, ps) = b.begin_function(it.intern("gp"), &specs, true, sp())?;
    let c2 = int_c(&mut b, body, 2)?;
    let big_v = b
        .emit_const(
            body,
            ConstVal::Int(Int::from(i128::from(i64::MAX) + 7)),
            i_f(),
            sp(),
        )?
        .1;
    let bt = b.emit_const(body, ConstVal::Bool(true), b_f(), sp())?.1;
    let sum_v = b.emit_prim(body, PrimOp::Add, &[ps[0], c2], i_f(), sp())?.1;
    let ok_cmp = b.emit_prim(body, PrimOp::Lt, &[ps[0], c2], b_f(), sp())?.1;
    let non_p = b.emit_prim(body, PrimOp::Lt, &[c2, big_v], b_f(), sp())?.1;
    let flip_bad = b
        .emit_prim(body, PrimOp::Lt, &[sum_v, ps[0]], b_f(), sp())?
        .1;
    let and_l = b.emit_prim(body, PrimOp::And, &[non_p, bt], b_f(), sp())?.1;
    let and_r = b.emit_prim(body, PrimOp::And, &[bt, non_p], b_f(), sp())?.1;
    let or_r = b
        .emit_prim(body, PrimOp::Or, &[ok_cmp, non_p], b_f(), sp())?
        .1;
    let call_out = call_self(&mut b, body, fid, &[ps[0]])?;
    let gammas = emit_bad_bool_gammas(&mut b, body, (c2, bt, ok_cmp, non_p))?;
    b.set_region_results(body, &[c2])?;
    let m = b.finish();

    for v in [ValueId(9999), sum_v, bt, big_v] {
        assert_eq!(const_int_of(&m, v), None);
    }
    let parent = DenseMap::with_capacity(m.regions.len());
    let resolve = |v: ValueId| resolve_value(&m, body, &parent, v);
    let ctx = GuardCtx {
        module: &m,
        rec_params: &[ps[0]],
        resolve: &resolve,
    };
    let mut arena = GuardArena::default();
    for bad in [ValueId(9999), non_p, flip_bad, and_l, and_r, or_r, call_out]
        .into_iter()
        .chain(gammas)
    {
        assert_eq!(ctx.parse(&mut arena, bad), None);
    }
    Ok(())
}

fn emit_bad_bool_gammas(
    b: &mut ModuleBuilder,
    body: zed_zir::RegionId,
    (c2, bt, ok_cmp, non_p): (ValueId, ValueId, ValueId, ValueId),
) -> Result<Vec<ValueId>, Box<dyn std::error::Error>> {
    let mk_br = |b: &mut ModuleBuilder, res: ValueId| -> Result<_, Box<dyn std::error::Error>> {
        let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(br, &[res])?;
        Ok(br)
    };
    let (b0, b1, b2) = (mk_br(b, bt)?, mk_br(b, ok_cmp)?, mk_br(b, bt)?);
    let g3 = b
        .emit_gamma(body, c2, &[], &[b0, b1, b2], &[b_f()], sp())?
        .1[0];
    let (ib0, ib1) = (mk_br(b, bt)?, mk_br(b, ok_cmp)?);
    let g_int = b.emit_gamma(body, c2, &[], &[ib0, ib1], &[b_f()], sp())?.1[0];
    let (pb0, pb1) = (mk_br(b, bt)?, mk_br(b, ok_cmp)?);
    let g_pred = b
        .emit_gamma(body, non_p, &[], &[pb0, pb1], &[b_f()], sp())?
        .1[0];
    let (r0_bad, r1_ok) = (mk_br(b, non_p)?, mk_br(b, bt)?);
    let g_r0 = b
        .emit_gamma(body, ok_cmp, &[], &[r0_bad, r1_ok], &[b_f()], sp())?
        .1[0];
    let (r0_ok, r1_bad) = (mk_br(b, bt)?, mk_br(b, non_p)?);
    let g_r1 = b
        .emit_gamma(body, ok_cmp, &[], &[r0_ok, r1_bad], &[b_f()], sp())?
        .1[0];
    Ok(vec![g3, g_int, g_pred, g_r0, g_r1])
}

#[test]
fn special_tags_cover_all_mask_closures() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let mut fids = Vec::new();
    for idx in 0..7 {
        let name = it.intern(&format!("sp_{idx}"));
        let (fid, r, p) = b.begin_function(name, &ps1, false, sp())?;
        b.set_region_results(r, &[p[0]])?;
        fids.push(fid);
    }
    let mut m = b.finish();
    m.cryptosafe_funcs.extend([fids[0], FuncId(99)]);
    m.memoized_funcs.push(fids[1]);
    m.intrinsics.push(IntrinsicTag {
        func: fids[2],
        id: IntrinsicId::BitPopcount,
    });
    m.c_exports.push(ZirCExport {
        func: fids[3],
        c_symbol: "c_sp3".to_owned(),
        zed_name: "sp_3".to_owned(),
        arena_mode: false,
    });
    m.foreign_imports.push(ZirForeignImport {
        func: fids[4],
        library: "m".to_owned(),
        symbol: "ext_sp4".to_owned(),
        isolated: false,
        commutes_all: false,
        params: Vec::new(),
        param_consumes: Vec::new(),
        ret: ZirFfiPrim::I64,
        ret_must_consume: false,
        release_symbol: None,
        lost_atom: u32::MAX,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: None,
    });
    m.linalg_tags.push(ZirLinalgTag {
        func: fids[5],
        op: ZirLinalgOp::MatmulDense {
            m: None,
            k: None,
            n: None,
            swizzle: None,
        },
        layout: None,
        dim_mismatch_atom: it.intern("dimensionMismatch"),
        singular_atom: it.intern("singularMatrix"),
    });
    m.ad_sites.push(ZirAdSite {
        func: fids[6],
        primal_func: fids[0],
        kind: ZirAdKind::Grad,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    m.tier_variants.push(TierVariantEntry {
        base_func: fids[0],
        tier_idx: 0,
        variant_func: fids[6],
    });
    let mask = special_func_mask(&m);
    assert_eq!(mask, vec![true; 7]);
    assert_eq!(
        analyze_func(&m, FuncId(99), &mask).err(),
        Some(Reject::Special)
    );
    assert_eq!(
        analyze_func(&m, FuncId(99), &[false; 105]).err(),
        Some(Reject::Shape)
    );
    Ok(())
}

fn add_analyze_shape_and_call_edges(b: &mut ModuleBuilder, it: &mut Interner) -> Res {
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let (_, r_z, _) = b.begin_function(it.intern("zero_res"), &ps1, false, sp())?;
    b.set_region_results(r_z, &[])?;

    let state_ty = ZirType::State(it.intern("io"));
    let st_ps = [
        ParamSpec::named(it.intern("s"), EdgeFact::typed(state_ty)),
        ParamSpec::named(it.intern("n"), i_f()),
    ];
    let (_, r_st, p_st) = b.begin_function(it.intern("state_p"), &st_ps, false, sp())?;
    b.set_region_results(r_st, &[p_st[1]])?;

    let (f65, r65, p65) = b.begin_function(it.intern("calls_65"), &ps1, false, sp())?;
    let m1 = shift(b, r65, p65[0], PrimOp::Sub, 1)?;
    let mut acc = int_c(b, r65, 0)?;
    for _ in 0..65 {
        let c = call_self(b, r65, f65, &[m1])?;
        acc = b.emit_prim(r65, PrimOp::Add, &[acc, c], i_f(), sp())?.1;
    }
    b.set_region_results(r65, &[acc])?;

    let (f_m, r_m, p_m) = b.begin_function(it.intern("two_outs"), &ps1, false, sp())?;
    let outs = b
        .emit_apply(
            r_m,
            ApplyTarget::Direct(f_m),
            &[p_m[0]],
            &[i_f(), i_f()],
            sp(),
        )?
        .1;
    b.set_region_results(r_m, &[outs[0]])?;

    let (_, r_ot, p_ot) = b.begin_function(it.intern("other_call"), &ps1, false, sp())?;
    let co = call_self(b, r_ot, f65, &[p_ot[0]])?;
    b.set_region_results(r_ot, &[co])?;
    Ok(())
}

fn add_analyze_affine_arg_edges(b: &mut ModuleBuilder, it: &mut Interner) -> Res {
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let (f_ar, r_ar, p_ar) = b.begin_function(it.intern("bad_arity"), &ps1, false, sp())?;
    let a0 = b
        .emit_apply(r_ar, ApplyTarget::Direct(f_ar), &[], &[i_f()], sp())?
        .1[0];
    let a1 = call_self(b, r_ar, f_ar, &[p_ar[0]])?;
    let s_ar = b.emit_prim(r_ar, PrimOp::Add, &[a0, a1], i_f(), sp())?.1;
    b.set_region_results(r_ar, &[s_ar])?;

    for (name, is_sub) in [("sub_const_lhs", true), ("add_two_params", false)] {
        let (fid, r, p) = b.begin_function(it.intern(name), &ps1, false, sp())?;
        let c10 = int_c(b, r, 10)?;
        let bad = if is_sub {
            b.emit_prim(r, PrimOp::Sub, &[c10, p[0]], i_f(), sp())?.1
        } else {
            b.emit_prim(r, PrimOp::Add, &[p[0], p[0]], i_f(), sp())?.1
        };
        let (x, y) = (call_self(b, r, fid, &[bad])?, call_self(b, r, fid, &[bad])?);
        let sum = b.emit_prim(r, PrimOp::Add, &[x, y], i_f(), sp())?.1;
        b.set_region_results(r, &[sum])?;
    }

    let (f_eh, r_eh, p_eh) = b.begin_function(it.intern("eh_param_arg"), &ps1, false, sp())?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let m1 = shift(b, eb, p_eh[0], PrimOp::Sub, 1)?;
    let c_eb = call_self(b, eb, f_eh, &[m1])?;
    b.set_region_results(eb, &[c_eb])?;
    let (eh, eh_p) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(i_f())])?;
    let c_eh = call_self(b, eh, f_eh, &[eh_p[0]])?;
    b.set_region_results(eh, &[c_eh])?;
    let arm = [ElseArm {
        atom: it.intern("oob"),
        handler: eh,
    }];
    let eo = b
        .emit_else_handle(r_eh, eb, &arm, None, &[], &[i_f()], sp())?
        .1;
    b.set_region_results(r_eh, &eo)?;
    Ok(())
}

fn add_analyze_rec_pos_edges(b: &mut ModuleBuilder, it: &mut Interner) -> Res {
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    let (f_id, r_id, p_id) = b.begin_function(it.intern("no_shift"), &ps1, false, sp())?;
    let (i0, i1) = (
        call_self(b, r_id, f_id, &[p_id[0]])?,
        call_self(b, r_id, f_id, &[p_id[0]])?,
    );
    let sid = b.emit_prim(r_id, PrimOp::Add, &[i0, i1], i_f(), sp())?.1;
    b.set_region_results(r_id, &[sid])?;

    let ps7: Vec<ParamSpec> = (0..7)
        .map(|k| ParamSpec::named(it.intern(&format!("d{k}")), i_f()))
        .collect();
    let (f7, r7, p7) = b.begin_function(it.intern("dims_7"), &ps7, false, sp())?;
    let mut shifted = Vec::with_capacity(7);
    for &pv in &p7 {
        shifted.push(shift(b, r7, pv, PrimOp::Sub, 1)?);
    }
    let (v7a, v7b) = (
        call_self(b, r7, f7, &shifted)?,
        call_self(b, r7, f7, &shifted)?,
    );
    let s7 = b.emit_prim(r7, PrimOp::Add, &[v7a, v7b], i_f(), sp())?.1;
    b.set_region_results(r7, &[s7])?;

    let f64_f = EdgeFact::typed(ZirType::F64);
    let f64_ps = [ParamSpec::new(f64_f.clone())];
    let (f_fl, r_fl, p_fl) = b.begin_function(it.intern("float_rec"), &f64_ps, false, sp())?;
    let one = int_c(b, r_fl, 1)?;
    let fsub = b
        .emit_prim(r_fl, PrimOp::Sub, &[p_fl[0], one], f64_f, sp())?
        .1;
    let (fa, fb) = (
        call_self(b, r_fl, f_fl, &[fsub])?,
        call_self(b, r_fl, f_fl, &[fsub])?,
    );
    let fs = b.emit_prim(r_fl, PrimOp::Add, &[fa, fb], i_f(), sp())?.1;
    b.set_region_results(r_fl, &[fs])?;

    let cong = DomainSummary {
        congruence: Congruence::new(Int::from(0), Int::from(2)),
        ..DomainSummary::default()
    };
    let ps_cg = [ParamSpec::named(it.intern("n"), i_f().with_domain(cong))];
    let (f_cg, r_cg, p_cg) = b.begin_function(it.intern("cong_rec"), &ps_cg, false, sp())?;
    let (ca, cb) = (
        shift(b, r_cg, p_cg[0], PrimOp::Sub, 1)?,
        shift(b, r_cg, p_cg[0], PrimOp::Sub, 2)?,
    );
    let (va, vb) = (
        call_self(b, r_cg, f_cg, &[ca])?,
        call_self(b, r_cg, f_cg, &[cb])?,
    );
    let scg = b.emit_prim(r_cg, PrimOp::Add, &[va, vb], i_f(), sp())?.1;
    b.set_region_results(r_cg, &[scg])?;
    Ok(())
}

#[test]
fn analyze_rejection_edges_and_deep_value_resolution() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    add_analyze_shape_and_call_edges(&mut b, &mut it)?;
    add_analyze_affine_arg_edges(&mut b, &mut it)?;
    add_analyze_rec_pos_edges(&mut b, &mut it)?;
    let mut m = b.finish();
    let st = rec_dp_module(&mut m, &it, &RecDpConfig::default())?;
    assert_eq!(st.funcs_lowered, 0);
    assert_eq!(st.rejected_shape, 4);
    assert_eq!(st.rejected_deps, 1);
    assert_eq!(st.rejected_params, 8);

    let mut b2 = ModuleBuilder::new();
    let (_, root, ps) =
        b2.begin_function(it.intern("deep_res"), &[ParamSpec::new(i_f())], false, sp())?;
    let bt = b2.emit_const(root, ConstVal::Bool(true), b_f(), sp())?.1;
    let mut parent = DenseMap::with_capacity(140);
    let (mut cur_r, mut cur_v) = (root, ps[0]);
    for _ in 0..66 {
        let (br0, p0) = b2.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f())])?;
        b2.set_region_results(br0, &[p0[0]])?;
        let (br1, p1) = b2.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f())])?;
        let (gnid, gouts) = b2.emit_gamma(cur_r, bt, &[cur_v], &[br0, br1], &[i_f()], sp())?;
        if cur_r != root {
            b2.set_region_results(cur_r, &gouts)?;
        }
        parent.insert(br0, (gnid, 0));
        parent.insert(br1, (gnid, 1));
        (cur_r, cur_v) = (br1, p1[0]);
    }
    b2.set_region_results(cur_r, &[cur_v])?;
    b2.set_region_results(root, &[ps[0]])?;
    let m2 = b2.finish();
    assert_eq!(
        resolve_value(&m2, root, &parent, ValueId(9999)),
        ValueId(9999)
    );
    assert_ne!(resolve_value(&m2, root, &parent, cur_v), ps[0]);
    Ok(())
}

pub(super) fn r2_pr(
    b: &mut ModuleBuilder,
    r: zed_zir::RegionId,
    op: PrimOp,
    ins: &[ValueId],
) -> Result<ValueId, Box<dyn std::error::Error>> {
    use super::lower_tests::{i_f, sp};
    Ok(b.emit_prim(r, op, ins, i_f(), sp())?.1)
}
