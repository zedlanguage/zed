//! Targeted unit coverage tests for `rt_pair_shims` and `proof_niche_pair` (`Wave O3-A`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{AbiParam, types};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_ds::DenseMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ModuleRcPlan, NodeId, ParBoolOp,
    ParamSpec, PrimOp, RcOp, RegionId, RegionKind, RegionRcPlan, RestitutedCallSite, ValueId,
    ZirError, ZirModule, ZirType,
};

use crate::abi_map::ValRepr;
use crate::proof_niche_pair::promote_niched_pair_components;
use crate::rt_pair_shims::declare_pair_rt_symbols;
use crate::{OptLevel, host_isa};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn tree_ty(leaf: SymId) -> ZirType {
    ZirType::Union(vec![
        ZirType::Atom(Some(leaf)),
        ZirType::Tuple(vec![ZirType::Unknown, ZirType::Unknown]),
    ])
}

#[test]
fn rt_pair_shims_incompatible_decl_covers_all_error_branches() -> TestRes {
    const PAIR_SYMS: [&str; 6] = [
        "zed_jit_tuple_pair_new_owned",
        "zed_jit_niched_pair_alloc",
        "zed_jit_niched_pair_reuse",
        "zed_jit_niched_pair_drop",
        "zed_jit_niched_pair_to_word",
        "zed_jit_word_to_niched_pair",
    ];
    for sym in PAIR_SYMS {
        let isa = host_isa(OptLevel::Fast)?;
        let ob = ObjectBuilder::new(isa, "pair_shim_err", default_libcall_names())?;
        let mut obj = ObjectModule::new(ob);
        let mut bad_sig = obj.make_signature();
        bad_sig.params.push(AbiParam::new(types::I8));
        let _ = obj.declare_function(sym, Linkage::Import, &bad_sig)?;
        assert!(
            declare_pair_rt_symbols(&mut obj).is_err(),
            "expected error on {sym}"
        );
    }
    Ok(())
}

fn build_happy_zir(
    names: &mut Interner,
    leaf: SymId,
    other: SymId,
) -> Result<(ZirModule, ValueId, ValueId), ZirError> {
    let sp = Span::synthetic();
    let ty = tree_ty(leaf);
    let tf = EdgeFact::typed(ty.clone());
    let mut b = ModuleBuilder::new();
    let ps1 = [ParamSpec::typed(None, ty.clone())];
    let (h_fid, h_r, h_p) = b.begin_function(names.intern("helper"), &ps1, false, sp)?;
    let (_, h_g0) = b.emit_prim(h_r, PrimOp::TupleGet(0), &[h_p[0]], tf.clone(), sp)?;
    b.set_region_results(h_r, &[h_g0])?;

    let m_ps = [
        ParamSpec::typed(None, ty.clone()),
        ParamSpec::typed(None, ZirType::Bool),
    ];
    let (m_fid, m_r, m_p) = b.begin_function(names.intern("main"), &m_ps, true, sp)?;
    b.set_entry(m_fid);
    let two_tup = ZirType::Union(vec![
        ZirType::Atom(Some(leaf)),
        ZirType::Tuple(vec![ZirType::Int, ZirType::Int]),
        ZirType::Tuple(vec![ZirType::Bool, ZirType::Bool]),
    ]);
    let _ = b.emit_const(
        m_r,
        ConstVal::Int(Int::from(0)),
        EdgeFact::typed(two_tup),
        sp,
    )?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &ps1)?;
    let lf = EdgeFact::typed(ZirType::Atom(Some(leaf)));
    let (_, a_leaf) = b.emit_const(b0, ConstVal::Atom(leaf), lf, sp)?;
    b.set_region_results(b0, &[a_leaf])?;
    let (b1, b1p) = b.create_region(RegionKind::GammaBranch, &ps1)?;
    let (_, g1) = b.emit_prim(b1, PrimOp::TupleGet(1), &[b1p[0]], tf.clone(), sp)?;
    let f_ty = [tf.clone()];
    let (_, co) = b.emit_apply(b1, ApplyTarget::Direct(h_fid), &[b1p[0]], &f_ty, sp)?;
    let (_, mk) = b.emit_prim(b1, PrimOp::TupleMake, &[g1, co[0]], tf.clone(), sp)?;
    b.set_region_results(b1, &[mk])?;
    let (_, g_out) = b.emit_gamma(m_r, m_p[1], &[m_p[0]], &[b0, b1], &f_ty, sp)?;
    let of = EdgeFact::typed(ZirType::Atom(Some(other)));
    let (_, other_a) = b.emit_const(m_r, ConstVal::Atom(other), of, sp)?;
    let (_, bad_a) = b.emit_const(
        m_r,
        ConstVal::Atom(leaf),
        EdgeFact::typed(ZirType::Atom(Some(leaf))),
        sp,
    )?;
    let _ = b.emit_prim(m_r, PrimOp::TupleMake, &[bad_a, other_a], tf, sp)?;
    b.set_region_results(m_r, &[g_out[0]])?;
    Ok((b.finish(), h_g0, other_a))
}

#[test]
fn proof_niche_pair_covers_no_seed_and_happy_apply_gamma_promotion() -> TestRes {
    let mut names = Interner::new();
    let leaf = names.intern("leaf");
    let other = names.intern("other");
    let sp = Span::synthetic();

    // 1. Non-empty module with zero seeds hits `!has_any_seed => return 0`.
    let mut nb = ModuleBuilder::new();
    let (nf, nr, np) = nb.begin_function(
        names.intern("id"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    nb.set_entry(nf);
    nb.set_region_results(nr, &[np[0]])?;
    let nz = nb.finish();
    let mut nvr = DenseMap::new();
    assert_eq!(
        promote_niched_pair_components(&nz, &ModuleRcPlan::default(), true, &mut nvr),
        0
    );

    // 2. Happy direct apply + gamma + TupleGet promotes clean component,
    // while the separate component containing `other_a` is whole-component disqualified.
    let (hz, h_g0, other_a) = build_happy_zir(&mut names, leaf, other)?;
    let mut hvr = DenseMap::new();
    for (vid, _) in hz.values.iter_enumerated() {
        let r = if vid == other_a {
            ValRepr::UnboxedAtom
        } else {
            ValRepr::BoxedWord
        };
        hvr.insert(vid, r);
    }
    let promoted = promote_niched_pair_components(&hz, &ModuleRcPlan::default(), true, &mut hvr);
    assert!(promoted >= 4);
    assert_eq!(hvr.get(h_g0).copied(), Some(ValRepr::NichedPtr(leaf.0)));
    assert_eq!(hvr.get(other_a).copied(), Some(ValRepr::UnboxedAtom));
    // 3. Assigning an incompatible scalar repr (`UnboxedI64`) disqualifies the whole component.
    let mut bad_vr = DenseMap::new();
    for (vid, _) in hz.values.iter_enumerated() {
        bad_vr.insert(
            vid,
            if vid == h_g0 {
                ValRepr::UnboxedI64
            } else {
                ValRepr::BoxedWord
            },
        );
    }
    assert_eq!(
        promote_niched_pair_components(&hz, &ModuleRcPlan::default(), true, &mut bad_vr),
        0
    );
    Ok(())
}

fn add_par_bool_branch(
    b: &mut ModuleBuilder,
    ty: &ZirType,
    val: bool,
) -> Result<RegionId, ZirError> {
    let sp = Span::synthetic();
    let (r, _) = b.create_region(
        RegionKind::ParBoolBranch,
        &[ParamSpec::typed(None, ty.clone())],
    )?;
    let (_, c) = b.emit_const(r, ConstVal::Bool(val), EdgeFact::typed(ZirType::Bool), sp)?;
    b.set_region_results(r, &[c])?;
    Ok(r)
}

fn build_disqualify_zir(
    names: &mut Interner,
    leaf: SymId,
) -> Result<(ZirModule, RegionId, NodeId, ValueId), ZirError> {
    let sp = Span::synthetic();
    let ty = tree_ty(leaf);
    let mut b = ModuleBuilder::new();
    let ps1 = [ParamSpec::typed(None, ty.clone())];
    let (cf, cr, cp) = b.begin_function(names.intern("cal"), &ps1, false, sp)?;
    b.set_region_results(cr, &[cp[0]])?;
    let m_ps = [
        ParamSpec::typed(None, ty.clone()),
        ParamSpec::typed(None, ZirType::Bool),
    ];
    let (mf, mr, mp) = b.begin_function(names.intern("m2"), &m_ps, true, sp)?;
    b.set_entry(mf);
    let f2 = [EdgeFact::typed(ty.clone()), EdgeFact::typed(ty.clone())];
    let (call_nid, _) = b.emit_apply(mr, ApplyTarget::Direct(cf), &[mp[0]], &f2, sp)?;
    let pb0 = add_par_bool_branch(&mut b, &ty, true)?;
    let pb1 = add_par_bool_branch(&mut b, &ty, false)?;
    let _ = b.emit_par_bool(
        mr,
        ParBoolOp::And,
        true,
        &[mp[0]],
        &[pb0, pb1],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ec) = b.emit_const(eb, ConstVal::Atom(leaf), EdgeFact::typed(ty.clone()), sp)?;
    b.set_region_results(eb, &[ec])?;
    let (ah, _) = b.create_region(RegionKind::ElseHandler, &[])?;
    let (_, ac) = b.emit_const(ah, ConstVal::Atom(leaf), EdgeFact::typed(ty.clone()), sp)?;
    b.set_region_results(ah, &[ac])?;
    let arm = [ElseArm {
        atom: leaf,
        handler: ah,
    }];
    let _ = b.emit_else_handle(mr, eb, &arm, None, &[], &[EdgeFact::typed(ty.clone())], sp)?;
    let (gb, _) = b.create_region(RegionKind::GammaBranch, &ps1)?;
    b.set_region_results(gb, &[])?;
    let _ = b.emit_gamma(mr, mp[1], &[mp[0]], &[gb], &[EdgeFact::typed(ty)], sp)?;
    b.set_region_results(mr, &[mp[0]])?;
    Ok((b.finish(), mr, call_nid, mp[0]))
}

#[test]
fn proof_niche_pair_covers_restitute_par_bool_else_arms_and_region_rc() -> TestRes {
    let mut names = Interner::new();
    let leaf = names.intern("leaf");
    let (dz, mr, call_nid, mp0) = build_disqualify_zir(&mut names, leaf)?;
    let mut drc = ModuleRcPlan::default();
    drc.restituted_calls.insert(
        call_nid,
        RestitutedCallSite {
            slot_mask: 1,
            tags: vec![leaf],
            unhandled_drops: Vec::new(),
        },
    );
    drc.regions.insert(
        mr,
        RegionRcPlan {
            region: mr,
            node_order: Vec::new(),
            param_modes: Vec::new(),
            entry_ops: vec![
                RcOp::DropResidual {
                    agg: mp0,
                    remaining_mask: 1,
                },
                RcOp::Dup(mp0),
            ],
            exit_ops: vec![
                RcOp::Drop(mp0),
                RcOp::TryReuse {
                    from: mp0,
                    target_node: NodeId(0),
                },
            ],
        },
    );
    let mut dvr = DenseMap::new();
    for (vid, _) in dz.values.iter_enumerated() {
        dvr.insert(vid, ValRepr::BoxedWord);
    }
    let _promoted = promote_niched_pair_components(&dz, &drc, true, &mut dvr);
    assert_eq!(dvr.get(mp0), Some(&ValRepr::BoxedWord));
    Ok(())
}
