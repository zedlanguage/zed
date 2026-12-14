//! Consolidated unit coverage tests for Wave O3-A (`rt_pair`, `proof_niche_pair`,
//! `ssa_niche_pair`, `ssa_coll_pair`, `rt_pair_shims`).

use std::ptr;

use zed_ds::DenseMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ModuleRcPlan, NodeRcOps, ParamSpec,
    PrimOp, RcOp, RegionId, RegionKind, ValueId, ZirType, plan_module_rc,
};

use crate::abi_map::{AtomTable, ValRepr};
use crate::match_gen::dump_module_clif;
use crate::proof_niche_pair::promote_niched_pair_components;
use crate::rt_pair::{
    zed_jit_niched_pair_alloc, zed_jit_niched_pair_drop, zed_jit_niched_pair_reuse,
    zed_jit_niched_pair_to_word, zed_jit_tuple_pair_new_owned, zed_jit_word_to_niched_pair,
};
use crate::ssa_niche_pair::niched_atom_const;
use crate::{OptLevel, analyze_module_opts};

#[test]
#[expect(
    unsafe_code,
    reason = "directly testing C-ABI rt_pair shims including null ctx and OOM paths"
)]
fn rt_pair_cabi_shims_null_oom_and_happy_paths() {
    let mut names = Interner::new();
    let atoms = AtomTable::from_interner(&mut names);
    let leaf = names.intern("leaf").0;
    let other = names.intern("other").0;
    assert_eq!(niched_atom_const(leaf, leaf), 0);
    assert_eq!(niched_atom_const(other, leaf), ((other as i64) << 3) | 1);

    // SAFETY: Null ctx sentinel calls are explicitly guarded by `ctx_mut(ctx)`.
    unsafe {
        let w_err = zed_jit_tuple_pair_new_owned(ptr::null_mut(), &raw const atoms, 0, 0, 0, 0);
        assert_eq!(w_err, Word::atom(atoms.type_mismatch));
        assert_eq!(zed_jit_niched_pair_alloc(ptr::null_mut(), 0, 0), 0);
        assert_eq!(zed_jit_niched_pair_reuse(ptr::null_mut(), 0, 0, 0), 0);
        zed_jit_niched_pair_drop(ptr::null_mut(), 0);
        assert_eq!(
            zed_jit_niched_pair_to_word(ptr::null_mut(), &raw const atoms, 0, leaf),
            Word::atom(atoms.type_mismatch)
        );
        assert_eq!(
            zed_jit_word_to_niched_pair(ptr::null_mut(), &raw const atoms, 0, 0, leaf),
            0
        );
    }

    // Happy paths: tuple pair alloc, niched alloc/reuse/to_word/word_to_niched/drop.
    let mut ctx = RtContext::new(64);
    // SAFETY: `ctx` and `atoms` are valid live references; returned words/ptrs are dropped cleanly.
    unsafe {
        let a0 = Word::atom(leaf);
        let pair_w = zed_jit_tuple_pair_new_owned(
            &raw mut ctx,
            &raw const atoms,
            a0.tag(),
            a0.payload_bits(),
            a0.tag(),
            a0.payload_bits(),
        );
        let niched = zed_jit_word_to_niched_pair(
            &raw mut ctx,
            &raw const atoms,
            pair_w.tag(),
            pair_w.payload_bits(),
            leaf,
        );
        assert_ne!(niched, 0);
        assert!(ctx.heap.dec_rc(pair_w).is_ok());

        let n2 = zed_jit_niched_pair_alloc(&raw mut ctx, 0, niched);
        assert_ne!(n2, 0);
        // Unique reuse (`rc == 1`) reuses `n2` in place.
        let n3 = zed_jit_niched_pair_reuse(&raw mut ctx, n2, 0, 0);
        assert_eq!(n3, n2);
        let back_w = zed_jit_niched_pair_to_word(&raw mut ctx, &raw const atoms, n3, leaf);
        assert!(back_w.is_heap_ptr());
        assert!(ctx.heap.dec_rc(back_w).is_ok());
        zed_jit_niched_pair_drop(&raw mut ctx, n3);
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    // OOM error paths across tuple_pair, niched_pair_alloc, niched_pair_reuse, to_word, word_to.
    let mut oom = RtContext::with_limits(64, 0);
    // SAFETY: `oom` has 0-byte heap budget so every alloc cleanly returns its error sentinel.
    unsafe {
        let a0 = Word::atom(leaf);
        let w_oom = zed_jit_tuple_pair_new_owned(
            &raw mut oom,
            &raw const atoms,
            a0.tag(),
            a0.payload_bits(),
            a0.tag(),
            a0.payload_bits(),
        );
        assert_eq!(w_oom, Word::atom(atoms.alloc_failed));
        assert_eq!(zed_jit_niched_pair_alloc(&raw mut oom, 0, 0), 0);
        assert_eq!(zed_jit_niched_pair_reuse(&raw mut oom, 0, 0, 0), 0);
        // Non-tuple word causes `word_to_niched_pair` error -> returns 0.
        let iv = Word::int(7);
        assert_eq!(
            zed_jit_word_to_niched_pair(
                &raw mut oom,
                &raw const atoms,
                iv.tag(),
                iv.payload_bits(),
                leaf,
            ),
            0
        );
    }
    // OOM during `niched_pair_to_word` (1 niched node = 24 B fits in 40 B, but 56 B Tuple fails).
    let mut tight = RtContext::with_limits(64, 40);
    // SAFETY: `tight` permits 1 24-byte NichedPairNode, then OOMs on 56-byte Tuple materialization.
    unsafe {
        let np = zed_jit_niched_pair_alloc(&raw mut tight, 0, 0);
        assert_ne!(np, 0);
        let w_fail = zed_jit_niched_pair_to_word(&raw mut tight, &raw const atoms, np, leaf);
        assert_eq!(w_fail, Word::atom(atoms.alloc_failed));
        zed_jit_niched_pair_drop(&raw mut tight, np);
        assert_eq!(tight.heap.live_objects(), 0);
    }
}

fn tree_union_ty(sentinel: SymId) -> ZirType {
    ZirType::Union(vec![
        ZirType::Atom(Some(sentinel)),
        ZirType::Tuple(vec![ZirType::Unknown, ZirType::Unknown]),
    ])
}

#[test]
fn proof_niche_pair_covers_disqualification_and_edge_branches() {
    let mut names = Interner::new();
    let leaf = names.intern("leaf");
    let alt = names.intern("alt");
    let tree_ty = tree_union_ty(leaf);
    let alt_ty = tree_union_ty(alt);
    let sp = Span::synthetic();

    // 1. Disabled / empty module returns 0.
    let empty = ModuleBuilder::new().finish();
    let mut reprs = DenseMap::<ValueId, ValRepr>::new();
    assert_eq!(
        promote_niched_pair_components(&empty, &ModuleRcPlan::default(), false, &mut reprs),
        0
    );
    assert_eq!(
        promote_niched_pair_components(&empty, &ModuleRcPlan::default(), true, &mut reprs),
        0
    );

    // 2. Conflicting sentinels, DismantleTake, Restitute, bad Direct Apply, bad Gamma, Theta/ElseHandle.
    let mut b = ModuleBuilder::new();
    let (fid, root, params) = b
        .begin_function(
            names.intern("main"),
            &[
                ParamSpec::typed(None, tree_ty.clone()),
                ParamSpec::typed(None, alt_ty),
            ],
            true,
            sp,
        )
        .expect("begin");
    b.set_entry(fid);
    // Non-sentinel union (3 variants) exercises `niched_pair_sentinel` None.
    let bad_u = ZirType::Union(vec![
        ZirType::Atom(Some(leaf)),
        ZirType::Tuple(vec![ZirType::Unknown]),
    ]);
    let (_, bad_c) = b
        .emit_const(
            root,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(bad_u),
            sp,
        )
        .expect("bad_c");
    // Conflicting sentinel pair: TupleMake(tree, alt).
    let (_, conflict_p) = b
        .emit_prim(
            root,
            PrimOp::TupleMake,
            &[params[0], params[1]],
            EdgeFact::typed(tree_ty.clone()),
            sp,
        )
        .expect("pair");
    // TupleGet with DismantleTake disqualifies input/output.
    let (tg_nid, tg_out) = b
        .emit_prim(
            root,
            PrimOp::TupleGet(0),
            &[conflict_p],
            EdgeFact::typed(tree_ty.clone()),
            sp,
        )
        .expect("tg");
    // Direct Apply to missing FuncId(99) + arity mismatch to fid.
    let (_, app_miss) = b
        .emit_apply(
            root,
            ApplyTarget::Direct(FuncId(99)),
            &[tg_out],
            &[EdgeFact::typed(tree_ty.clone())],
            sp,
        )
        .expect("app_miss");
    let (_, app_arity) = b
        .emit_apply(
            root,
            ApplyTarget::Direct(fid),
            &[app_miss[0]],
            &[EdgeFact::typed(tree_ty.clone())],
            sp,
        )
        .expect("app_arity");
    // Theta + ElseHandle with default_arm exercise `disqualify_subregions`.
    let (th_body, th_p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, tree_ty.clone())],
        )
        .expect("th");
    let (_, cond_f) = b
        .emit_const(
            th_body,
            ConstVal::Bool(false),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("cf");
    b.set_region_results(th_body, &[cond_f, th_p[0]])
        .expect("thr");
    let (_, th_out) = b
        .emit_theta(
            root,
            th_body,
            &[app_arity[0]],
            &[EdgeFact::typed(tree_ty.clone())],
            sp,
        )
        .expect("theta");
    let (eh_body, _) = b.create_region(RegionKind::ElseBody, &[]).expect("eb");
    let (_, eb_c) = b
        .emit_const(
            eh_body,
            ConstVal::Atom(leaf),
            EdgeFact::typed(tree_ty.clone()),
            sp,
        )
        .expect("ebc");
    b.set_region_results(eh_body, &[eb_c]).expect("ebr");
    let (eh_def, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("ed");
    let (_, ed_c) = b
        .emit_const(
            eh_def,
            ConstVal::Atom(leaf),
            EdgeFact::typed(tree_ty.clone()),
            sp,
        )
        .expect("edc");
    b.set_region_results(eh_def, &[ed_c]).expect("edr");
    let (_, eh_out) = b
        .emit_else_handle(
            root,
            eh_body,
            &[],
            Some(eh_def),
            &[],
            &[EdgeFact::typed(tree_ty.clone())],
            sp,
        )
        .expect("eh");
    // Bad Gamma branch (arity mismatch) exercises `link_gamma` mismatch path.
    let (gb_bad, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gb");
    b.set_region_results(gb_bad, &[]).expect("gbr");
    let (_, g_cond) = b
        .emit_const(
            root,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("gc");
    let (_, _) = b
        .emit_gamma(
            root,
            g_cond,
            &[eh_out[0]],
            &[gb_bad, RegionId(999)],
            &[EdgeFact::typed(tree_ty)],
            sp,
        )
        .expect("gamma");
    let _ = bad_c;
    b.set_region_results(root, &[th_out[0]]).expect("res");

    let zir = b.finish();
    let mut rc = ModuleRcPlan::default();
    rc.node_ops.insert(
        tg_nid,
        NodeRcOps {
            input_modes: Vec::new(),
            pre: vec![RcOp::DismantleTake {
                agg: conflict_p,
                field_index: 0,
                slot_mask: 1,
                dst: tg_out,
            }],
            post: vec![RcOp::Restitute {
                value: th_out[0],
                source_node: tg_nid,
                tag: leaf,
            }],
        },
    );
    let mut vr = DenseMap::<ValueId, ValRepr>::new();
    for (vid, _) in zir.values.iter_enumerated() {
        vr.insert(vid, ValRepr::BoxedWord);
    }
    assert_eq!(promote_niched_pair_components(&zir, &rc, true, &mut vr), 0);
}

#[test]
fn ssa_niche_pair_and_coll_pair_edge_lowering_paths() {
    let mut names = Interner::new();
    let atoms = AtomTable::from_interner(&mut names);
    let leaf = names.intern("leaf");
    let other = names.intern("other");
    let tree_ty = tree_union_ty(leaf);
    let sp = Span::synthetic();

    // Build closed NichedPtr module covering: IsAnyAtom, AtomIs(leaf), AtomIs(other),
    // AtomIs(PAR_BOOL_CANCELLED_ATOM), AtomIs on Int & Atom, TupleMake with TryReuse,
    // and TupleGet(u32::MAX) slow path.
    let mut b = ModuleBuilder::new();
    let (fid, root, params) = b
        .begin_function(
            names.intern("main"),
            &[
                ParamSpec::typed(None, tree_ty.clone()),
                ParamSpec::typed(None, ZirType::Int),
            ],
            true,
            sp,
        )
        .expect("begin");
    b.set_entry(fid);
    let (_, a_leaf) = b
        .emit_const(
            root,
            ConstVal::Atom(leaf),
            EdgeFact::typed(ZirType::Atom(Some(leaf))),
            sp,
        )
        .expect("leaf");
    let (_, is_any) = b
        .emit_prim(
            root,
            PrimOp::IsAnyAtom,
            &[params[0]],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("is_any");
    let (_, is_other) = b
        .emit_prim(
            root,
            PrimOp::AtomIs(other),
            &[params[0]],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("is_other");
    let (_, is_cancel) = b
        .emit_prim(
            root,
            PrimOp::AtomIs(SymId(zed_rt::abi::PAR_BOOL_CANCELLED_ATOM)),
            &[params[0]],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("is_cancel");
    let (_, is_int) = b
        .emit_prim(
            root,
            PrimOp::AtomIs(leaf),
            &[params[1]],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("is_int");
    let (_, is_bare) = b
        .emit_prim(
            root,
            PrimOp::AtomIs(leaf),
            &[a_leaf],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("is_bare");
    let (_, slow_get) = b
        .emit_prim(
            root,
            PrimOp::TupleGet(u32::MAX),
            &[params[1]],
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("slow_get");
    // Reuse-eligible pair built from `params[0]`.
    let (_, pair_reused) = b
        .emit_prim(
            root,
            PrimOp::TupleMake,
            &[a_leaf, a_leaf],
            EdgeFact::typed(tree_ty),
            sp,
        )
        .expect("pair_reused");
    let (_, o1) = b
        .emit_prim(
            root,
            PrimOp::Or,
            &[is_any, is_other],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("o1");
    let (_, o2) = b
        .emit_prim(
            root,
            PrimOp::Or,
            &[o1, is_cancel],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("o2");
    let (_, o3) = b
        .emit_prim(
            root,
            PrimOp::Or,
            &[o2, is_int],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("o3");
    let (_, o4) = b
        .emit_prim(
            root,
            PrimOp::Or,
            &[o3, is_bare],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("o4");
    let (_, out_tup) = b
        .emit_prim(
            root,
            PrimOp::TupleMake,
            &[o4, slow_get],
            EdgeFact::typed(ZirType::Unknown),
            sp,
        )
        .expect("out_tup");
    b.set_region_results(root, &[out_tup]).expect("res");
    let (_, r_reuse, p_reuse) = b
        .begin_function(
            interner.intern("o3a_pair_reused_fn"),
            &[ParamSpec {
                name: None,
                fact: EdgeFact::typed(tree_ty.clone()),
            }],
            true,
            sp,
        )
        .expect("fn_reuse");
    let (_, a_leaf_r) = b
        .emit_const(
            r_reuse,
            ConstVal::Atom(leaf),
            EdgeFact::typed(tree_ty.clone()),
            sp,
        )
        .expect("alr");
    let (_, _keep_p) = b
        .emit_prim(
            r_reuse,
            PrimOp::AtomIs(leaf),
            &[p_reuse[0]],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .expect("kp");
    let (_, pair_reused_only) = b
        .emit_prim(
            r_reuse,
            PrimOp::TupleMake,
            &[a_leaf_r, a_leaf_r],
            EdgeFact::typed(tree_ty),
            sp,
        )
        .expect("pair_reused_only");
    b.set_region_results(r_reuse, &[pair_reused_only])
        .expect("res_r");
    let zir = b.finish();
    let rc = plan_module_rc(&zir).expect("rc");
    let opt = analyze_module_opts(&zir, &rc, true);
    assert!(matches!(opt.repr(pair_reused_only), ValRepr::NichedPtr(_)));
    let clif = dump_module_clif(&zir, &rc, atoms, OptLevel::Speed, true).expect("clif");
    assert!(clif.contains("function ") && clif.contains("call "));
    let _ = pair_reused;
}
