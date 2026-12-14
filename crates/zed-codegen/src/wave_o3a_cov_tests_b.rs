//! Edge-lowering unit coverage tests for Wave O3-A (`ssa_niche_pair`, `ssa_coll_pair`).

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType, plan_module_rc};

use crate::abi_map::{AtomTable, ValRepr};
use crate::match_gen::dump_module_clif;
use crate::{OptLevel, analyze_module_opts};

fn tree_union_ty(sentinel: SymId) -> ZirType {
    ZirType::Union(vec![
        ZirType::Atom(Some(sentinel)),
        ZirType::Tuple(vec![ZirType::Unknown, ZirType::Unknown]),
    ])
}

#[test]
fn ssa_niche_pair_and_coll_pair_edge_lowering_paths() {
    let mut names = Interner::new();
    let atoms = AtomTable::from_interner(&mut names);
    let leaf = names.intern("leaf");
    let other = names.intern("other");
    let tree_ty = tree_union_ty(leaf);
    let sp = Span::synthetic();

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
            names.intern("o3a_pair_reused_fn"),
            &[ParamSpec::typed(None, tree_ty.clone())],
            true,
            sp,
        )
        .expect("fn_reuse");
    let (_, a_leaf_r) = b
        .emit_const(
            r_reuse,
            ConstVal::Atom(leaf),
            EdgeFact::typed(ZirType::Atom(Some(leaf))),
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
    let (_, pair_reused) = b
        .emit_prim(
            r_reuse,
            PrimOp::TupleMake,
            &[a_leaf_r, a_leaf_r],
            EdgeFact::typed(tree_ty),
            sp,
        )
        .expect("pair_reused");
    b.set_region_results(r_reuse, &[pair_reused])
        .expect("res_r");

    let zir = b.finish();
    let rc = plan_module_rc(&zir).expect("rc");
    let opt = analyze_module_opts(&zir, &rc, true);
    assert!(matches!(opt.repr(pair_reused), ValRepr::NichedPtr(_)));
    let clif = dump_module_clif(&zir, &rc, atoms, OptLevel::Speed, true).expect("clif");
    assert!(clif.contains("function ") && clif.contains("call "));
}
