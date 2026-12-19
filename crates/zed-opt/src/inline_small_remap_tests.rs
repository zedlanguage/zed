//! Regression test for Bug #11: `inline_small_helpers` MUST clone `NodeRemapInfo`
//! entries in `module.remaps` whenever it clones a remap primitive node.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder,
    NodeRemapInfo, ParamSpec, PrimOp, RegionKind, ZirRemapOp, ZirType, validate_module,
};

use crate::closure_defunc::{ClosureDefuncConfig, defunctionalize_known_closures};
use crate::inline_small::{InlineSmallConfig, inline_small_helpers};

#[test]
fn inline_small_clones_remap_metadata_for_inlined_map_inverse() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let unk = EdgeFact::unknown();
    let int_f = EdgeFact::typed(ZirType::Int);
    let ps = ParamSpec::new(unk.clone());

    let (f_inv, r_inv, p_inv) = mb
        .begin_function(it.intern("inv_helper"), &[ps], false, sp)
        .expect("begin inv_helper");
    let (inv_nid, inv_v) = mb
        .emit_prim(r_inv, PrimOp::MapInverse, &[p_inv[0]], unk.clone(), sp)
        .expect("emit MapInverse");
    mb.set_region_results(r_inv, &[inv_v]).expect("set results");

    let (f_main, r_main, _) = mb
        .begin_function(it.intern("main"), &[], true, sp)
        .expect("begin main");
    let (_, k1) = mb
        .emit_const(r_main, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
        .expect("c1");
    let (_, v1) = mb
        .emit_const(r_main, ConstVal::Int(Int::from(10)), int_f, sp)
        .expect("v1");
    let (_, m0) = mb
        .emit_prim(r_main, PrimOp::MapMake, &[k1, v1], unk.clone(), sp)
        .expect("MapMake");
    let (_, call_out) = mb
        .emit_apply(
            r_main,
            ApplyTarget::Direct(f_inv),
            &[m0],
            std::slice::from_ref(&unk),
            sp,
        )
        .expect("apply inv_helper");
    mb.emit_return(r_main, &[call_out[0]], sp).expect("ret");
    mb.set_region_results(r_main, &[call_out[0]])
        .expect("main res");
    mb.set_entry(f_main);

    let mut zir = mb.finish();
    zir.remaps.push(NodeRemapInfo {
        node: inv_nid,
        op: ZirRemapOp::Inverse,
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    assert!(validate_module(&zir).is_ok());

    let stats = inline_small_helpers(&mut zir, &InlineSmallConfig::default());
    assert_eq!(stats.inlined_calls, 1);
    assert!(
        validate_module(&zir).is_ok(),
        "inlined MapInverse must retain cloned NodeRemapInfo: {:?}",
        validate_module(&zir)
    );
    assert!(zir.remaps.len() >= 2);
}

#[test]
fn closure_defunc_clones_remap_metadata_for_specialized_lambda() {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let unk = EdgeFact::unknown();
    let int_f = EdgeFact::typed(ZirType::Int);
    let ps = ParamSpec::new(unk.clone());

    let (f_main, r_main, _) = mb
        .begin_function(it.intern("main"), &[], true, sp)
        .expect("begin main");
    let (_, k1) = mb
        .emit_const(r_main, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
        .expect("c1");
    let (_, v1) = mb
        .emit_const(r_main, ConstVal::Int(Int::from(10)), int_f, sp)
        .expect("v1");
    let (_, m0) = mb
        .emit_prim(r_main, PrimOp::MapMake, &[k1, v1], unk.clone(), sp)
        .expect("MapMake");
    let (r_lam, p_lam) = mb
        .create_region(RegionKind::Lambda, &[ps])
        .expect("lambda region");
    let (inv_nid, inv_v) = mb
        .emit_prim(r_lam, PrimOp::MapInverse, &[p_lam[0]], unk.clone(), sp)
        .expect("emit MapInverse");
    mb.set_region_results(r_lam, &[inv_v]).expect("lam res");
    let (_, lam_val) = mb
        .emit_lambda(r_main, r_lam, 1, 1, &[], unk.clone(), sp)
        .expect("lam");
    let (_, call_out) = mb
        .emit_apply(
            r_main,
            ApplyTarget::Indirect,
            &[lam_val, m0],
            std::slice::from_ref(&unk),
            sp,
        )
        .expect("indirect apply");
    mb.emit_return(r_main, &[call_out[0]], sp).expect("ret");
    mb.set_region_results(r_main, &[call_out[0]])
        .expect("main res");
    mb.set_entry(f_main);

    let mut zir = mb.finish();
    zir.remaps.push(NodeRemapInfo {
        node: inv_nid,
        op: ZirRemapOp::Inverse,
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    assert!(validate_module(&zir).is_ok());

    let res = defunctionalize_known_closures(&mut zir, &it, &ClosureDefuncConfig::release())
        .expect("defunctionalize");
    assert_eq!(res.stats.direct_calls_devirtualized, 1);
    assert!(
        validate_module(&zir).is_ok(),
        "specialized lambda MapInverse must retain cloned NodeRemapInfo: {:?}",
        validate_module(&zir)
    );
    assert_eq!(zir.remaps.len(), 1);
    assert!(
        zir.nodes
            .get(zir.remaps[0].node)
            .is_some_and(|n| matches!(n.kind, zed_zir::NodeKind::Prim(PrimOp::MapInverse))),
        "surviving specialized MapInverse must own the cloned NodeRemapInfo"
    );
}
