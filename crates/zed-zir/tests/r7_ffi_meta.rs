//! Coverage and contract tests for `zed-zir::ffi_meta` (`R7-03a`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, TreeShakeRoots, ZirCExport, ZirError, ZirFfiPrim,
    ZirForeignImport, ZirType, alpha_hash_module, tree_shake_module, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_pair_module(
    interner: &mut Interner,
) -> Result<(zed_zir::ZirModule, FuncId, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (f0, r0, _) = b.begin_function(interner.intern("imp_fn"), &[], false, sp)?;
    let (_, c0) = b.emit_const(r0, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(r0, &[c0])?;

    let (f1, r1, _) = b.begin_function(interner.intern("exp_fn"), &[], true, sp)?;
    let (_, c1) = b.emit_const(r1, ConstVal::Int(Int::from(7)), int_f, sp)?;
    b.set_region_results(r1, &[c1])?;
    b.set_entry(f1);

    b.record_foreign_import(ZirForeignImport {
        func: f0,
        library: "m".to_owned(),
        symbol: "sin".to_owned(),
        isolated: true,
        commutes_all: true,
        params: vec![ZirFfiPrim::F64, ZirFfiPrim::NullableHandle],
        param_consumes: vec![false, true],
        ret: ZirFfiPrim::F64,
        ret_must_consume: true,
        release_symbol: Some("drop_h".to_owned()),
        lost_atom: 1,
        signal_atom: 2,
        exit_atom: 3,
        none_atom: 4,
        ret_refinement: None,
    });
    b.record_c_export(ZirCExport {
        func: f1,
        c_symbol: "custom_exp".to_owned(),
        zed_name: "exp_fn".to_owned(),
        arena_mode: true,
    });
    Ok((b.finish(), f0, f1))
}

#[test]
fn ffi_prim_tags_roundtrip_and_invalid_tag_fails_closed() {
    let all = [
        ZirFfiPrim::Void,
        ZirFfiPrim::Bool,
        ZirFfiPrim::I8,
        ZirFfiPrim::U8,
        ZirFfiPrim::I16,
        ZirFfiPrim::U16,
        ZirFfiPrim::I32,
        ZirFfiPrim::U32,
        ZirFfiPrim::I64,
        ZirFfiPrim::U64,
        ZirFfiPrim::ISize,
        ZirFfiPrim::USize,
        ZirFfiPrim::F32,
        ZirFfiPrim::F64,
        ZirFfiPrim::Ptr,
        ZirFfiPrim::NullablePtr,
        ZirFfiPrim::Handle,
        ZirFfiPrim::NullableHandle,
    ];
    for (idx, prim) in all.into_iter().enumerate() {
        assert_eq!(prim.tag(), idx as u8);
        assert_eq!(ZirFfiPrim::from_tag(prim.tag()), Some(prim));
    }
    assert_eq!(ZirFfiPrim::from_tag(18), None);
    assert_eq!(ZirFfiPrim::from_tag(255), None);
}

#[test]
fn ffi_meta_validate_hash_copy_lookup_and_tree_shake() -> TestRes {
    let mut interner = Interner::new();
    let (mut m, f0, f1) = build_pair_module(&mut interner)?;

    assert!(validate_module(&m).is_ok());
    assert!(m.is_foreign_import(f0));
    assert!(!m.is_foreign_import(f1));
    assert_eq!(
        m.foreign_import_of(f0).map(|i| i.symbol.as_str()),
        Some("sin")
    );
    assert_eq!(
        m.c_export_of(f1).map(|e| e.c_symbol.as_str()),
        Some("custom_exp")
    );
    assert!(m.c_export_of(f0).is_none());

    let h1 = alpha_hash_module(&m, &interner)?;
    m.foreign_imports[0].release_symbol = None;
    let h2 = alpha_hash_module(&m, &interner)?;
    assert_ne!(h1, h2);

    // Copy metadata with both mapped and skipped FuncIds + dedup.
    let mut dup_src = m.clone();
    dup_src.foreign_imports.push(m.foreign_imports[0].clone());
    dup_src.c_exports.push(m.c_exports[0].clone());
    let mut dst_b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (nf0, r0, _) = dst_b.begin_function(interner.intern("nf0"), &[], false, sp)?;
    let (_, c0) = dst_b.emit_const(r0, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    dst_b.set_region_results(r0, &[c0])?;
    dst_b.copy_ffi_metadata_from(&dup_src, |fid| (fid == f0 || fid == f1).then_some(nf0));
    let copied = dst_b.finish();
    assert_eq!(copied.foreign_imports.len(), 1);
    assert_eq!(copied.c_exports.len(), 1);

    // Tree shake keeping BOTH f0 and f1 remaps both foreign_imports and c_exports.
    let (shaken_both, _) = tree_shake_module(&m, &TreeShakeRoots::Explicit(vec![f0, f1]))?;
    assert_eq!(shaken_both.foreign_imports.len(), 1);
    assert_eq!(shaken_both.c_exports.len(), 1);

    // Tree shake keeping only f1 drops f0 foreign_import while keeping f1 c_export.
    let (shaken_one, _) = tree_shake_module(&m, &TreeShakeRoots::Explicit(vec![f1]))?;
    assert!(shaken_one.foreign_imports.is_empty());
    assert_eq!(shaken_one.c_exports.len(), 1);

    // Validation fails closed on out-of-bounds FuncId in foreign_imports and c_exports.
    let mut bad_imp = m.clone();
    bad_imp.foreign_imports[0].func = FuncId(99);
    assert!(matches!(
        validate_module(&bad_imp),
        Err(ZirError::FuncOutOfBounds {
            func: FuncId(99),
            ..
        })
    ));

    let mut bad_exp = m;
    bad_exp.c_exports[0].func = FuncId(88);
    assert!(matches!(
        validate_module(&bad_exp),
        Err(ZirError::FuncOutOfBounds {
            func: FuncId(88),
            ..
        })
    ));
    Ok(())
}
