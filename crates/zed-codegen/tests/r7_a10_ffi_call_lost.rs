//! Regression tests for `@foreign` callback `#lost` enforcement and
//! unconditional FP environment isolation across foreign call boundaries.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::c_abi::{AbiStandard, CAbiTarget, CFnPtrSig, CPrim, CTypeArena, LayoutCache};
use zed_codegen::ffi_call::{
    CallEpilogueOp, CallPrologueOp, FfiCallError, ForeignExecutionModel, ForeignImportDecl,
    ForeignParamMarshaling, ForeignReturnMarshaling, FpControlReg, lower_foreign_call,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn fn_ptr_callback_param_requires_lost_atom() -> TestRes {
    let mut arena = CTypeArena::new();
    let i32_ty = arena.prim(CPrim::I32);
    let cb_ty = arena.fn_ptr(vec![i32_ty], i32_ty, false);
    let mut cache = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);
    let mut decl = ForeignImportDecl {
        library: "libcb".to_owned(),
        symbol: "register_cb".to_owned(),
        sig: CFnPtrSig {
            ret: i32_ty,
            params: vec![cb_ty],
            variadic: false,
        },
        execution: ForeignExecutionModel::CallerThread,
        commutes_all: false,
        param_marshaling: vec![ForeignParamMarshaling::ByValue],
        return_marshaling: ForeignReturnMarshaling::PlainValue,
        includes_lost_atom: false,
        requires_fp_isolation: false,
    };
    assert!(matches!(
        lower_foreign_call(&arena, &mut cache, &decl),
        Err(FfiCallError::MissingLostAtom { .. })
    ));

    decl.includes_lost_atom = true;
    let plan = lower_foreign_call(&arena, &mut cache, &decl)?;
    assert!(plan.includes_lost_atom);
    Ok(())
}

#[test]
fn fp_isolation_applied_unconditionally_even_when_flag_is_false() -> TestRes {
    let mut arena = CTypeArena::new();
    let f64_ty = arena.prim(CPrim::F64);
    let mut sysv = LayoutCache::new(CAbiTarget::SysVAmd64, AbiStandard::C11);
    let decl = ForeignImportDecl {
        library: "libm".to_owned(),
        symbol: "cos".to_owned(),
        sig: CFnPtrSig {
            ret: f64_ty,
            params: vec![f64_ty],
            variadic: false,
        },
        execution: ForeignExecutionModel::CallerThread,
        commutes_all: true,
        param_marshaling: vec![ForeignParamMarshaling::ByValue],
        return_marshaling: ForeignReturnMarshaling::PlainValue,
        includes_lost_atom: false,
        requires_fp_isolation: false,
    };
    let plan = lower_foreign_call(&arena, &mut sysv, &decl)?;
    assert_eq!(plan.fp_isolation_reg, Some(FpControlReg::Mxcsr));
    assert!(
        plan.prologue
            .contains(&CallPrologueOp::SaveZedFpEnv(FpControlReg::Mxcsr))
    );
    assert!(
        plan.epilogue
            .contains(&CallEpilogueOp::RestoreZedFpEnv(FpControlReg::Mxcsr))
    );
    Ok(())
}
