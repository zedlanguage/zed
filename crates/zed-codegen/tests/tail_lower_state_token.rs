//! Regression test for `tail_lower::define_top_function` result-representation validation.
//!
//! Verifies that stack-guarded functions returning a boxed word plus a trailing `UnboxedUnit`
//! state token compile cleanly, while stack-guarded multi-word returns fail closed.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{
    AotConfig, AtomTable, CodegenError, JitConfig, JitModule, OptLevel, emit_module_object,
};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirModule, ZirType,
    plan_module_rc,
};

type Res<T> = Result<T, Box<dyn Error>>;

fn build_recursive_pair_module(second_is_state: bool) -> Res<ZirModule> {
    let mut interner = Interner::new();
    let mut mb = ModuleBuilder::new();
    let sp = Span::synthetic();
    let box_f = EdgeFact::unknown();
    let st_f = EdgeFact::typed(ZirType::State(interner.intern("io")));

    let params = if second_is_state {
        vec![ParamSpec::new(st_f.clone())]
    } else {
        vec![]
    };
    let (f_rec, r_rec, pvals) =
        mb.begin_function(interner.intern("rec_top"), &params, !second_is_state, sp)?;
    let (args, res_facts) = if second_is_state {
        (vec![pvals[0]], vec![box_f.clone(), st_f])
    } else {
        (vec![], vec![box_f.clone(), box_f.clone()])
    };
    let (_, c_res) = mb.emit_apply(r_rec, ApplyTarget::Direct(f_rec), &args, &res_facts, sp)?;
    let (_, one) = mb.emit_const(r_rec, ConstVal::Int(1.into()), box_f.clone(), sp)?;
    let (_, sum) = mb.emit_prim(r_rec, PrimOp::Add, &[c_res[0], one], box_f, sp)?;
    let second_val = if second_is_state { c_res[1] } else { one };
    mb.set_region_results(r_rec, &[sum, second_val])?;
    mb.set_entry(f_rec);
    Ok(mb.finish())
}

#[test]
fn stack_guarded_allows_trailing_unboxed_unit_and_rejects_multi_word() -> Res<()> {
    let mod_ok = build_recursive_pair_module(true)?;
    let rc_ok = plan_module_rc(&mod_ok)?;
    let atoms = AtomTable::default();
    let ok_res = JitModule::compile(
        &mod_ok,
        &rc_ok,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
            atoms,
        },
    );
    assert!(
        ok_res.is_ok(),
        "trailing UnboxedUnit state token must compile: {:?}",
        ok_res.err()
    );

    let mod_bad = build_recursive_pair_module(false)?;
    let rc_bad = plan_module_rc(&mod_bad)?;
    let bad_res = JitModule::compile(
        &mod_bad,
        &rc_bad,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
            atoms,
        },
    );
    assert!(
        matches!(bad_res, Err(CodegenError::Backend(ref m)) if m.contains("single boxed word")),
        "multi-word stack-guarded return must fail closed"
    );

    let aot_cfg = AotConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: true,
        ..AotConfig::default()
    };
    assert!(emit_module_object(&mod_ok, &rc_ok, None, None, &aot_cfg).is_ok());
    let aot_bad = emit_module_object(&mod_bad, &rc_bad, None, None, &aot_cfg);
    assert!(matches!(
        aot_bad,
        Err(CodegenError::Backend(ref m)) if m.contains("single boxed word")
    ));
    Ok(())
}
