//! Unit tests for `ssa_entry.rs` (`param_i64_bounds`, `expected_word_tag`,
//! `func_specialized_sig` missing-region path, `declare_top_funcs` conflict error,
//! and `intern_blob_in_func` empty-string path).

use std::error::Error;

use cranelift_codegen::ir::Signature;
use cranelift_codegen::isa::CallConv;
use cranelift_module::{Linkage, Module};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, FuncDef, IntInterval, ModuleBuilder, ParamSpec, RegionId,
    RegionKind, ValueId, ZirModule, ZirType, plan_module_rc,
};

use super::{declare_top_funcs, expected_word_tag, param_i64_bounds};
use crate::abi_map::ValRepr;
use crate::proof_opts::analyze_module_opts;
use crate::ssa_lower_ext::LowerExtState;
use crate::{AotConfig, AtomTable, JitConfig, JitModule, OptLevel, emit_module_object};

#[test]
fn param_i64_bounds_covers_all_none_and_bounded_paths() -> Result<(), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let no_dom = EdgeFact::typed(ZirType::Int);
    let empty_dom = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary::default()),
        ..EdgeFact::typed(ZirType::Int)
    };
    let lo_oob = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval::closed(
                Int::from(i128::from(i64::MIN) - 1),
                Int::from(10i64),
            )),
            ..DomainSummary::default()
        }),
        ..EdgeFact::typed(ZirType::Int)
    };
    let hi_oob = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval::closed(
                Int::from(0i64),
                Int::from(i128::from(i64::MAX) + 1),
            )),
            ..DomainSummary::default()
        }),
        ..EdgeFact::typed(ZirType::Int)
    };
    let full_i64 = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval::closed(
                Int::from(i64::MIN),
                Int::from(i64::MAX),
            )),
            ..DomainSummary::default()
        }),
        ..EdgeFact::typed(ZirType::Int)
    };
    let tight = EdgeFact {
        ty: ZirType::Int,
        domain: Some(DomainSummary {
            interval: Some(IntInterval::closed(Int::from(0i64), Int::from(42i64))),
            ..DomainSummary::default()
        }),
        ..EdgeFact::typed(ZirType::Int)
    };
    let (r, ps) = mb.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(no_dom),
            ParamSpec::new(empty_dom),
            ParamSpec::new(lo_oob),
            ParamSpec::new(hi_oob),
            ParamSpec::new(full_i64),
            ParamSpec::new(tight),
        ],
    )?;
    mb.set_region_results(r, &[ps[0]])?;
    let mut interner = Interner::new();
    let f = mb.add_function(interner.intern("f"), r, true, sp)?;
    mb.set_entry(f);
    let zir = mb.finish();

    assert_eq!(param_i64_bounds(&zir, ps[5], ValRepr::BoxedWord), None);
    assert_eq!(
        param_i64_bounds(&zir, ValueId(u32::MAX), ValRepr::UnboxedI64),
        None
    );
    assert_eq!(param_i64_bounds(&zir, ps[0], ValRepr::UnboxedI64), None);
    assert_eq!(param_i64_bounds(&zir, ps[1], ValRepr::UnboxedI64), None);
    assert_eq!(param_i64_bounds(&zir, ps[2], ValRepr::UnboxedI64), None);
    assert_eq!(param_i64_bounds(&zir, ps[3], ValRepr::UnboxedI64), None);
    assert_eq!(param_i64_bounds(&zir, ps[4], ValRepr::UnboxedI64), None);
    assert_eq!(
        param_i64_bounds(&zir, ps[5], ValRepr::UnboxedI64),
        Some((0, 42))
    );
    assert!(expected_word_tag(ValRepr::UnboxedUnit).is_some());
    assert!(expected_word_tag(ValRepr::BoxedWord).is_none());

    // Exercise missing body region error in `func_specialized_sig` + `finish_top_func_body`.
    let mut bad_zir = ZirModule::new();
    let bad_fid = bad_zir.funcs.push(FuncDef {
        name: SymId(0),
        body: RegionId(99),
        exported: true,
        span: sp,
    });
    bad_zir.entry = Some(bad_fid);
    let bad_rc = plan_module_rc(&ZirModule::new())?;
    assert!(JitModule::compile(&bad_zir, &bad_rc, JitConfig::default()).is_err());

    // Exercise `declare_top_funcs` error arms on pre-existing conflicting symbol names.
    let isa = crate::host_isa_pic(OptLevel::Speed)?;
    for conflict_name in ["zed_fn_0", "zed_entry_0"] {
        let mut obj = ObjectModule::new(ObjectBuilder::new(
            isa.clone(),
            "conflict",
            cranelift_module::default_libcall_names(),
        )?);
        let bad_sig = Signature::new(CallConv::SystemV);
        obj.declare_function(conflict_name, Linkage::Export, &bad_sig)?;
        let opt = analyze_module_opts(&bad_zir, &bad_rc, false);
        let rest = zed_hash::FastHashMap::default();
        let ext = LowerExtState::default();
        assert!(declare_top_funcs(&bad_zir, &opt, &rest, &ext, &mut obj).is_err());
    }

    // Exercise `intern_blob_in_func` with an empty string constant in both JIT and AOT.
    let atoms = AtomTable::from_interner(&mut interner);
    let mut mb2 = ModuleBuilder::new();
    let (r2, _) = mb2.create_region(RegionKind::Function, &[])?;
    let empty_s = mb2
        .emit_const(
            r2,
            ConstVal::Str(String::new()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )?
        .1;
    mb2.set_region_results(r2, &[empty_s])?;
    let f2 = mb2.add_function(interner.intern("empty_s"), r2, true, sp)?;
    mb2.set_entry(f2);
    let m2 = mb2.finish();
    let rc2 = plan_module_rc(&m2)?;
    let _jit = JitModule::compile(
        &m2,
        &rc2,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: false,
            atoms,
        },
    )?;
    let obj = emit_module_object(
        &m2,
        &rc2,
        None,
        Some(&interner),
        &AotConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: false,
            atoms,
            ..AotConfig::default()
        },
    )?;
    assert!(!obj.bytes.is_empty());
    Ok(())
}
