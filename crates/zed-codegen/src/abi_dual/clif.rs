//! Safe-Rust Cranelift CLIF SSA emitters for safe niche ABI-boundary `Word`
//! materialization and Dual-Strategy (layout-polymorphic witness table vs.
//! monomorphized speed) function stubs, verified via `cranelift_codegen::verify_function`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{
    AbiParam, Function, InstBuilder, MachMemFlags, Signature, UserFuncName, Value, types,
};
use cranelift_codegen::isa::CallConv;
use cranelift_codegen::verify_function;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use zed_rt::tag;

use super::model::{
    AbiDualError, DualNicheKind, DualNichePlan, LayoutWitnessTable, LoweringStrategy,
    SealedResultRow,
};
use crate::{OptLevel, host_isa};

/// Verified Cranelift CLIF artifact produced for a niche boundary adapter or
/// Dual-Strategy lowering stub.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClifDualArtifact {
    /// Deterministic emitted function name.
    pub func_name: String,
    /// Lowering strategy used for this artifact.
    pub strategy: LoweringStrategy,
    /// Niche kind lowered by this artifact.
    pub niche_kind: DualNicheKind,
    /// Deterministic Cranelift CLIF textual IR after verification.
    pub clif_ir: String,
    /// Number of Cranelift ABI parameters.
    pub param_count: usize,
    /// Number of Cranelift ABI returns.
    pub return_count: usize,
    /// Always `true` once `cranelift_codegen::verify_function` succeeds.
    pub verified: bool,
}

fn emit_atom_chain_select(fb: &mut FunctionBuilder<'_>, idx_val: Value, atoms: &[u32]) -> Value {
    let mut cur = fb
        .ins()
        .iconst(types::I64, i64::from(atoms.first().copied().unwrap_or(0)));
    for (slot, &atom_id) in atoms.iter().enumerate().skip(1) {
        let eq = fb.ins().icmp_imm_s(IntCC::Equal, idx_val, slot as i64);
        let id_val = fb.ins().iconst(types::I64, i64::from(atom_id));
        cur = fb.ins().select(eq, id_val, cur);
    }
    cur
}

fn validate_clif_niche_plan(plan: &DualNichePlan) -> Result<(), AbiDualError> {
    let ok = match plan.kind {
        DualNicheKind::StandardWord => plan.register_bytes == 16,
        DualNicheKind::UnboxedSingleton => plan.register_bytes == 8 || plan.register_bytes == 16,
        DualNicheKind::UnboxedScalar
        | DualNicheKind::NichedI64 { .. }
        | DualNicheKind::NichedPtr { .. }
        | DualNicheKind::NichedF64 => plan.register_bytes == 8,
    };
    if !ok {
        return Err(AbiDualError::ClifVerification(
            "niche plan register_bytes disagrees with DualNicheKind".to_owned(),
        ));
    }
    Ok(())
}

fn emit_niche_unpack_body(
    fb: &mut FunctionBuilder<'_>,
    plan: &DualNichePlan,
    params: &[Value],
) -> (Value, Value) {
    match plan.kind {
        DualNicheKind::NichedI64 { .. } => {
            let raw = params[0];
            let is_neg = fb.ins().icmp_imm_s(IntCC::SignedLessThan, raw, 0);
            let neg_raw = fb.ins().ineg(raw);
            let idx = fb.ins().iadd_imm_s(neg_raw, -1);
            let atom_pay = emit_atom_chain_select(fb, idx, plan.atoms());
            let t_atom = fb.ins().iconst(types::I64, tag::ATOM as i64);
            let t_int = fb.ins().iconst(types::I64, tag::INT as i64);
            let tag_v = fb.ins().select(is_neg, t_atom, t_int);
            let pay_v = fb.ins().select(is_neg, atom_pay, raw);
            (tag_v, pay_v)
        }
        DualNicheKind::NichedPtr { .. } => {
            let raw = params[0];
            let low = fb.ins().band_imm_u(raw, 0b111);
            let is_null = fb.ins().icmp_imm_s(IntCC::Equal, raw, 0);
            let is_low = fb.ins().icmp_imm_s(IntCC::NotEqual, low, 0);
            let is_atom = fb.ins().bor(is_null, is_low);
            let atom_pay = emit_atom_chain_select(fb, raw, plan.atoms());
            let t_atom = fb.ins().iconst(types::I64, tag::ATOM as i64);
            let t_ptr = fb.ins().iconst(types::I64, tag::HEAP_PTR as i64);
            let tag_v = fb.ins().select(is_atom, t_atom, t_ptr);
            let pay_v = fb.ins().select(is_atom, atom_pay, raw);
            (tag_v, pay_v)
        }
        DualNicheKind::NichedF64 => {
            let f = params[0];
            let is_nan = fb.ins().fcmp(FloatCC::Unordered, f, f);
            let bits = fb.ins().bitcast(types::I64, MachMemFlags::new(), f);
            let atom_id = i64::from(plan.atoms().first().copied().unwrap_or(0));
            let atom_pay = fb.ins().iconst(types::I64, atom_id);
            let t_atom = fb.ins().iconst(types::I64, tag::ATOM as i64);
            let t_f64 = fb.ins().iconst(types::I64, tag::F64 as i64);
            let tag_v = fb.ins().select(is_nan, t_atom, t_f64);
            let pay_v = fb.ins().select(is_nan, atom_pay, bits);
            (tag_v, pay_v)
        }
        DualNicheKind::UnboxedSingleton if plan.register_bytes == 16 => (params[0], params[1]),
        DualNicheKind::UnboxedSingleton | DualNicheKind::UnboxedScalar if plan.scalar_is_f32 => {
            let promoted = fb.ins().fpromote(types::F64, params[0]);
            let canon = crate::abi_map::canonicalize_f64_ssa(fb, promoted);
            let bits = fb.ins().bitcast(types::I64, MachMemFlags::new(), canon);
            let t_val = fb.ins().iconst(types::I64, tag::F64 as i64);
            (t_val, bits)
        }
        DualNicheKind::UnboxedSingleton | DualNicheKind::UnboxedScalar
            if plan.scalar_word_tag == tag::F64 =>
        {
            let f = fb.ins().bitcast(types::F64, MachMemFlags::new(), params[0]);
            let canon = crate::abi_map::canonicalize_f64_ssa(fb, f);
            let bits = fb.ins().bitcast(types::I64, MachMemFlags::new(), canon);
            let t_val = fb.ins().iconst(types::I64, tag::F64 as i64);
            (t_val, bits)
        }
        DualNicheKind::UnboxedSingleton
            if plan.scalar_word_tag == tag::ATOM && plan.singleton_wrapper_tag != 0 =>
        {
            let t_val = fb.ins().iconst(types::I64, tag::ATOM as i64);
            let pay_val = fb
                .ins()
                .iconst(types::I64, i64::from(plan.singleton_wrapper_tag));
            (t_val, pay_val)
        }
        DualNicheKind::UnboxedSingleton | DualNicheKind::UnboxedScalar => {
            let raw = params[0];
            let t_val = fb.ins().iconst(types::I64, plan.scalar_word_tag as i64);
            (t_val, raw)
        }
        DualNicheKind::StandardWord => (params[0], params[1]),
    }
}

/// Emits and verifies a real Cranelift CLIF SSA function that materializes a
/// canonical 16-byte `(tag: I64, payload: I64)` [`zed_rt::Word`] at an external
/// ABI boundary from a single niched SSA register (`abi_boundary_materializes_word`).
pub fn emit_niche_boundary_clif(
    func_name: &str,
    plan: &DualNichePlan,
) -> Result<ClifDualArtifact, AbiDualError> {
    validate_clif_niche_plan(plan)?;
    let isa = match host_isa(OptLevel::Fast) {
        Ok(isa) => isa,
        Err(e) => return Err(AbiDualError::ClifVerification(e.to_string())),
    };
    let mut sig = Signature::new(CallConv::SystemV);
    match plan.kind {
        DualNicheKind::NichedF64 => sig.params.push(AbiParam::new(types::F64)),
        DualNicheKind::StandardWord => {
            sig.params.push(AbiParam::new(types::I64));
            sig.params.push(AbiParam::new(types::I64));
        }
        DualNicheKind::UnboxedSingleton if plan.register_bytes == 16 => {
            sig.params.push(AbiParam::new(types::I64));
            sig.params.push(AbiParam::new(types::I64));
        }
        _ if plan.scalar_is_f32 => sig.params.push(AbiParam::new(types::F32)),
        _ => sig.params.push(AbiParam::new(types::I64)),
    }
    sig.returns.push(AbiParam::new(types::I64));
    sig.returns.push(AbiParam::new(types::I64));

    let param_count = sig.params.len();
    let return_count = sig.returns.len();
    let mut func = Function::with_name_signature(UserFuncName::user(0, 1), sig);
    let mut fb_ctx = FunctionBuilderContext::new();
    {
        let mut fb = FunctionBuilder::new(&mut func, &mut fb_ctx);
        let entry = fb.create_block();
        fb.append_block_params_for_function_params(entry);
        fb.switch_to_block(entry);
        fb.seal_block(entry);
        let params: Vec<Value> = fb.block_params(entry).to_vec();
        let (tag_v, pay_v) = emit_niche_unpack_body(&mut fb, plan, &params);
        fb.ins().return_(&[tag_v, pay_v]);
        fb.finalize(isa.frontend_config());
    }
    if let Err(errs) = verify_function(&func, &*isa) {
        return Err(AbiDualError::ClifVerification(errs.to_string()));
    }
    Ok(ClifDualArtifact {
        func_name: func_name.to_owned(),
        strategy: LoweringStrategy::MonomorphizedSpeed,
        niche_kind: plan.kind,
        clif_ir: func.display().to_string(),
        param_count,
        return_count,
        verified: true,
    })
}

fn dual_stub_signature(strategy: LoweringStrategy, plan: &DualNichePlan) -> Signature {
    let mut sig = Signature::new(CallConv::SystemV);
    match strategy {
        LoweringStrategy::LayoutPolymorphicWitness => {
            sig.params.push(AbiParam::new(types::I64)); // witness_table ptr
            sig.params.push(AbiParam::new(types::I64)); // caller-owned buffer ptr
            sig.returns.push(AbiParam::new(types::I64)); // returned size / tag
            sig.returns.push(AbiParam::new(types::I64)); // returned buffer ptr
        }
        LoweringStrategy::MonomorphizedSpeed => match plan.kind {
            DualNicheKind::NichedF64 => {
                sig.params.push(AbiParam::new(types::F64));
                sig.returns.push(AbiParam::new(types::F64));
            }
            DualNicheKind::StandardWord => {
                sig.params.push(AbiParam::new(types::I64));
                sig.params.push(AbiParam::new(types::I64));
                sig.returns.push(AbiParam::new(types::I64));
                sig.returns.push(AbiParam::new(types::I64));
            }
            DualNicheKind::UnboxedSingleton if plan.register_bytes == 16 => {
                sig.params.push(AbiParam::new(types::I64));
                sig.params.push(AbiParam::new(types::I64));
                sig.returns.push(AbiParam::new(types::I64));
                sig.returns.push(AbiParam::new(types::I64));
            }
            _ if plan.scalar_is_f32 => {
                sig.params.push(AbiParam::new(types::F32));
                sig.returns.push(AbiParam::new(types::F32));
            }
            _ => {
                sig.params.push(AbiParam::new(types::I64));
                sig.returns.push(AbiParam::new(types::I64));
            }
        },
    }
    sig
}

/// Emits and verifies a Dual-Strategy CLIF stub contrasting the shared
/// `LayoutPolymorphicWitness` calling convention `(witness_ptr: I64, val_ptr: I64)`
/// against the `MonomorphizedSpeed` unboxed-register calling convention.
pub fn emit_dual_strategy_stub_clif(
    func_name: &str,
    strategy: LoweringStrategy,
    witness: &LayoutWitnessTable,
    result_row: &SealedResultRow,
) -> Result<ClifDualArtifact, AbiDualError> {
    validate_clif_niche_plan(&result_row.niche_plan)?;
    let isa = match host_isa(OptLevel::Fast) {
        Ok(isa) => isa,
        Err(e) => return Err(AbiDualError::ClifVerification(e.to_string())),
    };
    let sig = dual_stub_signature(strategy, &result_row.niche_plan);
    let param_count = sig.params.len();
    let return_count = sig.returns.len();
    let mut func = Function::with_name_signature(UserFuncName::user(0, 2), sig);
    let mut fb_ctx = FunctionBuilderContext::new();
    {
        let mut fb = FunctionBuilder::new(&mut func, &mut fb_ctx);
        let entry = fb.create_block();
        fb.append_block_params_for_function_params(entry);
        fb.switch_to_block(entry);
        fb.seal_block(entry);
        let params: Vec<Value> = fb.block_params(entry).to_vec();
        match strategy {
            LoweringStrategy::LayoutPolymorphicWitness => {
                // Witness table layout: offset 0 = size: u32, offset 4 = align: u32,
                // offset 8 = ownership_slots: u32.
                let sz32 = fb
                    .ins()
                    .load(types::I32, MachMemFlags::trusted(), params[0], 0);
                let sz64 = fb.ins().uextend(types::I64, sz32);
                let expected = fb.ins().iconst(types::I64, i64::from(witness.size));
                let combined = fb.ins().bor(sz64, expected);
                fb.ins().return_(&[combined, params[1]]);
            }
            LoweringStrategy::MonomorphizedSpeed => {
                fb.ins().return_(&params);
            }
        }
        fb.finalize(isa.frontend_config());
    }
    if let Err(errs) = verify_function(&func, &*isa) {
        return Err(AbiDualError::ClifVerification(errs.to_string()));
    }
    Ok(ClifDualArtifact {
        func_name: func_name.to_owned(),
        strategy,
        niche_kind: result_row.niche_plan.kind,
        clif_ir: func.display().to_string(),
        param_count,
        return_count,
        verified: true,
    })
}
