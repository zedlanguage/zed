//! Unit tests exercising Cranelift `Module` declaration/definition error paths
//! in [`crate::loop_gen_emit`] (`R4-01b/par-seq-upd`).

use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_rt::StencilHalo1D;

use crate::loop_gen::LoopExecPlan;
use crate::loop_gen_emit::{KernelIrKind, KernelSpec, declare_and_define, lower_plan_into_module};
use crate::loop_gen_ir::init_i64_sig;
use crate::{CodegenError, OptLevel, host_isa, host_isa_pic};

fn exercise_module_errors<M: Module>(module: &mut M) {
    let spec_a = KernelSpec {
        name: "zed_loop_direct_ring",
        param_count: 5,
        kind: KernelIrKind::DirectRing,
        body: None,
    };
    let bad_sig = KernelSpec {
        name: "zed_loop_direct_ring",
        param_count: 3,
        kind: KernelIrKind::DirectRing,
        body: None,
    };
    assert!(declare_and_define(module, spec_a).is_ok());
    assert!(declare_and_define(module, spec_a).is_err());
    assert!(declare_and_define(module, bad_sig).is_err());

    let stencil_plan = LoopExecPlan::Unswitched1DStencil {
        width: 8,
        halo: StencilHalo1D {
            max_lookback: 1,
            left_halo: 1,
            right_halo: 1,
        },
        weights: [1, 2, 1],
        divisor: 4,
        fail_threshold: None,
    };
    let mut wrong_bnd = module.make_signature();
    init_i64_sig(&mut wrong_bnd, 1);
    assert!(
        module
            .declare_function("zed_loop_stencil1d_boundary", Linkage::Export, &wrong_bnd)
            .is_ok()
    );
    assert!(lower_plan_into_module(module, stencil_plan, None).is_err());

    let ring_plan = LoopExecPlan::DirectRingBuffer {
        var_count: 2,
        max_lookback: 1,
        sentinel_depth: 0,
        peeled_steps: 0,
    };
    assert!(lower_plan_into_module(module, ring_plan, None).is_err());
}

#[test]
fn declare_and_define_propagates_module_conflict_errors() -> Result<(), CodegenError> {
    let isa_jit = host_isa(OptLevel::Speed)?;
    let mut jit = JITModule::new(JITBuilder::with_isa(isa_jit, default_libcall_names()));
    exercise_module_errors(&mut jit);

    let isa_obj = host_isa_pic(OptLevel::Speed)?;
    let builder = ObjectBuilder::new(isa_obj, "dup_err", default_libcall_names())?;
    let mut obj = ObjectModule::new(builder);
    exercise_module_errors(&mut obj);
    Ok(())
}
