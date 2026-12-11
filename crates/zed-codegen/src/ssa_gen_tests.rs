//! Unit tests exercising `const_val_of` OOB guards, `COLL_PATCH_FLAG_MAP`
//! lowering, minimal-param wavefront IR, and null `FrameRing` guard in [`super`].

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, HyperplaneSchedule, RtContext};
use zed_span::Span;
use zed_zir::{
    COLL_PATCH_FLAG_MAP, ConstVal, EdgeFact, FrameVarWindowSpec, FrameWindowPlan, ModuleBuilder,
    ParamSpec, PrimOp, ThetaRetentionSpec, ThetaStepCountSpec, ValueId, ZirType, plan_module_rc,
};

use crate::loop_gen_body::{BodyInst, LoopBodyKind, LoopBodyProgram, compute_loop_body_digest};
use crate::{JitConfig, JitModule, OptLevel};

use super::{
    compile_wavefront_hyperplane_jit, const_atom_id_of, const_int_of, exec_frame_plan_via_cabi,
};

#[test]
fn ssa_gen_covers_const_oob_pmap_patch_minimal_wf_and_null_ring() {
    let empty_mod = ModuleBuilder::new().finish();
    assert_eq!(const_int_of(&empty_mod, ValueId(99)), None);
    assert_eq!(const_atom_id_of(&empty_mod, ValueId(99)), None);

    // Lower a `PrimOp::CollPatch` with `COLL_PATCH_FLAG_MAP` to hit `pmap_patch` dispatch,
    // and exercise all `const_int_of` / `const_atom_id_of` / `const_val_of` branches.
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let unk = EdgeFact::typed(ZirType::Unknown);
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b
        .begin_function(
            interner.intern("pmap_patch_fn"),
            &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
            true,
            sp,
        )
        .expect("fn");
    b.set_entry(fid);
    let (_, flags_v) = b
        .emit_const(
            rid,
            ConstVal::Int(Int::from(i64::from(COLL_PATCH_FLAG_MAP))),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("flags");
    let (_, atom_v) = b
        .emit_const(
            rid,
            ConstVal::Atom(interner.intern("k")),
            EdgeFact::typed(ZirType::Atom(None)),
            sp,
        )
        .expect("atom");
    let (_, patched) = b
        .emit_prim(
            rid,
            PrimOp::CollPatch,
            &[ps[0], ps[1], flags_v, atom_v],
            unk,
            sp,
        )
        .expect("coll patch");
    b.set_region_results(rid, &[patched]).expect("res");
    let m = b.finish();
    assert_eq!(
        const_int_of(&m, flags_v),
        Some(i64::from(COLL_PATCH_FLAG_MAP))
    );
    assert_eq!(const_int_of(&m, atom_v), None);
    assert_eq!(const_int_of(&m, ps[0]), None);
    assert_eq!(const_int_of(&m, patched), None);
    assert!(const_atom_id_of(&m, atom_v).is_some());
    assert_eq!(const_atom_id_of(&m, flags_v), None);
    assert_eq!(const_atom_id_of(&m, ps[0]), None);
    assert_eq!(const_atom_id_of(&m, patched), None);
    let rc = plan_module_rc(&m).expect("rc");
    let _jit = JitModule::compile(&m, &rc, JitConfig::default()).expect("compile pmap patch");

    // 1-param and 5-param wavefront cell bodies cover both skipping and emitting
    // `flat_idx`, `cur`, and zero-padded extra args in `build_wavefront_cell_ir`.
    let sched = HyperplaneSchedule::plan(&[1, 1], &[&[1, 0], &[0, 1]]).expect("sched");
    let alpha = Digest::from_bytes([2u8; 32]);
    for pcount in [1u32, 5u32] {
        let insts = vec![BodyInst::Param(0)];
        let body = LoopBodyProgram {
            kind: LoopBodyKind::Wavefront2D,
            param_count: pcount,
            insts: insts.clone(),
            result_slot: 0,
            has_guard_fail: false,
            module_alpha_digest: alpha,
            digest: compute_loop_body_digest(
                LoopBodyKind::Wavefront2D,
                pcount,
                &insts,
                0,
                false,
                alpha,
            ),
        };
        let _wf =
            compile_wavefront_hyperplane_jit(sched.clone(), &body, OptLevel::Fast).expect("wf jit");
    }

    // `FixedRing(0)` makes `zed_rt_frame_ring_new` return null -> hits L344-346 error branch.
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let mut bad_plan = FrameWindowPlan::new(
        vec![FrameVarWindowSpec {
            slot: 0,
            ty: ZirType::Int,
            local: false,
            max_lookback: 1,
            retention: ThetaRetentionSpec::FixedRing(1),
            sentinel_depth: 0,
            may_carry_skipped_sentinel: false,
            debug_name: None,
        }],
        ThetaStepCountSpec::ExactConst(1),
        Some(1),
        false,
        Vec::new(),
        sp,
        &interner,
    )
    .expect("plan");
    bad_plan.vars[0].retention = ThetaRetentionSpec::FixedRing(0);
    assert!(exec_frame_plan_via_cabi(&mut ctx, &bad_plan, &[], &[], 0, 0, 0).is_err());
}
