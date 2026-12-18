//! Stack-guard prologue and parameter/capture unpacking for `CallConv::Tail`
//! closure trampolines (`crate::closure_gen`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_rt::tag;
use zed_zir::ValueId;

use crate::abi_map::unbox_from_word;
use crate::closure_gen::LambdaMeta;
use crate::ssa_ctrl_branch::emit_lambda_param_tag_guard;
use crate::ssa_entry::{expected_word_tag, param_i64_bounds};
use crate::ssa_lower::{FuncValMap, LowerModuleCtx};
use crate::tail_lower::tail_return_indirect::emit_conditional_clo_drop;

/// Drops a slice of direct SSA `(tag, payload)` words without allocating a stack slot.
pub(crate) fn emit_direct_word_drops<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    words: &[(Value, Value)],
    use_atomic: bool,
) {
    if words.is_empty() {
        return;
    }
    let dec_sym = mctx.share.rc_dec_for_flag(&mctx.rt, use_atomic);
    let dec = mctx.clif.declare_func_in_func(dec_sym, builder.func);
    for &(wt, wp) in words {
        builder.ins().call(dec, &[ctx_val, wt, wp]);
    }
}

pub(crate) fn emit_lambda_stack_guard<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    clo: (Value, Value, Value),
    clo_atomic: bool,
    arg_words: &[(Value, Value)],
    args_atomic: bool,
) {
    let (clo_t, clo_p, clo_owned) = clo;
    let enter_fn = mctx
        .clif
        .declare_func_in_func(mctx.rt.stack_enter, builder.func);
    let call = builder.ins().call(enter_fn, &[ctx_val]);
    let (st, sp) = {
        let r = builder.inst_results(call);
        (r[0], r[1])
    };
    let ok = builder.ins().icmp_imm_s(IntCC::Equal, st, tag::UNIT as i64);
    let is_cancel = builder.ins().icmp_imm_s(
        IntCC::Equal,
        sp,
        i64::from(zed_rt::abi::PAR_BOOL_CANCELLED_ATOM),
    );
    let ovf_id = builder
        .ins()
        .iconst(types::I64, i64::from(mctx.atoms.stack_overflow));
    let ret_p = builder.ins().select(is_cancel, sp, ovf_id);

    let (body_blk, fail_blk) = (builder.create_block(), builder.create_block());
    builder.ins().brif(ok, body_blk, &[], fail_blk, &[]);
    builder.switch_to_block(fail_blk);
    builder.seal_block(fail_blk);
    emit_direct_word_drops(mctx, builder, ctx_val, arg_words, args_atomic);
    emit_conditional_clo_drop(mctx, builder, ctx_val, clo_t, clo_p, clo_owned, clo_atomic);
    builder.ins().return_(&[st, ret_p]);
    builder.switch_to_block(body_blk);
    builder.seal_block(body_blk);
}

#[expect(
    clippy::too_many_arguments,
    reason = "unpacks direct-arg closure parameters and captured environment slots"
)]
pub(crate) fn load_lambda_params<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    meta: LambdaMeta,
    region_params: &[ValueId],
    needs_stack_guard: bool,
    ctx_val: Value,
    clo: (Value, Value, Value),
    clo_atomic: bool,
    arg_words: &[(Value, Value)],
) -> FuncValMap {
    let (clo_t, clo_p, _) = clo;
    let param_count = meta.param_count as usize;
    let mut val_map = mctx.take_val_map();
    let par_body = mctx.share.is_region_parallel(meta.body);
    for (idx, &pvid) in region_params.iter().enumerate() {
        let repr = mctx.opt.repr(pvid);
        let (wt, wp) = if idx < param_count {
            let (wt, wp) = arg_words[idx];
            if let Some(want_tag) = expected_word_tag(repr) {
                let bounds = param_i64_bounds(mctx.zir, pvid, repr);
                let use_atomic = par_body || mctx.share.value_is_shared(pvid);
                emit_lambda_param_tag_guard(
                    mctx,
                    builder,
                    want_tag,
                    bounds,
                    needs_stack_guard,
                    use_atomic,
                    ctx_val,
                    clo,
                    clo_atomic,
                    arg_words,
                    wt,
                    wp,
                );
            }
            (wt, wp)
        } else {
            let cap_idx = builder.ins().iconst(types::I64, (idx - param_count) as i64);
            let cap_fn = mctx
                .clif
                .declare_func_in_func(mctx.rt.closure_capture, builder.func);
            let call = builder
                .ins()
                .call(cap_fn, &[ctx_val, clo_t, clo_p, cap_idx]);
            let res = builder.inst_results(call);
            (res[0], res[1])
        };
        val_map.insert(pvid, unbox_from_word(builder, repr, wt, wp));
    }
    val_map
}

#[cfg(test)]
mod closure_gen_cov_tests {
    use super::super::closure_gen::declare_lambdas;
    use crate::{AtomTable, JitConfig, JitModule, OptLevel};
    use cranelift_jit::{JITBuilder, JITModule};
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_rt::{OwnedWord, RtContext};
    use zed_span::Span;
    use zed_zir::{
        ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RcOp, RegionKind, ZirType,
        plan_module_rc,
    };

    #[test]
    fn declare_lambdas_rejects_u16_overflow_and_lowers_closure_reuse() {
        let (mut intr, sp) = (Interner::new(), Span::synthetic());
        let int_f = EdgeFact::typed(ZirType::Int);
        let atoms = AtomTable::from_interner(&mut intr);

        // 1. Arity > u16::MAX fails closed in declare_lambdas.
        let mut mb0 = ModuleBuilder::new();
        let (f0, r0, _) = mb0
            .begin_function(intr.intern("bad_arity"), &[], true, sp)
            .expect("f0");
        let (lr, _) = mb0.create_region(RegionKind::Lambda, &[]).expect("lr");
        let lc = mb0
            .emit_const(lr, ConstVal::Int(Int::from(1_i64)), int_f.clone(), sp)
            .expect("c")
            .1;
        mb0.set_region_results(lr, &[lc]).expect("lr");
        let (_, lv) = mb0
            .emit_lambda(
                r0,
                lr,
                u32::from(u16::MAX) + 1,
                1,
                &[],
                EdgeFact::unknown(),
                sp,
            )
            .expect("l");
        mb0.set_region_results(r0, &[lv]).expect("r0");
        mb0.set_entry(f0);
        let z0 = mb0.finish();
        let mut jm =
            JITModule::new(JITBuilder::new(cranelift_module::default_libcall_names()).expect("jb"));
        assert!(declare_lambdas(&z0, &mut jm).is_err());

        // 2. Closure reuse path (reuse_from = Some(old_clo)) + CLIF dump in emit_lambda_alloc.
        let mut mb = ModuleBuilder::new();
        let ps = [ParamSpec::new(int_f.clone())];
        let (f1, r1, p1) = mb
            .begin_function(intr.intern("reuse_clo"), &ps, true, sp)
            .expect("f1");
        let ps2 = [ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())];
        let (lb1, lbp1) = mb.create_region(RegionKind::Lambda, &ps2).expect("lb1");
        let s1 = mb
            .emit_prim(lb1, PrimOp::Add, &[lbp1[0], lbp1[1]], int_f.clone(), sp)
            .expect("a1")
            .1;
        mb.set_region_results(lb1, &[s1]).expect("lbr1");
        let (lb2, lbp2) = mb.create_region(RegionKind::Lambda, &ps2).expect("lb2");
        let s2 = mb
            .emit_prim(lb2, PrimOp::Add, &[lbp2[0], lbp2[1]], int_f.clone(), sp)
            .expect("a2")
            .1;
        mb.set_region_results(lb2, &[s2]).expect("lbr2");
        let (_, _lam1) = mb
            .emit_lambda(r1, lb1, 1, 1, &[p1[0]], EdgeFact::unknown(), sp)
            .expect("l1");
        let (nid, lam2) = mb
            .emit_lambda(r1, lb2, 1, 1, &[p1[0]], EdgeFact::unknown(), sp)
            .expect("l2");
        mb.set_region_results(r1, &[lam2]).expect("r1r");
        mb.set_entry(f1);
        let z = mb.finish();
        let rc = plan_module_rc(&z).expect("rc");
        assert!(
            rc.node_ops
                .get(nid)
                .is_some_and(|o| o.pre.iter().any(|op| matches!(op, RcOp::TryReuse { .. })))
        );
        let opt = crate::proof_opts::analyze_module_opts(&z, &rc, true);
        let mut jm2 =
            JITModule::new(JITBuilder::new(cranelift_module::default_libcall_names()).expect("jb"));
        let rt2 = crate::rt_symbols::declare_rt_symbols(&mut jm2).expect("rt");
        let (_, clif) = crate::ssa_lower::lower_module_with_clif_dump(
            &z, &rc, &opt, &mut jm2, rt2, atoms, None,
        )
        .expect("clif");
        assert!(clif.contains("zed_lam_"));
        let cfg = JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
            atoms,
        };
        let jit = JitModule::compile(&z, &rc, cfg).expect("jit");
        let mut ctx = RtContext::new(256);
        let v = OwnedWord::int(7);
        assert!(jit.call_func_owned(f1, &mut ctx, &[&v]).is_err());
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}
