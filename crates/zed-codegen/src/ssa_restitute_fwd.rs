//! Compact forwarding stubs for large top-level functions that already emit
//! a companion `zed_fn_{fid}_rest(..., restitute_mask: I64)` body.
//!
//! When a large non-TCO, non-fueled, non-scalar-return function has a
//! restitution companion, `zed_fn_{fid}` forwards directly to
//! `zed_fn_{fid}_rest(params..., 0)` instead of duplicating the full function
//! body in native AOT binaries.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Signature, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_zir::{NodeKind, RegionId, ZirModule};

use crate::CodegenError;
use crate::ssa_entry::FuncMeta;
use crate::ssa_lower::LowerModuleCtx;

/// Minimum ZIR node count in a function's region tree before `zed_fn_{fid}`
/// forwards to `zed_fn_{fid}_rest(..., 0)` instead of duplicating its body.
const REST_FORWARD_MIN_NODES: usize = 48;

/// Handles tier dispatchers, foreign stubs, and linalg bridge functions before
/// general top-level function lowering.
pub(crate) fn try_define_special_top_func<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<bool, CodegenError> {
    Ok(
        crate::intrinsics_emit::try_define_tier_dispatcher(mctx, meta, fb_ctx)?
            || crate::ffi_call::lower_ssa::try_define_foreign_stub(mctx, meta, fb_ctx)?
            || crate::linalg::lower_bridge::try_define_linalg_func(mctx, meta, fb_ctx)?,
    )
}

/// Counts total ZIR nodes reachable within `root` and its nested regions,
/// stopping early once `limit` is reached.
pub(crate) fn region_tree_node_count_capped(
    zir: &ZirModule,
    root: RegionId,
    limit: usize,
) -> usize {
    let mut stack = vec![root];
    let mut count = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        count += reg.nodes.len();
        if count >= limit {
            return count;
        }
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::DagSchedule {
                    chunks: branches, ..
                } => {
                    stack.extend_from_slice(zir.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for arm in zir.else_arms(arms).unwrap_or(&[]) {
                        stack.push(arm.handler);
                    }
                    stack.extend(default_arm);
                }
                _ => {}
            }
        }
    }
    count
}

/// Emits a compact forwarding stub `zed_fn_{fid}(params...) -> zed_fn_{fid}_rest(params..., 0)`
/// when `meta` already has a restitution companion with a matching ABI and no TCO/fuel/scalar-ret
/// divergence. Returns `Ok(true)` if the stub was emitted.
pub(crate) fn try_define_rest_forwarder<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    sig: &Signature,
    fuel_worker: Option<ClifFuncId>,
    tail_count: usize,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<bool, CodegenError> {
    if fuel_worker.is_some()
        || tail_count > 0
        || mctx.ext.fueled_rest_workers.contains_key(&meta.zir_id)
        || mctx.ext.tail_borrow.has_mask(meta.zir_id)
        || mctx.ext.scalar.plan.get(meta.zir_id).is_some()
    {
        return Ok(false);
    }
    let Some(&rest_clif_id) = mctx.rest_funcs.get(&meta.zir_id) else {
        return Ok(false);
    };
    if region_tree_node_count_capped(mctx.zir, meta.body, REST_FORWARD_MIN_NODES)
        < REST_FORWARD_MIN_NODES
    {
        return Ok(false);
    }
    let target_cfg = mctx.clif.target_config();
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = sig.clone();
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let mut call_args = builder.block_params(entry).to_vec();
        call_args.push(builder.ins().iconst(types::I64, 0));
        let rest_ref = mctx.clif.declare_func_in_func(rest_clif_id, builder.func);
        let call = builder.ins().call(rest_ref, &call_args);
        let rets = builder.inst_results(call).to_vec();
        builder.ins().return_(&rets);
        builder.finalize(target_cfg);
    }
    mctx.clif.define_function(meta.clif_id, &mut ctx)?;
    mctx.record_compiled_debug(meta.clif_id, mctx.func_debug_name(meta), meta.span, &ctx);
    mctx.clif.clear_context(&mut ctx);
    Ok(true)
}

#[cfg(test)]
mod tests {
    use zed_span::Span;
    use zed_zir::{
        EdgeFact, ElseArm, ModuleBuilder, ParBoolOp, ParamSpec, PrimOp, RegionKind, ZirType,
    };

    use super::region_tree_node_count_capped;

    #[test]
    fn region_tree_node_count_walks_nested_control_and_caps() {
        let sp = Span::synthetic();
        let f_int = EdgeFact::typed(ZirType::Int);
        let f_bool = EdgeFact::typed(ZirType::Bool);
        let mut mb = ModuleBuilder::new();
        let (root, ps) = mb
            .create_region(
                RegionKind::Function,
                &[
                    ParamSpec::new(f_bool.clone()),
                    ParamSpec::new(f_int.clone()),
                ],
            )
            .expect("root");
        let (g0, _) = mb.create_region(RegionKind::GammaBranch, &[]).expect("g0");
        let (_, a0) = mb
            .emit_prim(g0, PrimOp::Add, &[ps[1], ps[1]], f_int.clone(), sp)
            .expect("a0");
        mb.set_region_results(g0, &[a0]).expect("r0");
        let (g1, _) = mb.create_region(RegionKind::GammaBranch, &[]).expect("g1");
        mb.set_region_results(g1, &[ps[1]]).expect("r1");
        let (_, go) = mb
            .emit_gamma(
                root,
                ps[0],
                &[],
                &[g0, g1],
                std::slice::from_ref(&f_int),
                sp,
            )
            .expect("g");
        let (th, tps) = mb
            .create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int.clone())])
            .expect("th");
        mb.set_region_results(th, &[ps[0], tps[0]]).expect("rth");
        let (_, tho) = mb
            .emit_theta(root, th, &[go[0]], std::slice::from_ref(&f_int), sp)
            .expect("theta");
        let (eb, _) = mb.create_region(RegionKind::ElseBody, &[]).expect("eb");
        mb.set_region_results(eb, &[tho[0]]).expect("reb");
        let (eh, _) = mb.create_region(RegionKind::ElseHandler, &[]).expect("eh");
        mb.set_region_results(eh, &[ps[1]]).expect("reh");
        let (ed, _) = mb.create_region(RegionKind::ElseHandler, &[]).expect("ed");
        mb.set_region_results(ed, &[ps[1]]).expect("red");
        let (_, eo) = mb
            .emit_else_handle(
                root,
                eb,
                &[ElseArm {
                    atom: zed_intern::SymId(0),
                    handler: eh,
                }],
                Some(ed),
                &[],
                std::slice::from_ref(&f_int),
                sp,
            )
            .expect("else");
        let (pb0, _) = mb
            .create_region(RegionKind::ParBoolBranch, &[])
            .expect("pb0");
        mb.set_region_results(pb0, &[ps[0]]).expect("rpb0");
        let (_, _) = mb
            .emit_par_bool(root, ParBoolOp::And, false, &[], &[pb0], f_bool, sp)
            .expect("pb");
        mb.set_region_results(root, &eo).expect("rr");
        let m = mb.finish();
        assert_eq!(region_tree_node_count_capped(&m, root, 100), 5);
        assert_eq!(region_tree_node_count_capped(&m, root, 4), 4);
        assert_eq!(
            region_tree_node_count_capped(&m, zed_zir::RegionId(99_999), 10),
            0
        );
        assert_eq!(
            crate::LinkerKind::detect_in_paths(None),
            crate::LinkerKind::SystemDriver
        );
        let empty_g = zed_zir::ZirGraph { regions: vec![] };
        assert!(crate::eval_i64_jit(&empty_g, crate::OptLevel::None).is_err());
        assert!(crate::emit_object(&empty_g, crate::OptLevel::None).is_err());
    }

    #[test]
    fn large_restitute_function_emits_and_executes_forwarding_stub() {
        let mut it = zed_intern::Interner::new();
        let sp = Span::synthetic();
        let arr_t = ZirType::Array(Box::new(ZirType::Int));
        let arr_f = EdgeFact::typed(arr_t.clone());
        let int_f = EdgeFact::typed(ZirType::Int);
        let bool_f = EdgeFact::typed(ZirType::Bool);
        let err_a = it.intern("errA");
        let err_f = EdgeFact::typed(ZirType::Atom(Some(err_a)));
        let res_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(err_a))]));
        let mut mb = ModuleBuilder::new();
        // Big callee (>= 48 nodes) returning `xs | #errA` so both normal and `_rest` paths compile.
        let (callee_fid, cr, cps) = mb
            .begin_function(
                it.intern("big_rest"),
                &[
                    ParamSpec::new(arr_f.clone()),
                    ParamSpec::new(bool_f.clone()),
                ],
                true,
                sp,
            )
            .expect("callee");
        let (_, one) = mb
            .emit_const(
                cr,
                zed_zir::ConstVal::Int(zed_num::Int::from(1)),
                int_f.clone(),
                sp,
            )
            .expect("one");
        let mut acc = one;
        for _ in 0..52 {
            let (_, next) = mb
                .emit_prim(cr, PrimOp::Add, &[acc, one], int_f.clone(), sp)
                .expect("add");
            acc = next;
        }
        let (bf, _) = mb.create_region(RegionKind::GammaBranch, &[]).expect("bf");
        let (_, ea) = mb
            .emit_const(bf, zed_zir::ConstVal::Atom(err_a), err_f.clone(), sp)
            .expect("ea");
        mb.set_region_results(bf, &[ea]).expect("rbf");
        let (bt, _) = mb.create_region(RegionKind::GammaBranch, &[]).expect("bt");
        let (_, pushed) = mb
            .emit_prim(bt, PrimOp::ArrayPush, &[cps[0], acc], arr_f.clone(), sp)
            .expect("push");
        mb.set_region_results(bt, &[pushed]).expect("rbt");
        let (_, go) = mb
            .emit_gamma(cr, cps[1], &[], &[bf, bt], std::slice::from_ref(&res_f), sp)
            .expect("gamma");
        mb.set_region_results(cr, &go).expect("rcr");
        // Caller triggers restitution on `big_rest` via ElseHandle reusing `xs`, plus direct call.
        let (main_fid, mr, mps) = mb
            .begin_function(
                it.intern("run_rest"),
                std::slice::from_ref(&ParamSpec::new(int_f.clone())),
                true,
                sp,
            )
            .expect("main");
        mb.set_entry(main_fid);
        let (_, z0) = mb
            .emit_const(
                mr,
                zed_zir::ConstVal::Int(zed_num::Int::from(0)),
                int_f.clone(),
                sp,
            )
            .expect("z0");
        let (_, flag_b) = mb
            .emit_prim(mr, PrimOp::Gt, &[mps[0], z0], bool_f, sp)
            .expect("flag_b");
        let (_, v10) = mb
            .emit_const(
                mr,
                zed_zir::ConstVal::Int(zed_num::Int::from(10)),
                int_f.clone(),
                sp,
            )
            .expect("v10");
        let (_, xs) = mb
            .emit_prim(mr, PrimOp::ArrayMake, &[v10], arr_f.clone(), sp)
            .expect("xs");
        let (eb, _) = mb.create_region(RegionKind::ElseBody, &[]).expect("eb");
        let (_, call_rest) = mb
            .emit_apply(
                eb,
                zed_zir::ApplyTarget::Direct(callee_fid),
                &[xs, flag_b],
                std::slice::from_ref(&res_f),
                sp,
            )
            .expect("call_rest");
        mb.set_region_results(eb, &call_rest).expect("reb");
        let (eh, _) = mb
            .create_region(
                RegionKind::ElseHandler,
                std::slice::from_ref(&ParamSpec::new(err_f)),
            )
            .expect("eh");
        mb.set_region_results(eh, &[xs]).expect("reh");
        let (_, eo) = mb
            .emit_else_handle(
                mr,
                eb,
                &[ElseArm {
                    atom: err_a,
                    handler: eh,
                }],
                None,
                &[],
                std::slice::from_ref(&arr_f),
                sp,
            )
            .expect("else");
        let (_, len1) = mb
            .emit_prim(mr, PrimOp::ArrayLen, &[eo[0]], int_f, sp)
            .expect("len1");
        mb.set_region_results(mr, &[len1]).expect("rmr");
        let m = mb.finish();
        let rc = zed_zir::plan_module_rc(&m).expect("rc");
        let jit = crate::JitModule::compile(&m, &rc, crate::JitConfig::default()).expect("jit");
        let mut ctx = zed_rt::RtContext::new(zed_rt::DEFAULT_STACK_LIMIT);
        let arg_f = zed_rt::OwnedWord::int(0);
        let out_err = jit
            .call_by_name_owned(it.intern("run_rest"), &mut ctx, &[&arg_f])
            .expect("call_false");
        assert_eq!(out_err.as_int(), Some(1));
        for w in [out_err, arg_f] {
            let _ = ctx.heap.release(w);
        }
        let arg_t = zed_rt::OwnedWord::int(1);
        let out_ok = jit
            .call_by_name_owned(it.intern("run_rest"), &mut ctx, &[&arg_t])
            .expect("call_true");
        assert_eq!(out_ok.as_int(), Some(2));
        for w in [out_ok, arg_t] {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}
