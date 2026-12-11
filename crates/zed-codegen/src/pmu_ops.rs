//! Cranelift C-ABI symbol declarations, JIT registrations, and SSA lowering for
//! the capability-gated hardware PMU and heap-allocation port (`R8-00/pmu-port`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_intern::SymId;
use zed_rt::abi;
use zed_zir::port_ops::port_sync_op_code;
use zed_zir::{PortOp, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, box_to_word, make_sig, unbox_from_word};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_ports::{emit_port_call, emit_port_word_dec, translate_port_word};
use crate::ssa_share::emit_port_promotions;

/// `PortOp::Sync` sub-op code for `pmu_open()` -> `zed_rt_pmu_open`.
pub const OP_PMU_OPEN: u32 = 90;
/// `PortOp::Sync` sub-op code for `pmu_start(h)` -> `zed_rt_pmu_start`.
pub const OP_PMU_START: u32 = 91;
/// `PortOp::Sync` sub-op code for `pmu_stop_read(h)` -> `zed_rt_pmu_stop_read`.
pub const OP_PMU_STOP_READ: u32 = 92;
/// `PortOp::Sync` sub-op code for `pmu_close(h)` -> `zed_rt_pmu_close`.
pub const OP_PMU_CLOSE: u32 = 93;
/// `PortOp::Sync` sub-op code for `heap_alloc_bytes()` -> `zed_rt_heap_alloc_bytes`.
pub const OP_HEAP_ALLOC_BYTES: u32 = 94;
/// `PortOp::Sync` sub-op code for `heap_live_objects()` -> `zed_rt_heap_live_objects`.
pub const OP_HEAP_LIVE_OBJECTS: u32 = 95;

/// Declared Cranelift `FuncId` handles for `zed_rt_pmu_*` and `zed_rt_heap_*` symbols.
#[derive(Clone, Copy, Debug)]
pub struct PmuRtSymbols {
    /// `zed_rt_pmu_open(ctx) -> Word`
    pub pmu_open: ClifFuncId,
    /// `zed_rt_pmu_start(ctx, handle) -> Word`
    pub pmu_start: ClifFuncId,
    /// `zed_rt_pmu_stop_read(ctx, handle) -> Word`
    pub pmu_stop_read: ClifFuncId,
    /// `zed_rt_pmu_close(ctx, handle) -> Word`
    pub pmu_close: ClifFuncId,
    /// `zed_rt_heap_alloc_bytes(ctx) -> Word`
    pub heap_alloc_bytes: ClifFuncId,
    /// `zed_rt_heap_live_objects(ctx) -> Word`
    pub heap_live_objects: ClifFuncId,
}

const I64: Type = types::I64;
const WORD: &[Type] = &[I64, I64];

const PMU_DECL_SPECS: &[(&str, &[Type], &[Type])] = &[
    ("zed_rt_pmu_open", &[I64], WORD),
    ("zed_rt_pmu_start", &[I64, I64, I64], WORD),
    ("zed_rt_pmu_stop_read", &[I64, I64, I64], WORD),
    ("zed_rt_pmu_close", &[I64, I64, I64], WORD),
    ("zed_rt_heap_alloc_bytes", &[I64], WORD),
    ("zed_rt_heap_live_objects", &[I64], WORD),
];

/// Registers all six `zed_rt_pmu_*` / `zed_rt_heap_*` symbols into `builder` for Cranelift JIT.
pub fn register_pmu_rt_symbols(builder: &mut JITBuilder) {
    let entries: &[(&str, *const u8)] = &[
        ("zed_rt_pmu_open", abi::zed_rt_pmu_open as *const u8),
        ("zed_rt_pmu_start", abi::zed_rt_pmu_start as *const u8),
        (
            "zed_rt_pmu_stop_read",
            abi::zed_rt_pmu_stop_read as *const u8,
        ),
        ("zed_rt_pmu_close", abi::zed_rt_pmu_close as *const u8),
        (
            "zed_rt_heap_alloc_bytes",
            abi::zed_rt_heap_alloc_bytes as *const u8,
        ),
        (
            "zed_rt_heap_live_objects",
            abi::zed_rt_heap_live_objects as *const u8,
        ),
    ];
    for &(name, ptr) in entries {
        builder.symbol(name, ptr);
    }
}

/// Declares all six `zed_rt_pmu_*` / `zed_rt_heap_*` C-ABI symbols in `module`.
pub fn declare_pmu_rt_symbols<M: Module>(module: &mut M) -> Result<PmuRtSymbols, CodegenError> {
    let mut ids = Vec::with_capacity(PMU_DECL_SPECS.len());
    for &(name, params, rets) in PMU_DECL_SPECS {
        let sig = make_sig(module, params, rets);
        ids.push(module.declare_function(name, Linkage::Import, &sig)?);
    }
    Ok(PmuRtSymbols {
        pmu_open: ids[0],
        pmu_start: ids[1],
        pmu_stop_read: ids[2],
        pmu_close: ids[3],
        heap_alloc_bytes: ids[4],
        heap_live_objects: ids[5],
    })
}

const fn resolve_pmu_sync_symbol(pmu: &PmuRtSymbols, op: u32) -> Option<(ClifFuncId, usize)> {
    match op {
        OP_PMU_OPEN => Some((pmu.pmu_open, 0)),
        OP_PMU_START => Some((pmu.pmu_start, 1)),
        OP_PMU_STOP_READ => Some((pmu.pmu_stop_read, 1)),
        OP_PMU_CLOSE => Some((pmu.pmu_close, 1)),
        OP_HEAP_ALLOC_BYTES => Some((pmu.heap_alloc_bytes, 0)),
        OP_HEAP_LIVE_OBJECTS => Some((pmu.heap_live_objects, 0)),
        _ => None,
    }
}

/// Lowers `NodeKind::PortCall`, intercepting `R8-00/pmu-port` `PortOp::Sync`
/// sub-op codes (`90..=95`) directly to `zed_rt_pmu_*` / `zed_rt_heap_*` C-ABI
/// calls in both JIT and AOT builds, and forwarding all other ports to
/// [`emit_port_call`].
pub(crate) fn emit_port_call_with_pmu<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    port: SymId,
    op: PortOp,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    if op == PortOp::Sync
        && let Some(sub_op) = port_sync_op_code(fl.mctx.zir, inputs)
        && let Some((sym, expected_args)) = resolve_pmu_sync_symbol(&fl.mctx.rt.pmu, sub_op)
    {
        return emit_pmu_sync_call(fl, sub_op, sym, expected_args, inputs, outputs);
    }
    emit_port_call(fl, port, op, inputs, outputs)
}

fn emit_pmu_sync_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: u32,
    sym: ClifFuncId,
    expected_args: usize,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let arg_ids = inputs.get(2..).unwrap_or(&[]);
    if arg_ids.len() != expected_args {
        return Err(CodegenError::Backend(format!(
            "PMU PortOp::Sync op {op} expected {expected_args} argument(s), got {}",
            arg_ids.len()
        )));
    }
    let mut call_args = Vec::with_capacity(1 + expected_args * 2);
    call_args.push(fl.ctx_val);
    let mut boxed_args = Vec::with_capacity(expected_args);
    for &vid in arg_ids {
        let v = fl.val(vid);
        let (wt, wp) = box_to_word(&mut fl.builder, v);
        call_args.push(wt);
        call_args.push(wp);
        boxed_args.push((vid, wt, wp));
    }
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let call = fl.builder.ins().call(callee, &call_args);
    let (raw0, raw1) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    emit_port_promotions(fl, inputs, raw0);
    for (vid, wt, wp) in boxed_args {
        let dec_sym = fl.mctx.share.rc_dec_sym(fl.mctx.zir, &fl.mctx.rt, vid);
        let dec = fl.mctx.clif.declare_func_in_func(dec_sym, fl.builder.func);
        fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
    }
    let (r0, r1) = translate_port_word(fl, raw0, raw1);
    if outputs.len() <= 1 {
        emit_port_word_dec(fl, inputs, outputs, r0, r1);
        return Ok(vec![SsaVal::Unit]);
    }
    let mut out = vec![SsaVal::Unit];
    for (idx, &ov) in outputs.iter().skip(1).enumerate() {
        if idx > 0 {
            let inc_sym = fl.mctx.share.rc_inc_sym(fl.mctx.zir, &fl.mctx.rt, ov);
            let inc = fl.mctx.clif.declare_func_in_func(inc_sym, fl.builder.func);
            fl.builder.ins().call(inc, &[fl.ctx_val, r0, r1]);
        }
        let repr = fl.mctx.opt.repr(ov);
        out.push(unbox_from_word(&mut fl.builder, repr, r0, r1));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi_map::{AtomTable, declare_rt_symbols};
    use crate::proof_opts::analyze_module_opts;
    use crate::ssa_lower::lower_module;
    use crate::{AotConfig, JitConfig, JitModule, OptLevel, emit_module_object};
    use cranelift_module::default_libcall_names;
    use cranelift_object::{ObjectBuilder, ObjectModule};
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::plan_module_rc;
    use zed_zir::port_ops::OP_CLOCK_NOW;
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, RegionKind, ZirType};

    fn lower_via_raw_object_module(
        m: &zed_zir::ZirModule,
        rc: &zed_zir::ModuleRcPlan,
    ) -> Result<(), CodegenError> {
        let isa = crate::host_isa_pic(OptLevel::Fast).expect("host isa");
        let ob = ObjectBuilder::new(isa, "pmu_obj_unit", default_libcall_names()).expect("builder");
        let mut om = ObjectModule::new(ob);
        let rt = declare_rt_symbols(&mut om).expect("rt symbols");
        let opt = analyze_module_opts(m, rc, true);
        let _ = lower_module(m, rc, &opt, &mut om, rt, AtomTable::default(), 0)?;
        Ok(())
    }

    #[test]
    fn pmu_sync_lowering_covers_all_ops_arity_error_discard_and_multi_out() {
        // 1. Bad arity on OP_PMU_START (expects 1 handle arg, given 0) fails closed in JIT & AOT.
        let mut bad = ModuleBuilder::new();
        let st_f = EdgeFact::typed(ZirType::State(SymId(1)));
        let (r_bad, ps_bad) = bad
            .create_region(RegionKind::Function, &[ParamSpec::new(st_f.clone())])
            .expect("bad region");
        let (_, op_start) = bad
            .emit_const(
                r_bad,
                ConstVal::Int(Int::from(i64::from(OP_PMU_START))),
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )
            .expect("op_start");
        let (_, outs_bad) = bad
            .emit_node(
                r_bad,
                NodeKind::PortCall {
                    port: SymId(1),
                    op: PortOp::Sync,
                },
                &[ps_bad[0], op_start],
                &[st_f.clone(), EdgeFact::unknown()],
                Span::synthetic(),
            )
            .expect("bad port call");
        bad.set_region_results(r_bad, &[outs_bad[1]]).expect("res");
        let _ = bad
            .add_function(SymId(2), r_bad, true, Span::synthetic())
            .expect("bad fn");
        let m_bad = bad.finish();
        let rc_bad = plan_module_rc(&m_bad).expect("bad rc");
        let aot_cfg = AotConfig {
            emit_main: false,
            emit_dwarf: false,
            ..AotConfig::default()
        };
        assert!(JitModule::compile(&m_bad, &rc_bad, JitConfig::default()).is_err());
        assert!(emit_module_object(&m_bad, &rc_bad, None, None, &aot_cfg).is_err());
        assert!(lower_via_raw_object_module(&m_bad, &rc_bad).is_err());

        // 2. All 6 PMU ops + non-PMU fallback: 1-output discard, 2-output standard,
        //    and 3-output multi-out (`inc_rc` path) compile cleanly across JIT, AOT, & ObjectModule.
        let mut b = ModuleBuilder::new();
        let (r, ps) = b
            .create_region(RegionKind::Function, &[ParamSpec::new(st_f.clone())])
            .expect("region");
        let mut st = ps[0];
        let (_, h_const) = b
            .emit_const(
                r,
                ConstVal::Int(Int::from(1i64)),
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )
            .expect("h_const");
        let (_, c_alloc) = b
            .emit_const(
                r,
                ConstVal::Int(Int::from(i64::from(OP_HEAP_ALLOC_BYTES))),
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )
            .expect("c_alloc");
        let (_, o_disc) = b
            .emit_node(
                r,
                NodeKind::PortCall {
                    port: SymId(1),
                    op: PortOp::Sync,
                },
                &[st, c_alloc],
                std::slice::from_ref(&st_f),
                Span::synthetic(),
            )
            .expect("o_disc");
        st = o_disc[0];

        let (_, c_open) = b
            .emit_const(
                r,
                ConstVal::Int(Int::from(i64::from(OP_PMU_OPEN))),
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )
            .expect("c_open");
        let (_, o_open) = b
            .emit_node(
                r,
                NodeKind::PortCall {
                    port: SymId(1),
                    op: PortOp::Sync,
                },
                &[st, c_open],
                &[st_f.clone(), EdgeFact::unknown(), EdgeFact::unknown()],
                Span::synthetic(),
            )
            .expect("o_open");
        st = o_open[0];

        for (code, has_arg) in [
            (OP_PMU_START, true),
            (OP_PMU_STOP_READ, true),
            (OP_PMU_CLOSE, true),
            (OP_HEAP_LIVE_OBJECTS, false),
            (OP_CLOCK_NOW, false),
        ] {
            let (_, c_op) = b
                .emit_const(
                    r,
                    ConstVal::Int(Int::from(i64::from(code))),
                    EdgeFact::typed(ZirType::Int),
                    Span::synthetic(),
                )
                .expect("c_op");
            let ins: Vec<ValueId> = if has_arg {
                vec![st, c_op, h_const]
            } else {
                vec![st, c_op]
            };
            let (_, outs) = b
                .emit_node(
                    r,
                    NodeKind::PortCall {
                        port: SymId(1),
                        op: PortOp::Sync,
                    },
                    &ins,
                    &[st_f.clone(), EdgeFact::unknown()],
                    Span::synthetic(),
                )
                .expect("outs");
            st = outs[0];
        }
        let (_, c_ret) = b
            .emit_const(
                r,
                ConstVal::Int(Int::from(0i64)),
                EdgeFact::typed(ZirType::Int),
                Span::synthetic(),
            )
            .expect("c_ret");
        b.set_region_results(r, &[c_ret]).expect("set res");
        let _ = b
            .add_function(SymId(2), r, true, Span::synthetic())
            .expect("add fn");
        let m = b.finish();
        let rc = plan_module_rc(&m).expect("rc");
        let _jit = JitModule::compile(&m, &rc, JitConfig::default()).expect("jit");
        let _aot = emit_module_object(&m, &rc, None, None, &aot_cfg).expect("aot");
        lower_via_raw_object_module(&m, &rc).expect("raw obj");

        // 3. Bad-arity prim inside a Lambda exercises `define_lambda_function?` error propagation.
        let mut bl = ModuleBuilder::new();
        let (r_main, _) = bl
            .create_region(RegionKind::Function, &[])
            .expect("main reg");
        let (r_lam, lam_ps) = bl
            .create_region(
                RegionKind::Lambda,
                &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
            )
            .expect("lam reg");
        let (add_nid, bad_add) = bl
            .emit_node(
                r_lam,
                NodeKind::Prim(zed_zir::PrimOp::Add),
                &[lam_ps[0], lam_ps[0]],
                &[EdgeFact::typed(ZirType::Int)],
                Span::synthetic(),
            )
            .expect("bad_add");
        bl.set_region_results(r_lam, &[bad_add[0]])
            .expect("lam res");
        let (_, clo_outs) = bl
            .emit_node(
                r_main,
                NodeKind::Lambda {
                    body: r_lam,
                    param_count: 1,
                    result_count: 1,
                },
                &[],
                &[EdgeFact::unknown()],
                Span::synthetic(),
            )
            .expect("lam node");
        bl.set_region_results(r_main, &[clo_outs[0]])
            .expect("main res");
        let _ = bl
            .add_function(SymId(3), r_main, true, Span::synthetic())
            .expect("add lam fn");
        let mut m_lam = bl.finish();
        let rc_lam = plan_module_rc(&m_lam).expect("rc lam");
        m_lam.nodes.get_mut(add_nid).expect("add node").inputs = zed_zir::IdSpan::new(0, 0);
        assert!(JitModule::compile(&m_lam, &rc_lam, JitConfig::default()).is_err());
    }
}
