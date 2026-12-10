//! RVSDG `NodeKind::PortCall` lowering with target-port validation and
//! `zed-rt` builtin-atom translation into the module's [`crate::AtomTable`].

#[path = "ssa_ports_ext.rs"]
mod ext;

use cranelift_codegen::ir::{InstBuilder, Value};
use cranelift_module::Module;
use zed_intern::SymId;
use zed_zir::port_ops::port_sync_op_code;
use zed_zir::{PortOp, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, unbox_from_word};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_share::emit_port_promotions;

pub(crate) fn translate_port_word<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    wt: Value,
    wp: Value,
) -> (Value, Value) {
    let atoms_ptr = fl.atoms_ptr_val();
    let tr = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.translate_port_word, fl.builder.func);
    let call = fl.builder.ins().call(tr, &[atoms_ptr, wt, wp]);
    let res = fl.builder.inst_results(call);
    (res[0], res[1])
}

/// Lowers `NodeKind::PortCall` to `zed-rt`'s `zed_rt_port_*` C-ABI symbols,
/// validating target ports and translating runtime builtin atoms to [`crate::AtomTable`].
pub fn emit_port_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    port: SymId,
    op: PortOp,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    let at = fl.mctx.atoms;
    match op {
        PortOp::Read => {
            let sym = if at.clock_port != u32::MAX && port.0 == at.clock_port {
                fl.mctx.rt.port_clock_now
            } else if at.stdin_port == u32::MAX
                || port.0 == at.stdin_port
                || port.0 == at.stdio_port
            {
                fl.mctx.rt.port_stdin
            } else {
                return Err(CodegenError::Backend(format!(
                    "unsupported PortOp::Read target port {port:?}"
                )));
            };
            let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
            let call = fl.builder.ins().call(callee, &[fl.ctx_val]);
            let (raw0, raw1) = {
                let r = fl.builder.inst_results(call);
                (r[0], r[1])
            };
            let (r0, r1) = translate_port_word(fl, raw0, raw1);
            let v_repr = outputs
                .first()
                .map_or(ValRepr::BoxedWord, |&v| fl.mctx.opt.repr(v));
            let val = unbox_from_word(&mut fl.builder, v_repr, r0, r1);
            Ok(vec![val, SsaVal::Unit])
        }
        PortOp::Push => {
            let sym = if port.0 == at.stderr_port {
                fl.mctx.rt.port_stderr
            } else if at.log_port != u32::MAX && port.0 == at.log_port {
                fl.mctx.rt.ports.log_write
            } else if at.stdout_port == u32::MAX
                || port.0 == at.stdout_port
                || port.0 == at.stdio_port
            {
                fl.mctx.rt.port_stdout
            } else {
                return Err(CodegenError::Backend(format!(
                    "unsupported PortOp::Push target port {port:?}"
                )));
            };
            let pv = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
            let (wt, wp) = box_to_word(&mut fl.builder, pv);
            let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
            let call = fl.builder.ins().call(callee, &[fl.ctx_val, wt, wp]);
            let (r0, r1) = {
                let r = fl.builder.inst_results(call);
                (r[0], r[1])
            };
            emit_port_promotions(fl, inputs, r0);
            let dec_in = inputs.get(1).map_or(fl.mctx.rt.dec_rc_atomic, |&v| {
                fl.mctx.share.rc_dec_sym(fl.mctx.zir, &fl.mctx.rt, v)
            });
            let dec_in_ref = fl.mctx.clif.declare_func_in_func(dec_in, fl.builder.func);
            fl.builder.ins().call(dec_in_ref, &[fl.ctx_val, wt, wp]);
            emit_port_word_dec(fl, inputs, outputs, r0, r1);
            Ok(vec![SsaVal::Unit])
        }
        PortOp::Sync => {
            if let Some(op) = port_sync_op_code(fl.mctx.zir, inputs) {
                return ext::emit_port_sync_op(fl, op, inputs, outputs);
            }
            if at.clock_port != u32::MAX
                && port.0 != at.clock_port
                && port.0 != at.stdio_port
                && port.0 != at.stderr_port
                && port.0 != at.stdout_port
            {
                return Err(CodegenError::Backend(format!(
                    "unsupported PortOp::Sync target port {port:?}"
                )));
            }
            Ok(emit_port_sync(fl, inputs, outputs))
        }
    }
}

fn emit_port_sync<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Vec<SsaVal> {
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.port_clock, fl.builder.func);
    let call = fl.builder.ins().call(callee, &[fl.ctx_val]);
    let (raw0, raw1) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    emit_port_promotions(fl, inputs, raw0);
    for &inp in inputs.iter().skip(1) {
        let v = fl.val(inp);
        let (wt, wp) = box_to_word(&mut fl.builder, v);
        let sym = fl.mctx.share.rc_dec_sym(fl.mctx.zir, &fl.mctx.rt, inp);
        let dec = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
        fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
    }
    let (r0, r1) = translate_port_word(fl, raw0, raw1);
    if outputs.len() <= 1 {
        emit_port_word_dec(fl, inputs, outputs, r0, r1);
        return vec![SsaVal::Unit];
    }
    let mut out = vec![SsaVal::Unit];
    for (idx, &ov) in outputs.iter().skip(1).enumerate() {
        if idx > 0 {
            let sym = fl.mctx.share.rc_inc_sym(fl.mctx.zir, &fl.mctx.rt, ov);
            let inc = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
            fl.builder.ins().call(inc, &[fl.ctx_val, r0, r1]);
        }
        let repr = fl.mctx.opt.repr(ov);
        out.push(unbox_from_word(&mut fl.builder, repr, r0, r1));
    }
    out
}

pub(crate) fn emit_port_word_dec<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    outputs: &[ValueId],
    wt: Value,
    wp: Value,
) {
    let atomic = inputs
        .iter()
        .chain(outputs.iter())
        .any(|&v| fl.mctx.share.is_atomic(fl.mctx.zir, v));
    let dec_sym = fl.mctx.share.rc_dec_for_flag(&fl.mctx.rt, atomic);
    let dec = fl.mctx.clif.declare_func_in_func(dec_sym, fl.builder.func);
    fl.builder.ins().call(dec, &[fl.ctx_val, wt, wp]);
}
