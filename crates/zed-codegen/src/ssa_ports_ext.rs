//! Phase-2 `PortOp::Sync` op-code dispatch for capability ports, `Store`/`StoreTxn`,
//! and port resilience policies (`R5-01a/wire-ports-cabi`, `R5-01a/net-proc`, `R5-01a/resilience`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::InstBuilder;
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_zir::ValueId;
use zed_zir::port_ops::{
    OP_CLOCK_MONOTONIC_NS, OP_CLOCK_NOW, OP_CLOCK_WALL_NS, OP_FS_EXISTS, OP_FS_LIST, OP_FS_READ,
    OP_FS_READ_BYTES, OP_FS_WRITE, OP_FS_WRITE_BYTES, OP_LOG_WRITE, OP_NET_CLOSE,
    OP_NET_LOCAL_ADDR, OP_NET_TCP_ACCEPT, OP_NET_TCP_CONNECT, OP_NET_TCP_LISTEN, OP_NET_TCP_RECV,
    OP_NET_TCP_RECV_BYTES, OP_NET_TCP_SEND, OP_NET_TCP_SEND_BYTES, OP_NET_UDP_BIND,
    OP_NET_UDP_RECV_FROM, OP_NET_UDP_SEND_TO, OP_POLICY_BOUND_NEW, OP_POLICY_BOUND_POP,
    OP_POLICY_BOUND_PUSH, OP_POLICY_BREAKER_CALL, OP_POLICY_BREAKER_NEW, OP_POLICY_HEDGE,
    OP_POLICY_RATE_ALLOW, OP_POLICY_RATE_NEW, OP_POLICY_RETRY, OP_POLICY_TIMEOUT, OP_PROC_RUN,
    OP_STDIN_READ_BYTES, OP_STDIN_READ_LINE, OP_STORE_BEGIN, OP_STORE_COMMIT, OP_STORE_DELETE,
    OP_STORE_GEN, OP_STORE_GET, OP_STORE_NEW, OP_STORE_PUT, OP_STORE_ROLLBACK,
};

use crate::CodegenError;
use crate::abi_map::{SsaVal, box_to_word, unbox_from_word};
use crate::rt_symbols::port_rt_symbols::PortRtSymbols;
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_ports::{emit_port_word_dec, translate_port_word};
use crate::ssa_share::emit_port_promotions;

fn resolve_sync_symbol(ports: &PortRtSymbols, op: u32) -> Option<(ClifFuncId, usize)> {
    let pair = match op {
        OP_FS_READ => (ports.file_read, 1),
        OP_FS_WRITE => (ports.file_write, 2),
        OP_FS_READ_BYTES => (ports.file_read_bytes, 1),
        OP_FS_WRITE_BYTES => (ports.file_write_bytes, 2),
        OP_FS_EXISTS => (ports.file_exists, 1),
        OP_FS_LIST => (ports.file_list, 1),
        OP_CLOCK_NOW => (ports.clock_now, 0),
        OP_CLOCK_WALL_NS => (ports.clock_wall_ns, 0),
        OP_CLOCK_MONOTONIC_NS => (ports.clock_monotonic_ns, 0),
        OP_STDIN_READ_LINE => (ports.stdin_read_line, 0),
        OP_STDIN_READ_BYTES => (ports.stdin_read_bytes, 1),
        OP_NET_TCP_LISTEN => (ports.net_tcp_listen, 1),
        OP_NET_TCP_CONNECT => (ports.net_tcp_connect, 1),
        OP_NET_TCP_ACCEPT => (ports.net_tcp_accept, 1),
        OP_NET_TCP_SEND => (ports.net_tcp_send, 2),
        OP_NET_TCP_RECV => (ports.net_tcp_recv, 2),
        OP_NET_TCP_SEND_BYTES => (ports.net_tcp_send_bytes, 2),
        OP_NET_TCP_RECV_BYTES => (ports.net_tcp_recv_bytes, 2),
        OP_NET_LOCAL_ADDR => (ports.net_local_addr, 1),
        OP_NET_UDP_BIND => (ports.net_udp_bind, 1),
        OP_NET_UDP_SEND_TO => (ports.net_udp_send_to, 3),
        OP_NET_UDP_RECV_FROM => (ports.net_udp_recv_from, 2),
        OP_NET_CLOSE => (ports.net_close, 1),
        OP_PROC_RUN => (ports.proc_run, 2),
        OP_LOG_WRITE => (ports.log_write, 1),
        OP_STORE_NEW => (ports.store_new, 1),
        OP_STORE_BEGIN => (ports.store_begin, 1),
        OP_STORE_GET => (ports.store_get, 3),
        OP_STORE_PUT => (ports.store_put, 4),
        OP_STORE_DELETE => (ports.store_delete, 3),
        OP_STORE_COMMIT => (ports.store_commit, 2),
        OP_STORE_ROLLBACK => (ports.store_rollback, 2),
        OP_STORE_GEN => (ports.store_gen, 1),
        OP_POLICY_TIMEOUT => (ports.policy_timeout, 2),
        OP_POLICY_RETRY => (ports.policy_retry, 4),
        OP_POLICY_HEDGE => (ports.policy_hedge, 4),
        OP_POLICY_BREAKER_NEW => (ports.policy_breaker_new, 2),
        OP_POLICY_BREAKER_CALL => (ports.policy_breaker_call, 3),
        OP_POLICY_RATE_NEW => (ports.policy_rate_new, 3),
        OP_POLICY_RATE_ALLOW => (ports.policy_rate_allow, 2),
        OP_POLICY_BOUND_NEW => (ports.policy_bound_new, 2),
        OP_POLICY_BOUND_PUSH => (ports.policy_bound_push, 2),
        OP_POLICY_BOUND_POP => (ports.policy_bound_pop, 1),
        _ => return None,
    };
    Some(pair)
}

/// Emits a Cranelift call to the C-ABI symbol matching Phase-2 `PortOp::Sync` `op`,
/// applying deferred `PortChannelEscape` promotion, owned argument release, and
/// builtin-atom translation into the module's [`crate::AtomTable`].
pub(crate) fn emit_port_sync_op<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: u32,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> Result<Vec<SsaVal>, CodegenError> {
    if op == 0 {
        return Ok(vec![SsaVal::Unit; outputs.len().max(1)]);
    }
    let (sym, expected_args) = resolve_sync_symbol(&fl.mctx.rt.ports, op).ok_or_else(|| {
        CodegenError::Backend(format!("unsupported PortOp::Sync sub-op code {op}"))
    })?;
    let arg_ids = inputs.get(2..).unwrap_or(&[]);
    if arg_ids.len() != expected_args {
        return Err(CodegenError::Backend(format!(
            "PortOp::Sync op {op} expected {expected_args} argument(s), got {}",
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
#[path = "ssa_ports_ext_tests.rs"]
mod tests;
