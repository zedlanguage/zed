//! Runtime C-ABI symbol declarations and Cranelift JIT registrations for all
//! Phase-1 and Phase-2 capability port, transactional store, and resilience
//! policy entrypoints (`R5-01a/wire-ports-cabi`, `R5-01a/net-proc`, `R5-01a/resilience`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{Type, types};
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::abi;

use crate::CodegenError;
use crate::abi_map::make_sig;

/// Declared Cranelift `FuncId` handles for all `zed_rt_port_*` C-ABI symbols.
#[derive(Clone, Copy, Debug)]
pub struct PortRtSymbols {
    /// `zed_rt_port_stdout_write(ctx, w) -> Word`
    pub stdout_write: ClifFuncId,
    /// `zed_rt_port_stderr_write(ctx, w) -> Word`
    pub stderr_write: ClifFuncId,
    /// `zed_rt_port_stdin_read_line(ctx) -> Word`
    pub stdin_read_line: ClifFuncId,
    /// `zed_rt_port_stdin_read_bytes(ctx, max_bytes) -> Word`
    pub stdin_read_bytes: ClifFuncId,
    /// `zed_rt_port_clock_monotonic_ns(ctx) -> Word`
    pub clock_monotonic_ns: ClifFuncId,
    /// `zed_rt_port_clock_wall_ns(ctx) -> Word`
    pub clock_wall_ns: ClifFuncId,
    /// `zed_rt_port_clock_now(ctx) -> Word`
    pub clock_now: ClifFuncId,
    /// `zed_rt_port_file_read(ctx, path) -> Word`
    pub file_read: ClifFuncId,
    /// `zed_rt_port_file_write(ctx, path, data) -> Word`
    pub file_write: ClifFuncId,
    /// `zed_rt_port_file_read_bytes(ctx, path) -> Word`
    pub file_read_bytes: ClifFuncId,
    /// `zed_rt_port_file_write_bytes(ctx, path, data) -> Word`
    pub file_write_bytes: ClifFuncId,
    /// `zed_rt_port_file_exists(ctx, path) -> Word`
    pub file_exists: ClifFuncId,
    /// `zed_rt_port_file_list(ctx, path) -> Word`
    pub file_list: ClifFuncId,
    /// `zed_rt_port_log_write(ctx, msg) -> Word`
    pub log_write: ClifFuncId,
    /// `zed_rt_port_proc_run(ctx, exe, args) -> Word`
    pub proc_run: ClifFuncId,
    /// `zed_rt_port_net_tcp_listen(ctx, addr) -> Word`
    pub net_tcp_listen: ClifFuncId,
    /// `zed_rt_port_net_tcp_connect(ctx, addr) -> Word`
    pub net_tcp_connect: ClifFuncId,
    /// `zed_rt_port_net_tcp_accept(ctx, listener) -> Word`
    pub net_tcp_accept: ClifFuncId,
    /// `zed_rt_port_net_tcp_send(ctx, handle, data) -> Word`
    pub net_tcp_send: ClifFuncId,
    /// `zed_rt_port_net_tcp_recv(ctx, handle, max_bytes) -> Word`
    pub net_tcp_recv: ClifFuncId,
    /// `zed_rt_port_net_tcp_send_bytes(ctx, handle, data) -> Word`
    pub net_tcp_send_bytes: ClifFuncId,
    /// `zed_rt_port_net_tcp_recv_bytes(ctx, handle, max_bytes) -> Word`
    pub net_tcp_recv_bytes: ClifFuncId,
    /// `zed_rt_port_net_local_addr(ctx, handle) -> Word`
    pub net_local_addr: ClifFuncId,
    /// `zed_rt_port_net_udp_bind(ctx, addr) -> Word`
    pub net_udp_bind: ClifFuncId,
    /// `zed_rt_port_net_udp_send_to(ctx, handle, addr, data) -> Word`
    pub net_udp_send_to: ClifFuncId,
    /// `zed_rt_port_net_udp_recv_from(ctx, handle, max_bytes) -> Word`
    pub net_udp_recv_from: ClifFuncId,
    /// `zed_rt_port_net_close(ctx, handle) -> Word`
    pub net_close: ClifFuncId,
    /// `zed_rt_port_store_new(ctx, init_gen) -> Word`
    pub store_new: ClifFuncId,
    /// `zed_rt_port_store_begin(ctx, store_id) -> Word`
    pub store_begin: ClifFuncId,
    /// `zed_rt_port_store_get(ctx, store_id, txn_id, key) -> Word`
    pub store_get: ClifFuncId,
    /// `zed_rt_port_store_put(ctx, store_id, txn_id, key, val) -> Word`
    pub store_put: ClifFuncId,
    /// `zed_rt_port_store_delete(ctx, store_id, txn_id, key) -> Word`
    pub store_delete: ClifFuncId,
    /// `zed_rt_port_store_commit(ctx, store_id, txn_id) -> Word`
    pub store_commit: ClifFuncId,
    /// `zed_rt_port_store_rollback(ctx, store_id, txn_id) -> Word`
    pub store_rollback: ClifFuncId,
    /// `zed_rt_port_store_gen(ctx, store_id) -> Word`
    pub store_gen: ClifFuncId,
    /// `zed_rt_port_policy_timeout(ctx, budget_ns, elapsed_ns) -> Word`
    pub policy_timeout: ClifFuncId,
    /// `zed_rt_port_policy_retry(ctx, max_retries, base_delay, fail_count, idem) -> Word`
    pub policy_retry: ClifFuncId,
    /// `zed_rt_port_policy_hedge(ctx, hedge_after, primary, secondary, idem) -> Word`
    pub policy_hedge: ClifFuncId,
    /// `zed_rt_port_policy_breaker_new(ctx, threshold, cooldown_ns) -> Word`
    pub policy_breaker_new: ClifFuncId,
    /// `zed_rt_port_policy_breaker_call(ctx, handle, ok, now_ns) -> Word`
    pub policy_breaker_call: ClifFuncId,
    /// `zed_rt_port_policy_rate_new(ctx, burst, period_ns, start_ns) -> Word`
    pub policy_rate_new: ClifFuncId,
    /// `zed_rt_port_policy_rate_allow(ctx, handle, now_ns) -> Word`
    pub policy_rate_allow: ClifFuncId,
    /// `zed_rt_port_policy_bound_new(ctx, capacity, mode) -> Word`
    pub policy_bound_new: ClifFuncId,
    /// `zed_rt_port_policy_bound_push(ctx, handle, item) -> Word`
    pub policy_bound_push: ClifFuncId,
    /// `zed_rt_port_policy_bound_pop(ctx, handle) -> Word`
    pub policy_bound_pop: ClifFuncId,
}

const I64: Type = types::I64;
const WORD: &[Type] = &[I64, I64];
const W0: &[Type] = &[I64];
const W1: &[Type] = &[I64, I64, I64];
const W2: &[Type] = &[I64, I64, I64, I64, I64];
const W3: &[Type] = &[I64, I64, I64, I64, I64, I64, I64];
const W4: &[Type] = &[I64, I64, I64, I64, I64, I64, I64, I64, I64];

const PORT_DECL_SPECS: &[(&str, &[Type])] = &[
    ("zed_rt_port_stdout_write", W1),
    ("zed_rt_port_stderr_write", W1),
    ("zed_rt_port_stdin_read_line", W0),
    ("zed_rt_port_stdin_read_bytes", W1),
    ("zed_rt_port_clock_monotonic_ns", W0),
    ("zed_rt_port_clock_wall_ns", W0),
    ("zed_rt_port_clock_now", W0),
    ("zed_rt_port_file_read", W1),
    ("zed_rt_port_file_write", W2),
    ("zed_rt_port_file_read_bytes", W1),
    ("zed_rt_port_file_write_bytes", W2),
    ("zed_rt_port_file_exists", W1),
    ("zed_rt_port_file_list", W1),
    ("zed_rt_port_log_write", W1),
    ("zed_rt_port_proc_run", W2),
    ("zed_rt_port_net_tcp_listen", W1),
    ("zed_rt_port_net_tcp_connect", W1),
    ("zed_rt_port_net_tcp_accept", W1),
    ("zed_rt_port_net_tcp_send", W2),
    ("zed_rt_port_net_tcp_recv", W2),
    ("zed_rt_port_net_local_addr", W1),
    ("zed_rt_port_net_udp_bind", W1),
    ("zed_rt_port_net_udp_send_to", W3),
    ("zed_rt_port_net_udp_recv_from", W2),
    ("zed_rt_port_net_close", W1),
    ("zed_rt_port_store_new", W1),
    ("zed_rt_port_store_begin", W1),
    ("zed_rt_port_store_get", W3),
    ("zed_rt_port_store_put", W4),
    ("zed_rt_port_store_delete", W3),
    ("zed_rt_port_store_commit", W2),
    ("zed_rt_port_store_rollback", W2),
    ("zed_rt_port_store_gen", W1),
    ("zed_rt_port_policy_timeout", W2),
    ("zed_rt_port_policy_retry", W4),
    ("zed_rt_port_policy_hedge", W4),
    ("zed_rt_port_policy_breaker_new", W2),
    ("zed_rt_port_policy_breaker_call", W3),
    ("zed_rt_port_policy_rate_new", W3),
    ("zed_rt_port_policy_rate_allow", W2),
    ("zed_rt_port_policy_bound_new", W2),
    ("zed_rt_port_policy_bound_push", W2),
    ("zed_rt_port_policy_bound_pop", W1),
    ("zed_rt_port_net_tcp_send_bytes", W2),
    ("zed_rt_port_net_tcp_recv_bytes", W2),
];

/// Registers every `zed_rt_port_*` C-ABI symbol in `builder` for Cranelift JIT execution.
pub(crate) fn register_port_rt_symbols(builder: &mut JITBuilder) {
    macro_rules! reg {
        ($($sym:ident),* $(,)?) => {
            $( builder.symbol(stringify!($sym), abi::$sym as *const u8); )*
        };
    }
    reg!(
        zed_rt_port_stdout_write,
        zed_rt_port_stderr_write,
        zed_rt_port_stdin_read_line,
        zed_rt_port_stdin_read_bytes,
        zed_rt_port_clock_monotonic_ns,
        zed_rt_port_clock_wall_ns,
        zed_rt_port_clock_now,
        zed_rt_port_file_read,
        zed_rt_port_file_write,
        zed_rt_port_file_read_bytes,
        zed_rt_port_file_write_bytes,
        zed_rt_port_file_exists,
        zed_rt_port_file_list,
        zed_rt_port_log_write,
        zed_rt_port_proc_run,
        zed_rt_port_net_tcp_listen,
        zed_rt_port_net_tcp_connect,
        zed_rt_port_net_tcp_accept,
        zed_rt_port_net_tcp_send,
        zed_rt_port_net_tcp_recv,
        zed_rt_port_net_tcp_send_bytes,
        zed_rt_port_net_tcp_recv_bytes,
        zed_rt_port_net_local_addr,
        zed_rt_port_net_udp_bind,
        zed_rt_port_net_udp_send_to,
        zed_rt_port_net_udp_recv_from,
        zed_rt_port_net_close,
        zed_rt_port_store_new,
        zed_rt_port_store_begin,
        zed_rt_port_store_get,
        zed_rt_port_store_put,
        zed_rt_port_store_delete,
        zed_rt_port_store_commit,
        zed_rt_port_store_rollback,
        zed_rt_port_store_gen,
        zed_rt_port_policy_timeout,
        zed_rt_port_policy_retry,
        zed_rt_port_policy_hedge,
        zed_rt_port_policy_breaker_new,
        zed_rt_port_policy_breaker_call,
        zed_rt_port_policy_rate_new,
        zed_rt_port_policy_rate_allow,
        zed_rt_port_policy_bound_new,
        zed_rt_port_policy_bound_push,
        zed_rt_port_policy_bound_pop,
    );
}

/// Declares every `zed_rt_port_*` C-ABI symbol in `module`.
pub(crate) fn declare_port_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<PortRtSymbols, CodegenError> {
    let mut ids = Vec::with_capacity(PORT_DECL_SPECS.len());
    for &(name, params) in PORT_DECL_SPECS {
        let sig = make_sig(module, params, WORD);
        ids.push(module.declare_function(name, Linkage::Import, &sig)?);
    }
    Ok(PortRtSymbols {
        stdout_write: ids[0],
        stderr_write: ids[1],
        stdin_read_line: ids[2],
        stdin_read_bytes: ids[3],
        clock_monotonic_ns: ids[4],
        clock_wall_ns: ids[5],
        clock_now: ids[6],
        file_read: ids[7],
        file_write: ids[8],
        file_read_bytes: ids[9],
        file_write_bytes: ids[10],
        file_exists: ids[11],
        file_list: ids[12],
        log_write: ids[13],
        proc_run: ids[14],
        net_tcp_listen: ids[15],
        net_tcp_connect: ids[16],
        net_tcp_accept: ids[17],
        net_tcp_send: ids[18],
        net_tcp_recv: ids[19],
        net_local_addr: ids[20],
        net_udp_bind: ids[21],
        net_udp_send_to: ids[22],
        net_udp_recv_from: ids[23],
        net_close: ids[24],
        store_new: ids[25],
        store_begin: ids[26],
        store_get: ids[27],
        store_put: ids[28],
        store_delete: ids[29],
        store_commit: ids[30],
        store_rollback: ids[31],
        store_gen: ids[32],
        policy_timeout: ids[33],
        policy_retry: ids[34],
        policy_hedge: ids[35],
        policy_breaker_new: ids[36],
        policy_breaker_call: ids[37],
        policy_rate_new: ids[38],
        policy_rate_allow: ids[39],
        policy_bound_new: ids[40],
        policy_bound_push: ids[41],
        policy_bound_pop: ids[42],
        net_tcp_send_bytes: ids[43],
        net_tcp_recv_bytes: ids[44],
    })
}
