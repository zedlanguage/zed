//! Canonical `NodeKind::PortCall { op: PortOp::Sync }` sub-operation op-codes
//! shared across `zed-zir`, `zed-check`, `zed-kernel`, `zed-codegen`, and `zed-driver`
//! (`R5-01a/wire-ports-cabi`, `R5-01a/resilience`).

#![forbid(unsafe_code)]

use zed_ds::Id;

use crate::ir::{ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

/// Read UTF-8 file contents (`fs.read`).
pub const OP_FS_READ: u32 = 1;
/// Write UTF-8 file contents (`fs.write`).
pub const OP_FS_WRITE: u32 = 2;
/// Check file/directory existence inside read sandbox (`fs.exists`).
pub const OP_FS_EXISTS: u32 = 3;
/// List sorted immediate directory entries inside read sandbox (`fs.list`).
pub const OP_FS_LIST: u32 = 4;
/// Read raw binary file contents (`fs.readBytes`).
pub const OP_FS_READ_BYTES: u32 = 5;
/// Write raw binary file contents (`fs.writeBytes`).
pub const OP_FS_WRITE_BYTES: u32 = 6;

/// Atomic `(wall_ns, monotonic_ns)` clock reading.
pub const OP_CLOCK_NOW: u32 = 10;
/// Wall-clock nanoseconds reading.
pub const OP_CLOCK_WALL_NS: u32 = 11;
/// Monotonic nanoseconds reading.
pub const OP_CLOCK_MONOTONIC_NS: u32 = 12;

/// Read one UTF-8 line from `stdin`.
pub const OP_STDIN_READ_LINE: u32 = 20;
/// Read bounded raw bytes from `stdin`.
pub const OP_STDIN_READ_BYTES: u32 = 21;

/// Bind a capability-checked TCP listener.
pub const OP_NET_TCP_LISTEN: u32 = 30;
/// Connect a capability-checked TCP stream.
pub const OP_NET_TCP_CONNECT: u32 = 31;
/// Accept an inbound TCP stream from a listener handle.
pub const OP_NET_TCP_ACCEPT: u32 = 32;
/// Send UTF-8 bytes over a TCP stream handle.
pub const OP_NET_TCP_SEND: u32 = 33;
/// Receive bounded UTF-8 bytes from a TCP stream handle.
pub const OP_NET_TCP_RECV: u32 = 34;
/// Query the local bound `ip:port` string of a TCP/UDP handle.
pub const OP_NET_LOCAL_ADDR: u32 = 35;
/// Bind a capability-checked UDP socket.
pub const OP_NET_UDP_BIND: u32 = 36;
/// Send a UDP datagram to an allowed peer address.
pub const OP_NET_UDP_SEND_TO: u32 = 37;
/// Receive a bounded UDP datagram returning `(peer_addr, payload)`.
pub const OP_NET_UDP_RECV_FROM: u32 = 38;
/// Close a previously opened TCP/UDP handle.
pub const OP_NET_CLOSE: u32 = 39;

/// Run a sandboxed child process directly without shell interpolation.
pub const OP_PROC_RUN: u32 = 40;

/// Write one structured log line via the `log` capability.
pub const OP_LOG_WRITE: u32 = 50;

/// Open a transactional KV store (with optional initial generation).
pub const OP_STORE_NEW: u32 = 60;
/// Begin a linear `StoreTxn` with persistent snapshot `base_gen` isolation.
pub const OP_STORE_BEGIN: u32 = 61;
/// Read a key from an open `StoreTxn`.
pub const OP_STORE_GET: u32 = 62;
/// Stage a put inside an open `StoreTxn`.
pub const OP_STORE_PUT: u32 = 63;
/// Stage a delete inside an open `StoreTxn`.
pub const OP_STORE_DELETE: u32 = 64;
/// Atomically commit and consume a `StoreTxn`.
pub const OP_STORE_COMMIT: u32 = 65;
/// Explicitly roll back and consume a `StoreTxn`.
pub const OP_STORE_ROLLBACK: u32 = 66;
/// Read the store's current generation counter.
pub const OP_STORE_GEN: u32 = 67;

/// Evaluate `@timeout(budget_ns)` against elapsed nanoseconds.
pub const OP_POLICY_TIMEOUT: u32 = 70;
/// Execute deterministic `retry(n, backoff:)` policy.
pub const OP_POLICY_RETRY: u32 = 71;
/// Execute deterministic `hedge(timeout:)` raced policy.
pub const OP_POLICY_HEDGE: u32 = 72;
/// Create a `CircuitBreaker` handle.
pub const OP_POLICY_BREAKER_NEW: u32 = 73;
/// Execute one call gate through a `CircuitBreaker` handle.
pub const OP_POLICY_BREAKER_CALL: u32 = 74;
/// Create a `RateLimiter` token-bucket handle.
pub const OP_POLICY_RATE_NEW: u32 = 75;
/// Acquire one token from a `RateLimiter` handle.
pub const OP_POLICY_RATE_ALLOW: u32 = 76;
/// Create a `BoundedPortQueue` ring handle.
pub const OP_POLICY_BOUND_NEW: u32 = 77;
/// Push one integer item into a `BoundedPortQueue` handle.
pub const OP_POLICY_BOUND_PUSH: u32 = 78;
/// Pop the oldest integer item from a `BoundedPortQueue` handle.
pub const OP_POLICY_BOUND_POP: u32 = 79;
/// Send raw binary `Bytes` over a TCP stream handle.
pub const OP_NET_TCP_SEND_BYTES: u32 = 80;
/// Receive bounded raw binary `Bytes` from a TCP stream handle.
pub const OP_NET_TCP_RECV_BYTES: u32 = 81;

/// Extracts the constant `PortOp::Sync` sub-operation code from `inputs[1]`, if present.
#[must_use]
pub fn port_sync_op_code(module: &ZirModule, inputs: &[ValueId]) -> Option<u32> {
    let &op_vid = inputs.get(1)?;
    let vdef = module.values.get(op_vid)?;
    let ValueOrigin::NodeOutput { node, .. } = vdef.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    let ConstVal::Int(n) = module.consts.get(cid)? else {
        return None;
    };
    let small = n.as_small()?;
    u32::try_from(small).ok()
}

/// Returns `true` iff `op` consumes a linear `StoreTxn` handle (`commit` or `rollback`).
#[must_use]
pub const fn is_store_txn_consumer(op: u32) -> bool {
    matches!(op, OP_STORE_COMMIT | OP_STORE_ROLLBACK)
}

/// Returns `true` iff `op` borrows an open `StoreTxn` handle without consuming it.
#[must_use]
pub const fn is_store_txn_borrower(op: u32) -> bool {
    matches!(op, OP_STORE_GET | OP_STORE_PUT | OP_STORE_DELETE)
}

/// If `nid` is an internal failure-atom-bubbling `Gamma` node whose selector checks
/// atom tags solely on `err_val` and whose error branch `brs[1]` has zero nodes and
/// returns `err_val` in slot `0` (optionally followed by threaded port-state tokens),
/// returns `Some(err_val)` (proving `err_val` is a failure atom, not a live linear
/// resource, whenever `brs[1]` executes). Callers MUST still check slots `1..` of
/// `brs[1]` for `mustConsume` linearity and slot agreement.
#[must_use]
pub fn atom_bubble_guarded_val(
    module: &ZirModule,
    nid: NodeId,
    brs: &[RegionId],
) -> Option<ValueId> {
    if brs.len() != 2 {
        return None;
    }
    let err_reg = module.regions.get(brs[1])?;
    if !err_reg.nodes.is_empty() || err_reg.results.is_empty() {
        return None;
    }
    let err_val = err_reg.results[0];
    let cond = *module.node_inputs(nid)?.first()?;
    is_atom_predicate_on(module, cond, err_val).then_some(err_val)
}

fn is_atom_predicate_on(module: &ZirModule, cond: ValueId, target: ValueId) -> bool {
    let mut budget = 64usize;
    prove_atom_predicate_on(module, cond, target, &mut budget)
}

fn prove_atom_predicate_on(
    module: &ZirModule,
    cond: ValueId,
    target: ValueId,
    budget: &mut usize,
) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    let Some(vdef) = module.values.get(cond) else {
        return false;
    };
    let ValueOrigin::NodeOutput { node, .. } = vdef.origin else {
        return false;
    };
    let Some(ndef) = module.nodes.get(node) else {
        return false;
    };
    let ins = module.node_inputs(node).unwrap_or(&[]);
    match ndef.kind {
        NodeKind::Prim(PrimOp::AtomIs(_) | PrimOp::IsAnyAtom) => ins == [target],
        NodeKind::Prim(PrimOp::And) if ins.len() == 2 => {
            prove_atom_predicate_on(module, ins[0], target, budget)
                || prove_atom_predicate_on(module, ins[1], target, budget)
        }
        NodeKind::Prim(PrimOp::Or) if ins.len() == 2 => {
            prove_atom_predicate_on(module, ins[0], target, budget)
                && prove_atom_predicate_on(module, ins[1], target, budget)
        }
        _ => false,
    }
}

pub(crate) fn module_ids_in_bounds(m: &ZirModule) -> bool {
    let (nr, nn, nv) = (m.regions.len(), m.nodes.len(), m.values.len());
    if m.funcs.as_slice().iter().any(|f| f.body.index() >= nr) {
        return false;
    }
    m.regions.iter_enumerated().all(|(_, reg)| {
        reg.params
            .iter()
            .chain(&reg.results)
            .all(|v| v.index() < nv)
            && reg.nodes.iter().all(|n| n.index() < nn)
    })
}

#[cfg(test)]
#[path = "port_ops_tests.rs"]
mod tests;
