//! Net, transactional `Store`/`StoreTxn`, and resilience policy dispatch for
//! [`super::KernelRtPortBridge`] (`R5-01a/net-proc`, `R5-01a/resilience`).

#![forbid(unsafe_code)]

use zed_kernel::Value;
use zed_rt::port_policy::QueuePushOutcome;
use zed_rt::rt_state_ext::RtPolicyTable;
use zed_zir::port_ops::{
    OP_NET_CLOSE, OP_NET_LOCAL_ADDR, OP_NET_TCP_ACCEPT, OP_NET_TCP_CONNECT, OP_NET_TCP_LISTEN,
    OP_NET_TCP_RECV, OP_NET_TCP_RECV_BYTES, OP_NET_TCP_SEND, OP_NET_TCP_SEND_BYTES,
    OP_NET_UDP_BIND, OP_NET_UDP_RECV_FROM, OP_NET_UDP_SEND_TO, OP_POLICY_BOUND_NEW,
    OP_POLICY_BOUND_POP, OP_POLICY_BOUND_PUSH, OP_POLICY_BREAKER_CALL, OP_POLICY_BREAKER_NEW,
    OP_POLICY_HEDGE, OP_POLICY_RATE_ALLOW, OP_POLICY_RATE_NEW, OP_POLICY_RETRY, OP_POLICY_TIMEOUT,
    OP_STORE_BEGIN, OP_STORE_COMMIT, OP_STORE_DELETE, OP_STORE_GEN, OP_STORE_GET, OP_STORE_NEW,
    OP_STORE_PUT, OP_STORE_ROLLBACK,
};

use super::KernelRtPortBridge;

impl KernelRtPortBridge {
    pub(super) fn dispatch_net_sync(&mut self, op: u32, args: &[Value]) -> Option<Value> {
        self.dispatch_tcp_sync(op, args)
            .or_else(|| self.dispatch_udp_close_sync(op, args))
    }

    fn dispatch_tcp_sync(&mut self, op: u32, args: &[Value]) -> Option<Value> {
        let val = match op {
            OP_NET_TCP_LISTEN => self.eval_res(|s| {
                s.admit(|c| !c.net_listen.is_empty())?;
                let a = s.arg_str(args, 0)?;
                let id = s.host.net_tcp_listen(a).map_err(|e| s.map_port_err(&e))?;
                Ok(s.u64_val(id))
            }),
            OP_NET_TCP_CONNECT => self.eval_res(|s| {
                s.admit(|c| !c.net_connect.is_empty())?;
                let a = s.arg_str(args, 0)?;
                let id = s.host.net_tcp_connect(a).map_err(|e| s.map_port_err(&e))?;
                Ok(s.u64_val(id))
            }),
            OP_NET_TCP_ACCEPT => self.eval_res(|s| {
                s.admit(|c| !c.net_listen.is_empty())?;
                let id = s.arg_u64(args, 0)?;
                let h = s.host.net_tcp_accept(id).map_err(|e| s.map_port_err(&e))?;
                Ok(s.u64_val(h))
            }),
            OP_NET_TCP_SEND => self.eval_res(|s| {
                s.admit(|c| !c.net_connect.is_empty() || !c.net_listen.is_empty())?;
                let (id, data) = (s.arg_u64(args, 0)?, s.arg_str(args, 1)?);
                let n = s
                    .host
                    .net_tcp_send(id, data.as_bytes())
                    .map_err(|e| s.map_port_err(&e))?;
                Ok(s.u64_val(n as u64))
            }),
            OP_NET_TCP_RECV => self.eval_res(|s| {
                s.admit(|c| !c.net_connect.is_empty() || !c.net_listen.is_empty())?;
                let (id, lim) = (s.arg_u64(args, 0)?, s.arg_max_bytes(args, 1)?);
                let b = s
                    .host
                    .net_tcp_recv(id, lim)
                    .map_err(|e| s.map_port_err(&e))?;
                Ok(s.bytes_to_str_val(b))
            }),
            OP_NET_TCP_SEND_BYTES => self.eval_res(|s| {
                s.admit(|c| !c.net_connect.is_empty() || !c.net_listen.is_empty())?;
                let (id, data) = (s.arg_u64(args, 0)?, s.arg_bytes(args, 1)?);
                let n = s
                    .host
                    .net_tcp_send(id, data)
                    .map_err(|e| s.map_port_err(&e))?;
                Ok(s.u64_val(n as u64))
            }),
            OP_NET_TCP_RECV_BYTES => self.eval_res(|s| {
                s.admit(|c| !c.net_connect.is_empty() || !c.net_listen.is_empty())?;
                let (id, lim) = (s.arg_u64(args, 0)?, s.arg_max_bytes(args, 1)?);
                let b = s
                    .host
                    .net_tcp_recv(id, lim)
                    .map_err(|e| s.map_port_err(&e))?;
                Ok(Value::Bytes(b))
            }),
            OP_NET_LOCAL_ADDR => self.eval_res(|s| {
                s.admit(|c| !c.net_connect.is_empty() || !c.net_listen.is_empty())?;
                let id = s.arg_u64(args, 0)?;
                let addr = s.host.net_local_addr(id).map_err(|e| s.map_port_err(&e))?;
                Ok(Value::Str(addr))
            }),
            _ => return None,
        };
        Some(val)
    }

    fn dispatch_udp_close_sync(&mut self, op: u32, args: &[Value]) -> Option<Value> {
        let val = match op {
            OP_NET_UDP_BIND => self.eval_res(|s| {
                s.admit(|c| !c.net_listen.is_empty())?;
                let a = s.arg_str(args, 0)?;
                let id = s.host.net_udp_bind(a).map_err(|e| s.map_port_err(&e))?;
                Ok(s.u64_val(id))
            }),
            OP_NET_UDP_SEND_TO => self.eval_res(|s| {
                s.admit(|c| !c.net_connect.is_empty())?;
                let (id, a, data) = (
                    s.arg_u64(args, 0)?,
                    s.arg_str(args, 1)?,
                    s.arg_str(args, 2)?,
                );
                let n = s
                    .host
                    .net_udp_send_to(id, a, data.as_bytes())
                    .map_err(|e| s.map_port_err(&e))?;
                Ok(s.u64_val(n as u64))
            }),
            OP_NET_UDP_RECV_FROM => self.eval_res(|s| {
                s.admit(|c| !c.net_listen.is_empty())?;
                let (id, lim) = (s.arg_u64(args, 0)?, s.arg_max_bytes(args, 1)?);
                let (peer, bytes) = s
                    .host
                    .net_udp_recv_from(id, lim)
                    .map_err(|e| s.map_port_err(&e))?;
                let body = s.bytes_to_str_val(bytes);
                if matches!(body, Value::Atom { .. }) {
                    return Ok(body);
                }
                Ok(Value::Tuple(vec![Value::Str(peer), body]))
            }),
            OP_NET_CLOSE => self.eval_res(|s| {
                s.check_limits()?;
                let id = s.arg_u64(args, 0)?;
                s.host.net_close(id).map_err(|e| s.map_port_err(&e))?;
                Ok(s.atom(s.atoms.ok))
            }),
            _ => return None,
        };
        Some(val)
    }

    pub(super) fn dispatch_store_sync(&mut self, op: u32, args: &[Value]) -> Option<Value> {
        let map_se = |s: &Self, e: zed_rt::store::StoreError| {
            s.translate_builtin(e.to_atom_word().as_atom().unwrap_or(0))
        };
        let val = match op {
            OP_STORE_NEW => self.eval_res(|s| {
                s.check_limits()?;
                let raw = s.arg_i64(args, 0)?;
                let start_gen = if raw == -1 {
                    u64::MAX
                } else {
                    u64::try_from(raw).map_err(|_| s.atom(s.atoms.invalid_limit))?
                };
                let id = s.stores.open_store(start_gen).map_err(|e| map_se(s, e))?;
                Ok(s.u64_val(id))
            }),
            OP_STORE_BEGIN => self.eval_res(|s| {
                s.check_limits()?;
                let sid = s.arg_u64(args, 0)?;
                let tid = s.stores.begin(sid).map_err(|e| map_se(s, e))?;
                Ok(s.u64_val(tid))
            }),
            OP_STORE_GET => self.eval_res(|s| {
                s.check_limits()?;
                let (sid, tid, k) = (
                    s.arg_u64(args, 0)?,
                    s.arg_u64(args, 1)?,
                    s.arg_str(args, 2)?,
                );
                let v = s.stores.get(sid, tid, k).map_err(|e| map_se(s, e))?;
                Ok(Value::Str(v))
            }),
            OP_STORE_PUT => self.eval_res(|s| {
                s.check_limits()?;
                let (sid, tid, k, v) = (
                    s.arg_u64(args, 0)?,
                    s.arg_u64(args, 1)?,
                    s.arg_str(args, 2)?,
                    s.arg_str(args, 3)?,
                );
                s.stores.put(sid, tid, k, v).map_err(|e| map_se(s, e))?;
                Ok(s.atom(s.atoms.ok))
            }),
            OP_STORE_DELETE => self.eval_res(|s| {
                s.check_limits()?;
                let (sid, tid, k) = (
                    s.arg_u64(args, 0)?,
                    s.arg_u64(args, 1)?,
                    s.arg_str(args, 2)?,
                );
                s.stores.delete(sid, tid, k).map_err(|e| map_se(s, e))?;
                Ok(s.atom(s.atoms.ok))
            }),
            OP_STORE_COMMIT => self.eval_res(|s| {
                s.check_limits()?;
                let (sid, tid) = (s.arg_u64(args, 0)?, s.arg_u64(args, 1)?);
                let g = s.stores.commit(sid, tid).map_err(|e| map_se(s, e))?;
                Ok(s.u64_val(g))
            }),
            OP_STORE_ROLLBACK => self.eval_res(|s| {
                s.check_limits()?;
                let (sid, tid) = (s.arg_u64(args, 0)?, s.arg_u64(args, 1)?);
                s.stores.rollback(sid, tid).map_err(|e| map_se(s, e))?;
                Ok(s.atom(s.atoms.ok))
            }),
            OP_STORE_GEN => self.eval_res(|s| {
                s.check_limits()?;
                let sid = s.arg_u64(args, 0)?;
                let g = s.stores.generation(sid).map_err(|e| map_se(s, e))?;
                Ok(s.u64_val(g))
            }),
            _ => return None,
        };
        Some(val)
    }

    pub(super) fn dispatch_policy_sync(&mut self, op: u32, args: &[Value]) -> Option<Value> {
        self.dispatch_policy_stateless(op, args)
            .or_else(|| self.dispatch_policy_stateful(op, args))
    }

    fn dispatch_policy_stateless(&mut self, op: u32, args: &[Value]) -> Option<Value> {
        let val = match op {
            OP_POLICY_TIMEOUT => self.eval_res(|s| {
                s.check_limits()?;
                let (b, e) = (s.arg_i64(args, 0)?, s.arg_i64(args, 1)?);
                RtPolicyTable::check_timeout(b, e).map_err(|err| s.map_policy_err(&err))?;
                Ok(s.atom(s.atoms.ok))
            }),
            OP_POLICY_RETRY => self.eval_res(|s| {
                s.check_limits()?;
                let (mr, bd, fc, idem) = (
                    s.arg_i64(args, 0)?,
                    s.arg_i64(args, 1)?,
                    s.arg_i64(args, 2)?,
                    s.arg_bool(args, 3)?,
                );
                let (att, back) =
                    RtPolicyTable::run_retry(mr, bd, fc, idem).map_err(|e| s.map_policy_err(&e))?;
                Ok(Value::Tuple(vec![
                    Value::Int(i64::from(att).into()),
                    s.u64_val(back),
                ]))
            }),
            OP_POLICY_HEDGE => self.eval_res(|s| {
                s.check_limits()?;
                let (ha, p, sec, idem) = (
                    s.arg_i64(args, 0)?,
                    s.arg_i64(args, 1)?,
                    s.arg_i64(args, 2)?,
                    s.arg_bool(args, 3)?,
                );
                let (w, el) =
                    RtPolicyTable::run_hedge(ha, p, sec, idem).map_err(|e| s.map_policy_err(&e))?;
                Ok(Value::Tuple(vec![Value::Int(w.into()), s.u64_val(el)]))
            }),
            _ => return None,
        };
        Some(val)
    }

    fn dispatch_policy_stateful(&mut self, op: u32, args: &[Value]) -> Option<Value> {
        let val = match op {
            OP_POLICY_BREAKER_NEW => self.eval_res(|s| {
                s.check_limits()?;
                let (t, cd) = (s.arg_i64(args, 0)?, s.arg_i64(args, 1)?);
                let id = s
                    .policies
                    .new_breaker(t, cd)
                    .map_err(|e| s.map_policy_err(&e))?;
                Ok(s.u64_val(id))
            }),
            OP_POLICY_BREAKER_CALL => self.eval_res(|s| {
                s.check_limits()?;
                let (id, ok, now) = (
                    s.arg_u64(args, 0)?,
                    s.arg_bool(args, 1)?,
                    s.arg_i64(args, 2)?,
                );
                let pass = s
                    .policies
                    .breaker_call(id, ok, now)
                    .map_err(|e| s.map_policy_err(&e))?;
                Ok(s.atom(if pass { s.atoms.ok } else { s.atoms.io_error }))
            }),
            OP_POLICY_RATE_NEW => self.eval_res(|s| {
                s.check_limits()?;
                let (b, p, st) = (
                    s.arg_i64(args, 0)?,
                    s.arg_i64(args, 1)?,
                    s.arg_i64(args, 2)?,
                );
                let id = s
                    .policies
                    .new_rate(b, p, st)
                    .map_err(|e| s.map_policy_err(&e))?;
                Ok(s.u64_val(id))
            }),
            OP_POLICY_RATE_ALLOW => self.eval_res(|s| {
                s.check_limits()?;
                let (id, now) = (s.arg_u64(args, 0)?, s.arg_i64(args, 1)?);
                s.policies
                    .rate_allow(id, now)
                    .map_err(|e| s.map_policy_err(&e))?;
                Ok(s.atom(s.atoms.ok))
            }),
            OP_POLICY_BOUND_NEW => self.eval_res(|s| {
                s.check_limits()?;
                let (cap, mode) = (s.arg_i64(args, 0)?, s.arg_i64(args, 1)?);
                let id = s
                    .policies
                    .new_bound(cap, mode)
                    .map_err(|e| s.map_policy_err(&e))?;
                Ok(s.u64_val(id))
            }),
            OP_POLICY_BOUND_PUSH => self.eval_res(|s| {
                s.check_limits()?;
                let (id, item) = (s.arg_u64(args, 0)?, s.arg_i64(args, 1)?);
                let out = s
                    .policies
                    .bound_push(id, item)
                    .map_err(|e| s.map_policy_err(&e))?;
                let atom = match out {
                    QueuePushOutcome::Enqueued | QueuePushOutcome::DroppedOldest(_) => s.atoms.ok,
                    QueuePushOutcome::Full(_)
                    | QueuePushOutcome::DroppedNewest(_)
                    | QueuePushOutcome::Blocked(_) => s.atoms.full,
                };
                Ok(s.atom(atom))
            }),
            OP_POLICY_BOUND_POP => self.eval_res(|s| {
                s.check_limits()?;
                let id = s.arg_u64(args, 0)?;
                let popped = s.policies.bound_pop(id).map_err(|e| s.map_policy_err(&e))?;
                Ok(popped.map_or_else(|| s.atom(s.atoms.empty), |v| Value::Int(v.into())))
            }),
            _ => return None,
        };
        Some(val)
    }
}

#[cfg(test)]
#[path = "kernel_port_bridge_ext_tests.rs"]
mod tests;
