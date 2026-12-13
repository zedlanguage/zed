//! Unit tests for `kernel_port_bridge_ext` covering TCP/UDP/net_close,
//! transactional Store/StoreTxn, and stateless/stateful resilience policies
//! across happy paths, capability denials, limit exhaustion, bad args, and
//! host/store/policy error closures.

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_kernel::{BuiltinAtoms, PortHost, Value};
use zed_rt::{MainLimits, MockPortHost, PortCaps};
use zed_zir::port_ops::{
    OP_NET_CLOSE, OP_NET_LOCAL_ADDR, OP_NET_TCP_ACCEPT, OP_NET_TCP_CONNECT, OP_NET_TCP_LISTEN,
    OP_NET_TCP_RECV, OP_NET_TCP_RECV_BYTES, OP_NET_TCP_SEND, OP_NET_TCP_SEND_BYTES,
    OP_NET_UDP_BIND, OP_NET_UDP_RECV_FROM, OP_NET_UDP_SEND_TO, OP_POLICY_BOUND_NEW,
    OP_POLICY_BOUND_POP, OP_POLICY_BOUND_PUSH, OP_POLICY_BREAKER_CALL, OP_POLICY_BREAKER_NEW,
    OP_POLICY_HEDGE, OP_POLICY_RATE_ALLOW, OP_POLICY_RATE_NEW, OP_POLICY_RETRY, OP_POLICY_TIMEOUT,
    OP_STORE_BEGIN, OP_STORE_COMMIT, OP_STORE_DELETE, OP_STORE_GEN, OP_STORE_GET, OP_STORE_NEW,
    OP_STORE_PUT, OP_STORE_ROLLBACK,
};

use super::super::KernelRtPortBridge;
use super::super::tests::{FailingPortHost, mk_atoms};

fn int_v(n: i64) -> Value {
    Value::Int(n.into())
}

fn str_v(s: &str) -> Value {
    Value::Str(s.to_owned())
}

fn sync_ok(br: &mut KernelRtPortBridge, op: u32, args: &[Value], ba: BuiltinAtoms) -> Value {
    br.sync(SymId(0), op, args, &[], ba).expect("sync")
}

fn assert_atom(br: &mut KernelRtPortBridge, op: u32, args: &[Value], ba: BuiltinAtoms) {
    assert!(matches!(sync_ok(br, op, args, ba), Value::Atom { .. }));
}

#[test]
fn net_tcp_udp_close_happy_error_denied_and_bad_args() {
    let mut interner = Interner::new();
    let (at, ba) = mk_atoms(&mut interner);
    let caps = FailingPortHost::permissive();

    // 1. Happy path via MockPortHost: TCP listen/connect/accept/send/recv/local_addr/close + UDP.
    let mock = MockPortHost::new(caps.clone());
    let mut br =
        KernelRtPortBridge::with_host(Box::new(mock), MainLimits::unbounded(), at, &mut interner);

    let lis = sync_ok(&mut br, OP_NET_TCP_LISTEN, &[str_v("127.0.0.1:0")], ba);
    let addr = sync_ok(&mut br, OP_NET_LOCAL_ADDR, std::slice::from_ref(&lis), ba);
    let cli = sync_ok(&mut br, OP_NET_TCP_CONNECT, &[addr], ba);
    let srv = sync_ok(&mut br, OP_NET_TCP_ACCEPT, std::slice::from_ref(&lis), ba);
    assert_eq!(
        sync_ok(&mut br, OP_NET_TCP_SEND, &[cli.clone(), str_v("ping")], ba),
        int_v(4)
    );
    assert_eq!(
        sync_ok(&mut br, OP_NET_TCP_RECV, &[srv.clone(), int_v(16)], ba),
        str_v("ping")
    );
    let raw_gzip = vec![0x1F_u8, 0x8B, 0x08, 0x00, 0xFF];
    assert_eq!(
        sync_ok(
            &mut br,
            OP_NET_TCP_SEND_BYTES,
            &[cli.clone(), Value::Bytes(raw_gzip.clone())],
            ba
        ),
        int_v(5)
    );
    assert_eq!(
        sync_ok(
            &mut br,
            OP_NET_TCP_RECV_BYTES,
            &[srv.clone(), int_v(16)],
            ba
        ),
        Value::Bytes(raw_gzip)
    );
    for h in [cli, srv, lis] {
        assert_eq!(sync_ok(&mut br, OP_NET_CLOSE, &[h], ba), br.atom(at.ok));
    }

    let u1 = sync_ok(&mut br, OP_NET_UDP_BIND, &[str_v("127.0.0.1:0")], ba);
    let u2 = sync_ok(&mut br, OP_NET_UDP_BIND, &[str_v("127.0.0.1:0")], ba);
    let u2_addr = sync_ok(&mut br, OP_NET_LOCAL_ADDR, std::slice::from_ref(&u2), ba);
    assert_eq!(
        sync_ok(
            &mut br,
            OP_NET_UDP_SEND_TO,
            &[u1.clone(), u2_addr, str_v("hi")],
            ba
        ),
        int_v(2)
    );
    assert!(matches!(
        sync_ok(&mut br, OP_NET_UDP_RECV_FROM, &[u2.clone(), int_v(16)], ba),
        Value::Tuple(_)
    ));
    for h in [u1, u2] {
        assert_eq!(sync_ok(&mut br, OP_NET_CLOSE, &[h], ba), br.atom(at.ok));
    }

    // 2. Host error closures + invalid UTF-8 UDP payload via FailingPortHost.
    let mut err_br = KernelRtPortBridge::with_host(
        Box::new(FailingPortHost {
            caps: caps.clone(),
            overflow_clock: false,
            bad_udp_utf8: false,
        }),
        MainLimits::unbounded(),
        at,
        &mut interner,
    );
    let net_cases: [(u32, Vec<Value>); 12] = [
        (OP_NET_TCP_LISTEN, vec![str_v("127.0.0.1:0")]),
        (OP_NET_TCP_CONNECT, vec![str_v("127.0.0.1:1")]),
        (OP_NET_TCP_ACCEPT, vec![int_v(1)]),
        (OP_NET_TCP_SEND, vec![int_v(1), str_v("x")]),
        (OP_NET_TCP_RECV, vec![int_v(1), int_v(8)]),
        (
            OP_NET_TCP_SEND_BYTES,
            vec![int_v(1), Value::Bytes(vec![0x1F, 0x8B])],
        ),
        (OP_NET_TCP_RECV_BYTES, vec![int_v(1), int_v(8)]),
        (OP_NET_LOCAL_ADDR, vec![int_v(1)]),
        (OP_NET_UDP_BIND, vec![str_v("127.0.0.1:0")]),
        (
            OP_NET_UDP_SEND_TO,
            vec![int_v(1), str_v("127.0.0.1:1"), str_v("x")],
        ),
        (OP_NET_UDP_RECV_FROM, vec![int_v(1), int_v(8)]),
        (OP_NET_CLOSE, vec![int_v(1)]),
    ];
    for (op, valid_args) in &net_cases {
        assert_atom(&mut err_br, *op, valid_args, ba);
        assert_atom(&mut err_br, *op, &[], ba);
        assert_atom(&mut err_br, *op, &[int_v(1)], ba);
        assert_atom(&mut err_br, *op, &[int_v(1), str_v("a")], ba);
    }

    // UDP recv invalid UTF-8 returns invalid_utf8 atom directly.
    let mut utf_br = KernelRtPortBridge::with_host(
        Box::new(FailingPortHost {
            caps: caps.clone(),
            overflow_clock: false,
            bad_udp_utf8: true,
        }),
        MainLimits::unbounded(),
        at,
        &mut interner,
    );
    assert_eq!(
        sync_ok(&mut utf_br, OP_NET_UDP_RECV_FROM, &[int_v(1), int_v(8)], ba),
        utf_br.atom(at.invalid_utf8)
    );

    // Denied caps + exhausted step limit on OP_NET_CLOSE.
    let mut denied = KernelRtPortBridge::new(
        PortCaps::deny_all(),
        MainLimits::unbounded(),
        at,
        &mut interner,
    );
    for (op, _) in &net_cases[..9] {
        assert_eq!(
            sync_ok(&mut denied, *op, &[], ba),
            denied.atom(at.permission_denied)
        );
    }
    let mut lim = KernelRtPortBridge::new(
        caps,
        MainLimits::unbounded().with_steps(0),
        at,
        &mut interner,
    );
    assert_atom(&mut lim, OP_NET_CLOSE, &[int_v(0)], ba);
}

#[test]
fn store_and_policy_sync_cover_all_happy_error_limit_and_arg_paths() {
    let mut interner = Interner::new();
    let (at, ba) = mk_atoms(&mut interner);
    let mut br = KernelRtPortBridge::new(
        PortCaps::deny_all(),
        MainLimits::unbounded(),
        at,
        &mut interner,
    );

    // --- Store ops happy + error paths ---
    let sid = sync_ok(&mut br, OP_STORE_NEW, &[int_v(0)], ba);
    let _ = sync_ok(&mut br, OP_STORE_NEW, &[int_v(-1)], ba);
    assert_eq!(
        sync_ok(&mut br, OP_STORE_NEW, &[int_v(-2)], ba),
        br.atom(at.invalid_limit)
    );

    let tid = sync_ok(&mut br, OP_STORE_BEGIN, std::slice::from_ref(&sid), ba);
    assert_eq!(
        sync_ok(
            &mut br,
            OP_STORE_PUT,
            &[sid.clone(), tid.clone(), str_v("k"), str_v("v")],
            ba
        ),
        br.atom(at.ok)
    );
    assert_eq!(
        sync_ok(
            &mut br,
            OP_STORE_GET,
            &[sid.clone(), tid.clone(), str_v("k")],
            ba
        ),
        str_v("v")
    );
    assert_eq!(
        sync_ok(
            &mut br,
            OP_STORE_DELETE,
            &[sid.clone(), tid.clone(), str_v("k")],
            ba
        ),
        br.atom(at.ok)
    );
    assert_eq!(
        sync_ok(&mut br, OP_STORE_COMMIT, &[sid.clone(), tid], ba),
        int_v(1)
    );
    assert_eq!(
        sync_ok(&mut br, OP_STORE_GEN, std::slice::from_ref(&sid), ba),
        int_v(1)
    );
    let tid2 = sync_ok(&mut br, OP_STORE_BEGIN, std::slice::from_ref(&sid), ba);
    assert_eq!(
        sync_ok(&mut br, OP_STORE_ROLLBACK, &[sid, tid2], ba),
        br.atom(at.ok)
    );

    let store_errs: [(u32, Vec<Value>); 7] = [
        (OP_STORE_BEGIN, vec![int_v(999)]),
        (OP_STORE_GET, vec![int_v(999), int_v(999), str_v("k")]),
        (
            OP_STORE_PUT,
            vec![int_v(999), int_v(999), str_v("k"), str_v("v")],
        ),
        (OP_STORE_DELETE, vec![int_v(999), int_v(999), str_v("k")]),
        (OP_STORE_COMMIT, vec![int_v(999), int_v(999)]),
        (OP_STORE_ROLLBACK, vec![int_v(999), int_v(999)]),
        (OP_STORE_GEN, vec![int_v(999)]),
    ];
    for (op, args) in &store_errs {
        assert_atom(&mut br, *op, args, ba);
        assert_atom(&mut br, *op, &[], ba);
        assert_atom(&mut br, *op, &[int_v(0)], ba);
        assert_atom(&mut br, *op, &[int_v(0), int_v(0)], ba);
        assert_atom(&mut br, *op, &[int_v(0), int_v(0), str_v("k")], ba);
    }
    assert_atom(&mut br, OP_STORE_NEW, &[], ba);

    // --- Policy ops happy + error paths ---
    assert_eq!(
        sync_ok(&mut br, OP_POLICY_TIMEOUT, &[int_v(100), int_v(50)], ba),
        br.atom(at.ok)
    );
    assert_eq!(
        sync_ok(&mut br, OP_POLICY_TIMEOUT, &[int_v(10), int_v(50)], ba),
        br.atom(at.timeout)
    );
    assert!(matches!(
        sync_ok(
            &mut br,
            OP_POLICY_RETRY,
            &[int_v(2), int_v(5), int_v(1), Value::Bool(true)],
            ba
        ),
        Value::Tuple(_)
    ));
    assert_atom(
        &mut br,
        OP_POLICY_RETRY,
        &[int_v(2), int_v(5), int_v(1), Value::Bool(false)],
        ba,
    );
    assert!(matches!(
        sync_ok(
            &mut br,
            OP_POLICY_HEDGE,
            &[int_v(5), int_v(20), int_v(1), Value::Bool(true)],
            ba
        ),
        Value::Tuple(_)
    ));
    assert_atom(
        &mut br,
        OP_POLICY_HEDGE,
        &[int_v(5), int_v(20), int_v(1), Value::Bool(false)],
        ba,
    );

    let bid = sync_ok(&mut br, OP_POLICY_BREAKER_NEW, &[int_v(1), int_v(100)], ba);
    assert_eq!(
        sync_ok(
            &mut br,
            OP_POLICY_BREAKER_CALL,
            &[bid.clone(), Value::Bool(true), int_v(1)],
            ba
        ),
        br.atom(at.ok)
    );
    assert_eq!(
        sync_ok(
            &mut br,
            OP_POLICY_BREAKER_CALL,
            &[bid.clone(), Value::Bool(false), int_v(2)],
            ba
        ),
        br.atom(at.io_error)
    );
    assert_eq!(
        sync_ok(
            &mut br,
            OP_POLICY_BREAKER_CALL,
            &[bid, Value::Bool(true), int_v(3)],
            ba
        ),
        br.atom(at.breaker_open)
    );
    assert_atom(&mut br, OP_POLICY_BREAKER_NEW, &[int_v(0), int_v(1)], ba);

    let rid = sync_ok(
        &mut br,
        OP_POLICY_RATE_NEW,
        &[int_v(1), int_v(100), int_v(0)],
        ba,
    );
    assert_eq!(
        sync_ok(&mut br, OP_POLICY_RATE_ALLOW, &[rid.clone(), int_v(0)], ba),
        br.atom(at.ok)
    );
    assert_eq!(
        sync_ok(&mut br, OP_POLICY_RATE_ALLOW, &[rid, int_v(0)], ba),
        br.atom(at.rate_limited)
    );
    assert_atom(
        &mut br,
        OP_POLICY_RATE_NEW,
        &[int_v(0), int_v(1), int_v(0)],
        ba,
    );

    let qid = sync_ok(&mut br, OP_POLICY_BOUND_NEW, &[int_v(1), int_v(0)], ba);
    assert_eq!(
        sync_ok(&mut br, OP_POLICY_BOUND_PUSH, &[qid.clone(), int_v(77)], ba),
        br.atom(at.ok)
    );
    assert_eq!(
        sync_ok(&mut br, OP_POLICY_BOUND_PUSH, &[qid.clone(), int_v(88)], ba),
        br.atom(at.full)
    );
    assert_eq!(
        sync_ok(&mut br, OP_POLICY_BOUND_POP, std::slice::from_ref(&qid), ba),
        int_v(77)
    );
    assert_eq!(
        sync_ok(&mut br, OP_POLICY_BOUND_POP, &[qid], ba),
        br.atom(at.empty)
    );
    assert_atom(&mut br, OP_POLICY_BOUND_NEW, &[int_v(0), int_v(0)], ba);
    assert_atom(&mut br, OP_POLICY_BOUND_PUSH, &[int_v(999), int_v(1)], ba);
    assert_atom(&mut br, OP_POLICY_BOUND_POP, &[int_v(999)], ba);

    // Exhausted limits + bad arg types across all store and policy opcodes.
    let mut lim = KernelRtPortBridge::new(
        PortCaps::deny_all(),
        MainLimits::unbounded().with_steps(0),
        at,
        &mut interner,
    );
    let all_ops = [
        OP_STORE_NEW,
        OP_STORE_BEGIN,
        OP_STORE_GET,
        OP_STORE_PUT,
        OP_STORE_DELETE,
        OP_STORE_COMMIT,
        OP_STORE_ROLLBACK,
        OP_STORE_GEN,
        OP_POLICY_TIMEOUT,
        OP_POLICY_RETRY,
        OP_POLICY_HEDGE,
        OP_POLICY_BREAKER_NEW,
        OP_POLICY_BREAKER_CALL,
        OP_POLICY_RATE_NEW,
        OP_POLICY_RATE_ALLOW,
        OP_POLICY_BOUND_NEW,
        OP_POLICY_BOUND_PUSH,
        OP_POLICY_BOUND_POP,
    ];
    for op in all_ops {
        assert_atom(&mut lim, op, &[], ba);
        assert_atom(&mut br, op, &[], ba);
        assert_atom(&mut br, op, &[Value::Unit], ba);
    }
    for op in [
        OP_STORE_GET,
        OP_STORE_PUT,
        OP_STORE_DELETE,
        OP_STORE_COMMIT,
        OP_STORE_ROLLBACK,
        OP_POLICY_TIMEOUT,
        OP_POLICY_RETRY,
        OP_POLICY_HEDGE,
        OP_POLICY_BREAKER_NEW,
        OP_POLICY_BREAKER_CALL,
        OP_POLICY_RATE_NEW,
        OP_POLICY_RATE_ALLOW,
        OP_POLICY_BOUND_NEW,
        OP_POLICY_BOUND_PUSH,
    ] {
        assert_atom(&mut br, op, &[int_v(999), Value::Unit], ba);
    }
    for op in [
        OP_STORE_GET,
        OP_STORE_PUT,
        OP_STORE_DELETE,
        OP_POLICY_RETRY,
        OP_POLICY_HEDGE,
        OP_POLICY_BREAKER_CALL,
        OP_POLICY_RATE_NEW,
    ] {
        assert_atom(&mut br, op, &[int_v(999), int_v(999), Value::Unit], ba);
    }
}
