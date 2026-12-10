//! Coverage integration tests for `abi_rpc_transport.rs` and the wire codec
//! functions of `abi_rpc_split.rs` (`rt_encode_rpc_frame`, `rt_decode_rpc_frame`,
//! `rt_rpc_frame_checksum`, `RtRpcPipeClient`, `RtRpcTcpClient`, `RtRpcLoopbackServer`).

#![forbid(unsafe_code)]

use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

use zed_rt::abi_rpc_split::{
    RT_RPC_CHECKSUM_BYTES, RT_RPC_HEADER_BYTES, RT_RPC_KIND_ERROR, RT_RPC_KIND_REQUEST,
    RT_RPC_KIND_RESPONSE, RT_RPC_MAGIC, RT_RPC_MAX_PAYLOAD_BYTES, RT_RPC_VERSION, RtRpcClient,
    RtRpcError, RtRpcFrame, RtRpcLoopbackServer, RtRpcPipeClient, RtRpcTcpClient,
    rt_decode_rpc_frame, rt_encode_rpc_frame, rt_rpc_frame_checksum,
};
use zed_rt::{Word, builtin_atom};

const DIGEST_A: [u8; 32] = [0xA5; 32];

#[test]
fn rpc_error_atoms_and_wire_codec_edges() {
    let cases = [
        (RtRpcError::SchemaMismatch, builtin_atom::CONTRACT_MISMATCH),
        (
            RtRpcError::ReplayDetected { last: 2, actual: 2 },
            builtin_atom::CONTRACT_MISMATCH,
        ),
        (
            RtRpcError::UntrustedPayload {
                detail: "tainted".to_owned(),
            },
            builtin_atom::CONTRACT_MISMATCH,
        ),
        (
            RtRpcError::RouteMismatch {
                expected: "a".to_owned(),
                actual: "b".to_owned(),
            },
            builtin_atom::NOT_FOUND,
        ),
        (
            RtRpcError::CapabilityDenied {
                detail: "net".to_owned(),
            },
            builtin_atom::PERMISSION_DENIED,
        ),
        (
            RtRpcError::Transport {
                detail: "eof".to_owned(),
            },
            builtin_atom::IO_ERROR,
        ),
        (
            RtRpcError::MalformedFrame {
                detail: "bad".to_owned(),
            },
            builtin_atom::INVALID_LIMIT,
        ),
    ];
    for (i, (err, atom)) in cases.iter().enumerate() {
        assert_eq!(err.to_atom_word(), Word::atom(*atom));
        assert!(!err.to_string().is_empty());
        assert!(!format!("{err:?}").is_empty());
        assert_eq!(err.clone(), *err);
        assert_ne!(err, &cases[(i + 1) % cases.len()].0);
    }

    for kind in [RT_RPC_KIND_REQUEST, RT_RPC_KIND_RESPONSE, RT_RPC_KIND_ERROR] {
        let wire = rt_encode_rpc_frame(kind, 7, &DIGEST_A, "math/add", b"42").expect("encode");
        assert_eq!(
            wire.len(),
            RT_RPC_HEADER_BYTES + 8 + 2 + RT_RPC_CHECKSUM_BYTES
        );
        let decoded = rt_decode_rpc_frame(&wire, RT_RPC_MAX_PAYLOAD_BYTES).expect("decode");
        assert_eq!(decoded.clone(), decoded);
        assert!(!format!("{decoded:?}").is_empty());
        assert_eq!(
            decoded,
            RtRpcFrame {
                kind,
                nonce: 7,
                schema_digest: DIGEST_A,
                route_id: "math/add".to_owned(),
                payload: b"42".to_vec(),
            }
        );
    }

    assert!(rt_encode_rpc_frame(0, 1, &DIGEST_A, "r", b"x").is_err());
    assert!(rt_encode_rpc_frame(RT_RPC_KIND_REQUEST, 1, &DIGEST_A, "", b"x").is_err());
    let long_route = "r".repeat(usize::from(u16::MAX) + 1);
    assert!(rt_encode_rpc_frame(RT_RPC_KIND_REQUEST, 1, &DIGEST_A, &long_route, b"x").is_err());
    let huge = vec![0u8; RT_RPC_MAX_PAYLOAD_BYTES + 1];
    assert!(rt_encode_rpc_frame(RT_RPC_KIND_REQUEST, 1, &DIGEST_A, "r", &huge).is_err());

    assert!(rt_decode_rpc_frame(&[], 1024).is_err());
    let mut base = rt_encode_rpc_frame(RT_RPC_KIND_REQUEST, 1, &DIGEST_A, "ok", b"payload")
        .expect("base frame");
    let mut bad_magic = base.clone();
    bad_magic[0] = b'X';
    assert!(rt_decode_rpc_frame(&bad_magic, 1024).is_err());
    let mut bad_ver = base.clone();
    bad_ver[4] = RT_RPC_VERSION + 1;
    assert!(rt_decode_rpc_frame(&bad_ver, 1024).is_err());
    let mut bad_kind = base.clone();
    bad_kind[5] = 9;
    assert!(rt_decode_rpc_frame(&bad_kind, 1024).is_err());
    let mut zero_route = base.clone();
    zero_route[6] = 0;
    zero_route[7] = 0;
    assert!(rt_decode_rpc_frame(&zero_route, 1024).is_err());
    assert!(rt_decode_rpc_frame(&base, 2).is_err());
    let mut trailing = base.clone();
    trailing.push(0);
    assert!(rt_decode_rpc_frame(&trailing, 1024).is_err());
    let last = base.len() - 1;
    base[last] ^= 0x01;
    assert!(rt_decode_rpc_frame(&base, 1024).is_err());

    // Valid BLAKE3 checksum over non-UTF-8 route bytes triggers UTF-8 decode error.
    let mut raw = Vec::new();
    raw.extend_from_slice(&RT_RPC_MAGIC);
    raw.push(RT_RPC_VERSION);
    raw.push(RT_RPC_KIND_REQUEST);
    raw.extend_from_slice(&2u16.to_be_bytes());
    raw.extend_from_slice(&1u32.to_be_bytes());
    raw.extend_from_slice(&1u64.to_be_bytes());
    raw.extend_from_slice(&DIGEST_A);
    raw.extend_from_slice(&[0xFF, 0xFE]);
    raw.push(b'z');
    let csum = rt_rpc_frame_checksum(&raw);
    raw.extend_from_slice(&csum);
    assert!(matches!(
        rt_decode_rpc_frame(&raw, 1024),
        Err(RtRpcError::MalformedFrame { .. })
    ));
}

#[test]
fn rpc_pipe_tcp_and_loopback_server_transport_edges() {
    let mut pipe = RtRpcPipeClient::new(|req| Ok(req.to_vec()));
    assert!(format!("{pipe:?}").contains("RtRpcPipeClient"));
    assert_eq!(pipe.next_nonce(), 1);
    assert_eq!(pipe.next_nonce(), 2);
    assert!(pipe.accept_response_nonce(0).is_err());
    assert!(pipe.accept_response_nonce(1).is_ok());
    assert!(pipe.accept_response_nonce(1).is_err());
    assert!(pipe.accept_response_nonce(3).is_ok());
    assert_eq!(pipe.exchange_frame(b"ping").expect("pipe"), b"ping");

    let spawn_with = |fail_init: bool| {
        RtRpcLoopbackServer::spawn_with_state(
            move || {
                if fail_init {
                    Err(RtRpcError::CapabilityDenied {
                        detail: "no init".to_owned(),
                    })
                } else {
                    Ok(())
                }
            },
            |(), req| Ok(req.to_vec()),
            |()| {},
        )
    };
    let init_err = spawn_with(true);
    assert!(matches!(init_err, Err(RtRpcError::CapabilityDenied { .. })));
    let init_ok = spawn_with(false).expect("init ok");
    init_ok.shutdown();

    let calls = Arc::new(AtomicUsize::new(0));
    let calls_bg = Arc::clone(&calls);
    let server = RtRpcLoopbackServer::spawn(move |req| {
        if calls_bg.fetch_add(1, Ordering::Relaxed) == 2 {
            return Err(RtRpcError::Transport {
                detail: "forced handler error".to_owned(),
            });
        }
        Ok(req.to_vec())
    })
    .expect("spawn server");
    let mut tcp = RtRpcTcpClient::connect(server.addr()).expect("connect");
    assert!(format!("{tcp:?}").contains("RtRpcTcpClient"));
    assert_eq!(tcp.next_nonce(), 1);
    assert!(tcp.accept_response_nonce(0).is_err());
    assert!(tcp.accept_response_nonce(1).is_ok());
    assert!(tcp.accept_response_nonce(1).is_err());
    assert_eq!(tcp.exchange_frame(b"hello").expect("tcp1"), b"hello");
    assert_eq!(tcp.exchange_frame(b"world").expect("tcp2"), b"world");
    assert!(matches!(
        tcp.exchange_frame(b"boom"),
        Err(RtRpcError::Transport { .. })
    ));
    server.shutdown();

    let closed_addr = {
        let l = TcpListener::bind("127.0.0.1:0").expect("bind");
        l.local_addr().expect("addr")
    };
    assert!(matches!(
        RtRpcTcpClient::connect(closed_addr),
        Err(RtRpcError::Transport { .. })
    ));

    let server2 = RtRpcLoopbackServer::spawn(|req| Ok(req.to_vec())).expect("spawn2");
    let _ = server2.addr();
    drop(server2);

    // Raw TCP peers returning 0-length, oversized-length, and truncated body replies.
    for reply in [
        0u32.to_be_bytes().to_vec(),
        (RT_RPC_MAX_PAYLOAD_BYTES as u32 + 99_999)
            .to_be_bytes()
            .to_vec(),
        vec![0, 0, 0, 10, b'a', b'b'],
    ] {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind raw");
        let a: SocketAddr = listener.local_addr().expect("raw addr");
        let h = thread::spawn(move || {
            let (mut s, _) = listener.accept().expect("accept");
            let mut hdr = [0u8; 4];
            let _ = s.read_exact(&mut hdr);
            let len = u32::from_be_bytes(hdr) as usize;
            let mut req = vec![0u8; len];
            let _ = s.read_exact(&mut req);
            let _ = s.write_all(&reply);
            let _ = s.flush();
        });
        let mut client = RtRpcTcpClient::connect(a).expect("connect raw");
        assert!(client.exchange_frame(b"q").is_err());
        let _ = h.join();
    }

    // Trigger `write_len_prefixed_frame` write error on client (peer immediately drops)
    // and on server `serve_loopback` (client drops before reading large 2 MiB reply).
    {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind drop");
        let a = listener.local_addr().expect("drop addr");
        let h = thread::spawn(move || {
            let (s, _) = listener.accept().expect("accept");
            drop(s);
        });
        let mut client = RtRpcTcpClient::connect(a).expect("conn drop");
        let _ = h.join();
        let big = vec![0xABu8; 2 * 1024 * 1024];
        let mut saw_err = false;
        for _ in 0..4 {
            if client.exchange_frame(&big).is_err() {
                saw_err = true;
                break;
            }
        }
        assert!(saw_err);
    }
    {
        let srv = RtRpcLoopbackServer::spawn(|_| Ok(vec![0xCDu8; 4 * 1024 * 1024]))
            .expect("big reply srv");
        let mut s = std::net::TcpStream::connect(srv.addr()).expect("raw conn");
        let _ = s.write_all(&1u32.to_be_bytes());
        let _ = s.write_all(b"x");
        let _ = s.flush();
        drop(s);
        thread::sleep(std::time::Duration::from_millis(25));
        srv.shutdown();
    }
}
