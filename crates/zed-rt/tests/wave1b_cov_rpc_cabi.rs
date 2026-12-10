//! C-ABI coverage tests for `abi_rpc_split.rs` (`zed_rt_rpc_frame_encode`,
//! `zed_rt_rpc_frame_decode`, `zed_rt_rpc_call`) exercising hex/raw digests,
//! RopeConcat/BytesSlice inputs, replay/route/schema/OOM errors, and zero leaks.

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use zed_rt::abi_rpc_split::{
    RT_RPC_KIND_ERROR, RT_RPC_KIND_REQUEST, RT_RPC_KIND_RESPONSE, RT_RPC_MAX_PAYLOAD_BYTES,
    RtRpcError, RtRpcLoopbackServer, RtRpcPipeClient, RtRpcTcpClient, rt_decode_rpc_frame,
    rt_encode_rpc_frame, zed_rt_rpc_call, zed_rt_rpc_frame_decode, zed_rt_rpc_frame_encode,
};
use zed_rt::{RtContext, Word, builtin_atom};

const DIGEST_A: [u8; 32] = [0xA5; 32];
const DIGEST_B: [u8; 32] = [0x5A; 32];

fn hex_of(bytes: &[u8; 32]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[expect(unsafe_code, reason = "C-ABI helper calling zed_rt_rpc_frame_encode")]
unsafe fn enc(
    ctx: *mut RtContext,
    kind: u8,
    nonce: u64,
    dig: Word,
    route: Word,
    pay: Word,
) -> Word {
    // SAFETY: Caller supplies valid ctx pointer and live heap words.
    unsafe {
        zed_rt_rpc_frame_encode(
            ctx,
            kind,
            nonce,
            dig.tag(),
            dig.payload(),
            route.tag(),
            route.payload(),
            pay.tag(),
            pay.payload(),
        )
    }
}

#[expect(unsafe_code, reason = "C-ABI helper calling zed_rt_rpc_frame_decode")]
unsafe fn dec(
    ctx: *mut RtContext,
    kind: u8,
    dig: Word,
    route: Word,
    last: u64,
    frame: Word,
    utf8: u8,
) -> Word {
    // SAFETY: Caller supplies valid ctx pointer and live heap words.
    unsafe {
        zed_rt_rpc_frame_decode(
            ctx,
            kind,
            dig.tag(),
            dig.payload(),
            route.tag(),
            route.payload(),
            last,
            frame.tag(),
            frame.payload(),
            utf8,
        )
    }
}

#[expect(unsafe_code, reason = "C-ABI helper calling zed_rt_rpc_call")]
unsafe fn rpc_call(ctx: *mut RtContext, route: Word, dig: Word, pay: Word, utf8: u8) -> Word {
    // SAFETY: Caller supplies valid ctx pointer and live heap words.
    unsafe {
        zed_rt_rpc_call(
            ctx,
            route.tag(),
            route.payload(),
            dig.tag(),
            dig.payload(),
            pay.tag(),
            pay.payload(),
            utf8,
        )
    }
}

fn dec_all(ctx: &mut RtContext, words: &[Word]) {
    #[expect(unsafe_code, reason = "releasing owned test words on RtHeap")]
    // SAFETY: Every word was allocated on `ctx.heap` and owned by this test.
    unsafe {
        for &w in words {
            if !w.is_scalar() {
                let _ = ctx.heap.dec_rc(w);
            }
        }
    }
}

#[test]
#[expect(unsafe_code, reason = "exercising C-ABI zed_rt_rpc_* entrypoints")]
fn rpc_cabi_encode_decode_and_call_full_matrix() {
    let mut ctx = RtContext::new(64);
    let dig_bytes = ctx.heap.alloc_bytes(&DIGEST_A).expect("dig");
    let dig_hex_l = ctx
        .heap
        .alloc_rope_str(&hex_of(&DIGEST_A)[..32])
        .expect("hl");
    let dig_hex_r = ctx
        .heap
        .alloc_rope_str(&hex_of(&DIGEST_A)[32..])
        .expect("hr");
    // SAFETY: `dig_hex_l` and `dig_hex_r` are live ropes on `ctx.heap`.
    let dig_hex = unsafe { ctx.heap.rope_concat(dig_hex_l, dig_hex_r) }.expect("concat");
    let dig_b = ctx.heap.alloc_bytes(&DIGEST_B).expect("dig b");
    let bad_dig_len = ctx.heap.alloc_bytes(&[1, 2, 3]).expect("short dig");
    let bad_dig_hex = ctx.heap.alloc_rope_str(&"g".repeat(64)).expect("bad hex");
    let route_r = ctx.heap.alloc_rope_str("svc/echo").expect("route");
    let route_other = ctx.heap.alloc_rope_str("svc/other").expect("other");
    let route_empty = ctx.heap.alloc_rope_str("").expect("empty");
    let route_bad_utf8 = ctx.heap.alloc_bytes(&[0xFF, 0xFE]).expect("bad utf8");
    let pay_buf = ctx.heap.alloc_bytes(b"hello-rpc").expect("pay");
    // SAFETY: `pay_buf` is a live BytesBuf on `ctx.heap`.
    let pay_slice = unsafe { ctx.heap.bytes_slice(pay_buf, 0, 5) }.expect("slice");
    let bad_utf8_pay = ctx.heap.alloc_bytes(&[0xFF]).expect("bad pay");
    let cp = &raw mut ctx;
    let null_p: *mut RtContext = std::ptr::null_mut();
    let int_w = Word::int(7);

    // SAFETY: Null pointers are explicitly handled; live pointers/words belong to `ctx`.
    unsafe {
        assert_eq!(
            enc(null_p, RT_RPC_KIND_REQUEST, 1, dig_bytes, route_r, pay_buf),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            dec(
                null_p,
                RT_RPC_KIND_REQUEST,
                dig_bytes,
                route_r,
                0,
                pay_buf,
                0
            ),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            rpc_call(null_p, route_r, dig_bytes, pay_buf, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        assert_eq!(
            enc(cp, RT_RPC_KIND_REQUEST, 1, bad_dig_len, route_r, pay_buf),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            enc(cp, RT_RPC_KIND_REQUEST, 1, bad_dig_hex, route_r, pay_buf),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            enc(cp, RT_RPC_KIND_REQUEST, 1, int_w, route_r, pay_buf),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            enc(cp, RT_RPC_KIND_REQUEST, 1, dig_hex, int_w, pay_buf),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            enc(cp, RT_RPC_KIND_REQUEST, 1, dig_hex, route_bad_utf8, pay_buf),
            Word::atom(builtin_atom::INVALID_UTF8)
        );
        assert_eq!(
            enc(cp, RT_RPC_KIND_REQUEST, 1, dig_hex, route_r, int_w),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            enc(cp, 99, 1, dig_hex, route_r, pay_slice),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );

        let frame_w = enc(cp, RT_RPC_KIND_REQUEST, 5, dig_hex, route_r, pay_slice);
        let dec_b = dec(cp, RT_RPC_KIND_REQUEST, dig_bytes, route_r, 4, frame_w, 0);
        let dec_s = dec(cp, RT_RPC_KIND_REQUEST, dig_hex, route_r, 4, frame_w, 1);
        assert_eq!(ctx.heap.rope_to_string(dec_s).expect("utf8"), "hello");
        assert_eq!(
            dec(cp, RT_RPC_KIND_RESPONSE, dig_bytes, route_r, 0, frame_w, 0),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            dec(cp, RT_RPC_KIND_REQUEST, dig_b, route_r, 0, frame_w, 0),
            Word::atom(builtin_atom::CONTRACT_MISMATCH)
        );
        assert_eq!(
            dec(
                cp,
                RT_RPC_KIND_REQUEST,
                dig_bytes,
                route_other,
                0,
                frame_w,
                0
            ),
            Word::atom(builtin_atom::NOT_FOUND)
        );
        assert_eq!(
            dec(cp, RT_RPC_KIND_REQUEST, dig_bytes, route_r, 5, frame_w, 0),
            Word::atom(builtin_atom::CONTRACT_MISMATCH)
        );
        assert_eq!(
            dec(cp, RT_RPC_KIND_REQUEST, int_w, route_r, 0, frame_w, 0),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        assert_eq!(
            dec(cp, RT_RPC_KIND_REQUEST, dig_bytes, route_r, 0, int_w, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            dec(cp, RT_RPC_KIND_REQUEST, dig_bytes, route_r, 0, pay_buf, 0),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        let bad_utf8_frame = enc(cp, RT_RPC_KIND_REQUEST, 9, dig_bytes, route_r, bad_utf8_pay);
        assert_eq!(
            dec(
                cp,
                RT_RPC_KIND_REQUEST,
                dig_bytes,
                route_r,
                0,
                bad_utf8_frame,
                1
            ),
            Word::atom(builtin_atom::INVALID_UTF8)
        );

        assert_eq!(
            rpc_call(cp, int_w, dig_bytes, pay_buf, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            rpc_call(cp, route_r, dig_bytes, int_w, 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            rpc_call(cp, route_r, dig_bytes, pay_buf, 0),
            Word::atom(builtin_atom::PERMISSION_DENIED)
        );

        let mode = Arc::new(AtomicUsize::new(0));
        let mode_h = Arc::clone(&mode);
        ctx.set_rpc_client(Box::new(RtRpcPipeClient::new(move |req| {
            let f = rt_decode_rpc_frame(req, RT_RPC_MAX_PAYLOAD_BYTES)?;
            match mode_h.load(Ordering::Relaxed) {
                0 => rt_encode_rpc_frame(
                    RT_RPC_KIND_RESPONSE,
                    f.nonce,
                    &f.schema_digest,
                    &f.route_id,
                    b"ok-resp",
                ),
                1 => Err(RtRpcError::Transport {
                    detail: "down".to_owned(),
                }),
                2 => Ok(b"garbage".to_vec()),
                3 => rt_encode_rpc_frame(
                    RT_RPC_KIND_ERROR,
                    f.nonce,
                    &f.schema_digest,
                    &f.route_id,
                    b"err",
                ),
                _ => rt_encode_rpc_frame(
                    RT_RPC_KIND_RESPONSE,
                    1,
                    &f.schema_digest,
                    &f.route_id,
                    b"replay",
                ),
            }
        })));
        let call_ok = rpc_call(cp, route_r, dig_bytes, pay_buf, 1);
        assert_eq!(ctx.heap.rope_to_string(call_ok).expect("resp"), "ok-resp");
        assert_eq!(
            rpc_call(cp, route_empty, dig_bytes, pay_buf, 0),
            Word::atom(builtin_atom::INVALID_LIMIT)
        );
        for (m, atom) in [
            (1, builtin_atom::IO_ERROR),
            (2, builtin_atom::INVALID_LIMIT),
            (3, builtin_atom::INVALID_LIMIT),
            (4, builtin_atom::CONTRACT_MISMATCH),
        ] {
            mode.store(m, Ordering::Relaxed);
            assert_eq!(
                rpc_call(cp, route_r, dig_bytes, pay_buf, 0),
                Word::atom(atom)
            );
        }

        // Real loopback TCP C-ABI round-trip.
        let srv = RtRpcLoopbackServer::spawn(|req| {
            let f = rt_decode_rpc_frame(req, RT_RPC_MAX_PAYLOAD_BYTES)?;
            rt_encode_rpc_frame(
                RT_RPC_KIND_RESPONSE,
                f.nonce,
                &f.schema_digest,
                &f.route_id,
                &f.payload,
            )
        })
        .expect("srv");
        ctx.set_rpc_client(Box::new(RtRpcTcpClient::connect(srv.addr()).expect("conn")));
        let tcp_out = rpc_call(cp, route_r, dig_bytes, pay_slice, 1);
        assert_eq!(ctx.heap.rope_to_string(tcp_out).expect("tcp"), "hello");
        srv.shutdown();

        dec_all(
            &mut ctx,
            &[
                dig_bytes,
                dig_hex_l,
                dig_hex_r,
                dig_hex,
                dig_b,
                bad_dig_len,
                bad_dig_hex,
                route_r,
                route_other,
                route_empty,
                route_bad_utf8,
                pay_buf,
                pay_slice,
                bad_utf8_pay,
                frame_w,
                dec_b,
                dec_s,
                bad_utf8_frame,
                call_ok,
                tcp_out,
            ],
        );
    }
    assert_eq!(ctx.heap.live_objects(), 0);

    let mut tight = RtContext::with_limits(64, 300);
    let td = tight.heap.alloc_bytes(&DIGEST_A).expect("td");
    let tr = tight.heap.alloc_rope_str("r").expect("tr");
    let tp = tight.heap.alloc_bytes(&[1u8; 64]).expect("tp");
    // SAFETY: All allocations belong to `tight.heap`.
    let res = unsafe { enc(&raw mut tight, RT_RPC_KIND_REQUEST, 1, td, tr, tp) };
    assert_eq!(res, Word::atom(builtin_atom::ALLOC_FAILED));
    dec_all(&mut tight, &[td, tr, tp]);
    assert_eq!(tight.heap.live_objects(), 0);
}
