//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler symbols, `0` host RPATHs, `live_objects() == 0`) for the Step 8 pure-Zed production
//! web-server stack (`HTTP/1.1`, `Router`, `HTTP/2 + HPACK`, `HTTP/3 + QUIC + QPACK`, `gRPC`,
//! `WebSockets`, and `HttpArena`).

#![forbid(unsafe_code)]

#[path = "r10_http_arena/helpers.rs"]
mod helpers;
#[path = "r10_http_arena/probes_a.rs"]
mod probes_a;
#[path = "r10_http_arena/probes_b.rs"]
mod probes_b;

use helpers::{
    ALL_NEW_NET_FILES, Res, alloc_byte_array, check_module_static, compile_linked_jit,
    take_byte_array, verify_four_way_program,
};
use probes_a::{
    PROG_HTTP1_CORE_DOS, PROG_HTTP2_HPACK, PROG_HTTP3_QUIC_QPACK, PROG_ROUTER_STATIC_GZIP,
};
use probes_b::{
    PROG_ARENA_GRPC, PROG_ARENA_H2, PROG_ARENA_H3, PROG_ARENA_HTTP1, PROG_ARENA_WS,
    PROG_GRPC_OVER_HTTP2, PROG_WEBSOCKET_RFC6455,
};
use zed_rt::codec_archive::{ArchiveLimits, gzip_decode};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

#[test]
fn all_net_modules_pass_static_loc_canon_fmt_and_check() -> Res<()> {
    for rel in ALL_NEW_NET_FILES {
        check_module_static(rel)?;
    }
    Ok(())
}

#[test]
fn http1_pipelining_chunked_multipart_and_dos_four_way_parity() -> Res<()> {
    verify_four_way_program("http1_core_dos", PROG_HTTP1_CORE_DOS)?;
    Ok(())
}

#[test]
fn router_static_json_gzip_and_cross_oracle_parity() -> Res<()> {
    verify_four_way_program("router_static_json_gzip", PROG_ROUTER_STATIC_GZIP)?;

    // Cross-verify our pure-Zed RFC 1952 `gzip_compress` directly against `zed_rt::codec_archive::gzip_decode`.
    let (unit, jit) = compile_linked_jit("router_gzip_oracle", "zed/lib/net/router.zed")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let payload = b"Zed HttpArena RFC 1952 GZIP interoperability check across 0123456789abcdef!";
    let w_in = alloc_byte_array(&mut ctx, payload)?;
    let sym = unit
        .interner
        .get("gzip_compress")
        .ok_or("missing gzip_compress")?;
    let w_gz = jit.call_by_name_owned(sym, &mut ctx, &[&w_in])?;
    let gz_bytes = take_byte_array(&mut ctx, w_gz)?;
    ctx.heap.release(w_in)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    let rt_decoded = gzip_decode(&gz_bytes, &ArchiveLimits::default())?;
    assert_eq!(
        rt_decoded.as_slice(),
        payload,
        "pure-Zed gzip must decode cleanly in zed_rt"
    );
    Ok(())
}

#[test]
fn http2_hpack_huffman_and_flow_control_four_way_parity() -> Res<()> {
    verify_four_way_program("http2_hpack_huffman", PROG_HTTP2_HPACK)?;
    Ok(())
}

#[test]
fn http3_quic_and_qpack_four_way_parity() -> Res<()> {
    verify_four_way_program("http3_quic_qpack", PROG_HTTP3_QUIC_QPACK)?;
    Ok(())
}

#[test]
fn grpc_over_http2_four_way_parity() -> Res<()> {
    verify_four_way_program("grpc_over_http2", PROG_GRPC_OVER_HTTP2)?;
    Ok(())
}

#[test]
fn websocket_rfc6455_four_way_parity() -> Res<()> {
    verify_four_way_program("websocket_rfc6455", PROG_WEBSOCKET_RFC6455)?;
    Ok(())
}

#[test]
fn http_arena_http1_endpoints_four_way_parity() -> Res<()> {
    verify_four_way_program("http_arena_http1", PROG_ARENA_HTTP1)?;
    Ok(())
}

#[test]
fn http_arena_http2_four_way_parity() -> Res<()> {
    verify_four_way_program("http_arena_h2", PROG_ARENA_H2)?;
    Ok(())
}

#[test]
fn http_arena_grpc_four_way_parity() -> Res<()> {
    verify_four_way_program("http_arena_grpc", PROG_ARENA_GRPC)?;
    Ok(())
}

#[test]
fn http_arena_http3_four_way_parity() -> Res<()> {
    verify_four_way_program("http_arena_h3", PROG_ARENA_H3)?;
    Ok(())
}

#[test]
fn http_arena_ws_four_way_parity() -> Res<()> {
    verify_four_way_program("http_arena_ws", PROG_ARENA_WS)?;
    Ok(())
}
