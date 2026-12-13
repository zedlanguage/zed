//! Zed 4-way parity probe programs for gRPC, WebSockets (RFC 6455), and HttpArena endpoints.
#![forbid(unsafe_code)]

pub const PROG_GRPC_OVER_HTTP2: &str = r#"
import net.http_types.{HttpHeader, http_bytes_eq_str, http_str_bytes};
import net.hpack.{hpack_context_new, hpack_decode};
import net.http2.{h2_conn_new, h2_decode_frame};
import net.grpc.{
  GrpcProtoField,
  grpc_decode_frame,
  grpc_decode_stream,
  grpc_encode_frame,
  grpc_handle_h2_call,
  grpc_pb_decode_fields,
  grpc_pb_fixed32_field,
  grpc_pb_fixed64_field,
  grpc_pb_varint_field,
};

main() -> int {
  f2: [int] = grpc_pb_varint_field(2, 17) else (#protoInvalidTag | #protoInvalidWireType | #protoVarintOverflow) -> [];
  f3: [int] = grpc_pb_varint_field(3, 25) else (#protoInvalidTag | #protoInvalidWireType | #protoVarintOverflow) -> [];
  f4: [int] = grpc_pb_fixed32_field(4, 0x12345678) else (#protoInvalidTag | #protoInvalidWireType | #protoVarintOverflow) -> [];
  f5: [int] = grpc_pb_fixed64_field(5, 0x0102030405060708) else (#protoInvalidTag | #protoInvalidWireType | #protoVarintOverflow) -> [];
  pb_in = f2.concat(f3).concat(f4).concat(f5);
  pb_ok = match grpc_pb_decode_fields(pb_in) {
    (#protoTruncated | #protoInvalidTag | #protoInvalidWireType | #protoVarintOverflow) -> false,
    fs -> fs.len == 4
      && (fs[2] else #outOfBounds -> GrpcProtoField()).int_val == 0x12345678
      && (fs[3] else #outOfBounds -> GrpcProtoField()).int_val == 0x0102030405060708,
  };
  g_req: [int] = grpc_encode_frame(false, pb_in, 65536) else #grpcResourceExhausted -> [];
  g_hdrs = [
    HttpHeader(name: http_str_bytes(":method"), value: http_str_bytes("POST")),
    HttpHeader(name: http_str_bytes(":path"), value: http_str_bytes("/ArenaService/Baseline")),
    HttpHeader(name: http_str_bytes("content-type"), value: http_str_bytes("application/grpc")),
  ];
  g_out = grpc_handle_h2_call(h2_conn_new(), 1, g_hdrs, g_req, 65536);
  g_h2_ok = match h2_decode_frame(g_out.wire, 0, 16384) {
    (#incomplete | #h2FrameSizeError | #h2ProtocolError) -> false,
    d1 -> match h2_decode_frame(g_out.wire, d1.next_off, 16384) {
      (#incomplete | #h2FrameSizeError | #h2ProtocolError) -> false,
      d2 -> match h2_decode_frame(g_out.wire, d2.next_off, 16384) {
        (#incomplete | #h2FrameSizeError | #h2ProtocolError) -> false,
        d3 -> {
          tr_ok = match hpack_decode(hpack_context_new(4096), d1.frame.payload, 32) {
            #hpackError -> false,
            hdec1 -> match hpack_decode(hdec1.ctx, d3.frame.payload, 32) {
              #hpackError -> false,
              hdec2 -> hdec2.headers.len == 1
                && http_bytes_eq_str((hdec2.headers[0] else #outOfBounds -> HttpHeader()).name, "grpc-status", false)
                && http_bytes_eq_str((hdec2.headers[0] else #outOfBounds -> HttpHeader()).value, "0", false),
            },
          };
          body_ok = match grpc_decode_frame(d2.frame.payload, 0, 65536) {
            (#incomplete | #grpcInternal | #grpcResourceExhausted) -> false,
            gm -> match grpc_pb_decode_fields(gm.msg.payload) {
              (#protoTruncated | #protoInvalidTag | #protoInvalidWireType | #protoVarintOverflow) -> false,
              rfs -> rfs.len == 3 && (rfs[1] else #outOfBounds -> GrpcProtoField()).int_val == 42,
            },
          };
          tr_ok && body_ok
        },
      },
    },
  };
  g_neg = (match grpc_decode_frame([2, 0, 0, 0, 0], 0, 65536) { #grpcInternal -> true, _ -> false })
    && (match grpc_encode_frame(false, [1, 2, 3, 4], 2) { #grpcResourceExhausted -> true, _ -> false });

  // Client-streaming StreamSum (3 frames -> sum 42) + ServerStream (4 frames)
  s_a: [int] = grpc_encode_frame(false, grpc_pb_varint_field(1, 10) else (#protoInvalidTag | #protoInvalidWireType | #protoVarintOverflow) -> [], 65536) else #grpcResourceExhausted -> [];
  s_b: [int] = grpc_encode_frame(false, grpc_pb_varint_field(1, 20) else (#protoInvalidTag | #protoInvalidWireType | #protoVarintOverflow) -> [], 65536) else #grpcResourceExhausted -> [];
  s_c: [int] = grpc_encode_frame(false, grpc_pb_varint_field(1, 12) else (#protoInvalidTag | #protoInvalidWireType | #protoVarintOverflow) -> [], 65536) else #grpcResourceExhausted -> [];
  sum_out = grpc_handle_h2_call(
    h2_conn_new(),
    3,
    [
      HttpHeader(name: http_str_bytes(":method"), value: http_str_bytes("POST")),
      HttpHeader(name: http_str_bytes(":path"), value: http_str_bytes("/ArenaService/StreamSum")),
      HttpHeader(name: http_str_bytes("content-type"), value: http_str_bytes("application/grpc")),
    ],
    s_a.concat(s_b).concat(s_c),
    65536,
  );
  ss_req: [int] = grpc_encode_frame(false, grpc_pb_varint_field(1, 4) else (#protoInvalidTag | #protoInvalidWireType | #protoVarintOverflow) -> [], 65536) else #grpcResourceExhausted -> [];
  ss_out = grpc_handle_h2_call(
    sum_out.conn,
    5,
    [
      HttpHeader(name: http_str_bytes(":method"), value: http_str_bytes("POST")),
      HttpHeader(name: http_str_bytes(":path"), value: http_str_bytes("/ArenaService/ServerStream")),
      HttpHeader(name: http_str_bytes("content-type"), value: http_str_bytes("application/grpc")),
    ],
    ss_req,
    65536,
  );
  ss_ok = match h2_decode_frame(ss_out.wire, 0, 16384) {
    (#incomplete | #h2FrameSizeError | #h2ProtocolError) -> false,
    h1 -> match h2_decode_frame(ss_out.wire, h1.next_off, 16384) {
      (#incomplete | #h2FrameSizeError | #h2ProtocolError) -> false,
      d1 -> match grpc_decode_stream(d1.frame.payload, 65536) {
        (#incomplete | #grpcInternal | #grpcResourceExhausted) -> false,
        ms -> ms.len == 4,
      },
    },
  };
  if pb_ok && g_h2_ok && g_neg && sum_out.wire.len > 20 && ss_ok then 1 else 0
}
"#;

pub const PROG_WEBSOCKET_RFC6455: &str = r#"
import net.http_types.{HttpLimits, http_bytes_eq, http_bytes_eq_str, http_str_bytes};
import net.http1.{http1_parse_request};
import net.websocket.{
  WS_BINARY,
  WS_CLOSE,
  WS_PING,
  WS_TEXT,
  WsDelivery,
  WsRoom,
  ws_accept_key,
  ws_decode_frame,
  ws_encode_frame,
  ws_handshake_response,
  ws_make_close_frame,
  ws_room_broadcast,
  ws_room_join,
  ws_room_leave,
};

main() -> int {
  acc_ok = http_bytes_eq_str(
    ws_accept_key(http_str_bytes("dGhlIHNhbXBsZSBub25jZQ==")),
    "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=",
    false,
  );
  upg_wire = http_str_bytes(
    "GET /ws HTTP/1.1\r\nHost: arena.zed\r\nUpgrade: websocket\r\nConnection: keep-alive, Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n",
  );
  upg_ok = match http1_parse_request(upg_wire, 0, HttpLimits()) {
    (#badRequest | #payloadTooLarge | #headersTooLarge | #incomplete) -> false,
    req -> match ws_handshake_response(upg_wire, req) {
      #badRequest -> false,
      resp -> resp.len > 90,
    },
  };
  bad_upg = match http1_parse_request(
    http_str_bytes("GET /ws HTTP/1.1\r\nHost: a\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 8\r\n\r\n"),
    0,
    HttpLimits(),
  ) {
    (#badRequest | #payloadTooLarge | #headersTooLarge | #incomplete) -> false,
    req -> match ws_handshake_response(
      http_str_bytes("GET /ws HTTP/1.1\r\nHost: a\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 8\r\n\r\n"),
      req,
    ) { #badRequest -> true, _ -> false },
  };
  big16 = for i in 0..<200 { 65 + i mod 26 };
  wf: [int] = ws_encode_frame(true, WS_BINARY, true, [0x37, 0xfa, 0x21, 0x3d], big16) else #wsProtocolError -> [];
  wf_ok = match ws_decode_frame(wf, 0, true, 1024) {
    (#incomplete | #wsProtocolError | #payloadTooLarge) -> false,
    dec -> dec.frame.opcode == WS_BINARY && dec.frame.masked && http_bytes_eq(dec.frame.payload, big16, false),
  };
  cf = ws_make_close_frame(1000, http_str_bytes("bye"));
  cf_ok = match ws_decode_frame(cf, 0, false, 125) {
    (#incomplete | #wsProtocolError | #payloadTooLarge) -> false,
    dec -> dec.frame.opcode == WS_CLOSE && dec.frame.payload.len == 5,
  };
  ws_neg = (match ws_decode_frame([0x81, 0x02, 65, 66], 0, true, 1024) { #wsProtocolError -> true, _ -> false })
    && (match ws_decode_frame([0x91, 0x80, 1, 2, 3, 4], 0, true, 1024) { #wsProtocolError -> true, _ -> false })
    && (match ws_decode_frame(wf, 0, true, 100) { #payloadTooLarge -> true, _ -> false })
    && (match ws_encode_frame(false, WS_PING, false, [], [1]) { #wsProtocolError -> true, _ -> false });
  r0 = ws_room_join(ws_room_join(ws_room_join(WsRoom(room_id: 1), 30), 10), 20);
  r1 = ws_room_leave(r0, 20);
  bc = ws_room_broadcast(r1, 10, WS_TEXT, http_str_bytes("hi"), false);
  rm_ok = bc.room.seq == 1 && bc.deliveries.len == 1
    && (bc.deliveries[0] else #outOfBounds -> WsDelivery()).client_id == 30;
  if acc_ok && upg_ok && bad_upg && wf_ok && cf_ok && ws_neg && rm_ok then 1 else 0
}
"#;

pub const PROG_ARENA_HTTP1: &str = r#"
import net.http_types.{ByteSpan, HttpLimits, http_kmp_find, http_str_bytes};
import net.http_arena_endpoints.{arena_db_new, arena_router, arena_static_files};
import net.http_arena.{arena_handle_http1};

main() -> int {
  r = arena_router();
  fs = arena_static_files();
  db = arena_db_new(64);
  lim = HttpLimits();
  pipe = http_str_bytes(
    "GET /baseline11?a=10&b=32 HTTP/1.1\r\nHost: a\r\n\r\nPOST /baseline11 HTTP/1.1\r\nHost: a\r\nContent-Length: 4\r\n\r\nechoGET /json HTTP/1.1\r\nHost: a\r\n\r\nGET /static/index.html HTTP/1.1\r\nHost: a\r\n\r\nGET /static/..%2fetc/passwd HTTP/1.1\r\nHost: a\r\n\r\nGET /db/5 HTTP/1.1\r\nHost: a\r\n\r\nGET /queries?queries=3 HTTP/1.1\r\nHost: a\r\n\r\n",
  );
  resp = arena_handle_http1(r, fs, db, pipe, lim);
  up_wire = http_str_bytes(
    "POST /upload HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n3\r\ndef\r\n0\r\n\r\n",
  );
  up_resp = arena_handle_http1(r, fs, db, up_wire, lim);
  dos_resp = arena_handle_http1(
    r,
    fs,
    db,
    http_str_bytes("POST /upload HTTP/1.1\r\nHost: a\r\nContent-Length: 9999999\r\n\r\n"),
    HttpLimits(max_body_bytes: 128),
  );
  rsp = ByteSpan(off: 0, len: resp.len);
  ok = http_kmp_find(resp, rsp, http_str_bytes("sum=42")) >= 0
    && http_kmp_find(resp, rsp, http_str_bytes("echo")) >= 0
    && http_kmp_find(resp, rsp, http_str_bytes("{\"message\":\"Hello, World!\"}")) >= 0
    && http_kmp_find(resp, rsp, http_str_bytes("Zed HttpArena")) >= 0
    && http_kmp_find(resp, rsp, http_str_bytes("403 Forbidden")) >= 0
    && http_kmp_find(resp, rsp, http_str_bytes("\"id\":5")) >= 0
    && http_kmp_find(up_resp, ByteSpan(off: 0, len: up_resp.len), http_str_bytes("\"bytes\":6")) >= 0
    && http_kmp_find(dos_resp, ByteSpan(off: 0, len: dos_resp.len), http_str_bytes("413 Payload Too Large")) >= 0;
  if ok then 1 else 0
}
"#;

pub const PROG_ARENA_H2: &str = r#"
import net.http_types.{HttpHeader, http_str_bytes};
import net.hpack.{hpack_context_new, hpack_encode};
import net.http2.{H2_FLAG_END_HEADERS, H2_FLAG_END_STREAM, H2_HEADERS, H2Frame, h2_conn_new, h2_encode_frame};
import net.http_arena_endpoints.{arena_db_new, arena_router};
import net.http_arena.{arena_handle_http2};

main() -> int {
  r = arena_router();
  db = arena_db_new(32);
  e1 = hpack_encode(
    hpack_context_new(4096),
    [
      HttpHeader(name: http_str_bytes(":method"), value: http_str_bytes("GET")),
      HttpHeader(name: http_str_bytes(":path"), value: http_str_bytes("/json")),
    ],
    true,
  );
  e2 = hpack_encode(
    e1.ctx,
    [
      HttpHeader(name: http_str_bytes(":method"), value: http_str_bytes("GET")),
      HttpHeader(name: http_str_bytes(":path"), value: http_str_bytes("/db/3")),
    ],
    true,
  );
  e3 = hpack_encode(
    e2.ctx,
    [
      HttpHeader(name: http_str_bytes(":method"), value: http_str_bytes("GET")),
      HttpHeader(name: http_str_bytes(":path"), value: http_str_bytes("/baseline11?a=7&b=8")),
    ],
    true,
  );
  f1: [int] = h2_encode_frame(
    H2Frame(frame_type: H2_HEADERS, flags: H2_FLAG_END_STREAM + H2_FLAG_END_HEADERS, stream_id: 1, payload: e1.wire),
    16384,
  ) else (#h2FrameSizeError | #h2ProtocolError) -> [];
  f2: [int] = h2_encode_frame(
    H2Frame(frame_type: H2_HEADERS, flags: H2_FLAG_END_STREAM + H2_FLAG_END_HEADERS, stream_id: 3, payload: e2.wire),
    16384,
  ) else (#h2FrameSizeError | #h2ProtocolError) -> [];
  f3: [int] = h2_encode_frame(
    H2Frame(frame_type: H2_HEADERS, flags: H2_FLAG_END_STREAM + H2_FLAG_END_HEADERS, stream_id: 5, payload: e3.wire),
    16384,
  ) else (#h2FrameSizeError | #h2ProtocolError) -> [];
  h2_out = arena_handle_http2(r, db, h2_conn_new(), f1.concat(f2).concat(f3));
  if h2_out.handled == 3 && h2_out.wire.len > 60 then 1 else 0
}
"#;

pub const PROG_ARENA_GRPC: &str = r#"
import net.http_types.{HttpHeader, http_str_bytes};
import net.hpack.{hpack_context_new, hpack_encode};
import net.http2.{H2_DATA, H2_FLAG_END_HEADERS, H2_FLAG_END_STREAM, H2_HEADERS, H2Frame, h2_conn_new, h2_encode_frame};
import net.grpc.{grpc_encode_frame, grpc_pb_varint_field};
import net.http_arena.{arena_handle_grpc};

main() -> int {
  e = hpack_encode(
    hpack_context_new(4096),
    [
      HttpHeader(name: http_str_bytes(":method"), value: http_str_bytes("POST")),
      HttpHeader(name: http_str_bytes(":path"), value: http_str_bytes("/ArenaService/Baseline")),
      HttpHeader(name: http_str_bytes("content-type"), value: http_str_bytes("application/grpc")),
    ],
    true,
  );
  fh: [int] = h2_encode_frame(
    H2Frame(frame_type: H2_HEADERS, flags: H2_FLAG_END_HEADERS, stream_id: 1, payload: e.wire),
    16384,
  ) else (#h2FrameSizeError | #h2ProtocolError) -> [];
  pb: [int] = grpc_pb_varint_field(2, 20) else (#protoInvalidTag | #protoInvalidWireType | #protoVarintOverflow) -> [];
  gbody: [int] = grpc_encode_frame(false, pb, 65536) else #grpcResourceExhausted -> [];
  fd: [int] = h2_encode_frame(
    H2Frame(frame_type: H2_DATA, flags: H2_FLAG_END_STREAM, stream_id: 1, payload: gbody),
    16384,
  ) else (#h2FrameSizeError | #h2ProtocolError) -> [];
  out = arena_handle_grpc(h2_conn_new(), fh.concat(fd), 65536);
  if out.handled == 1 && out.wire.len > 30 then 1 else 0
}
"#;

pub const PROG_ARENA_H3: &str = r#"
import net.http_types.{HttpHeader, http_str_bytes};
import net.http3.{h3_decode_message_quic, h3_encode_message_quic, qpack_table_new};
import net.http_arena_endpoints.{arena_db_new, arena_router};
import net.http_arena.{arena_handle_http3};

main() -> int {
  r = arena_router();
  db = arena_db_new(32);
  qt = qpack_table_new(4096);
  dcid = [1, 2, 3, 4];
  h3_req: [int] = h3_encode_message_quic(
    dcid,
    1,
    0,
    qt,
    [
      HttpHeader(name: http_str_bytes(":method"), value: http_str_bytes("GET")),
      HttpHeader(name: http_str_bytes(":path"), value: http_str_bytes("/json")),
    ],
    [],
    true,
  ) else (#quicProtocolError | #h3FrameError) -> [];
  ok = match arena_handle_http3(r, db, qt, dcid, 2, h3_req) {
    (#incomplete | #quicProtocolError | #h3FrameError | #qpackError) -> false,
    reply -> match h3_decode_message_quic(qt, reply, 4) {
      (#incomplete | #quicProtocolError | #h3FrameError | #qpackError) -> false,
      msg -> msg.stream_id == 0 && msg.body.len == 27,
    },
  };
  if ok then 1 else 0
}
"#;

pub const PROG_ARENA_WS: &str = r#"
import net.http_types.{HttpLimits, http_str_bytes};
import net.websocket.{WS_TEXT, WsRoom, ws_encode_frame, ws_room_join};
import net.http_arena.{arena_handle_ws_frame, arena_handle_ws_upgrade};

main() -> int {
  upg = arena_handle_ws_upgrade(
    http_str_bytes(
      "GET /ws HTTP/1.1\r\nHost: a\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n",
    ),
    HttpLimits(),
  );
  room = ws_room_join(ws_room_join(WsRoom(room_id: 1), 1), 2);
  cframe: [int] = ws_encode_frame(true, WS_TEXT, true, [1, 2, 3, 4], http_str_bytes("ping-room"))
    else #wsProtocolError -> [];
  ok = upg.len > 90
    && match arena_handle_ws_frame(room, 1, cframe, 1024) {
      (#incomplete | #wsProtocolError | #payloadTooLarge) -> false,
      out -> out.reply.len > 2 && out.broadcasts.len == 1 && out.room.seq == 1,
    };
  if ok then 1 else 0
}
"#;
