//! Zed 4-way parity probe programs for HTTP/1.1, Router/GZIP, HTTP/2+HPACK, and HTTP/3+QUIC+QPACK.
#![forbid(unsafe_code)]

pub const PROG_HTTP1_CORE_DOS: &str = r#"
import net.http_types.{
  ByteSpan,
  HttpHeader,
  HttpLimits,
  HttpRequestView,
  HttpResponse,
  QueryParam,
  http_append_bytes,
  http_bytes_eq_str,
  http_parse_query,
  http_percent_decode,
  http_str_bytes,
};
import net.http1.{
  http1_encode_chunked,
  http1_parse_pipeline,
  http1_parse_request,
  http1_request_body,
  http1_serialize_response,
};
import net.http1_multipart.{
  http1_extract_boundary,
  http1_parse_multipart,
  http1_stream_upload_stats,
};

main() -> int {
  lim = HttpLimits();
  pipe = http_str_bytes(
    "GET /baseline11?a=10&b=32 HTTP/1.1\r\nHost: arena.zed\r\n\r\nPOST /baseline11 HTTP/1.1\r\nHost: arena.zed\r\nContent-Length: 5\r\nConnection: close\r\n\r\nhello",
  );
  ok_pipe = match http1_parse_pipeline(pipe, lim) {
    (#badRequest | #payloadTooLarge | #headersTooLarge | #incomplete) -> false,
    rs -> {
      r0 = rs[0] else #outOfBounds -> HttpRequestView();
      r1 = rs[1] else #outOfBounds -> HttpRequestView();
      b1 = http1_request_body(pipe, r1);
      rs.len == 2 && r0.keep_alive && !r1.keep_alive && http_bytes_eq_str(b1, "hello", false)
    },
  };
  q_ok = match http_parse_query(http_str_bytes("k=a+b%20c&n=42"), ByteSpan(off: 0, len: 14)) {
    #badRequest -> false,
    ps -> ps.len == 2
      && http_bytes_eq_str((ps[0] else #outOfBounds -> QueryParam()).value, "a b c", false)
      && http_bytes_eq_str((ps[1] else #outOfBounds -> QueryParam()).value, "42", false),
  };
  bad_pct = match http_percent_decode(http_str_bytes("%ZZ"), 0, 3, false) { #badRequest -> true, _ -> false };
  ch_wire = http_append_bytes(
    http_str_bytes("POST /upload HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n"),
    http1_encode_chunked(http_str_bytes("chunked-body!"), 4),
  );
  ok_chunk = match http1_parse_request(ch_wire, 0, lim) {
    (#badRequest | #payloadTooLarge | #headersTooLarge | #incomplete) -> false,
    req -> req.chunked && http_bytes_eq_str(http1_request_body(ch_wire, req), "chunked-body!", false),
  };
  mp_ct = http_str_bytes("multipart/form-data; boundary=ZEDBND");
  mp_body = http_str_bytes(
    "--ZEDBND\r\nContent-Disposition: form-data; name=\"f1\"; filename=\"a.txt\"\r\nContent-Type: text/plain\r\n\r\nabc\r\n--ZEDBND\r\nContent-Disposition: form-data; name=\"f2\"\r\n\r\ndefg\r\n--ZEDBND--\r\n",
  );
  ok_mp = match http1_extract_boundary(mp_ct, ByteSpan(off: 0, len: mp_ct.len)) {
    #badRequest -> false,
    bnd -> match http1_parse_multipart(mp_body, bnd, 8) {
      (#badRequest | #payloadTooLarge) -> false,
      parts -> {
        st = http1_stream_upload_stats(mp_body, parts);
        parts.len == 2 && st.total_bytes == 7 && st.part_count == 2 && st.byte_sum == 700
      },
    },
  };
  n_bare_lf = match http1_parse_request(http_str_bytes("GET / HTTP/1.1\nHost: a\n\n"), 0, lim) {
    #badRequest -> true,
    _ -> false,
  };
  n_smug = match http1_parse_request(
    http_str_bytes("POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 1\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n"),
    0,
    lim,
  ) { #badRequest -> true, _ -> false };
  n_too_big = match http1_parse_request(
    http_str_bytes("POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 100\r\n\r\n"),
    0,
    HttpLimits(max_body_bytes: 16),
  ) { #payloadTooLarge -> true, _ -> false };
  n_hdr_big = match http1_parse_request(
    http_str_bytes("GET / HTTP/1.1\r\nHost: a\r\nX-A: 1\r\nX-B: 2\r\n\r\n"),
    0,
    HttpLimits(max_headers: 2),
  ) { #headersTooLarge -> true, _ -> false };
  n_crlf_resp = match http1_serialize_response(
    HttpResponse(
      status: 200,
      headers: [HttpHeader(name: http_str_bytes("x-ok"), value: http_str_bytes("a\r\nEvil: 1"))],
    ),
    false,
  ) { #badRequest -> true, _ -> false };
  if ok_pipe && q_ok && bad_pct && ok_chunk && ok_mp && n_bare_lf && n_smug && n_too_big && n_hdr_big
    && n_crlf_resp then 1 else 0
}
"#;

pub const PROG_ROUTER_STATIC_GZIP: &str = r#"
import net.http_types.{HttpResponse, http_bytes_eq, http_bytes_eq_str, http_str_bytes};
import net.router.{
  RouteParam,
  Router,
  StaticEntry,
  gzip_compress,
  gzip_decompress,
  http_compress_response,
  json_encode_db_row,
  json_encode_message,
  json_escape_bytes,
  router_add,
  router_match,
  static_confine_path,
  static_etag,
  static_serve,
};

main() -> int {
  r0 = router_add(Router(), 0, "/users/:id/profile", 10);
  r1 = router_add(r0, 0, "/static/*path", 20);
  r2 = router_add(r1, 1, "/upload", 30);
  m1 = match router_match(r2, 0, http_str_bytes("/users/99/profile")) {
    (#notFound | #methodNotAllowed) -> false,
    rm -> rm.handler_id == 10
      && rm.params.len == 1
      && http_bytes_eq_str((rm.params[0] else #outOfBounds -> RouteParam()).value, "99", false),
  };
  m2 = match router_match(r2, 0, http_str_bytes("/static/a/b.js")) {
    (#notFound | #methodNotAllowed) -> false,
    rm -> rm.handler_id == 20 && http_bytes_eq_str(rm.wildcard, "a/b.js", false),
  };
  m3 = match router_match(r2, 0, http_str_bytes("/upload")) { #methodNotAllowed -> true, _ -> false };
  m4 = match router_match(r2, 0, http_str_bytes("/nope")) { #notFound -> true, _ -> false };
  b_html = http_str_bytes("<h1>ok</h1>");
  et = static_etag(b_html);
  files = [StaticEntry(path: http_str_bytes("/index.html"), body: b_html, etag: et)];
  s200 = match static_serve(files, http_str_bytes("index.html"), []) {
    (#forbidden | #notFound) -> false,
    r -> r.status == 200 && http_bytes_eq(r.body, b_html, false),
  };
  s304 = match static_serve(files, http_str_bytes("/index.html"), et) {
    (#forbidden | #notFound) -> false,
    r -> r.status == 304 && r.body.len == 0,
  };
  s403a = match static_confine_path(http_str_bytes("../etc/passwd")) { #forbidden -> true, _ -> false };
  s403b = match static_confine_path(http_str_bytes("%2e%2e/secret")) { #forbidden -> true, _ -> false };
  j_ok = http_bytes_eq_str(json_encode_message("Hello, World!"), "{\"message\":\"Hello, World!\"}", false)
    && http_bytes_eq_str(json_encode_db_row(7, 4242), "{\"id\":7,\"randomNumber\":4242}", false)
    && http_bytes_eq_str(json_escape_bytes(http_str_bytes("a\"b\n")), "a\\\"b\\n", false);
  plain = http_str_bytes("HttpArena streaming gzip response payload 1234567890!");
  gz_ok = match gzip_decompress(gzip_compress(plain)) {
    #badRequest -> false,
    dec -> http_bytes_eq(dec, plain, false),
  };
  comp = http_compress_response(
    HttpResponse(status: 200, body: plain),
    http_str_bytes("br, gzip, deflate"),
  );
  c_ok = match gzip_decompress(comp.body) {
    #badRequest -> false,
    dec -> http_bytes_eq(dec, plain, false),
  };
  if m1 && m2 && m3 && m4 && s200 && s304 && s403a && s403b && j_ok && gz_ok && c_ok then 1 else 0
}
"#;

pub const PROG_HTTP2_HPACK: &str = r#"
import net.hpack_huffman.{
  hpack_huff_decode_with,
  hpack_huff_encode_with,
  hpack_huff_lengths,
  hpack_huff_table,
};
import net.hpack.{hpack_context_new, hpack_decode, hpack_encode};
import net.http_types.{HttpHeader, http_bytes_eq, http_bytes_eq_str, http_str_bytes};
import net.http2.{
  H2_CONTINUATION,
  H2_DATA,
  H2_FLAG_END_HEADERS,
  H2_FLAG_END_STREAM,
  H2_HEADERS,
  H2Frame,
  H2Stream,
  h2_conn_new,
  h2_conn_step,
  h2_decode_frame,
  h2_encode_frame,
  h2_encode_response,
  h2_goaway_frame,
  h2_has_preface,
  h2_ping_frame,
  h2_priority_frame,
  h2_push_promise_frame,
  h2_rst_stream_frame,
  h2_settings_frame,
  h2_window_update_frame,
};

main() -> int {
  lens = hpack_huff_lengths();
  kraft = loop i {
    initial .s = 1;
    while i < 256;
    l = lens[i] else #outOfBounds -> 30;
    sh_raw = 30 - l;
    sh: int[0..=25] = if sh_raw is int[0..=25] then sh_raw else 0;
    s' = s + shl(1, sh);
  }.s;
  ht = hpack_huff_table();
  hw1 = hpack_huff_encode_with(ht, http_str_bytes("www.example.com"));
  hw2 = hpack_huff_encode_with(ht, http_str_bytes("no-cache"));
  want1 = [0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff];
  want2 = [0xa8, 0xeb, 0x10, 0x64, 0x9c, 0xbf];
  huff_ok = kraft == 1073741824
    && http_bytes_eq(hw1, want1, false)
    && http_bytes_eq(hw2, want2, false)
    && (match hpack_huff_decode_with(ht, hw1) {
      #hpackError -> false,
      d -> http_bytes_eq_str(d, "www.example.com", false),
    })
    && (match hpack_huff_decode_with(ht, [0x00]) { #hpackError -> true, _ -> false });

  enc0 = hpack_context_new(256);
  dec0 = hpack_context_new(256);
  hlist = [
    HttpHeader(name: http_str_bytes(":method"), value: http_str_bytes("GET")),
    HttpHeader(name: http_str_bytes(":path"), value: http_str_bytes("/json")),
    HttpHeader(name: http_str_bytes("x-arena"), value: http_str_bytes("zed-h2")),
  ];
  e1 = hpack_encode(enc0, hlist, true);
  e2 = hpack_encode(e1.ctx, hlist, true);
  hp_ok = e2.wire.len < e1.wire.len
    && match hpack_decode(dec0, e1.wire, 32) {
      #hpackError -> false,
      d1 -> match hpack_decode(d1.ctx, e2.wire, 32) {
        #hpackError -> false,
        d2 -> d2.headers.len == 3
          && http_bytes_eq_str((d2.headers[2] else #outOfBounds -> HttpHeader()).value, "zed-h2", false),
      },
    };

  pref_ok = h2_has_preface(http_str_bytes("PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"), 0);
  c0 = h2_conn_new();
  set_ok = match h2_conn_step(c0, h2_settings_frame([(5, 16384)], false)) {
    (#h2ProtocolError | #h2FlowControlError | #h2StreamClosed | #h2CompressionError) -> false,
    st -> st.replies.len == 1,
  };
  ping_ok = match h2_conn_step(c0, h2_ping_frame([1, 2, 3, 4, 5, 6, 7, 8], false)) {
    (#h2ProtocolError | #h2FlowControlError | #h2StreamClosed | #h2CompressionError) -> false,
    st -> st.replies.len == 1 && (st.replies[0] else #outOfBounds -> H2Frame()).flags == 1,
  };
  hb = e1.wire;
  cut = hb.len div 2;
  cont_ok = match h2_conn_step(
    c0,
    H2Frame(frame_type: H2_HEADERS, flags: 0, stream_id: 1, payload: hb.slice(0, cut)),
  ) {
    (#h2ProtocolError | #h2FlowControlError | #h2StreamClosed | #h2CompressionError) -> false,
    s1 -> {
      bad_inter = match h2_conn_step(s1.conn, h2_ping_frame([0, 0, 0, 0, 0, 0, 0, 0], false)) {
        #h2ProtocolError -> true,
        _ -> false,
      };
      match h2_conn_step(
        s1.conn,
        H2Frame(frame_type: H2_CONTINUATION, flags: H2_FLAG_END_HEADERS, stream_id: 1, payload: hb.slice(cut, hb.len)),
      ) {
        (#h2ProtocolError | #h2FlowControlError | #h2StreamClosed | #h2CompressionError) -> false,
        s2 -> match h2_conn_step(
          s2.conn,
          H2Frame(frame_type: H2_DATA, flags: H2_FLAG_END_STREAM, stream_id: 1, payload: http_str_bytes("abc")),
        ) {
          (#h2ProtocolError | #h2FlowControlError | #h2StreamClosed | #h2CompressionError) -> false,
          s3 -> {
            slot = s3.conn.stream_idx.get(1) else #notFound -> -1;
            st = s3.conn.streams[slot] else #outOfBounds -> H2Stream();
            bad_inter && s3.ready_stream_id == 1 && s3.conn.recv_window == 65532
              && http_bytes_eq_str(st.body, "abc", false)
          },
        },
      }
    },
  };
  wu_neg = match h2_conn_step(c0, h2_window_update_frame(0, 0)) { #h2ProtocolError -> true, _ -> false }
    && match h2_conn_step(c0, h2_window_update_frame(0, 2147483647)) { #h2FlowControlError -> true, _ -> false };
  aux_ok = (match h2_encode_frame(h2_priority_frame(3, 1, false, 16), 16384) {
    (#h2FrameSizeError | #h2ProtocolError) -> false,
    w -> match h2_decode_frame(w, 0, 16384) {
      (#incomplete | #h2FrameSizeError | #h2ProtocolError) -> false,
      d -> d.frame.frame_type == 2 && d.frame.stream_id == 3,
    },
  })
    && (match h2_encode_frame(h2_rst_stream_frame(3, 8), 16384) {
      (#h2FrameSizeError | #h2ProtocolError) -> false,
      w -> w.len == 13,
    })
    && (match h2_encode_frame(h2_push_promise_frame(1, 2, hb, true), 16384) {
      (#h2FrameSizeError | #h2ProtocolError) -> false,
      w -> w.len == 13 + hb.len,
    })
    && (match h2_encode_frame(h2_goaway_frame(1, 0, http_str_bytes("bye")), 16384) {
      (#h2FrameSizeError | #h2ProtocolError) -> false,
      w -> w.len == 20,
    });
  resp = h2_encode_response(c0, 1, 200, [], http_str_bytes("ok"), []);
  if huff_ok && hp_ok && pref_ok && set_ok && ping_ok && cont_ok && wu_neg && aux_ok && resp.wire.len > 18
  then 1 else 0
}
"#;

pub const PROG_HTTP3_QUIC_QPACK: &str = r#"
import net.http_types.{HttpHeader, http_bytes_eq, http_bytes_eq_str, http_str_bytes};
import net.quic_frame.{
  QUIC_FRAME_ACK,
  QUIC_FRAME_CONNECTION_CLOSE,
  QUIC_FRAME_CRYPTO,
  QUIC_FRAME_MAX_DATA,
  QUIC_FRAME_MAX_STREAM_DATA,
  QUIC_PKT_INITIAL,
  QUIC_V1,
  QuicFrame,
  quic_append_varint,
  quic_decode_frames,
  quic_decode_packet,
  quic_decode_varint,
  quic_encode_frame,
  quic_encode_long_packet,
};
import net.http3.{
  H3Settings,
  h3_decode_frame,
  h3_decode_goaway,
  h3_decode_message_quic,
  h3_decode_settings,
  h3_encode_goaway,
  h3_encode_message_quic,
  h3_encode_settings,
  qpack_decode_headers,
  qpack_encode_headers,
  qpack_table_insert,
  qpack_table_new,
};

main() -> int {
  v1 = quic_append_varint([], 37) else #quicVarintOverflow -> [];
  v2 = quic_append_varint([], 15293) else #quicVarintOverflow -> [];
  v4 = quic_append_varint([], 494878333) else #quicVarintOverflow -> [];
  v8 = quic_append_varint([], 151288809941952652) else #quicVarintOverflow -> [];
  vi_ok = http_bytes_eq(v1, [0x25], false)
    && http_bytes_eq(v2, [0x7b, 0xbd], false)
    && http_bytes_eq(v4, [0x9d, 0x7f, 0x3e, 0x7d], false)
    && http_bytes_eq(v8, [0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c], false)
    && (match quic_decode_varint(v8, 0) { #incomplete -> false, r -> r.value == 151288809941952652 });

  f_cr: [int] = quic_encode_frame(QuicFrame(frame_type: QUIC_FRAME_CRYPTO, offset: 0, data: http_str_bytes("chlo")))
    else #quicProtocolError -> [];
  f_ak: [int] = quic_encode_frame(QuicFrame(frame_type: QUIC_FRAME_ACK, ack_largest: 5, ack_delay: 2, ack_first_range: 1))
    else #quicProtocolError -> [];
  f_md: [int] = quic_encode_frame(QuicFrame(frame_type: QUIC_FRAME_MAX_DATA, max_val: 1048576))
    else #quicProtocolError -> [];
  f_ms: [int] = quic_encode_frame(QuicFrame(frame_type: QUIC_FRAME_MAX_STREAM_DATA, stream_id: 4, max_val: 65536))
    else #quicProtocolError -> [];
  f_cc: [int] = quic_encode_frame(QuicFrame(frame_type: QUIC_FRAME_CONNECTION_CLOSE, error_code: 0, reason: http_str_bytes("ok")))
    else #quicProtocolError -> [];
  pl = f_cr.concat(f_ak).concat(f_md).concat(f_ms).concat(f_cc);
  lpkt: [int] = quic_encode_long_packet(QUIC_PKT_INITIAL, QUIC_V1, [1, 2, 3, 4], [5, 6], [9], 7, pl)
    else #quicProtocolError -> [];
  q_ok = match quic_decode_packet(lpkt, 0, 4) {
    (#incomplete | #quicProtocolError) -> false,
    po -> po.packet.is_long && po.packet.packet_num == 7
      && match quic_decode_frames(po.packet.payload) {
        (#incomplete | #quicProtocolError) -> false,
        fs -> fs.len == 5 && (fs[0] else #outOfBounds -> QuicFrame()).frame_type == QUIC_FRAME_CRYPTO
          && (fs[3] else #outOfBounds -> QuicFrame()).max_val == 65536,
      },
  };

  s_pl = h3_encode_settings(H3Settings(qpack_max_table_capacity: 4096, max_field_section_size: 32768, qpack_blocked_streams: 8));
  s_ok = match h3_decode_settings(s_pl) {
    #h3SettingsError -> false,
    s -> s.qpack_max_table_capacity == 4096 && s.max_field_section_size == 32768 && s.qpack_blocked_streams == 8,
  };
  s_bad = match h3_decode_settings([0x02, 0x01]) { #h3SettingsError -> true, _ -> false };
  ga_ok = match h3_encode_goaway(12) {
    #h3FrameError -> false,
    w -> match h3_decode_frame(w, 0) {
      (#incomplete | #h3FrameError) -> false,
      f -> match h3_decode_goaway(f.frame.payload) { #h3FrameError -> false, id -> id == 12 },
    },
  };
  t0 = qpack_table_insert(
    qpack_table_new(4096),
    HttpHeader(name: http_str_bytes("x-custom"), value: http_str_bytes("arena-qpack")),
  );
  hs = [
    HttpHeader(name: http_str_bytes(":method"), value: http_str_bytes("GET")),
    HttpHeader(name: http_str_bytes(":path"), value: http_str_bytes("/json")),
    HttpHeader(name: http_str_bytes("x-custom"), value: http_str_bytes("arena-qpack")),
    HttpHeader(name: http_str_bytes("x-lit"), value: http_str_bytes("value-1")),
  ];
  qenc = qpack_encode_headers(t0, hs, true);
  qp_ok = match qpack_decode_headers(t0, qenc.wire, 32) {
    #qpackError -> false,
    out -> out.len == 4
      && http_bytes_eq_str((out[2] else #outOfBounds -> HttpHeader()).value, "arena-qpack", false)
      && http_bytes_eq_str((out[3] else #outOfBounds -> HttpHeader()).value, "value-1", false),
  };
  dcid = [10, 20, 30, 40];
  h3_ok = match h3_encode_message_quic(dcid, 3, 4, t0, hs, http_str_bytes("body3"), true) {
    (#quicProtocolError | #h3FrameError) -> false,
    pkt -> match h3_decode_message_quic(t0, pkt, 4) {
      (#incomplete | #quicProtocolError | #h3FrameError | #qpackError) -> false,
      msg -> msg.stream_id == 4 && msg.headers.len == 4 && http_bytes_eq_str(msg.body, "body3", false),
    },
  };
  if vi_ok && q_ok && s_ok && s_bad && ga_ok && qp_ok && h3_ok then 1 else 0
}
"#;
