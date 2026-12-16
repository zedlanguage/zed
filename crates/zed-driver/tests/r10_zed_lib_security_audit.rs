//! Pre-v0.0.1 adversarial security, RFC, and numerical correctness regression suite
//! for `zed/lib/` (net, tls13, formats, ml/llama, ml/torch) with 4-way differential parity
//! and hardware-PMU `1x -> 8x` scaling checks.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, format_word_surface,
    link_workspace_to_source, load_workspace_from_file, prepare_source_with_prelude,
    verify_differential,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved_with_mode};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct Lib {
    jit: JitModule,
    interner: Interner,
}

impl Lib {
    fn compile(rel: &str, extra: &str) -> Result<Self, Box<dyn Error>> {
        let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../zed/lib")
            .join(rel);
        let pkg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&p, &pkg)?;
        assert!(!ws.has_errors(), "{:?}", ws.diagnostics);
        let mut src = link_workspace_to_source(&ws);
        if !extra.is_empty() {
            src.push('\n');
            src.push_str(extra);
        }
        Self::compile_source(rel, &src)
    }

    fn compile_source(label: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let prep = prepare_source_with_prelude(src, true);
        let mut interner = Interner::new();
        let staged = compile_unit_interleaved_with_mode(
            FileId(0),
            &prep.source,
            zed_check::intrinsics::IntrinsicCheckConfig::default(),
            &mut interner,
            StageLimits::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            staged.parsed.errors.is_empty()
                && staged.resolved.errors.is_empty()
                && !staged.typed.has_errors(),
            "compile failed for {label}: parsed={:?} resolved={:?}",
            staged.parsed.errors,
            staged.resolved.errors
        );
        let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;
        let atoms = AtomTable::from_interner(&mut interner);
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { jit, interner })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }

    fn surface(
        &self,
        ctx: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<String, Box<dyn Error>> {
        let sym = self.sym(name)?;
        let w = self.jit.call_by_name_owned(sym, ctx, args)?;
        let s = format_word_surface(ctx, w.as_ref(&ctx.heap)?, &self.interner);
        ctx.heap.release(w)?;
        Ok(s)
    }
}

fn alloc_bytes(ctx: &mut RtContext, bs: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let mut elems = Vec::with_capacity(bs.len());
    for &b in bs {
        elems.push(OwnedWord::from_scalar(Word::int(i64::from(b)))?);
    }
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = ctx.heap.alloc_array_owned(&refs)?;
    for w in elems {
        ctx.heap.release(w)?;
    }
    Ok(arr)
}

fn assert_4way(rep: &zed_driver::OracleReport, want: &str) {
    assert_eq!(rep.kernel_canonical, want);
    assert_eq!(rep.jit_pre_pe_canonical, want);
    assert_eq!(rep.jit_post_pe_canonical, want);
    assert_eq!(rep.aot_canonical, want);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(rep.max_check_executions <= 1);
}

fn call_and_release(jit: &JitModule, sym: SymId, ctx: &mut RtContext, args: &[&OwnedWord]) -> u64 {
    let out = jit.call_by_name_owned(sym, ctx, args).ok();
    let tag = out.as_ref().map_or(0u64, |w| {
        w.as_ref(&ctx.heap).map_or(0, |r| r.as_word().payload())
    });
    if let Some(w) = out {
        let _ = ctx.heap.release(w);
    }
    black_box(tag)
}

#[test]
fn audit_tcp_ip_fragmentation_and_rfc793_rst_suppression() -> TestRes {
    let extra = r#"
audit_tcp_check() -> int {
  c = ipv4(10, 0, 0, 1);
  s = ipv4(10, 0, 0, 2);
  svcs: Map(int, (IpHeader, TcpHeader, Bytes) -> Bytes) = { 13 -> daytime_receive };
  syn = encode_tcp_ip_packet(c, s, 50000, 13, 100, 0, TCP_SYN, 4096, Bytes());
  ok_syn = match tcp_ip_step(svcs, syn) { #ignored -> 0, #badPacket -> 0, #badChecksum -> 0, _ -> 1 };
  tcp_b = syn.slice(20, 40);
  ip_mf = IpHeader(version: 4, headerSize: 5, typeOfService: 0, length: 40, identification: 1, flags: 1, offset: 0, timeToLive: 64, protocol: PROTO_TCP, checksum: 0, sourceAddress: c, destinationAddress: s);
  mf_pkt = (ip_mf with { checksum = finish_checksum(sum_be16(ip_mf.serializeBytes, 0)) }).serializeBytes ++ tcp_b;
  ok_mf = match decode_tcp_ip_packet(mf_pkt) { #badPacket -> 1, _ -> 0 };
  ip_off = IpHeader(version: 4, headerSize: 5, typeOfService: 0, length: 40, identification: 1, flags: 0, offset: 8, timeToLive: 64, protocol: PROTO_TCP, checksum: 0, sourceAddress: c, destinationAddress: s);
  off_pkt = (ip_off with { checksum = finish_checksum(sum_be16(ip_off.serializeBytes, 0)) }).serializeBytes ++ tcp_b;
  ok_off = match decode_tcp_ip_packet(off_pkt) { #badPacket -> 1, _ -> 0 };
  rst_closed = encode_tcp_ip_packet(c, s, 50000, 9999, 100, 0, TCP_RST, 4096, Bytes());
  ok_rst_closed = match tcp_ip_step(svcs, rst_closed) { #ignored -> 1, _ -> 0 };
  rst_open = encode_tcp_ip_packet(c, s, 50000, 13, 100, 0, bitOr(TCP_RST, TCP_PSH), 4096, "hi".bytes());
  ok_rst_open = match tcp_ip_step(svcs, rst_open) { #ignored -> 1, _ -> 0 };
  ok_syn + ok_mf * 2 + ok_off * 4 + ok_rst_closed * 8 + ok_rst_open * 16
}
"#;
    let lib = Lib::compile("net/tcp_ip_stack.zed", extra)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(lib.surface(&mut ctx, "audit_tcp_check", &[])?, "31");
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn audit_tls13_signature_octet_validation() -> TestRes {
    let extra = r#"
audit_tls_sig_octets() -> int {
  key = for _ in 0..<270 { 0 };
  sig_hi = (for _ in 0..<255 { 1 }).push(256);
  sig_neg = (for _ in 0..<255 { 1 }).push(-1);
  ok1 = if tls_verify_server_signature(key, [1, 2, 3], sig_hi) then 0 else 1;
  ok2 = if tls_verify_server_signature(key, [1, 2, 3], sig_neg) then 0 else 1;
  ok1 + ok2 * 2
}
"#;
    let lib = Lib::compile("net/tls13/signature.zed", extra)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(lib.surface(&mut ctx, "audit_tls_sig_octets", &[])?, "3");
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn audit_http1_chunked_forbidden_trailers_and_bounds() -> TestRes {
    let lib = Lib::compile("net/http1.zed", "")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let zero = OwnedWord::int(0);
    let cap = OwnedWord::int(1024);

    let ok_in = alloc_bytes(&mut ctx, b"2\r\nhi\r\n0\r\nX-Check: ok\r\n\r\n")?;
    let ok_s = lib.surface(&mut ctx, "http1_decode_chunked", &[&ok_in, &zero, &cap])?;
    ctx.heap.release(ok_in)?;
    assert!(ok_s.contains("[104, 105]"), "expected `hi`, got {ok_s}");

    for bad in [
        &b"0\r\nTransfer-Encoding: chunked\r\n\r\n"[..],
        b"0\r\nContent-Length: 5\r\n\r\n",
        b"0\r\nHost: evil.example\r\n\r\n",
    ] {
        let inp = alloc_bytes(&mut ctx, bad)?;
        assert_eq!(
            lib.surface(&mut ctx, "http1_decode_chunked", &[&inp, &zero, &cap])?,
            "#badRequest"
        );
        ctx.heap.release(inp)?;
    }

    let mut many = b"0\r\n".to_vec();
    for i in 0..70 {
        many.extend_from_slice(format!("X-T{i}: v\r\n").as_bytes());
    }
    many.extend_from_slice(b"\r\n");
    let many_in = alloc_bytes(&mut ctx, &many)?;
    assert_eq!(
        lib.surface(&mut ctx, "http1_decode_chunked", &[&many_in, &zero, &cap])?,
        "#badRequest"
    );
    ctx.heap.release(many_in)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn audit_http2_rfc9113_settings_trailers_idle_wu_and_close_leak() -> TestRes {
    let extra = r#"
audit_h2_check() -> int {
  c0 = h2_conn_new();
  ok_s0 = match h2_conn_step(c0, h2_settings_frame([(2, 0)], false)) { #h2ProtocolError -> 0, _ -> 1 };
  ok_s2 = match h2_conn_step(c0, h2_settings_frame([(2, 2)], false)) { #h2ProtocolError -> 1, _ -> 0 };
  c_prio = match h2_conn_step(c0, h2_priority_frame(1, 0, false, 16)) {
    H2StepOut(conn:, replies:, ready_stream_id:) -> { _ = (replies, ready_stream_id); conn },
    _ -> c0,
  };
  ok_wu = match h2_conn_step(c_prio, h2_window_update_frame(1, 100)) { #h2ProtocolError -> 1, _ -> 0 };
  hdr_blk = [0x83];
  c_open = match h2_conn_step(c0, H2Frame(frame_type: H2_HEADERS, flags: H2_FLAG_END_HEADERS, stream_id: 1, payload: hdr_blk)) {
    H2StepOut(conn:, replies:, ready_stream_id:) -> { _ = (replies, ready_stream_id); conn },
    _ -> c0,
  };
  ok_bad_tr = match h2_conn_step(c_open, H2Frame(frame_type: H2_HEADERS, flags: H2_FLAG_END_HEADERS, stream_id: 1, payload: hdr_blk)) {
    #h2ProtocolError -> 1,
    _ -> 0,
  };
  ok_good_tr = match h2_conn_step(c_open, H2Frame(frame_type: H2_HEADERS, flags: bitOr(H2_FLAG_END_HEADERS, H2_FLAG_END_STREAM), stream_id: 1, payload: hdr_blk)) {
    H2StepOut(conn:, replies:, ready_stream_id:) -> { _ = (conn, replies); if ready_stream_id == 1 then 1 else 0 },
    _ -> 0,
  };
  st4 = (c_open.streams[0] else #outOfBounds -> H2Stream()) with { state = 4 };
  c_hcl = c_open with { streams = [st4] };
  ok_leak = match h2_conn_step(c_hcl, H2Frame(frame_type: H2_DATA, flags: H2_FLAG_END_STREAM, stream_id: 1, payload: [])) {
    H2StepOut(conn:, replies:, ready_stream_id:) -> { _ = (replies, ready_stream_id); if conn.active_streams == 0 then 1 else 0 },
    _ -> 0,
  };
  ok_s0 + ok_s2 * 2 + ok_wu * 4 + ok_bad_tr * 8 + ok_good_tr * 16 + ok_leak * 32
}
"#;
    let lib = Lib::compile("net/http2.zed", extra)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(lib.surface(&mut ctx, "audit_h2_check", &[])?, "63");
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn audit_http3_qpack_ric_and_quic_frame_bounds() -> TestRes {
    let h3_extra = r#"
audit_h3_ric() -> int {
  t0 = qpack_table_new(4096);
  t1 = match qpack_decode_headers(t0, [0x00, 0x00, 0xC0], 16) {
    #qpackError -> t0,
    hs -> match hs[0] { #outOfBounds -> t0, h -> qpack_table_insert(t0, h) },
  };
  bad_block = [0x00, 0x01, 0x80];
  ok_bad = match qpack_decode_headers(t1, bad_block, 16) { #qpackError -> 1, _ -> 0 };
  good_block = [0x02, 0x00, 0x80];
  ok_good = match qpack_decode_headers(t1, good_block, 16) { #qpackError -> 0, hs -> if hs.len == 1 then 1 else 0 };
  ok_bad + ok_good * 2
}
"#;
    let h3 = Lib::compile("net/http3.zed", h3_extra)?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(h3.surface(&mut ctx, "audit_h3_ric", &[])?, "3");

    let q_extra = r#"
audit_quic_check() -> int {
  s_bad = [0x0E, 0x00, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01, 0x41];
  ok_s = match quic_decode_frame(s_bad, 0) { #quicProtocolError -> 1, _ -> 0 };
  c_bad = [0x06, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x01, 0x41];
  ok_c = match quic_decode_frame(c_bad, 0) { #quicProtocolError -> 1, _ -> 0 };
  a_bad = [0x02, 0x05, 0x00, 0x01, 0x02, 0x02, 0x00];
  ok_ab = match quic_decode_frame(a_bad, 0) { #quicProtocolError -> 1, _ -> 0 };
  a_ok = [0x02, 0x05, 0x00, 0x01, 0x02, 0x01, 0x00];
  ok_ag = match quic_decode_frame(a_ok, 0) { QuicFrameOut(frame:, next_off:) -> { _ = frame; if next_off == 7 then 1 else 0 }, _ -> 0 };
  ok_s + ok_c * 2 + ok_ab * 4 + ok_ag * 8
}
"#;
    let q = Lib::compile("net/quic_frame.zed", q_extra)?;
    assert_eq!(q.surface(&mut ctx, "audit_quic_check", &[])?, "15");
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn audit_formats_pickle_build_and_toml_dotted_reopen() -> TestRes {
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);

    let pkl = Lib::compile("formats/pickle_safe.zed", "")?;
    let (l64, l256, l16) = (OwnedWord::int(64), OwnedWord::int(256), OwnedWord::int(16));
    let build_in = alloc_bytes(&mut ctx, &[0x80, 0x02, 0x7D, 0x7D, 0x62, 0x2E])?;
    let pkl_s = pkl.surface(
        &mut ctx,
        "pkl_decode_safe",
        &[&build_in, &l64, &l64, &l256, &l16],
    )?;
    ctx.heap.release(build_in)?;
    assert!(
        pkl_s.contains("opaque_refs: 1"),
        "BUILD must record opaque_refs >= 1, got {pkl_s}"
    );

    let toml = Lib::compile("formats/toml.zed", "")?;
    let bad_reopen = alloc_bytes(&mut ctx, b"[a]\nb.c = 1\n[a.b]\nd = 2\n")?;
    assert_eq!(
        toml.surface(&mut ctx, "tcfg_parse_toml", &[&bad_reopen])?,
        "#tomlDuplicateKey"
    );
    ctx.heap.release(bad_reopen)?;

    let ok_super = alloc_bytes(&mut ctx, b"[a.b]\nc = 1\n[a]\nd = 2\n")?;
    let s1 = toml.surface(&mut ctx, "tcfg_parse_toml", &[&ok_super])?;
    ctx.heap.release(ok_super)?;
    assert!(s1.contains("entries: 2"), "expected entries: 2, got {s1}");

    let ok_sib = alloc_bytes(&mut ctx, b"[a]\nb.c = 1\nb.d = 2\n")?;
    let s2 = toml.surface(&mut ctx, "tcfg_parse_toml", &[&ok_sib])?;
    ctx.heap.release(ok_sib)?;
    assert!(s2.contains("entries: 2"), "expected entries: 2, got {s2}");
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn audit_ml_neumaier_inf_and_torch_nan_propagation() -> TestRes {
    let run_4way = |tag: &str, rel: &str, main_fn: &str| -> TestRes {
        let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../zed/lib")
            .join(rel);
        let pkg = PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        };
        let ws = load_workspace_from_file(&p, &pkg)?;
        assert!(!ws.has_errors(), "{rel}: {:?}", ws.diagnostics);
        let mut src = link_workspace_to_source(&ws);
        src.push('\n');
        src.push_str(main_fn);
        let rep = verify_differential(tag, &src, &OracleConfig::default())?;
        assert_4way(&rep, "int:1");
        Ok(())
    };

    run_4way(
        "r10_audit_neumaier_inf",
        "ml/llama/num.zed",
        "main() -> int { r = neumaier_dot([1.0e308, 1.0e308], 0, [1.0, 1.0], 0, 2); if r == 1.0 / 0.0 && !(r != r) then 1 else 0 }",
    )?;
    run_4way(
        "r10_audit_tensor_max_nan",
        "ml/torch/tensor.zed",
        "main() -> int { nan = 0.0 / 0.0; match tensor_from_data([3], [1.0, nan, 2.0]) { #shapeMismatch -> 0, t -> match tensor_max(t) { #emptyTensor -> 0, v -> if v != v then 1 else 0 } } }",
    )?;
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/lib/ml/torch");
    let t_src = std::fs::read_to_string(base.join("tensor.zed"))?;
    let nn_raw = std::fs::read_to_string(base.join("nn.zed"))?;
    let nn_body = nn_raw
        .split_once("};\n")
        .map_or(nn_raw.as_str(), |(_, rest)| rest);
    let ce_src = format!(
        "{t_src}\n{nn_body}\nmain() -> int {{ nan = 0.0 / 0.0; logits = Tensor(shape: [1, 2], strides: [2, 1], offset: 0, data: [1.0, nan]); match cross_entropy_loss(logits, [0]) {{ #shapeMismatch -> 0, #outOfBounds -> 0, v -> if v != v then 1 else 0 }} }}\n"
    );
    let ce_rep = verify_differential("r10_audit_ce_nan", &ce_src, &OracleConfig::default())?;
    assert_4way(&ce_rep, "int:1");
    Ok(())
}

#[test]
fn audit_four_way_differential_parity_and_aot_budget() -> TestRes {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/lib/formats/toml.zed");
    let pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&p, &pkg)?;
    assert!(!ws.has_errors(), "{:?}", ws.diagnostics);
    let mut src = link_workspace_to_source(&ws).replace("main() -> int = toml_self_check();", "");
    src.push_str(
        r#"
main() -> int {
  bad = [91, 97, 93, 10, 98, 46, 99, 32, 61, 32, 49, 10, 91, 97, 46, 98, 93, 10, 100, 32, 61, 32, 50, 10];
  ok = [91, 97, 46, 98, 93, 10, 99, 32, 61, 32, 49, 10, 91, 97, 93, 10, 100, 32, 61, 32, 50, 10];
  r1 = match tcfg_parse_toml(bad) { #tomlDuplicateKey -> 40, _ -> 0 };
  r2 = match tcfg_parse_toml(ok) { #tomlSyntaxError -> 0, #tomlDuplicateKey -> 0, st -> st.entries };
  r1 + r2
}
"#,
    );
    let rep = verify_differential("r10_audit_toml_4way", &src, &OracleConfig::default())?;
    assert_4way(&rep, "int:42");
    Ok(())
}

#[test]
fn audit_pmu_scaling_quic_ack_and_toml_dotted() -> TestRes {
    let quic = Lib::compile("net/quic_frame.zed", "")?;
    let sym_q = quic.sym("quic_decode_frame")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let zero = OwnedWord::int(0);
    let build_ack = |ranges: usize| -> Vec<u8> {
        let largest = (ranges as u64) * 2 + 10;
        let mut out = vec![0x02];
        let enc2 = |v: u64, dst: &mut Vec<u8>| {
            dst.push(0x40 | ((v >> 8) as u8 & 0x3F));
            dst.push((v & 0xFF) as u8);
        };
        enc2(largest, &mut out);
        out.push(0x00);
        enc2(ranges as u64, &mut out);
        out.push(0x00);
        for _ in 0..ranges {
            out.push(0x00);
            out.push(0x00);
        }
        out
    };
    let q_sm = alloc_bytes(&mut ctx, &build_ack(64))?;
    let q_lg = alloc_bytes(&mut ctx, &build_ack(512))?;
    let rep = check_scaling(
        "quic_ack_ranges_linear_64_to_512",
        64,
        3,
        |n| n == 64,
        |&is_sm| {
            let b = if is_sm { &q_sm } else { &q_lg };
            call_and_release(&quic.jit, sym_q, &mut ctx, &[b, &zero])
        },
    )?;
    ctx.heap.release(q_sm)?;
    ctx.heap.release(q_lg)?;
    assert!(matches!(rep.metric, WorkMetric::RetiredInstructions));
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= LINEAR_CAP,
        "work_ratio={:.2}",
        rep.work_ratio
    );

    let neg = check_scaling(
        "neg_ctrl_quad_100_to_800",
        100,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(neg, Err(BenchError::WorkLimitExceeded { .. })));
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
