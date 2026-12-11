//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT
//! ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`), exact RFC 791/793 wire-byte vector
//! verification, and fail-closed negative controls for `zed/lib/net/tcp_ip_stack.zed` and
//! `with bits(1..=64)` / `with bitorder(#msb | #lsb)` binary grammars.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::E_USER_GRAMMAR_INVALID;
use zed_codegen::{
    AotOutputMode, COMPILER_SYMBOL_DENYLIST, OptLevel, RuntimeArchiveConfig, check_standalone_elf,
    ensure_runtime_archive,
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, emit_aot_object, inspect_elf64, link_aot_object,
    verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r7_tcpip_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn warm_archive() -> TestRes {
    static READY: OnceLock<Result<(), String>> = OnceLock::new();
    match READY.get_or_init(|| {
        ensure_runtime_archive(&RuntimeArchiveConfig::default())
            .map(|_| ())
            .map_err(|e| e.to_string())
    }) {
        Ok(()) => Ok(()),
        Err(msg) => Err(msg.clone().into()),
    }
}

fn repo_root() -> Result<PathBuf, Box<dyn Error>> {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .map(Path::to_path_buf)
        .ok_or_else(|| "workspace root not found".into())
}

fn verify_four_way_and_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    warm_archive()?;
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicate check");
    assert_eq!(rep.kernel_canonical, expected, "[{tag}] kernel");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "[{tag}] Pre-PE JIT");
    assert_eq!(rep.jit_post_pe_canonical, expected, "[{tag}] Post-PE JIT");
    assert_eq!(rep.aot_canonical, expected, "[{tag}] AOT ELF");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.0.join(tag);
    let cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe_path)
    };
    let obj = emit_aot_object(&unit, &cfg)?;
    let linked = link_aot_object(&obj, &cfg)?;
    assert!(linked.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.binary.path)?;
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.to_ascii_lowercase().contains(bad),
                "[{tag}] compiler symbol `{sym}` leaked"
            );
        }
    }
    let out = Command::new(&linked.binary.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT run failed: {out:?}");
    assert_eq!(
        String::from_utf8(out.stdout)?.trim_end_matches('\n'),
        expected
    );
    Ok(())
}

#[test]
fn t01_tcp_ip_stack_daytime_four_way_and_stripped_elf() -> TestRes {
    let src = fs::read_to_string(repo_root()?.join("zed/lib/net/tcp_ip_stack.zed"))?;
    verify_four_way_and_elf(
        "r7_tcp_ip_daytime",
        &src,
        "tuple:(int:18,int:25,int:16,int:20,str:\"Fri 11 Dec 2026 21:05:00 UTC\\n\",bool:true)",
    )
}

#[test]
fn t02_rfc791_rfc793_exact_wire_bytes_and_negative_controls() -> TestRes {
    let base = fs::read_to_string(repo_root()?.join("zed/lib/net/tcp_ip_stack.zed"))?;
    let without_main = base
        .split("/// Executes the end-to-end TCP/IP DAYTIME exchange.")
        .next()
        .ok_or("missing main marker in tcp_ip_stack.zed")?;
    let probe = format!(
        r#"{without_main}
main() -> (int, int, int, int, int, int, bool, bool, bool, bool) {{
  c_ip = ipv4(10, 0, 0, 1);
  s_ip = ipv4(10, 0, 0, 2);
  syn = encode_tcp_ip_packet(c_ip, s_ip, 49152, 13, 1000, 0, TCP_SYN, 65535, Bytes());
  b0 = syn[0] else #outOfBounds -> -1;
  b6 = syn[6] else #outOfBounds -> -1;
  b7 = syn[7] else #outOfBounds -> -1;
  tcp12 = syn[32] else #outOfBounds -> -1;
  tcp13 = syn[33] else #outOfBounds -> -1;

  // Non-zero 3-bit flags (5 = 0b101) + 13-bit fragment offset (0x00B9 = 185) => 0xA0, 0xB9.
  frag = IpHeader(
    version: 4, headerSize: 5, typeOfService: 0, length: 40, identification: 0x1234,
    flags: 5, offset: 185, timeToLive: 64, protocol: PROTO_TCP, checksum: 0,
    sourceAddress: c_ip, destinationAddress: s_ip,
  );
  fb = frag.serializeBytes;
  fb6 = fb[6] else #outOfBounds -> -1;
  fb7 = fb[7] else #outOfBounds -> -1;
  frag_ok = match IpHeader.parseBytes(fb) {{
    #syntaxError(pos:, expected:) -> {{
      _ = (pos, expected);
      false
    }},
    p -> fb6 == 0xA0 && fb7 == 0xB9 && p.flags == 5 && p.offset == 185,
  }};

  // Negative controls:
  // 1. Corrupt byte 1 (typeOfService) of IP header => #badChecksum
  corrupt_ip = syn.slice(0, 1) ++ Bytes(0x01) ++ syn.slice(2, syn.len);
  bad_ip_ck = match decode_tcp_ip_packet(corrupt_ip) {{ #badChecksum -> true, _ -> false }};

  // 2. Corrupt TCP window byte => #badChecksum (IP checksum still valid, TCP checksum invalid)
  corrupt_tcp = syn.slice(0, 34) ++ Bytes(0x00) ++ syn.slice(35, syn.len);
  bad_tcp_ck = match decode_tcp_ip_packet(corrupt_tcp) {{ #badChecksum -> true, _ -> false }};

  // 3. Truncated packet => #badPacket; bare ACK on registered port => #ignored
  short_bad = match decode_tcp_ip_packet(syn.slice(0, 19)) {{ #badPacket -> true, _ -> false }};
  ack_pkt = encode_tcp_ip_packet(c_ip, s_ip, 49152, 13, 1001, 1, TCP_ACK, 65535, Bytes());
  ack_ign = match tcp_ip_step({{ 13 -> daytime_receive }}, ack_pkt) {{ #ignored -> true, _ -> false }};

  (b0, b6, b7, tcp12, tcp13, syn.len, frag_ok, bad_ip_ck && bad_tcp_ck, short_bad, ack_ign)
}}
"#
    );
    // b0=0x45 (69), b6=0x40 (64, DF flag=2), b7=0, tcp12=0x50 (80, offset=5), tcp13=0x02 (SYN=2), len=40
    verify_four_way_and_elf(
        "r7_tcp_ip_vectors",
        &probe,
        "tuple:(int:69,int:64,int:0,int:80,int:2,int:40,bool:true,bool:true,bool:true,bool:true)",
    )
}

#[test]
fn t03_bitfield_lsb_signed_and_static_bitorder_negative_controls() -> TestRes {
    // Positive: LSB-first bitfield + signed 5-bit field round-trip 4-way.
    let lsb_src = r#"
struct LsbWord grammar {
  lo: u8 with bits(3) with bitorder(#lsb)
  sig: i8 with bits(5) with bitorder(#lsb)
}
main() -> (int, int, int) {
  w = LsbWord(lo: 5, sig: -7);
  bs = w.serializeBytes;
  b0 = bs[0] else #outOfBounds -> -1;
  match LsbWord.parseBytes(bs) {
    #syntaxError(pos:, expected:) -> {
      _ = (pos, expected);
      (-1, -1, -1)
    },
    p -> (b0, p.lo, p.sig),
  }
}
"#;
    // lo=5 (0b101) in bits 0..2, sig=-7 (5-bit two's comp 25 = 0b11001) in bits 3..7 => (25<<3)|5 = 205
    verify_four_way_and_elf("r7_bitfield_lsb", lsb_src, "tuple:(int:205,int:5,int:-7)")?;

    // Negative control 1: non-byte-aligned bitfield missing `with bitorder(...)` rejected statically.
    let missing_order = r#"
struct BadOrder grammar {
  a: u8 with bits(3)
  b: u8 with bits(5)
}
main() -> int = 0;
"#;
    let unit1 = compile_source_with_mode(
        "bad_bitorder.zed",
        missing_order,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        unit1
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_USER_GRAMMAR_INVALID),
        "expected {E_USER_GRAMMAR_INVALID} for missing bitorder:\n{}",
        unit1.render_diagnostics(DiagFormat::Plain)
    );

    // Negative control 2: unclosed bitfield sum (3 + 4 = 7 != 8) rejected statically.
    let unclosed = r#"
struct UnclosedBits grammar {
  a: u8 with bits(3) with bitorder(#msb)
  b: u8 with bits(4) with bitorder(#msb)
}
main() -> int = 0;
"#;
    let unit2 = compile_source_with_mode(
        "unclosed_bits.zed",
        unclosed,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        unit2
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_USER_GRAMMAR_INVALID),
        "expected {E_USER_GRAMMAR_INVALID} for unclosed bitfields:\n{}",
        unit2.render_diagnostics(DiagFormat::Plain)
    );
    Ok(())
}
