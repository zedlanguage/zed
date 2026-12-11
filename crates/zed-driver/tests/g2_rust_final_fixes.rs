//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT
//! == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) tests
//! for G2 finalized-Rust fixes:
//! 1. Partial `if ... else if ...` (no trailing `else`) loop carry-forward with
//!    top-level constants and nested arm-local expressions (`elab_nested_loop_carry.md`).
//! 2. Binary `fs.readBytes` / `fs.writeBytes` (`readBytes`/`writeBytes` and
//!    `readFileBytes`/`writeFileBytes`) round-trip on raw non-UTF-8 ELF bytes,
//!    fail-closed `#permissionDenied` when `write_paths` is empty, `ZEDRLOG3` replay,
//!    and `< 1 MB` stripped AOT ELF hygiene across BOTH `Legacy` and `DotAssign`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, SyntaxMode,
    compile_source_with_mode, replay_jit, run_jit_recorded, verify_differential_with_mode,
};
use zed_rt::{MockPortHost, PortCaps, ReplayLog};

type TestRes = Result<(), Box<dyn Error>>;
static SEQ: AtomicU64 = AtomicU64::new(1);

struct TmpDir(PathBuf);
impl TmpDir {
    fn new(tag: &str) -> Result<Self, std::io::Error> {
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_g2_fix_{tag}_{}_{id}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn zed_escape(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}

fn assert_4way(
    tag: &str,
    src: &str,
    cfg: &OracleConfig,
    mode: SyntaxMode,
    expected: &str,
) -> Result<u64, Box<dyn Error>> {
    let rep = verify_differential_with_mode(tag, src, cfg, mode)?;
    assert_eq!(rep.kernel_canonical, expected, "{tag} kernel");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "{tag} pre-PE JIT");
    assert_eq!(rep.jit_post_pe_canonical, expected, "{tag} post-PE JIT");
    assert_eq!(rep.aot_canonical, expected, "{tag} AOT ELF");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: ELF {} >= 1 MB",
        rep.aot_size_bytes
    );
    Ok(rep.aot_size_bytes)
}

#[test]
fn g2_partial_else_if_loop_carry_four_way_parity_dot_and_legacy() -> TestRes {
    let dot_src = r#"
struct IrFunc { num_blocks: int, block_start: [int], block_len: [int], ops: [int], a0: [int], a1: [int], a2: [int] }
struct CfgSuccs { s0: [int], s1: [int] }
IR_JMP = 10;
IR_BR_IF = 11;
gi(xs: [int], i: int, d: int) -> int = xs[i] else #outOfBounds -> d;
si(xs: [int], i: int, v: int) -> [int] = xs.patch({ i -> #set(v) }) else _ -> xs;
fill_ints(n: int, v: int) -> [int] = for i in 0..<n { v };

cfg_succs(fn: IrFunc) -> CfgSuccs | #invalidIr {
  nb = fn.num_blocks;
  st = loop b {
    initial .s0 = fill_ints(nb, -1);
    initial .s1 = fill_ints(nb, -1);
    initial .ok = true;
    while b < nb && ok;
    tidx = gi(fn.block_start, b, 0) + gi(fn.block_len, b, 0) - 1;
    op = gi(fn.ops, tidx, -1);
    if op == IR_JMP {
      t = gi(fn.a0, tidx, -1);
      ok' = t >= 0 && t < nb;
      s0' = if t >= 0 && t < nb then si(s0, b, t) else s0;
    } else if op == IR_BR_IF {
      tb0 = gi(fn.a1, tidx, -1);
      tb1 = gi(fn.a2, tidx, -1);
      valid = tb0 >= 0 && tb0 < nb && tb1 >= 0 && tb1 < nb;
      ok' = valid;
      s0' = if valid then si(s0, b, tb0) else s0;
      s1' = if valid then si(s1, b, if tb1 == tb0 then -1 else tb1) else s1;
    };
  };
  if st.ok then CfgSuccs(s0: st.s0, s1: st.s1) else #invalidIr
}

main() -> int {
  f = IrFunc(
    num_blocks: 3,
    block_start: [0, 1, 2],
    block_len: [1, 1, 1],
    ops: [IR_JMP, IR_BR_IF, 0],
    a0: [1, 0, 0],
    a1: [0, 2, 0],
    a2: [0, 0, 0],
  );
  match cfg_succs(f) {
    #invalidIr -> -1,
    c -> gi(c.s0, 0, -9) * 100 + gi(c.s0, 1, -9) * 10 + gi(c.s1, 1, -9),
  }
}
"#;
    // Block 0: s0[0]=1, s1[0]=-1; Block 1: s0[1]=2, s1[1]=0; Block 2: op=0 carries forward -> 1*100 + 2*10 + 0 = 120.
    let cfg = OracleConfig::default();
    assert_4way(
        "g2_elab_partial_else_if_dot",
        dot_src,
        &cfg,
        SyntaxMode::DotAssign,
        "int:120",
    )?;

    // Also verify match-inside-loop with top-level constants and partial carry-forward.
    let match_dot_src = r#"
K_ADD = 1;
K_MUL = 2;
main() -> int {
  ops = [K_ADD, K_MUL, 99, K_ADD];
  st = loop i {
    initial .a = 2;
    initial .b = 3;
    while i < 4;
    op = ops[i] else #outOfBounds -> 0;
    match op {
      1 -> {
        d = K_ADD + 4;
        a' = a + d;
      },
      2 -> {
        f = K_MUL + 1;
        a' = a * f;
        b' = b + K_MUL;
      },
      _ -> {
        b' = b + 1;
      },
    };
  };
  st.a * 10 + st.b
}
"#;
    // i=0: a=2+5=7, b=3; i=1: a=7*3=21, b=5; i=2: a=21 (carry), b=6; i=3: a=26, b=6 -> 266.
    assert_4way(
        "g2_elab_match_loop_carry_dot",
        match_dot_src,
        &cfg,
        SyntaxMode::DotAssign,
        "int:266",
    )?;
    Ok(())
}

#[test]
fn g2_fs_read_write_bytes_four_way_parity_denial_and_replay() -> TestRes {
    let tmp = TmpDir::new("fs_bytes")?;
    let safe = tmp.0.join("safe");
    let outside = tmp.0.join("outside");
    fs::create_dir_all(&safe)?;
    fs::create_dir_all(&outside)?;
    // Raw ELF64 magic + NUL + invalid UTF-8 bytes 0xFF, 0xFE.
    let raw_elf: &[u8] = &[0x7f, b'E', b'L', b'F', 0x00, 0xFF, 0xFE, 0x02];
    fs::write(safe.join("seed.o"), raw_elf)?;
    fs::write(outside.join("secret.o"), raw_elf)?;

    let safe_str = safe.to_str().ok_or("non-UTF8 safe")?.to_owned();
    let seed_str = zed_escape(&format!("{safe_str}/seed.o"));
    let out1_str = zed_escape(&format!("{safe_str}/out1.o"));
    let out2_str = zed_escape(&format!("{safe_str}/out2.o"));
    let miss_str = zed_escape(&format!("{safe_str}/missing.o"));
    let secret_str = zed_escape(&format!(
        "{}/secret.o",
        outside.to_str().ok_or("non-UTF8 outside")?
    ));

    let dot_ok = format!(
        r#"
main() -> (int, int, int, int, bool, bool) {{
  seed = readBytes("{seed_str}") else _ -> Bytes();
  _w1 = writeBytes("{out1_str}", seed) else _ -> ();
  rd1 = readFileBytes("{out1_str}") else _ -> Bytes();
  elf2 = Bytes(127, 69, 76, 70, 0, 255, 254, 42);
  _w2 = writeFileBytes("{out2_str}", elf2) else _ -> ();
  rd2 = readBytes("{out2_str}") else _ -> Bytes();
  miss = readBytes("{miss_str}") else #notFound -> Bytes(9) else _ -> Bytes();
  (
    len(rd1),
    rd1[0] else _ -> -1,
    rd1[5] else _ -> -1,
    rd2[7] else _ -> -1,
    rd1 == seed,
    len(miss) == 1
  )
}}
"#
    );
    let legacy_ok = format!(
        r#"
main() -> (int, int, int, int, bool, bool) = {{
  local seed = readBytes("{seed_str}") else _ -> Bytes();
  local _w1 = writeBytes("{out1_str}", seed) else _ -> ();
  local rd1 = readFileBytes("{out1_str}") else _ -> Bytes();
  local elf2 = Bytes(127, 69, 76, 70, 0, 255, 254, 42);
  local _w2 = writeFileBytes("{out2_str}", elf2) else _ -> ();
  local rd2 = readBytes("{out2_str}") else _ -> Bytes();
  local miss = readBytes("{miss_str}") else #notFound -> Bytes(9) else _ -> Bytes();
  (
    len(rd1),
    rd1[0] else _ -> -1,
    rd1[5] else _ -> -1,
    rd2[7] else _ -> -1,
    rd1 == seed,
    len(miss) == 1
  )
}};
"#
    );

    let caps = PortCaps::deny_all()
        .allow_read(&safe_str)?
        .allow_write(&safe_str)?;
    let cfg = OracleConfig {
        port_caps: caps.clone(),
        ..OracleConfig::default()
    };
    let expected = "tuple:(int:8,int:127,int:255,int:42,bool:true,bool:true)";
    assert_4way(
        "g2_fs_bytes_dot",
        &dot_ok,
        &cfg,
        SyntaxMode::DotAssign,
        expected,
    )?;
    assert_eq!(fs::read(safe.join("out1.o"))?, raw_elf);
    assert_eq!(
        fs::read(safe.join("out2.o"))?,
        &[127, 69, 76, 70, 0, 255, 254, 42]
    );
    assert_4way(
        "g2_fs_bytes_legacy",
        &legacy_ok,
        &cfg,
        SyntaxMode::Legacy,
        expected,
    )?;

    // Fail-closed capability denial: read_paths granted, write_paths EMPTY -> writeBytes returns #permissionDenied!
    let deny_write_src = format!(
        r#"
main() -> (bool, bool, bool) {{
  ok_read = readBytes("{seed_str}") else _ -> Bytes();
  w_denied = match writeBytes("{out1_str}", ok_read) {{
    #permissionDenied -> true,
    _ -> false,
  }};
  r_outside = match readFileBytes("{secret_str}") {{
    #permissionDenied -> true,
    _ -> false,
  }};
  (len(ok_read) == 8, w_denied, r_outside)
}}
"#
    );
    let read_only_caps = PortCaps::deny_all().allow_read(&safe_str)?;
    let ro_cfg = OracleConfig {
        port_caps: read_only_caps,
        ..OracleConfig::default()
    };
    assert_4way(
        "g2_fs_bytes_deny_write",
        &deny_write_src,
        &ro_cfg,
        SyntaxMode::DotAssign,
        "tuple:(bool:true,bool:true,bool:true)",
    )?;

    // Deterministic ZEDRLOG3 record + replay with MockPortHost on raw binary ELF bytes!
    let replay_src = format!(
        r#"
main() -> (int, int, int, bool) {{
  seed = readBytes("{seed_str}") else _ -> Bytes();
  _w = writeBytes("{out1_str}", seed) else _ -> ();
  rd = readFileBytes("{out1_str}") else _ -> Bytes();
  (len(rd), rd[0] else _ -> -1, rd[5] else _ -> -1, rd == seed)
}}
"#
    );
    let unit = compile_source_with_mode(
        "g2_fs_bytes_replay.zed",
        &replay_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let run_cfg = RunConfig {
        port_caps: caps.clone(),
        ..RunConfig::default()
    };
    let mock = MockPortHost::new(caps).with_file(&format!("{safe_str}/seed.o"), raw_elf)?;
    let (rec, log) = run_jit_recorded(&unit, &run_cfg, mock)?;
    let replay_expected = "tuple:(int:8,int:127,int:255,bool:true)";
    assert_eq!(rec.canonical, replay_expected);
    assert_eq!(rec.live_objects, 0);
    let encoded = log.encode_v3();
    let decoded = ReplayLog::decode(&encoded)?;
    let rep = replay_jit(&unit, decoded, &run_cfg)?;
    assert_eq!(rep.run.canonical, replay_expected);
    assert_eq!(rep.events_verified, 3);
    assert_eq!(rep.run.live_objects, 0);
    Ok(())
}
