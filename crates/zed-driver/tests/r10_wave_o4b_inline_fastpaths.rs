//! Wave O4-B (`P1`) verification suite:
//! 1. Inline `SmallString` / `SmallBytes` (`0..=14 B`) `StrByteLen`, `BytesLen`,
//!    `StrByteAt`, `BytesGet`, and `Eq`/`Ne` fast paths: CLIF audit, 0..=14 B
//!    boundary checks, 15-byte heap fallback, `#outOfBounds` negative controls,
//!    4-way differential parity (`< 1 MB` ELF), and `live_objects == 0`.
//! 2. Inline `ObjTag::FlatMap` (`22`) `MapLen` and single-probe `MapGet` fast
//!    paths: CLIF audit, `Int` & `SmallString` keys, long heap-rope keys, hash
//!    collision fallback, `#notFound` miss, empty map (`cap == 0`), heap-value
//!    inline RC retain (`live_objects == 0`), and 4-way differential parity.
//! 3. `egraph_pass` pure scalar sub-DAG saturation inside `Theta` loop bodies
//!    and `Gamma` branch regions: `Grade::Proved` cert replay, `@cryptosafe`
//!    secret isolation, strict IEEE-754 `f64` non-reassociation, and 4-way
//!    differential parity.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared selfhost opt test helper")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod opt_helpers;

use std::error::Error;

use zed_codegen::{OptLevel, dump_module_clif};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source, run_jit,
    verify_differential,
};
use zed_verify::Grade;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag_name: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential(tag_name, src, &OracleConfig::default())?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag_name}: kernel vs pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag_name}: pre-PE vs post-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag_name}: post-PE JIT vs AOT mismatch"
    );
    assert_eq!(
        rep.aot_canonical, want,
        "{tag_name}: unexpected canonical value"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag_name}: AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    let unit = compile_source(tag_name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{tag_name}: compile errors: {:?}",
        unit.diagnostics.as_slice()
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag_name}: RC leak detected");
    Ok(())
}

fn clif_of(name: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{name}: compile errors: {:?}",
        unit.diagnostics.as_slice()
    );
    let res = unit.residual().ok_or("missing residual")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?;
    Ok(clif)
}

#[test]
fn small_string_and_small_bytes_inline_clif_and_negative_controls() -> TestRes {
    let clif_src = r#"
probe_small(s: Utf8String, b: Bytes, i: int) -> int {
  sl = s.byte_len;
  bl = b.len;
  sb = s.byte_at(i) else #outOfBounds -> -1;
  bb = b[i] else #outOfBounds -> -1;
  eq = if s == "abcdef" then 1 else 0;
  sl + bl + sb + bb + eq
}

main() -> int = probe_small("abcdef", Bytes(10, 20, 30, 40, 50, 60, 70), 5);
"#;
    let clif = clif_of("wave_o4b_small_clif", clif_src)?;
    assert!(
        clif.contains("band")
            && clif.contains("ushr")
            && clif.contains("iconst.i64 14")
            && clif.contains("cold:"),
        "expected inline SmallString/SmallBytes bitmask+shift fast path with cold fallback:\n{clif}"
    );
    let inline_byte_extract = (clif.contains("select") && clif.contains("ishl"))
        || (clif.contains("stack_addr") && clif.contains("uload8"));
    assert!(
        inline_byte_extract,
        "expected inline SmallString/SmallBytes byte extraction in CLIF:\n{clif}"
    );

    // Boundary & negative-control 4-way differential parity:
    // 0 B, 6 B (tag boundary), 7 B (payload boundary), 14 B (max inline), 15 B (heap rope),
    // #outOfBounds at -1 and len, and SmallString/SmallBytes equality.
    let parity_src = r#"
check_str(s: Utf8String) -> int {
  n = s.byte_len;
  first = s.byte_at(0) else #outOfBounds -> -100;
  last = s.byte_at(n - 1) else #outOfBounds -> -200;
  oob_hi = s.byte_at(n) else #outOfBounds -> 7;
  oob_lo = s.byte_at(-1) else #outOfBounds -> 9;
  n * 1000 + first + last + oob_hi + oob_lo
}

check_bytes(b: Bytes) -> int {
  n = b.len;
  first = b[0] else #outOfBounds -> -100;
  last = b[n - 1] else #outOfBounds -> -200;
  oob_hi = b[n] else #outOfBounds -> 11;
  oob_lo = b[-1] else #outOfBounds -> 13;
  n * 1000 + first + last + oob_hi + oob_lo
}

main() -> int {
  s0 = check_str("");
  s6 = check_str("abcdef");
  s7 = check_str("abcdefg");
  s14 = check_str("0123456789abcd");
  s15 = check_str("0123456789abcde");
  b0 = check_bytes(Bytes());
  b6 = check_bytes(Bytes(1, 2, 3, 4, 5, 6));
  b7 = check_bytes(Bytes(1, 2, 3, 4, 5, 6, 7));
  b14 = check_bytes(Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14));
  b15 = check_bytes(Bytes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15));
  eq_ok = if "0123456789abcd" == "0123456789abcd" && "0123456789abcd" != "0123456789abcx"
    && "0123456789abcde" == "0123456789abcde"
    && Bytes(1, 2, 3) == Bytes(1, 2, 3) && Bytes(1, 2, 3) != Bytes(1, 2, 4)
  then 1 else 0;
  s0 + s6 + s7 + s14 + s15 + b0 + b6 + b7 + b14 + b15 + eq_ok
}
"#;
    // Expected:
    // s0: 0 - 100 - 200 + 7 + 9 = -284
    // s6: 6000 + 97 + 102 + 16 = 6215
    // s7: 7000 + 97 + 103 + 16 = 7216
    // s14: 14000 + 48 + 100 + 16 = 14164
    // s15: 15000 + 48 + 101 + 16 = 15165
    // b0: 0 - 100 - 200 + 11 + 13 = -276
    // b6: 6000 + 1 + 6 + 24 = 6031
    // b7: 7000 + 1 + 7 + 24 = 7032
    // b14: 14000 + 1 + 14 + 24 = 14039
    // b15: 15000 + 1 + 15 + 24 = 15040
    // eq_ok: 1
    let want = -284 + 6215 + 7216 + 14164 + 15165 - 276 + 6031 + 7032 + 14039 + 15040 + 1;
    assert_4way("wave_o4b_small_parity", parity_src, &format!("int:{want}"))
}

#[test]
fn flat_map_inline_len_get_clif_collision_miss_and_rc_safety() -> TestRes {
    let clif_src = r#"
probe_map(m: Map(Utf8String, int), k: Utf8String) -> int {
  n = m.len;
  v = m.get(k) else #notFound -> -1;
  n + v
}

main() -> int {
  m = Map().set("alpha", 10).set("beta", 20);
  probe_map(m, "alpha")
}
"#;
    let clif = clif_of("wave_o4b_flat_map_clif", clif_src)?;
    assert!(
        clif.contains("uload8.i64 notrap aligned")
            && clif.contains("iconst.i64 22")
            && clif.contains("uload32.i64 notrap aligned")
            && clif.contains("iconst.i64 40")
            && clif.contains("cold:"),
        "expected inline FlatMap header/slot fast path with cold fallback in CLIF:\n{clif}"
    );
    assert!(
        clif.contains("0x7fff_ffff_ffff_fffe") && clif.contains("store notrap aligned"),
        "expected inline non-atomic RC retain fast path in CLIF:\n{clif}"
    );

    // 4-way parity covering:
    // - empty map (cap == 0) len + #notFound
    // - Int keys (0, negative, positive, 80 keys forcing hash collisions / linear probe > 0)
    // - SmallString keys (0..=14 B) and heap-rope keys (> 14 B)
    // - Heap-allocated string values (> 14 B) testing inline non-atomic RC retain & live_objects == 0
    let parity_src = r#"
main() -> int {
  empty_m: Map(int, int) = Map();
  e_len = empty_m.len;
  e_miss = empty_m.get(0) else #notFound -> 42;

  im = loop i {
    initial .m: Map(int, int) = Map();
    while i < 80;
    k = i - 40;
    m' = m.set(k, k * 3 + 1);
  }.m;

  int_sum = loop i {
    initial .acc = 0;
    while i < 80;
    k = i - 40;
    v = im.get(k) else #notFound -> -99999;
    acc' = acc + v;
  }.acc;
  int_miss = im.get(999) else #notFound -> 7;

  sm = Map()
    .set("", "heap_value_payload_exceeds_fourteen_bytes_00")
    .set("k", "heap_value_payload_exceeds_fourteen_bytes_01")
    .set("abcdef", "heap_value_payload_exceeds_fourteen_bytes_02")
    .set("0123456789abcd", "heap_value_payload_exceeds_fourteen_bytes_03")
    .set("0123456789abcdef_long_key", "heap_value_payload_exceeds_fourteen_bytes_04");

  v0 = sm.get("") else #notFound -> "";
  v1 = sm.get("k") else #notFound -> "";
  v2 = sm.get("abcdef") else #notFound -> "";
  v3 = sm.get("0123456789abcd") else #notFound -> "";
  v4 = sm.get("0123456789abcdef_long_key") else #notFound -> "";
  sm_miss = sm.get("missing") else #notFound -> "x";

  e_len + e_miss + im.len + int_sum + int_miss + sm.len
    + v0.byte_len + v1.byte_len + v2.byte_len + v3.byte_len + v4.byte_len
    + sm_miss.byte_len
}
"#;
    // int_sum = sum_{k=-40}^{39} (3k + 1) = 3*(-40) + 80 = -40
    // e_len(0) + e_miss(42) + im.len(80) + int_sum(-40) + int_miss(7) + sm.len(5)
    // + 5 * 44 (220) + 1 = 315
    assert_4way("wave_o4b_flat_map_parity", parity_src, "int:315")
}

#[test]
fn egraph_subdag_inside_theta_and_gamma_certified_and_negative_controls() -> TestRes {
    // 1. Positive control: redundant pure scalar sub-DAGs inside BOTH a Theta loop
    //    and a Gamma conditional branch must be discovered, saturated, independently
    //    certified at Grade::Proved, spliced, and pass 4-way differential parity.
    let subdag_src = r#"
loop_and_branch(n: int, flag: bool) -> int {
  base = loop i {
    initial .acc = 0;
    while i < n;
    t = ((acc + 0) * 1) + ((i + 1) - 1) + bitXor(i, i);
    acc' = t;
  }.acc;
  if flag {
    ((base + 10) - 10) + (0 * n) + 5
  } else {
    ((base + 0) * 1) - (0 * n) + 3
  }
}

main() -> int = loop_and_branch(10, true) + loop_and_branch(10, false);
"#;
    let unit = compile_source("wave_o4b_subdag_pos", subdag_src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "compile errors: {:?}",
        unit.diagnostics.as_slice()
    );
    assert!(
        unit.middle_end
            .as_ref()
            .is_some_and(|m| m.egraph_funcs >= 1)
            && !unit.egraph_certs.is_empty(),
        "expected egraph_pass to converge pure sub-DAGs inside Theta/Gamma: {:?}",
        unit.middle_end
    );
    for cert in &unit.egraph_certs {
        assert_eq!(
            cert.verify_report.grade,
            Grade::Proved,
            "sub-DAG cert for {} must be Grade::Proved",
            cert.func_name
        );
    }
    // sum(0..10) = 45; (45 + 5) + (45 + 3) = 98
    assert_4way("wave_o4b_subdag_pos_4way", subdag_src, "int:98")?;

    // 2. Negative control: @cryptosafe function with Theta loop preserves secret isolation.
    let cs_src = r#"
@cryptosafe
cs_loop(secret: int, n: int) -> int = loop i {
  initial .acc = secret;
  while i < n;
  acc' = bitXor(acc, i) + ((i + 0) * 1);
}.acc;

main() -> int = cs_loop(12345, 8);
"#;
    let cs_unit = compile_source("wave_o4b_subdag_cs", cs_src, CompileConfig::default())?;
    assert!(
        !cs_unit.has_errors(),
        "cryptosafe compile errors: {:?}",
        cs_unit.diagnostics.as_slice()
    );
    for cert in &cs_unit.egraph_certs {
        if cert.func_name == "cs_loop" {
            assert!(
                cert.is_cryptosafe,
                "cs_loop sub-DAG cert must preserve is_cryptosafe"
            );
            assert_eq!(cert.verify_report.grade, Grade::Proved);
        }
    }
    let cs_rep = verify_differential("wave_o4b_subdag_cs_4way", cs_src, &OracleConfig::default())?;
    assert_eq!(cs_rep.kernel_canonical, cs_rep.jit_post_pe_canonical);
    assert_eq!(cs_rep.jit_post_pe_canonical, cs_rep.aot_canonical);

    // 3. Negative control: strict IEEE-754 f64 loop must NEVER reassociate floats.
    // (1e16 + 1.0) - 1e16 == 0.0 in IEEE-754, whereas 1e16 + (1.0 - 1e16) == 1.0.
    let fp_src = r#"
ieee_loop(n: int) -> f64 = loop i {
  initial .acc = 0.0;
  while i < n;
  big = 10000000000000000.0;
  step = (big + 1.0) - big;
  acc' = acc + step;
}.acc;

main() -> f64 = ieee_loop(5);
"#;
    let fp_unit = compile_source("wave_o4b_subdag_fp", fp_src, CompileConfig::default())?;
    assert!(
        !fp_unit.has_errors(),
        "fp compile errors: {:?}",
        fp_unit.diagnostics.as_slice()
    );
    for cert in &fp_unit.egraph_certs {
        if cert.func_name == "ieee_loop" {
            assert_eq!(
                cert.rule_merges, 0,
                "strict IEEE-754 float sub-DAG must undergo 0 algebraic rule merges"
            );
        }
    }
    assert_4way("wave_o4b_subdag_fp_4way", fp_src, "f64:0x0000000000000000")
}

#[test]
fn selfhost_subdag_runtime_parity() -> Result<(), Box<dyn Error>> {
    let glue = r#"
import opt.egraph.zir_bridge.subdag.{subdag_config_default};
main() -> int = subdag_config_default().max_subdag_nodes;
"#;
    assert_eq!(
        opt_helpers::run_staged_jit("wave_o4b_subdag_sh", glue)?,
        "128"
    );
    Ok(())
}
