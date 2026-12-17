//! Wave P2 differential parity, adversarial soundness, CLIF inspection, and AOT ELF tests
//! for guarded `FusedElse` (`Shr`/`Shl`/`Add`/`Sub`), `HOT_HELPER_MAX_NODES = 256`,
//! straight-line `FlatI64`/`FlatF64` chain forwarding, and `ObjTag::BytesBuf` fast paths.

#![forbid(unsafe_code)]

use std::error::Error;
use std::process::Command;

use zed_codegen::{
    AotConfig, AtomTable, JitConfig, JitModule, LinkConfig, OptLevel, dump_module_clif,
    emit_module_object, link_executable,
};
use zed_intern::Interner;
use zed_rt::RtContext;
use zed_span::SourceMap;

type TestRes = Result<(), Box<dyn Error>>;

const STACK_LIMIT: u32 = 64 * 1024;

fn elaborate_src(
    tag: &str,
    src: &str,
) -> Result<(zed_check::ElaboratedUnit, Interner, AtomTable), Box<dyn Error>> {
    let mut sources = SourceMap::new();
    let fid = sources.add_file(format!("{tag}.zed"), src.to_owned())?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(fid, src, &mut interner);
    assert!(
        p.errors.is_empty() && !r.has_errors() && !t.has_errors(),
        "{tag}: check failed: parse={:?} resolve={:?} type={:?}",
        p.errors,
        r.errors,
        t.diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    Ok((elab, interner, atoms))
}

fn eval_jit_i64(
    elab: &zed_check::ElaboratedUnit,
    interner: &mut Interner,
    atoms: AtomTable,
    enable_proof_opts: bool,
) -> Result<i64, Box<dyn Error>> {
    let main_sym = interner.intern("main");
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts,
            atoms,
        },
    )?;
    let mut rt = RtContext::new(STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut rt, &[])?;
    let val = out.as_int().ok_or("expected integer return from main")?;
    assert_eq!(rt.heap.live_objects(), 0, "JIT heap leak");
    Ok(val)
}

fn check_3way_i64(tag: &str, src: &str, expected: i64) -> TestRes {
    let (elab, mut interner, atoms) = elaborate_src(tag, src)?;
    let main_sym = interner.intern("main");
    let kv = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
    let zed_kernel::Value::Int(ref ki) = kv else {
        return Err(format!("{tag}: expected Int, got {kv:?}").into());
    };
    assert_eq!(ki.to_i64(), Some(expected), "{tag}: kernel mismatch");
    let pre = eval_jit_i64(&elab, &mut interner, atoms, false)?;
    let post = eval_jit_i64(&elab, &mut interner, atoms, true)?;
    assert_eq!(pre, expected, "{tag}: Pre-PE JIT mismatch");
    assert_eq!(post, expected, "{tag}: Post-PE JIT mismatch");
    Ok(())
}

fn check_4way_aot_i64(tag: &str, src: &str, expected: i64) -> TestRes {
    check_3way_i64(tag, src, expected)?;
    let (elab, _interner, atoms) = elaborate_src(tag, src)?;
    let tmp = std::env::temp_dir().join(format!("zed_p2_{tag}_{}", std::process::id()));
    std::fs::create_dir_all(&tmp)?;
    let exe = tmp.join(tag);
    let cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
        emit_dwarf: false,
        emit_main: true,
        ..AotConfig::default()
    };
    let obj = emit_module_object(&elab.module, &elab.rc_plan, None, None, &cfg)?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe))?;
    let _ = Command::new("strip").arg(&linked.path).status();
    let elf_size = std::fs::metadata(&linked.path)?.len();
    assert!(
        elf_size < 1_048_576,
        "{tag}: stripped AOT ELF too large: {elf_size} bytes"
    );
    let nm = Command::new("nm").arg("-C").arg(&exe).output();
    if let Ok(out) = nm {
        let syms = String::from_utf8_lossy(&out.stdout);
        for forbidden in ["cranelift", "zed_check", "zed_kernel", "zed_parse"] {
            assert!(
                !syms.contains(forbidden),
                "{tag}: compiler symbol `{forbidden}` leaked into AOT ELF"
            );
        }
    }
    let run = Command::new(&exe).output()?;
    let _ = std::fs::remove_dir_all(&tmp);
    assert!(run.status.success(), "{tag}: AOT binary exited non-zero");
    let stdout = String::from_utf8_lossy(&run.stdout).trim().to_owned();
    assert_eq!(
        stdout,
        format!("int:{expected}"),
        "{tag}: AOT stdout mismatch"
    );
    Ok(())
}

#[test]
fn fused_else_guarded_shr_shl_add_sub_and_overflow_parity() -> TestRes {
    let src = r#"
rev_put_fixed32(b0: [int], base: int, v: int) -> [int] {
  b1 = b0.set(base, bitAnd(v, 255)) else #outOfBounds -> b0;
  b2 = b1.set(base + 1, bitAnd(shr(v, 8), 255)) else #outOfBounds -> b1;
  b3 = b2.set(base + 2, bitAnd(shr(v, 16), 255)) else #outOfBounds -> b2;
  b3.set(base + 3, bitAnd(shr(v, 24), 255)) else #outOfBounds -> b3
}

dyn_shift_set(b0: [int], base: int, v: int, sh: int[0..]) -> [int] {
  b1 = b0.set(base + 1, bitAnd(shr(v, sh), 255)) else #outOfBounds -> b0;
  b1.set(base - 1, bitAnd(shl(v, sh), 255)) else #outOfBounds -> b1
}

overflow_and_shift_edges(b0: [int], big: int, neg_big: int) -> [int] {
  b1 = b0.set(big + 1, 77) else #outOfBounds -> b0;
  b2 = b1.set(neg_big - 1, 88) else #outOfBounds -> b1;
  b3 = b2.set(0, bitAnd(shl(big, 4), 255)) else #outOfBounds -> b2;
  b3.set(1, bitAnd(shr(big, 65), 255)) else #outOfBounds -> b3
}

main() -> int {
  buf = [0, 0, 0, 0, 0, 0, 0, 0];
  b1 = rev_put_fixed32(buf, 2, 0x12345678);
  b2 = dyn_shift_set(b1, 1, 0x00AB, 4);
  b3 = overflow_and_shift_edges(b2, 9223372036854775807, -9223372036854775808);
  s0 = b3[0] else #outOfBounds -> 0;
  s1 = b3[1] else #outOfBounds -> 0;
  s2 = b3[2] else #outOfBounds -> 0;
  s3 = b3[3] else #outOfBounds -> 0;
  s4 = b3[4] else #outOfBounds -> 0;
  s5 = b3[5] else #outOfBounds -> 0;
  s0 + s1 * 10 + s2 * 100 + s3 * 1000 + s4 * 10000 + s5 * 100000
}
"#;
    // b1: [0, 0, 0x78, 0x56, 0x34, 0x12, 0, 0]
    // b2: base=1 -> b[2]=bitAnd(shr(0xAB,4),255)=0x0A=10, b[0]=bitAnd(shl(0xAB,4),255)=0xB0=176
    // b3: big+1 -> OOB (no change), neg_big-1 -> OOB (no change),
    //     b[0]=bitAnd(shl(i64::MAX,4),255)=0xF0=240, b[1]=bitAnd(shr(i64::MAX,65),255)=0
    // s0=240, s1=0, s2=10, s3=0x56=86, s4=0x34=52, s5=0x12=18
    let expected = 240 + 10 * 100 + 86 * 1000 + 52 * 10_000 + 18 * 100_000;
    check_4way_aot_i64("fused_else_guarded_ops", src, expected)
}

#[test]
fn straight_line_chain_forwarding_clif_and_adversarial_cow_dup() -> TestRes {
    let src = r#"
chain_i64(b0: [int], base: int, v: int) -> [int] {
  b1 = b0.set(base, bitAnd(v, 255)) else #outOfBounds -> b0;
  b2 = b1.set(base + 1, bitAnd(shr(v, 8), 255)) else #outOfBounds -> b1;
  b3 = b2.set(base + 2, bitAnd(shr(v, 16), 255)) else #outOfBounds -> b2;
  b4 = b3.set(base + 3, bitAnd(shr(v, 24), 255)) else #outOfBounds -> b3;
  b4
}

chain_f64(a0: [f64]) -> f64 {
  a1 = a0.set(0, 1.5) else #outOfBounds -> a0;
  a2 = a1.set(1, 2.5) else #outOfBounds -> a1;
  a3 = a2.set(2, 3.0) else #outOfBounds -> a2;
  x = a3[0] else #outOfBounds -> 0.0;
  y = a3[1] else #outOfBounds -> 0.0;
  z = a3[2] else #outOfBounds -> 0.0;
  x + y + z
}

adversarial_shared_cow() -> int {
  orig = [10, 20, 30, 40];
  updated = chain_i64(orig, 0, 0x04030201);
  // `orig` is still live here -> RC=2 on entry to `chain_i64` -> MUST CoW!
  o0 = orig[0] else #outOfBounds -> 0;
  o3 = orig[3] else #outOfBounds -> 0;
  u0 = updated[0] else #outOfBounds -> 0;
  u3 = updated[3] else #outOfBounds -> 0;
  o0 + o3 + u0 * 100 + u3 * 1000
}

adversarial_dup_mid_chain(b0: [int]) -> int {
  b1 = b0.set(0, 11) else #outOfBounds -> b0;
  b2 = b1.set(1, 22) else #outOfBounds -> b1;
  // Both `b1` and `b2` live -> `b1` is Dup'd, must NOT unsoundly mutate `b1`!
  x1 = b1[1] else #outOfBounds -> 0;
  x2 = b2[1] else #outOfBounds -> 0;
  x1 * 100 + x2
}

main() -> int {
  c = adversarial_shared_cow();
  d = adversarial_dup_mid_chain([1, 2, 3]);
  f = chain_f64([0.0, 0.0, 0.0]);
  c + d + (if f == 7.0 { 7 } else { 0 })
}
"#;
    // c = 10 + 40 + 1*100 + 4*1000 = 4150
    // d = 2*100 + 22 = 222
    // f = 7.0 -> 7
    check_3way_i64("straight_line_chain_adv", src, 4150 + 222 + 7)?;
    let (elab, _interner, atoms) = elaborate_src("straight_line_chain_clif", src)?;
    let clif = dump_module_clif(&elab.module, &elab.rc_plan, atoms, OptLevel::Speed, true)?;
    assert!(
        clif.contains("sadd_overflow"),
        "expected inline sadd_overflow in FusedElse prefix CLIF"
    );
    Ok(())
}

#[test]
fn bytes_buf_slice_small_bytes_fast_paths_and_oob_parity() -> TestRes {
    let src = r#"
sum_bytes_loop(bs: Bytes) -> int {
  n = bs.len;
  loop i {
    initial .acc = 0;
    while i < n;
    b0 = bs[i] else #outOfBounds -> 0;
    b1 = bs[i + 1] else #outOfBounds -> 0;
    acc' = acc + b0 + b1;
  }.acc
}

main() -> int {
  // SmallBytes (<= 14 bytes)
  sm = "hello".bytes();
  // Heap BytesBuf (> 14 bytes)
  buf = "0123456789abcdef0123456789ABCDEF".bytes();
  // Heap BytesSlice (sub-slice of BytesBuf)
  slc = buf.slice(4, 24);
  oob_sm = sm[99] else #outOfBounds -> 7;
  oob_buf = buf[99] else #outOfBounds -> 11;
  oob_slc = slc[99] else #outOfBounds -> 13;
  sm.len + buf.len + slc.len + sum_bytes_loop(sm) + sum_bytes_loop(buf) + sum_bytes_loop(slc)
    + oob_sm + oob_buf + oob_slc
}
"#;
    let (elab, mut interner, atoms) = elaborate_src("bytes_buf_4way", src)?;
    let main_sym = interner.intern("main");
    let kv = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
    let zed_kernel::Value::Int(ref ki) = kv else {
        return Err("expected Int from kernel".into());
    };
    let expected = ki.to_i64().ok_or("kernel Int did not fit i64")?;
    check_4way_aot_i64("bytes_buf_4way", src, expected)?;
    let clif = dump_module_clif(&elab.module, &elab.rc_plan, atoms, OptLevel::Speed, true)?;
    assert!(
        clif.contains("uload32") && clif.contains("uload8"),
        "expected inline BytesBuf uload32/uload8 fast path in CLIF"
    );
    Ok(())
}

#[test]
fn loop_hot_256_node_helper_unlocks_inline_fast_paths_in_large_module() -> TestRes {
    // Build a >2048-node module (prefer_inline_fast_path == false) with a ~90-node
    // codec helper called from a Theta loop; verify LoopHotFuncs (cap=256) unlocks inline ops.
    let mut src = String::from(
        r#"
codec_helper(b0: [int], base: int, v: int) -> [int] {
  b1 = b0.set(base, bitAnd(v, 255)) else #outOfBounds -> b0;
  b2 = b1.set(base + 1, bitAnd(shr(v, 8), 255)) else #outOfBounds -> b1;
  b3 = b2.set(base + 2, bitAnd(shr(v, 16), 255)) else #outOfBounds -> b2;
  b4 = b3.set(base + 3, bitAnd(shr(v, 24), 255)) else #outOfBounds -> b3;
  b5 = b4.set(base + 4, bitAnd(v, 127)) else #outOfBounds -> b4;
  b6 = b5.set(base + 5, bitAnd(shr(v, 7), 127)) else #outOfBounds -> b5;
  b7 = b6.set(base + 6, bitAnd(shr(v, 14), 127)) else #outOfBounds -> b6;
  b7.set(base + 7, bitAnd(shr(v, 21), 127)) else #outOfBounds -> b7
}
"#,
    );
    // Add 70 cold functions so total ZIR nodes > 2048 and funcs > 64.
    for i in 0..140 {
        src.push_str(&format!(
            concat!(
                "cold_{i}(x: int) -> int {{ a = x + {i}; b = a + 1; c = b + 2; ",
                "d = c + 3; e = d + 4; f = e + 5; g = f + 6; h = g + 7; h }}\n"
            ),
            i = i,
        ));
    }
    src.push_str(
        r#"
main() -> int {
  fin = loop i {
    initial .buf = [0, 0, 0, 0, 0, 0, 0, 0];
    while i < 16;
    buf' = codec_helper(buf, 0, 0x11223344 + i);
  }.buf;
  a = fin[0] else #outOfBounds -> 0;
  b = fin[3] else #outOfBounds -> 0;
  c = fin[7] else #outOfBounds -> 0;
  a + b * 100 + c * 10000
}
"#,
    );
    // Final iteration i=15 -> v = 0x11223353
    // a = 0x53 = 83, b = 0x11 = 17, c = (0x11223353 >> 21) & 127 = 9
    let v: i64 = 0x1122_3344 + 15;
    let expected = (v & 255) + ((v >> 24) & 255) * 100 + ((v >> 21) & 127) * 10000;
    check_3way_i64("loop_hot_256_large_mod", &src, expected)?;
    let (elab, _interner, atoms) = elaborate_src("loop_hot_256_clif", &src)?;
    assert!(
        elab.module.nodes.len() > 2048 && elab.module.funcs.len() > 64,
        "test fixture must exceed large-module cap (nodes={}, funcs={})",
        elab.module.nodes.len(),
        elab.module.funcs.len()
    );
    let clif = dump_module_clif(&elab.module, &elab.rc_plan, atoms, OptLevel::Speed, true)?;
    assert!(
        clif.contains("sadd_overflow"),
        "expected loop-hot 256-node helper to emit inline FusedElse fast paths in large module"
    );
    Ok(())
}

#[test]
fn guarded_prefix_all_ops_f64_chain_and_transitive_hot() -> TestRes {
    let src = r#"
guarded_i64_all(arr: [int], base: int, v: int, s: int[0..]) -> [int] {
  a1 = ({
    idx = base + 1;
    w = bitOr(bitXor(bitXor(255, shr(v, 8)), shl(v, 2)), 7);
    arr.set(idx, w)
  }) else #outOfBounds -> arr;
  ({
    idx = base - 1;
    w = bitAnd(shr(v, s), 255) + bitAnd(shl(v, s), 255);
    a1.set(idx, w)
  }) else #outOfBounds -> a1
}

guarded_f64_chain(arr: [f64], base: int, x: f64) -> [f64] {
  a1 = ({
    idx = base + 1;
    arr.set(idx, x)
  }) else #outOfBounds -> arr;
  ({
    idx = base + 2;
    a1.set(idx, x + 1.0)
  }) else #outOfBounds -> a1
}

leaf_hot(arr: [int], n: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    acc' = acc + (arr[i] else #outOfBounds -> 0);
  }.acc
}

mid_hot(arr: [int], n: int) -> int {
  leaf_hot(arr, n) + (arr[0] else #outOfBounds -> 0)
}

unswitched_guarded(arr: [int], i: int, n: int) -> [int] {
  if i >= n { arr } else {
    next = arr.set(i + 1, bitAnd(shr(i + 100, 1), 255)) else #outOfBounds -> arr;
    unswitched_guarded(next, i + 1, n)
  }
}

main() -> int {
  res = loop k {
    initial .a = [1, 1, 1, 1, 1, 1, 1, 1];
    initial .f = [1.5, 1.5, 1.5, 1.5, 1.5, 1.5, 1.5, 1.5];
    initial .total = 0;
    while k < 4;
    sh = if k == 3 { 70 } else { k + 1 };
    a' = guarded_i64_all(a, 2, 1025 + k * 13, sh);
    f' = guarded_f64_chain(f, 1, 2.5);
    total' = total + mid_hot(a', 4) + k;
  };
  fv = res.f[3] else #outOfBounds -> 0.0;
  fb = if fv > 3.0 { 1 } else { 0 };
  s_i = guarded_i64_all([5, 6, 7, 8, 9, 10], bitAnd(res.total, 1) + 1, 2049, 2);
  s_f = guarded_f64_chain([1.0, 2.0, 3.0, 4.0, 5.0], bitAnd(res.total, 1), 4.5);
  u = unswitched_guarded([0, 0, 0, 0, 0, 0], 0, 4);
  sfv = s_f[2] else #outOfBounds -> 0.0;
  p1 = (u[2] else #outOfBounds -> 0) + res.total + (res.a[1] else #outOfBounds -> 0);
  p2 = (res.a[3] else #outOfBounds -> 0) + fb + (s_i[2] else #outOfBounds -> 0);
  p1 + p2 + if sfv > 1.0 { 1 } else { 0 }
}
"#;
    let (elab, mut interner, atoms) = elaborate_src("guarded_prefix_all", src)?;
    let main_sym = interner.intern("main");
    let kv = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
    let zed_kernel::Value::Int(ref ki) = kv else {
        return Err(format!("expected Int, got {kv:?}").into());
    };
    let expected = ki.to_i64().ok_or("expected i64")?;
    let pre = eval_jit_i64(&elab, &mut interner, atoms, false)?;
    let post = eval_jit_i64(&elab, &mut interner, atoms, true)?;
    assert_eq!(pre, expected, "guarded_prefix Pre-PE mismatch");
    assert_eq!(post, expected, "guarded_prefix Post-PE mismatch");
    Ok(())
}
