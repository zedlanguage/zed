//! P0 Cranelift verifier regression, 4-way `< 1 MB` stripped ELF parity, and Core-0
//! hardware-PMU `1x -> 8x` scaling test for deeply nested `if/else` chains returning
//! owned `[int]`, `Bytes`, and `Record` values (`else #outOfBounds -> []` & early exits).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, verify_differential_with_mode,
};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

/// 4-, 8-, and 12-deep nested `if/else` chains returning owned `[int]` (modeled on
/// unrolled `rev_put_fixed64_at` / `rev_wrap_len_at` with `.set(...) else #outOfBounds -> []`
/// and early exits).
const NESTED_IF_INT_ARRAY_SRC: &str = r#"
local rev_put_4(buf: [int], pos: int, v: int) -> [int] =
  if pos < 4 { buf }
  else if v == 0 {
    b1: [int] = buf.set(pos - 1, 0) else #outOfBounds -> [];
    b1.set(pos - 2, 1) else #outOfBounds -> []
  } else if v == 1 {
    b1: [int] = buf.set(pos - 1, 10) else #outOfBounds -> [];
    b1.set(pos - 2, 11) else #outOfBounds -> []
  } else if v == 2 {
    b1: [int] = buf.set(pos - 1, 20) else #outOfBounds -> [];
    b1.set(pos - 2, 21) else #outOfBounds -> []
  } else {
    b1: [int] = buf.set(pos - 1, v) else #outOfBounds -> [];
    b2: [int] = b1.set(pos - 2, v + 1) else #outOfBounds -> [];
    b3: [int] = b2.set(pos - 3, v + 2) else #outOfBounds -> [];
    b3.set(pos - 4, v + 3) else #outOfBounds -> []
  };

local rev_put_fixed64_8(buf: [int], pos: int, v: int) -> [int] =
  if pos < 8 { buf }
  else if v == 0 { buf.set(pos - 1, 0) else #outOfBounds -> [] }
  else if v == 1 {
    b1: [int] = buf.set(pos - 1, 1) else #outOfBounds -> [];
    b1.set(pos - 2, 2) else #outOfBounds -> []
  } else if v == 2 {
    b1: [int] = buf.set(pos - 1, 3) else #outOfBounds -> [];
    b1.set(pos - 2, 4) else #outOfBounds -> []
  } else if v == 3 {
    b1: [int] = buf.set(pos - 1, 5) else #outOfBounds -> [];
    b1.set(pos - 2, 6) else #outOfBounds -> []
  } else if v == 4 {
    b1: [int] = buf.set(pos - 1, 7) else #outOfBounds -> [];
    b1.set(pos - 2, 8) else #outOfBounds -> []
  } else if v == 5 {
    b1: [int] = buf.set(pos - 1, 9) else #outOfBounds -> [];
    b1.set(pos - 2, 10) else #outOfBounds -> []
  } else if v == 6 {
    b1: [int] = buf.set(pos - 1, 11) else #outOfBounds -> [];
    b1.set(pos - 2, 12) else #outOfBounds -> []
  } else {
    b1: [int] = buf.set(pos - 1, bitAnd(v, 255)) else #outOfBounds -> [];
    b2: [int] = b1.set(pos - 2, bitAnd(shr(v, 8), 255)) else #outOfBounds -> [];
    b3: [int] = b2.set(pos - 3, bitAnd(shr(v, 16), 255)) else #outOfBounds -> [];
    b4: [int] = b3.set(pos - 4, bitAnd(shr(v, 24), 255)) else #outOfBounds -> [];
    b5: [int] = b4.set(pos - 5, bitAnd(shr(v, 32), 255)) else #outOfBounds -> [];
    b6: [int] = b5.set(pos - 6, bitAnd(shr(v, 40), 255)) else #outOfBounds -> [];
    b7: [int] = b6.set(pos - 7, bitAnd(shr(v, 48), 255)) else #outOfBounds -> [];
    b7.set(pos - 8, bitAnd(shr(v, 56), 255)) else #outOfBounds -> []
  };

local rev_wrap_len_12(buf: [int], pos: int, tag: int) -> [int] =
  if pos < 12 { buf }
  else if tag == 0 { buf.set(pos - 1, 100) else #outOfBounds -> [] }
  else if tag == 1 {
    b1: [int] = buf.set(pos - 1, 101) else #outOfBounds -> [];
    b1.set(pos - 2, 1) else #outOfBounds -> []
  } else if tag == 2 {
    b1: [int] = buf.set(pos - 1, 102) else #outOfBounds -> [];
    b1.set(pos - 2, 2) else #outOfBounds -> []
  } else if tag == 3 {
    b1: [int] = buf.set(pos - 1, 103) else #outOfBounds -> [];
    b1.set(pos - 2, 3) else #outOfBounds -> []
  } else if tag == 4 {
    b1: [int] = buf.set(pos - 1, 104) else #outOfBounds -> [];
    b1.set(pos - 2, 4) else #outOfBounds -> []
  } else if tag == 5 {
    b1: [int] = buf.set(pos - 1, 105) else #outOfBounds -> [];
    b1.set(pos - 2, 5) else #outOfBounds -> []
  } else if tag == 6 {
    b1: [int] = buf.set(pos - 1, 106) else #outOfBounds -> [];
    b1.set(pos - 2, 6) else #outOfBounds -> []
  } else if tag == 7 {
    b1: [int] = buf.set(pos - 1, 107) else #outOfBounds -> [];
    b1.set(pos - 2, 7) else #outOfBounds -> []
  } else if tag == 8 {
    b1: [int] = buf.set(pos - 1, 108) else #outOfBounds -> [];
    b1.set(pos - 2, 8) else #outOfBounds -> []
  } else if tag == 9 {
    b1: [int] = buf.set(pos - 1, 109) else #outOfBounds -> [];
    b1.set(pos - 2, 9) else #outOfBounds -> []
  } else if tag == 10 {
    b1: [int] = buf.set(pos - 1, 110) else #outOfBounds -> [];
    b1.set(pos - 2, 10) else #outOfBounds -> []
  } else {
    b1: [int] = buf.set(pos - 1, 111) else #outOfBounds -> [];
    b2: [int] = b1.set(pos - 2, 11) else #outOfBounds -> [];
    b2.set(pos - 3, tag) else #outOfBounds -> []
  };

local sum_arr(xs: [int]) -> int = loop i {
  initial acc = 0;
  while i < xs.len;
  v = xs[i] else #outOfBounds -> 0;
  acc' = acc + v;
  acc'
};

bench_nested_int_arr(n: int) -> int {
  seed = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  fin = loop i {
    initial buf = seed;
    while i < n;
    b1 = rev_put_4(buf, 16, bitAnd(i, 3));
    b2 = rev_put_fixed64_8(b1, 12, bitAnd(i, 7));
    buf' = rev_wrap_len_12(b2, 12, bitAnd(i, 15));
    buf'
  };
  sum_arr(fin)
}

main() -> int = bench_nested_int_arr(26);
"#;

/// 4-, 8-, and 12-deep nested `if/else` chains returning owned `Bytes` values with
/// early exits.
const NESTED_IF_BYTES_SRC: &str = r#"
local put_bytes_4(b: Bytes, k: int) -> Bytes =
  if k < 0 { b }
  else if k == 0 { b ++ Bytes(1, 2) }
  else if k == 1 { b ++ Bytes(3, 4) }
  else if k == 2 { b ++ Bytes(5, 6) }
  else { b ++ Bytes(7, 8) };

local put_bytes_8(b: Bytes, k: int) -> Bytes =
  if k < 0 { b }
  else if k == 0 { b ++ Bytes(10) }
  else if k == 1 { b ++ Bytes(11) }
  else if k == 2 { b ++ Bytes(12) }
  else if k == 3 { b ++ Bytes(13) }
  else if k == 4 { b ++ Bytes(14) }
  else if k == 5 { b ++ Bytes(15) }
  else if k == 6 { b ++ Bytes(16) }
  else { b ++ Bytes(17) };

local put_bytes_12(b: Bytes, k: int) -> Bytes =
  if k < 0 { b }
  else if k == 0 { b ++ Bytes(1) }
  else if k == 1 { b ++ Bytes(2) }
  else if k == 2 { b ++ Bytes(3) }
  else if k == 3 { b ++ Bytes(4) }
  else if k == 4 { b ++ Bytes(5) }
  else if k == 5 { b ++ Bytes(6) }
  else if k == 6 { b ++ Bytes(7) }
  else if k == 7 { b ++ Bytes(8) }
  else if k == 8 { b ++ Bytes(9) }
  else if k == 9 { b ++ Bytes(10) }
  else if k == 10 { b ++ Bytes(11) }
  else { b ++ Bytes(12) };

local checksum_bytes(b: Bytes) -> int = loop i {
  initial acc = 0;
  while i < b.len;
  v = b[i] else #outOfBounds -> 0;
  acc' = acc + v;
  acc'
};

local run_bytes_chain(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  b1 = put_bytes_4(Bytes(1, 2), bitAnd(i, 3) - 1);
  b2 = put_bytes_8(b1, bitAnd(i, 7) - 1);
  b3 = put_bytes_12(b2, bitAnd(i, 15) - 1);
  acc' = acc + checksum_bytes(b3);
  acc'
};

main() -> int = run_bytes_chain(18);
"#;

/// 4-, 8-, and 12-deep nested `if/else` chains returning owned `Record` containing
/// `[int]` mutated via `.set(...) else #outOfBounds -> []` and early exits.
const NESTED_IF_RECORD_SRC: &str = r#"
type BufRec = { buf: [int], pos: int, tag: int };

local step_rec_4(st: BufRec, k: int) -> BufRec =
  if st.pos < 4 { st }
  else if k == 0 {
    b1: [int] = st.buf.set(0, 10) else #outOfBounds -> [];
    { buf: b1, pos: st.pos, tag: 0 }
  } else if k == 1 {
    b1: [int] = st.buf.set(0, 20) else #outOfBounds -> [];
    b2: [int] = b1.set(1, 21) else #outOfBounds -> [];
    { buf: b2, pos: st.pos, tag: 1 }
  } else if k == 2 {
    b1: [int] = st.buf.set(0, 30) else #outOfBounds -> [];
    b2: [int] = b1.set(1, 31) else #outOfBounds -> [];
    { buf: b2, pos: st.pos, tag: 2 }
  } else {
    b1: [int] = st.buf.set(0, 40) else #outOfBounds -> [];
    b2: [int] = b1.set(1, 41) else #outOfBounds -> [];
    { buf: b2, pos: st.pos, tag: 3 }
  };

local step_rec_8(st: BufRec, k: int) -> BufRec =
  if st.pos < 4 { st }
  else if k == 0 { { buf: st.buf.set(1, 1) else #outOfBounds -> [], pos: st.pos, tag: 10 } }
  else if k == 1 { { buf: st.buf.set(1, 2) else #outOfBounds -> [], pos: st.pos, tag: 11 } }
  else if k == 2 { { buf: st.buf.set(1, 3) else #outOfBounds -> [], pos: st.pos, tag: 12 } }
  else if k == 3 { { buf: st.buf.set(1, 4) else #outOfBounds -> [], pos: st.pos, tag: 13 } }
  else if k == 4 { { buf: st.buf.set(1, 5) else #outOfBounds -> [], pos: st.pos, tag: 14 } }
  else if k == 5 { { buf: st.buf.set(1, 6) else #outOfBounds -> [], pos: st.pos, tag: 15 } }
  else if k == 6 { { buf: st.buf.set(1, 7) else #outOfBounds -> [], pos: st.pos, tag: 16 } }
  else {
    b1: [int] = st.buf.set(1, 8) else #outOfBounds -> [];
    b2: [int] = b1.set(2, 9) else #outOfBounds -> [];
    { buf: b2, pos: st.pos, tag: 17 }
  };

local step_rec_12(st: BufRec, k: int) -> BufRec =
  if st.pos < 4 { st }
  else if k == 0 { { buf: st.buf.set(2, 100) else #outOfBounds -> [], pos: st.pos, tag: 20 } }
  else if k == 1 { { buf: st.buf.set(2, 101) else #outOfBounds -> [], pos: st.pos, tag: 21 } }
  else if k == 2 { { buf: st.buf.set(2, 102) else #outOfBounds -> [], pos: st.pos, tag: 22 } }
  else if k == 3 { { buf: st.buf.set(2, 103) else #outOfBounds -> [], pos: st.pos, tag: 23 } }
  else if k == 4 { { buf: st.buf.set(2, 104) else #outOfBounds -> [], pos: st.pos, tag: 24 } }
  else if k == 5 { { buf: st.buf.set(2, 105) else #outOfBounds -> [], pos: st.pos, tag: 25 } }
  else if k == 6 { { buf: st.buf.set(2, 106) else #outOfBounds -> [], pos: st.pos, tag: 26 } }
  else if k == 7 { { buf: st.buf.set(2, 107) else #outOfBounds -> [], pos: st.pos, tag: 27 } }
  else if k == 8 { { buf: st.buf.set(2, 108) else #outOfBounds -> [], pos: st.pos, tag: 28 } }
  else if k == 9 { { buf: st.buf.set(2, 109) else #outOfBounds -> [], pos: st.pos, tag: 29 } }
  else if k == 10 { { buf: st.buf.set(2, 110) else #outOfBounds -> [], pos: st.pos, tag: 30 } }
  else {
    b1: [int] = st.buf.set(2, 111) else #outOfBounds -> [];
    b2: [int] = b1.set(3, 112) else #outOfBounds -> [];
    { buf: b2, pos: st.pos, tag: 31 }
  };

local run_rec_chain(n: int) -> int {
  seed: BufRec = { buf: [0, 0, 0, 0], pos: 4, tag: 0 };
  fin = loop i {
    initial st = seed;
    while i < n;
    s1 = step_rec_4(st, bitAnd(i, 3));
    s2 = step_rec_8(s1, bitAnd(i, 7));
    st' = step_rec_12(s2, bitAnd(i, 15));
    st'
  };
  early = step_rec_12({ buf: [1, 2, 3, 4], pos: 2, tag: 5 }, 3);
  v0 = fin.buf[0] else #outOfBounds -> 0;
  v1 = fin.buf[1] else #outOfBounds -> 0;
  v2 = fin.buf[2] else #outOfBounds -> 0;
  v3 = fin.buf[3] else #outOfBounds -> 0;
  v0 + v1 + v2 + v3 + fin.tag + early.tag
}

main() -> int = run_rec_chain(18);
"#;

fn run_cfg(use_residual: bool, opt_level: OptLevel, enable_proof_opts: bool) -> RunConfig {
    RunConfig {
        use_residual,
        opt_level,
        enable_proof_opts,
        ..RunConfig::default()
    }
}

fn verify_case_4way(name: &str, src: &str) -> TestRes {
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    let mut expected: Option<String> = None;
    for cfg in [
        run_cfg(false, OptLevel::Fast, false),
        run_cfg(true, OptLevel::Fast, false),
        run_cfg(false, OptLevel::Speed, true),
        run_cfg(true, OptLevel::Speed, true),
    ] {
        let out = run_jit(&unit, &cfg, None)?;
        assert_eq!(out.live_objects, 0, "{name} leaked under {cfg:?}");
        if let Some(exp) = &expected {
            assert_eq!(&out.canonical, exp, "{name} mismatch under {cfg:?}");
        } else {
            expected = Some(out.canonical);
        }
    }

    let diff = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
    let exp = expected.as_deref().unwrap_or("");
    assert_eq!(
        [
            diff.kernel_canonical.as_str(),
            diff.jit_pre_pe_canonical.as_str(),
            diff.jit_post_pe_canonical.as_str(),
            diff.aot_canonical.as_str(),
        ],
        [exp; 4]
    );
    assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let elf_p = std::env::temp_dir().join(format!("zed_{name}_{}.bin", std::process::id()));
    let _ = fs::remove_file(&elf_p);
    let mut bcfg = BuildConfig::new(elf_p.clone());
    bcfg.strip = true;
    let _ = build_aot(&unit, &bcfg)?;
    let bytes = fs::read(&elf_p)?;
    let _ = fs::remove_file(&elf_p);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());
    eprintln!(
        "[nested_if_4way] {name} canonical={} stripped_elf={} B debug_bytes={} live_objects=0",
        diff.aot_canonical, audit.total_bytes, audit.debug_bytes
    );
    Ok(())
}

#[test]
fn nested_if_owned_int_array_4way_parity() -> TestRes {
    verify_case_4way("nested_if_int_arr", NESTED_IF_INT_ARRAY_SRC)
}

#[test]
fn nested_if_owned_bytes_4way_parity() -> TestRes {
    verify_case_4way("nested_if_bytes", NESTED_IF_BYTES_SRC)
}

#[test]
fn nested_if_owned_record_4way_parity() -> TestRes {
    verify_case_4way("nested_if_record", NESTED_IF_RECORD_SRC)
}

#[test]
fn nested_if_owned_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let unit = compile_source_with_mode(
        "nested_if_pmu",
        NESTED_IF_INT_ARRAY_SRC,
        CompileConfig::default(),
        DotAssign,
    )?;
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some("bench_nested_int_arr"))
        .map(|(id, _)| id)
        .ok_or("missing bench_nested_int_arr")?;

    let mut ctx = RtContext::default();
    let rep = check_scaling(
        "bench_nested_int_arr",
        64,
        512,
        |n| n,
        |&n| {
            let arg = OwnedWord::int(i64::try_from(n).unwrap_or(64));
            if let Ok(out) = jit.call_func_owned(fid, &mut ctx, &[&arg]) {
                let _ = (
                    black_box(out.as_ref(&ctx.heap).is_ok()),
                    ctx.heap.release(out),
                );
            }
            let _ = ctx.heap.release(arg);
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    eprintln!(
        "[nested_if_pmu] {} {:?} {:.2}x ({}->{}) b={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} {:.2}x",
        rep.name,
        rep.work_ratio
    );

    let neg_super = check_scaling(
        "nested_if_neg_super",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(
        neg_super,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_sub = check_scaling(
        "nested_if_neg_sub",
        64,
        512,
        |n| n,
        |&_n| {
            let mut x = 0x9e37_79b9_7f4a_7c15u64;
            for _ in 0..64 {
                x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
            }
            black_box(x);
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Linear { min_ratio: 2.0 }),
        Err(BenchError::WorkBelowMinimum { .. })
    ));

    let neg_alloc = check_scaling(
        "nested_if_neg_alloc",
        64,
        512,
        |n| n,
        |&n| {
            black_box((0..n as u64).collect::<Vec<u64>>().len());
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
