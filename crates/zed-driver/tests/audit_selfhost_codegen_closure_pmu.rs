//! Pre-Retirement §9.1 Full Closure & Lockstep Mirror Audit Suite for `zed/selfhost/codegen/**`:
//! - 4-way `< 1 MB` stripped ELF parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`)
//!   covering `#132` (`ByteScanPred::AsciiOnly`, `@cryptosafe` guards, hoisted `BytesLen`/`StrByteLen`),
//!   `#112` (`SmallStr`/`SmallBytes` 112-bit register slice), `#113` (3-deep branchless `select` + Lemire
//!   `fastmod`), Perceus `RC=1` `.set` (`-> []`) / `.pop()` DFS, and linear `.concat(sep)` formatting.
//! - Release ZIR constant-map folding audit (`0` residual `MapMake`/`MapGet` on singleton-key config maps).
//! - Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, SyntaxMode, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{FuncId, NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_AUDIT_CLOSURE: &str = r#"
local STR_SCAN_CFG = {
  #simdByteScanLanes -> 16,
  #swarByteScanLanes -> 8,
  #asciiHighBitMask -> 128,
  #asciiPrintableMin -> 32,
  #asciiPrintableMax -> 126,
  #jsonQuoteByte -> 34,
  #jsonBackslashByte -> 92,
};

local SMALL_SLICE_CFG = {
  #smallInlineMaxCap -> 14,
  #smallWordBits -> 112,
};

type ByteScanPred = #asciiOnly | #jsonPlain | #asciiPrintable | #notByte(int);

is_special_byte(pred: ByteScanPred, b: int) -> bool = match pred {
  #asciiOnly -> b >= STR_SCAN_CFG[#asciiHighBitMask],
  #jsonPlain -> b < STR_SCAN_CFG[#asciiPrintableMin]
    || b == STR_SCAN_CFG[#jsonQuoteByte]
    || b == STR_SCAN_CFG[#jsonBackslashByte],
  #asciiPrintable -> b < STR_SCAN_CFG[#asciiPrintableMin]
    || b > STR_SCAN_CFG[#asciiPrintableMax],
  #notByte(needle) -> b == needle,
};

can_inline_small_slice(cs: bool, small: bool, len: int, lo: int, hi: int) -> bool = !cs
  && small
  && len >= 0
  && len <= SMALL_SLICE_CFG[#smallInlineMaxCap]
  && lo >= 0
  && lo <= hi
  && hi <= len;

can_hoist_safe(inv: bool, uses_idx: bool, cnt: int, is_cs: bool) -> bool =
  !is_cs && inv && uses_idx && cnt < STR_SCAN_CFG[#swarByteScanLanes];

clamp3_select(x: int, lo: int, mid: int, hi: int) -> int =
  if x < lo { lo } else if x < mid { mid } else if x > hi { hi } else { x };

rc1_dfs_pop_and_set(n: int[0..=200000]) -> int {
  init = loop i {
    initial .arr: [int] = [];
    while i < n;
    arr' = arr.push(0);
  }.arr;
  st = loop i {
    initial .arr = init;
    while i < n;
    arr' = arr.set(i, (i * 7 + 3) mod 97) else #outOfBounds -> [];
  }.arr;
  stk0 = loop i {
    initial .s: [int] = [];
    while i < n;
    s' = s.push(st[i] else #outOfBounds -> 0);
  }.s;
  loop {
    initial .stk = stk0;
    initial .acc = 0;
    while stk.len > 0;
    (rest, v) = stk.pop() else #empty -> ([], 0);
    stk' = rest;
    acc' = (acc + v) mod 1000003;
  }.acc
}

linear_concat_join(n: int[0..=200000]) -> int {
  parts = loop i {
    initial .out: [Utf8String] = [];
    while i < n;
    tok = if (i mod 2) == 0 then "ab" else "cd";
    out' = out.push(tok);
  }.out;
  joined = parts.concat(",");
  joined.byte_len
}

ascii_scan_hoisted(s: Utf8String, reps: int[0..=100000]) -> int = loop r {
  initial .acc = 0;
  while r < reps;
  inner = loop i {
    initial .cnt = 0;
    while i < s.byte_len;
    b = s.byte_at(i) else #outOfBounds -> 0;
    cnt' = if is_special_byte(#asciiOnly, b) { cnt + b } else { cnt + 1 };
  }.cnt;
  acc' = (acc + inner) mod 1000003;
}.acc;

@cryptosafe
cs_gate_probe(bs: Bytes, s: Utf8String) -> int {
  b0 = bs[0] else #outOfBounds -> 0;
  s0 = s.byte_at(0) else #outOfBounds -> 0;
  bl = bs.len;
  sl = s.byte_len;
  ok_h = if can_hoist_safe(true, true, 0, true) then 1 else 0;
  ok_s = if can_inline_small_slice(true, true, 14, 2, 10) then 1 else 0;
  b0 + s0 + bl + sl + ok_h + ok_s
}

main() -> int {
  ascii_hits = loop b {
    initial .c = 0;
    while b < 256;
    c' = c + (if is_special_byte(#asciiOnly, b) then 1 else 0);
  }.c;
  sl_ok = if can_inline_small_slice(false, true, 14, 2, 10) then 100 else 0;
  sl_cs = if can_inline_small_slice(true, true, 14, 2, 10) then 1000 else 0;
  h_ok = if can_hoist_safe(true, true, 3, false) then 10 else 0;
  h_cs = if can_hoist_safe(true, true, 3, true) then 10000 else 0;
  cmov = clamp3_select(-5, 0, 10, 50) + clamp3_select(25, 0, 10, 50) + clamp3_select(99, 0, 10, 50);
  dfs = rc1_dfs_pop_and_set(64);
  cat = linear_concat_join(64);
  scan = ascii_scan_hoisted("hello_world_0123456789", 2) + ascii_scan_hoisted("café-🚀", 2);
  cs = cs_gate_probe(Bytes(1, 2, 3, 4), "abcd");
  ascii_hits + sl_ok + sl_cs + h_ok + h_cs + cmov + dfs + cat + scan + cs
}
"#;

fn compile_at(tag: &str, src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::at(level), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == sym).then_some(fid))
        .ok_or_else(|| format!("missing func `{name}`").into())
}

#[test]
fn p91_4way_parity_selfhost_mirrors_and_rc_unique() -> TestRes {
    let rep = verify_differential_with_mode(
        "audit_selfhost_codegen_closure_4way",
        SRC_AUDIT_CLOSURE,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    eprintln!(
        "[p91-4way] canonical={} aot_size={} B",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn p91_release_zir_const_map_folds_to_zero_residual() -> TestRes {
    let rel = compile_at("p91_const_map", SRC_AUDIT_CLOSURE, MiddleEndLevel::Release)?;
    let res = rel.residual().ok_or("missing release residual")?;
    let (mut map_make, mut map_get) = (0usize, 0usize);
    for (_, node) in res.residual_module.nodes.iter_enumerated() {
        match node.kind {
            NodeKind::Prim(PrimOp::MapMake) => map_make += 1,
            NodeKind::Prim(PrimOp::MapGet) => map_get += 1,
            _ => {}
        }
    }
    assert_eq!(map_make, 0, "expected 0 residual MapMake in Release ZIR");
    assert_eq!(map_get, 0, "expected 0 residual MapGet in Release ZIR");
    Ok(())
}

#[test]
fn p91_core0_pmu_linear_concat_and_ascii_scan_1x_to_8x() -> TestRes {
    let rel = compile_at("p91_pmu_rel", SRC_AUDIT_CLOSURE, MiddleEndLevel::Release)?;
    let rel_res = rel.residual().ok_or("missing rel residual")?;
    let jit = JitModule::compile(
        &rel_res.residual_module,
        &rel_res.residual_rc_plan,
        JitConfig {
            atoms: rel.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;

    let f_scan = find_func(&rel, "ascii_scan_hoisted")?;
    let f_dfs = find_func(&rel, "rc1_dfs_pop_and_set")?;
    let f_cat = find_func(&rel, "linear_concat_join")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let ascii_str = "selfhost_codegen_audit_ascii_payload_0123456789_".repeat(12);
    let str_word = ctx.heap.alloc_rope_str_owned(&ascii_str)?;
    let mut call_err: Option<String> = None;

    // 1. Hoisted AsciiOnly scan loop: O(n) scaling + 0 steady-state heap allocations
    let scan_rep = check_scaling(
        "p91_ascii_scan_hoisted_1x_to_8x",
        32,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| match jit.call_func_owned(f_scan, &mut ctx, &[&str_word, arg]) {
            Ok(out) => {
                let v = out.as_int().unwrap_or(0);
                if let Err(e) = ctx.heap.release(out) {
                    call_err = Some(e.to_string());
                }
                black_box(v)
            }
            Err(e) => {
                call_err = Some(e.to_string());
                0
            }
        },
    )?;
    if let Some(err) = call_err.take() {
        return Err(err.into());
    }
    scan_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    scan_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        scan_rep.work_ratio <= PREFERRED_RATIO,
        "scan work_ratio {:.2}x > {PREFERRED_RATIO}x",
        scan_rep.work_ratio
    );
    eprintln!("[p91-pmu] ascii_scan_hoisted={scan_rep:?}");
    ctx.heap.release(str_word)?;
    assert_eq!(ctx.heap.live_objects(), 0, "leaked objects after scan");

    // 2. RC=1 `.set(... -> [])` + `.pop()` DFS loop: O(n) scaling
    let dfs_rep = check_scaling(
        "p91_rc1_dfs_pop_and_set_1x_to_8x",
        256,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| match jit.call_func_owned(f_dfs, &mut ctx, &[arg]) {
            Ok(out) => {
                let v = out.as_int().unwrap_or(0);
                if let Err(e) = ctx.heap.release(out) {
                    call_err = Some(e.to_string());
                }
                black_box(v)
            }
            Err(e) => {
                call_err = Some(e.to_string());
                0
            }
        },
    )?;
    if let Some(err) = call_err.take() {
        return Err(err.into());
    }
    dfs_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    dfs_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        dfs_rep.work_ratio <= PREFERRED_RATIO,
        "dfs work_ratio {:.2}x > {PREFERRED_RATIO}x",
        dfs_rep.work_ratio
    );
    eprintln!("[p91-pmu] rc1_dfs_pop_and_set={dfs_rep:?}");
    assert_eq!(ctx.heap.live_objects(), 0, "leaked objects after dfs");

    // 3. Linear `.concat(sep)` formatting loop: O(n) scaling
    let cat_rep = check_scaling(
        "p91_linear_concat_join_1x_to_8x",
        512,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| match jit.call_func_owned(f_cat, &mut ctx, &[arg]) {
            Ok(out) => {
                let v = out.as_int().unwrap_or(0);
                if let Err(e) = ctx.heap.release(out) {
                    call_err = Some(e.to_string());
                }
                black_box(v)
            }
            Err(e) => {
                call_err = Some(e.to_string());
                0
            }
        },
    )?;
    if let Some(err) = call_err.take() {
        return Err(err.into());
    }
    cat_rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    cat_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        cat_rep.work_ratio <= PREFERRED_RATIO,
        "concat work_ratio {:.2}x > {PREFERRED_RATIO}x",
        cat_rep.work_ratio
    );
    eprintln!("[p91-pmu] linear_concat_join={cat_rep:?}");
    assert_eq!(ctx.heap.live_objects(), 0, "leaked objects after concat");
    Ok(())
}

#[test]
fn p91_negative_controls_fail_closed() -> TestRes {
    let work_err = check_scaling(
        "p91_neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..(n as u64) {
                for j in 0..(n as u64) {
                    acc = acc.wrapping_add(i.wrapping_mul(j) ^ 0x5a5a);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(work_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {work_err:?}"
    );

    let alloc_rep = check_scaling(
        "p91_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let buf = vec![0u8; n * 64];
            black_box(buf.len())
        },
    )?;
    let alloc_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc_err:?}"
    );
    Ok(())
}
