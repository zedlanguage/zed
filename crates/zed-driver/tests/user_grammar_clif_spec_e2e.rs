//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) and Core-0
//! Hardware-PMU `1x -> 8x` scaling + fail-closed negative controls for direct-to-Cranelift
//! specialized lowering of constant `ZUG1` `struct ... grammar`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, OracleReport, SyntaxMode,
    compile_source_with_mode, verify_differential,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn assert_4way(tag: &str, source: &str, expected: &str) -> Result<OracleReport, Box<dyn Error>> {
    let rep = verify_differential(tag, source, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, expected, "{tag}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "{tag}: pre-PE mismatch");
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "{tag}: post-PE mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag}: AOT mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF size {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    Ok(rep)
}

#[test]
fn binary_log_frame_4way_parity_and_malformed_errors() -> TestRes {
    let src = r#"
struct LogFrame grammar {
    magic: u16 with endian(#big)
    level: u8
    flags: u8
    ts: u32 with endian(#little)
    code: u16 with endian(#big)
    val: u32 with endian(#little)
}

roundtrip(i: int) -> int {
    raw = LogFrame(
        magic: 43981,
        level: i mod 4,
        flags: 7,
        ts: 100000 + i,
        code: 200 + (i mod 50),
        val: i * 17,
    ).serializeBytes;
    f = LogFrame.parseBytes(raw)
        else #syntaxError(_) -> LogFrame(magic: 0, level: 0, flags: 0, ts: 0, code: 0, val: 0);
    f.magic + f.level + f.flags + f.ts + f.code + f.val
}

struct ShortRaw grammar { a: u8 b: u8 }

bad_len() -> int {
    short_raw = ShortRaw(a: 1, b: 2).serializeBytes;
    f = LogFrame.parseBytes(short_raw)
        else #syntaxError(_) -> LogFrame(magic: 99, level: 3, flags: 0, ts: 0, code: 0, val: 0);
    f.magic * 10 + f.level
}

main() -> (int, int) = (roundtrip(5), bad_len());
"#;
    let expected_rt = 43981 + 1 + 7 + 100005 + 205 + 85;
    let expected = format!("tuple:(int:{expected_rt},int:993)");
    assert_4way("binary_log_frame_4way", src, &expected)?;
    Ok(())
}

#[test]
fn binary_wide_frame_gt14_4way_parity() -> TestRes {
    let src = r#"
struct WideFrame grammar {
    bytes(0x7A, 0x65)
    a: i8
    b: i16 with endian(#little)
    c: i32 with endian(#big)
    d: i64 with endian(#little)
    flag: bool
}

main() -> int {
    raw = WideFrame(
        a: -12,
        b: -300,
        c: 70000,
        d: -900000,
        flag: true,
    ).serializeBytes;
    f = WideFrame.parseBytes(raw)
        else #syntaxError(_) -> WideFrame(a: 0, b: 0, c: 0, d: 0, flag: false);
    bonus = if f.flag { 1 } else { 0 };
    f.a + f.b + f.c + f.d + bonus
}
"#;
    let expected = format!("int:{}", -12 - 300 + 70000 - 900000 + 1);
    assert_4way("binary_wide_frame_gt14_4way", src, &expected)?;
    Ok(())
}

#[test]
fn text_struct_grammar_4way_parity_including_rope_concat_and_errors() -> TestRes {
    let src = r#"
type Word = Utf8String matching grammar { alpha+ };
type Num = Utf8String matching grammar { digit+ };

struct KvLine grammar {
    k: Word
    "="
    v: Num
}

parse_one(s: Utf8String) -> Utf8String {
    rec = KvLine.parseText(s) else #syntaxError(_) -> KvLine(k: "err", v: "0");
    rec.serializeText
}

main() -> (Utf8String, Utf8String, Utf8String) {
    a = parse_one("  alpha = 42 ");
    long_lhs = "abcdefghijklmno" ++ "pqrst";
    b = parse_one(long_lhs ++ "=" ++ "987654321012345");
    c = parse_one("");
    (a, b, c)
}
"#;
    assert_4way(
        "text_struct_grammar_4way",
        src,
        "tuple:(str:\"alpha=42\",str:\"abcdefghijklmnopqrst=987654321012345\",str:\"err=0\")",
    )?;
    Ok(())
}

const PMU_SRC: &str = r#"
struct LogFrame grammar {
    magic: u16 with endian(#big)
    level: u8
    flags: u8
    ts: u32 with endian(#little)
    code: u16 with endian(#big)
    val: u32 with endian(#little)
}

bench_bin_loop(n: int) -> int {
    res = loop i {
        initial .acc = 0;
        while i < n;
        raw = LogFrame(
            magic: 43981,
            level: i mod 4,
            flags: 7,
            ts: 100000 + i,
            code: 200 + (i mod 50),
            val: i * 17,
        ).serializeBytes;
        f = LogFrame.parseBytes(raw)
            else #syntaxError(_) -> LogFrame(magic: 0, level: 0, flags: 0, ts: 0, code: 0, val: 0);
        acc' = acc + f.level + f.code;
    };
    res.acc
}

bench_quad_control(n: int) -> int {
    res = loop i {
        initial .acc = 0;
        while i < n;
        inner = loop j {
            initial .s = 0;
            while j < n;
            s' = s + ((i + j) mod 7);
        };
        acc' = acc + inner.s;
    };
    res.acc
}

main() -> int = bench_bin_loop(8);
"#;

struct CompiledPmu {
    jit: JitModule,
    interner: Interner,
}

impl CompiledPmu {
    fn build() -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_source_with_mode(
            "user_grammar_pmu.zed",
            PMU_SRC,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let atoms = AtomTable::from_interner(&mut unit.interner);
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn run_i64(&mut self, name: &str, n: i64) -> Result<i64, Box<dyn Error>> {
        let sym: SymId = self.interner.intern(name);
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let arg = OwnedWord::int(n);
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &[&arg])?;
        let val = out.as_ref(&ctx.heap)?.as_int().ok_or("expected int")?;
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0, "{name}: live_objects leak");
        Ok(val)
    }
}

#[test]
fn pmu_binary_grammar_linear_scaling_and_negative_controls() -> TestRes {
    let mut b = CompiledPmu::build()?;
    let rep = check_scaling(
        "user_grammar_bin_log_frame",
        256,
        5,
        |n| n,
        |&n| {
            let r = b.run_i64("bench_bin_loop", n as i64);
            assert!(r.is_ok(), "bench_bin_loop failed: {r:?}");
            black_box(r.unwrap_or(0))
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "work ratio {:.2}x exceeded {LINEAR_WORK_CAP}",
        rep.work_ratio
    );
    eprintln!(
        concat!(
            "[PMU] user_grammar_bin_log_frame: work_ratio={:.2}x ",
            "bytes_ratio={:?} bytes=({:?} -> {:?}) metric={:?}",
        ),
        rep.work_ratio, rep.bytes_ratio, rep.bytes_small, rep.bytes_large, rep.metric
    );

    let alloc_err = rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation, got {alloc_err:?}"
    );

    let work_err = check_scaling(
        "neg_quad_work_limit",
        64,
        5,
        |n| n,
        |&n| {
            let r = b.run_i64("bench_quad_control", n as i64);
            assert!(r.is_ok(), "bench_quad_control failed: {r:?}");
            black_box(r.unwrap_or(0))
        },
    );
    assert!(
        matches!(work_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {work_err:?}"
    );
    Ok(())
}
