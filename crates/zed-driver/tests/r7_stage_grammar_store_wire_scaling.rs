//! Hardware-PMU `1x -> 8x` scaling benchmarks (`zed-benchkit`, `WorkMetric::RetiredInstructions`)
//! for `R7-01/rt-compile`, `R7-03b/user-grammar`, and `R7-03b/persist-store` end-to-end wiring:
//!
//! 1. `O(1)` `<= 1.5x` `BytesExpectation::ExpectZero` (`0 -> 0 B`) `RtCompileCache` hit lookup;
//! 2. Linear `1x -> 8x` (`<= 9.0x` work AND bytes) compiled `.zed` `Json.parseText` + `doc.serializeText`
//!    round-trip over JSON arrays of length `N` vs `8N` (`live_objects() == 0`);
//! 3. Linear `1x -> 8x` (`<= 9.0x` work AND bytes) compiled `.zed` transactional WAL batch `store_put`
//!    + single atomic `store_commit` + `store_checkpoint` + `store_close` (`N` vs `8N` rows,
//!      `live_objects() == 0`);
//! 4. Fail-closed negative controls proving quadratic `O(n^2)` work blowup fails
//!    `WorkLimitExceeded` and hidden heap allocation fails `ExpectZero` (`UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_stage::bta::BtaSeeds;
use zed_stage::rt_compile::{
    CompileCapabilityGrant, EvictionPolicy, InputTaint, RtCompileCache, RtCompileConfig,
    RtCompileOutcome, RtCompileRequest, StaticInput, project_rt_compile,
};
use zed_stage::{MixResidualCache, SpecArg, StageLimits};
use zed_zir::{ConstVal, FuncId};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

// ============================================================================
// 1. O(1) ExpectZero (0 -> 0 B) RtCompileCache Hit Scaling
// ============================================================================

#[test]
fn rt_compile_cache_hit_is_o1_zero_alloc() -> TestRes {
    let src = r#"
scale(k: int, x: int) -> int = x * k + 1;
main() -> int = scale(3, 10);
"#;
    let unit = compile_source_with_mode(
        "rt_cache_hit.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(!unit.has_errors());
    let pre_spec = unit
        .elaborated()
        .ok_or("missing elaborated")?
        .module
        .clone();
    let scale_fid = FuncId(0);
    let cap = CompileCapabilityGrant::new(1, "bench-host", StageLimits::default());
    let seeds = BtaSeeds::default();
    let mut mix_cache = MixResidualCache::default();
    let mut interner: Interner = unit.interner.clone();

    // Populate `small` (64) and `large` (512 = 8x) distinct keys in two caches strictly OUTSIDE measurement.
    let mut cache_small = RtCompileCache::new(1024, 64 << 20, EvictionPolicy::Lru)?;
    let mut cache_large = RtCompileCache::new(1024, 64 << 20, EvictionPolicy::Lru)?;
    let mut key_small = None;
    let mut key_large = None;
    for i in 0..512i64 {
        let inputs = [
            StaticInput::clean(SpecArg::Const(ConstVal::Int(Int::from(i)))),
            StaticInput::dynamic(),
        ];
        let req = RtCompileRequest {
            pre_spec: &pre_spec,
            target: Some(scale_fid),
            static_inputs: &inputs,
            source_taint: InputTaint::Clean,
            seeds: &seeds,
            capability: Some(&cap),
            config: RtCompileConfig::default(),
        };
        if i < 64 {
            let small_out =
                project_rt_compile(&req, &mut cache_small, &mut mix_cache, &mut interner)?;
            if i == 31
                && let RtCompileOutcome::Compiled { key, .. } = small_out
            {
                key_small = Some(key);
            }
        }
        let large_out = project_rt_compile(&req, &mut cache_large, &mut mix_cache, &mut interner)?;
        if i == 255
            && let RtCompileOutcome::Compiled { key, .. } = large_out
        {
            key_large = Some(key);
        }
    }
    let ks = key_small.ok_or("missing small cache key")?;
    let kl = key_large.ok_or("missing large cache key")?;

    let report = check_scaling(
        "rt_compile_cache_hit_o1",
        64,
        5,
        |n| n,
        |&n| {
            let (cache, key) = if n <= 64 {
                (&cache_small, ks)
            } else {
                (&cache_large, kl)
            };
            let mut hits = 0u64;
            for _ in 0..2048 {
                if let Some(entry) = cache.lookup(black_box(&key)) {
                    hits = hits
                        .wrapping_add(u64::from(entry.residual.residual_module.nodes.len() as u32));
                }
            }
            black_box(hits)
        },
    )?;
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(matches!(
        report.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    eprintln!(
        "[r7_wire_scaling] rt_compile_cache_hit: {:?} work={}/{} ({:.2}x) bytes={}/{}",
        report.metric,
        report.work_large,
        report.work_small,
        report.work_ratio,
        report.bytes_large,
        report.bytes_small
    );
    Ok(())
}

// ============================================================================
// 2. Linear 1x -> 8x Compiled `.zed` User-Grammar JSON Parse/Print Round-Trip
// ============================================================================

struct GrammarSample {
    ctx: RtContext,
    arg: OwnedWord,
    expected_len: usize,
}

impl GrammarSample {
    fn new(n: usize) -> Result<Self, Box<dyn Error>> {
        let mut json = String::with_capacity(n * 16 + 2);
        json.push('[');
        for i in 0..n {
            if i > 0 {
                json.push(',');
            }
            json.push_str(&format!("{{\"k\":{i}}}"));
        }
        json.push(']');
        let expected_len = json.len();
        let mut ctx = RtContext::default();
        let arg = ctx.heap.alloc_rope_str_owned(&json)?;
        Ok(Self {
            ctx,
            arg,
            expected_len,
        })
    }

    fn call(mut self, jit: &JitModule, entry: FuncId) -> Result<(Self, OwnedWord), Box<dyn Error>> {
        let out = jit.call_func_owned(entry, &mut self.ctx, &[&self.arg])?;
        Ok((self, out))
    }

    fn verify(mut self, out: OwnedWord) -> TestRes {
        let h = &mut self.ctx.heap;
        let printed = h.inspect_rope_to_string(out.as_ref(h)?)?;
        assert_eq!(printed.len(), self.expected_len);
        h.release(out)?;
        h.release(self.arg)?;
        assert_eq!(h.live_objects(), 0);
        Ok(())
    }
}

type GrammarCallResult = Result<(GrammarSample, OwnedWord), Box<dyn Error>>;

struct CheckedGrammarOut(Option<GrammarCallResult>);

impl Drop for CheckedGrammarOut {
    fn drop(&mut self) {
        if let Some(res) = self.0.take() {
            let check = res.and_then(|(s, out)| s.verify(out));
            if !std::thread::panicking() {
                assert!(check.is_ok(), "grammar scaling check failed: {check:?}");
            }
        }
    }
}

#[test]
fn compiled_user_grammar_json_roundtrip_scales_linearly_1x_to_8x() -> TestRes {
    let src = r#"
struct KeyVal  grammar { key: JsonStr ":" value: Json }
struct JsonObj grammar { "{" entries: KeyVal* sep "," "}" }
struct JsonArr grammar { "[" items: Json* sep "," "]" }
type JsonStr = Utf8String matching grammar { "\"" (alpha | digit | " ")* "\"" };
type JsonNum = Utf8String matching grammar { "-"? digit+ ("." digit+)? };
type JsonLit = Utf8String matching grammar { "true" | "false" | "null" };
type Json    = JsonObj | JsonArr | JsonStr | JsonNum | JsonLit;

main(src: Utf8String) -> Utf8String = match Json.parseText(src) {
    #syntaxError(pos:) -> "error at ${pos}",
    doc -> doc.serializeText,
};
"#;
    let unit = compile_source_with_mode(
        "grammar_json_scale.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::Legacy,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let entry = res.residual_module.entry.ok_or("missing main")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;

    let report = check_scaling_fresh(
        "user_grammar_json_roundtrip",
        128,
        3,
        GrammarSample::new,
        |sample| CheckedGrammarOut(Some(black_box(sample).and_then(|s| s.call(&jit, entry)))),
    )?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "grammar work ratio {:.2}x > {PREFERRED_RATIO}x",
        report.work_ratio
    );
    assert!(
        report.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "grammar bytes ratio {:?} > {PREFERRED_RATIO}x",
        report.bytes_ratio
    );
    eprintln!(
        "[r7_wire_scaling] grammar_json_roundtrip: {:?} work={}/{} ({:.2}x) bytes={}/{} ({:?}x)",
        report.metric,
        report.work_large,
        report.work_small,
        report.work_ratio,
        report.bytes_large,
        report.bytes_small,
        report.bytes_ratio
    );
    Ok(())
}

// ============================================================================
// 3. Linear 1x -> 8x Compiled `.zed` Persistent Store WAL Batch Commit
// ============================================================================

struct StoreBatchSample {
    ctx: RtContext,
    count_arg: OwnedWord,
    expected_rows: i64,
}

impl StoreBatchSample {
    fn new(n: usize) -> Result<Self, Box<dyn Error>> {
        let ctx = RtContext::default();
        let count_arg = OwnedWord::int(n as i64);
        Ok(Self {
            ctx,
            count_arg,
            expected_rows: n as i64,
        })
    }

    fn call(mut self, jit: &JitModule, entry: FuncId) -> Result<(Self, OwnedWord), Box<dyn Error>> {
        let out = jit.call_func_owned(entry, &mut self.ctx, &[&self.count_arg])?;
        Ok((self, out))
    }

    fn verify(mut self, out: OwnedWord) -> TestRes {
        assert_eq!(out.as_int(), Some(self.expected_rows));
        self.ctx.heap.release(out)?;
        self.ctx.heap.release(self.count_arg)?;
        assert_eq!(self.ctx.heap.live_objects(), 0);
        Ok(())
    }
}

type StoreCallResult = Result<(StoreBatchSample, OwnedWord), Box<dyn Error>>;

struct CheckedStoreOut(Option<StoreCallResult>);

impl Drop for CheckedStoreOut {
    fn drop(&mut self) {
        if let Some(res) = self.0.take() {
            let check = res.and_then(|(s, out)| s.verify(out));
            if !std::thread::panicking() {
                assert!(check.is_ok(), "store batch scaling check failed: {check:?}");
            }
        }
    }
}

#[test]
fn compiled_persist_store_wal_batch_commit_scales_linearly_1x_to_8x() -> TestRes {
    let src = r#"
main(n: int) -> int {
    s = store_open("v1:batch:file:transactional:id=i64!pk,val=i64", ":memory:") else _ -> -1;
    st = loop {
        initial i = 0;
        initial .tx = store_begin(s) else _ -> -1;
        while i < n;
        tx' = store_put(tx, "k${i}", { id: i, val: i * 3 }) else _ -> -1;
        i' = i + 1;
    };
    g = store_commit(st.tx) else _ -> -1;
    pages = @after(g) store_checkpoint(s) else _ -> -1;
    closed = @after(pages) store_close(s) else _ -> -1;
    closed
}
"#;
    let unit = compile_source_with_mode(
        "persist_store_scale.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let entry = res.residual_module.entry.ok_or("missing main")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;

    let report = check_scaling_fresh(
        "persist_store_wal_batch_commit",
        64,
        3,
        StoreBatchSample::new,
        |sample| CheckedStoreOut(Some(black_box(sample).and_then(|s| s.call(&jit, entry)))),
    )?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "store batch work ratio {:.2}x > {PREFERRED_RATIO}x",
        report.work_ratio
    );
    assert!(
        report.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "store batch bytes ratio {:?} > {PREFERRED_RATIO}x",
        report.bytes_ratio
    );
    eprintln!(
        "[r7_wire_scaling] store_wal_batch: {:?} work={}/{} ({:.2}x) bytes={}/{} ({:?}x)",
        report.metric,
        report.work_large,
        report.work_small,
        report.work_ratio,
        report.bytes_large,
        report.bytes_small,
        report.bytes_ratio
    );
    Ok(())
}

// ============================================================================
// 4. Fail-Closed Negative Controls (Work Blowup & Unexpected Allocation)
// ============================================================================

#[test]
fn scaling_negative_controls_reject_quadratic_work_and_hidden_alloc() -> TestRes {
    let quad = check_scaling(
        "quadratic_negative_control",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "alloc_negative_control",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).map(black_box).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
