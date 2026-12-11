//! Hardware-PMU `1x -> 8x` scaling benchmark for `A17` WP-E (`P1-2`):
//! Escapes `n * {1..8}` KiB of mixed 1–4-byte UTF-8 through pure-Zed
//! `rpc_escape_json_bytes` (`zed/tooling/agent_api/repair_rpc.zed`), verifying
//! `RetiredInstructions <= 9.0x` and `MustAllocate` bytes `<= 9.0x`, plus a
//! deliberately quadratic re-concatenation negative control (`> 10.5x`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, SyntaxMode, compile_source_with_mode};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn make_mixed_utf8_kib(kib: usize) -> Vec<u8> {
    let chunk: &[u8] = b"ab\xc3\xa9\xe2\x82\xac\xf0\x9f\x98\x80\"\\\n\x7f\xc3z";
    let target = kib * 1024;
    let mut out = Vec::with_capacity(target + chunk.len());
    while out.len() < target {
        out.extend_from_slice(chunk);
    }
    out.truncate(target);
    out
}

fn compile_escape_jit() -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut src = fs::read_to_string(root.join("zed/tooling/agent_api/repair_rpc.zed"))?;
    src.push_str("\nmain(bs: Bytes) -> int = rpc_escape_json_bytes(bs).len;\n");
    let mut unit = compile_source_with_mode(
        "r9_a17_agent_escape.zed",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let atoms = AtomTable::from_interner(&mut unit.interner);
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let entry = res.residual_module.entry.ok_or("missing entry")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok((jit, entry))
}

struct BytesFx {
    ctx: RtContext,
    bs: Option<OwnedWord>,
    live_before: u64,
}

impl Drop for BytesFx {
    fn drop(&mut self) {
        if let Some(w) = self.bs.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0);
    }
}

#[test]
fn utf8_json_escape_scales_linearly_1x_to_8x_with_negative_control() -> BenchRes {
    let (jit, entry) = compile_escape_jit()?;
    let rep = check_scaling_fresh(
        "r9_a17_rpc_escape_utf8_1k_to_8k",
        1,
        5,
        |kib| {
            let mut ctx = RtContext::default();
            let raw = make_mixed_utf8_kib(kib);
            let bs = ctx.heap.alloc_bytes_owned(&raw).ok();
            let live_before = ctx.heap.live_objects();
            BytesFx {
                ctx,
                bs,
                live_before,
            }
        },
        |mut fx| {
            let val = if let Some(b_ref) = fx.bs.as_ref() {
                let r = jit.call_func_owned(entry, &mut fx.ctx, &[b_ref]);
                assert!(r.is_ok(), "JIT escape failed: {r:?}");
                r.ok().and_then(|w| w.as_int()).unwrap_or(0)
            } else {
                0
            };
            assert!(val > 0);
            assert_eq!(fx.ctx.heap.live_objects(), fx.live_before);
            (fx, black_box(val))
        },
    )?;
    eprintln!(
        "[r9_a17_agent_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "work {:.2}x",
            rep.work_ratio
        );
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(br <= PREFERRED_RATIO, "bytes {br:.2}x");
    }

    // Negative control: quadratic string re-concatenation exceeds HARD_LIMIT_RATIO (10.5x).
    let neg = zed_benchkit::check_scaling(
        "neg_ctrl_quadratic_reconcat_a17_agent",
        128,
        5,
        |n| vec![b'a'; n],
        |bytes| {
            let mut acc = String::new();
            for &b in bytes {
                let mut next = String::with_capacity(acc.len() + 1);
                for ch in acc.chars() {
                    next.push(ch);
                }
                next.push(char::from(b));
                acc = next;
            }
            black_box(acc.len())
        },
    );
    assert!(matches!(neg, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}
