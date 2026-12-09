//! Hardware-PMU scaling for compiled codec programs. The benchmark returns each
//! invocation's context to benchkit so inspection and destruction follow the counters.

#![forbid(unsafe_code)]

use std::error::Error;
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, DiagFormat, compile_source};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

#[derive(Clone, Copy)]
enum Input {
    Binary,
    Csv,
    Tsv,
    Archive,
    Invalid,
}

impl Input {
    fn body(self) -> &'static str {
        match self {
            Self::Binary => "bin_base64().decode(bin_base64().encode(wire))",
            Self::Csv => "csv(#rfc4180).encode(csv(#rfc4180).decode(wire))",
            Self::Tsv => "tsv(#ianaEscaped).encode(tsv(#ianaEscaped).decode(wire))",
            Self::Archive => "vfsRead(zipArchive().encode([(\"data\", 0, wire)]), \"data\")",
            Self::Invalid => "codec_apply(-15, 256, wire)",
        }
    }

    fn text(self) -> bool {
        matches!(self, Self::Csv | Self::Tsv)
    }
}

struct Sample {
    ctx: RtContext,
    arg: OwnedWord,
    kind: Input,
    invalid_atom: u32,
}

impl Sample {
    fn new(n: usize, kind: Input, invalid_atom: u32) -> Result<Self, Box<dyn Error>> {
        let mut ctx = RtContext::default();
        let arg = match kind {
            Input::Csv => ctx.heap.alloc_rope_str_owned(&"a,\"b,c\"\r\n".repeat(n)),
            Input::Tsv => ctx.heap.alloc_rope_str_owned(&"a\tb\\tc\n".repeat(n)),
            _ => ctx
                .heap
                .alloc_bytes_owned(&(0..n).map(|i| (i & 255) as u8).collect::<Vec<_>>()),
        }?;
        Ok(Self {
            ctx,
            arg,
            kind,
            invalid_atom,
        })
    }

    fn call(mut self, jit: &JitModule, entry: FuncId) -> Result<(Self, OwnedWord), Box<dyn Error>> {
        let out = jit.call_func_owned(entry, &mut self.ctx, &[&self.arg])?;
        Ok((self, out))
    }

    fn verify(mut self, out: OwnedWord) -> TestRes {
        let h = &mut self.ctx.heap;
        match self.kind {
            Input::Invalid => assert_eq!(out.as_raw_word().as_atom(), Some(self.invalid_atom)),
            Input::Csv | Input::Tsv => assert_eq!(
                h.inspect_rope_to_string(out.as_ref(h)?)?,
                h.inspect_rope_to_string(self.arg.as_ref(h)?)?
            ),
            _ => assert_eq!(
                h.inspect_bytes(out.as_ref(h)?)?,
                h.inspect_bytes(self.arg.as_ref(h)?)?
            ),
        }
        h.release(out)?;
        h.release(self.arg)?;
        assert_eq!(h.live_objects(), 0);
        Ok(())
    }
}

type Invocation = Result<(Sample, OwnedWord), Box<dyn Error>>;

struct CheckedOutput(Option<Invocation>);

impl Drop for CheckedOutput {
    fn drop(&mut self) {
        if let Some(result) = self.0.take() {
            let check = result.and_then(|(sample, out)| sample.verify(out));
            if !std::thread::panicking() {
                assert!(check.is_ok(), "codec invocation failed: {check:?}");
            }
        }
    }
}

fn measure(name: &str, kind: Input, n: usize) -> TestRes {
    let source = format!(
        "main(wire: {}) -> Any = {};",
        if kind.text() { "Utf8String" } else { "Bytes" },
        kind.body()
    );
    let unit = compile_source(name, &source, CompileConfig::default())?;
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
        name,
        n,
        3,
        |size| Sample::new(size, kind, unit.atoms.invalid),
        |input| CheckedOutput(Some(black_box(input).and_then(|s| s.call(&jit, entry)))),
    )?;
    eprintln!(
        "{name} {:?} work={}/{} bytes={}/{}",
        report.metric, report.work_large, report.work_small, report.bytes_large, report.bytes_small
    );
    if matches!(kind, Input::Invalid) {
        report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
        report.assert_bytes(BytesExpectation::ExpectZero)?;
        assert!(matches!(
            report.assert_bytes(BytesExpectation::MustAllocate),
            Err(BenchError::UnexpectedZeroBytes { .. })
        ));
    } else {
        report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
        report.assert_bytes(BytesExpectation::MustAllocate)?;
        assert!(
            report.work_ratio <= PREFERRED_RATIO
                && report.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO)
        );
        assert!(matches!(
            report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ));
        assert!(matches!(
            report.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ));
    }
    Ok(())
}

#[test]
fn compiled_codec_scaling() -> TestRes {
    for (name, kind, n) in [
        ("binary", Input::Binary, 8192),
        ("csv", Input::Csv, 512),
        ("tsv", Input::Tsv, 512),
        ("zip_vfs", Input::Archive, 32768),
        ("invalid", Input::Invalid, 4096),
    ] {
        measure(name, kind, n)?;
    }
    Ok(())
}

#[test]
fn quadratic_negative_control() {
    let result = check_scaling_fresh(
        "quadratic",
        64,
        3,
        |n| n,
        |n| {
            let mut sum = 0;
            for a in 0..n {
                for b in 0..n {
                    sum += black_box(a ^ b);
                }
            }
            sum
        },
    );
    assert!(matches!(result, Err(BenchError::WorkLimitExceeded { .. })));
}
