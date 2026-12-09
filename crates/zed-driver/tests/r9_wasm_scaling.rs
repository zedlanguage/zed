//! Instruction and allocation scaling of the complete ZIR-to-binary path.
#![forbid(unsafe_code)]

use std::{error::Error, fmt::Write as _};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
    check_scaling_with_threads,
};
use zed_codegen::{
    AtomTable,
    wasm::{WasmHost, WasmLowerError, compile_wasm},
};
use zed_driver::{CompileConfig, compile_source};
use zed_intern::Interner;
use zed_zir::{NodeId, NodeKind, PortOp, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Input = (ZirModule, Interner, AtomTable);

fn program(n: usize) -> Result<Input, Box<dyn Error>> {
    let mut src = String::new();
    for i in 0..n {
        writeln!(src, "f{i}(n: int) -> int = n * 5 + {i};")?;
    }
    writeln!(src, "main() -> int = f{}(9);", n - 1)?;
    let u = compile_source("batch.zed", &src, CompileConfig::default())?;
    let z = u
        .elaborated()
        .ok_or("batch failed to elaborate")?
        .module
        .clone();
    Ok((z, u.interner, u.atoms))
}

#[test]
fn complete_compilation_and_first_unsupported_port_scale() -> Result<(), Box<dyn Error>> {
    let mut small = program(64)?;
    let mut large = program(512)?;
    let report = check_scaling_with_threads(
        "wasm_compile_binary",
        64,
        3,
        |n| if n == 64 { &small } else { &large },
        |&&(ref z, ref names, atoms)| {
            compile_wasm(black_box(z), names, atoms, WasmHost::Standalone).map(|b| b.len())
        },
    )?;
    // Verify both compiler invocations fully assembled before accepting measurements.
    for (z, names, atoms) in [&small, &large] {
        assert!(compile_wasm(z, names, *atoms, WasmHost::Standalone)?.starts_with(b"\0asm"));
    }
    report.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio <= 9.0 && report.bytes_ratio.is_some_and(|r| r <= 9.0),
        "{report:?}"
    );
    eprintln!("{report:?}");
    for (z, names, _) in [&mut small, &mut large] {
        z.nodes.get_mut(NodeId(0)).ok_or("empty batch")?.kind = NodeKind::PortCall {
            port: names.intern("process_signals"),
            op: PortOp::Read,
        };
    }
    let report = check_scaling(
        "wasm_reject_port",
        64,
        9,
        |n| if n == 64 { &small } else { &large },
        |&&(ref z, ref names, atoms)| {
            matches!(
                compile_wasm(black_box(z), names, atoms, WasmHost::Wasi),
                Err(WasmLowerError::Port { .. })
            )
        },
    )?;
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!("{report:?}");
    let quadratic = check_scaling(
        "wasm_quadratic_control",
        64,
        3,
        |n| n,
        |&n| {
            let mut sum = 0usize;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add(black_box(i * j));
                }
            }
            black_box(sum)
        },
    );
    assert!(matches!(
        quadratic,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
