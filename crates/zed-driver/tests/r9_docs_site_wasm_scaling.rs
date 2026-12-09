//! Instruction and allocation scaling of the standalone Wasm lowering for a batch of parameterized lessons.
#![forbid(unsafe_code)]

use std::{error::Error, fmt::Write as _};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, black_box,
    check_scaling, check_scaling_with_threads,
};
use zed_codegen::{
    AtomTable,
    wasm::{WasmHost, WasmLowerError, compile_wasm},
};
use zed_driver::{CompileConfig, compile_source_with_mode};
use zed_intern::Interner;
use zed_syntax::SyntaxMode;
use zed_zir::{NodeId, NodeKind, PortOp, ZirModule};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Input = (ZirModule, Interner, AtomTable);

fn program(n: usize) -> Result<Input, Box<dyn Error>> {
    let mut src = String::new();
    for i in 0..n {
        writeln!(
            src,
            "lesson{i}(input: int) -> int = {{ scaled = input * 5; scaled + {i} }};"
        )?;
    }
    writeln!(src, "main() -> int = lesson{}(input: 9);", n - 1)?;
    let u = compile_source_with_mode(
        "lessons.zed",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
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
        "docs_site_wasm_compile_binary",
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
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    report.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio <= 9.0 && report.bytes_ratio.is_some_and(|r| r <= 9.0),
        "{report:?}"
    );
    eprintln!("{report:?}");
    for (z, names, atoms) in [&mut small, &mut large] {
        z.nodes.get_mut(NodeId(0)).ok_or("empty batch")?.kind = NodeKind::PortCall {
            port: names.intern("process_signals"),
            op: PortOp::Read,
        };
        assert!(matches!(
            compile_wasm(z, names, *atoms, WasmHost::Standalone),
            Err(WasmLowerError::Port { .. })
        ));
    }
    let report = check_scaling(
        "docs_site_wasm_reject_port",
        64,
        9,
        |n| if n == 64 { &small } else { &large },
        |&&(ref z, ref names, atoms)| {
            matches!(
                compile_wasm(black_box(z), names, atoms, WasmHost::Standalone),
                Err(WasmLowerError::Port { .. })
            )
        },
    )?;
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!("{report:?}");
    let quadratic = check_scaling(
        "docs_site_wasm_quadratic_control",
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
    eprintln!("quadratic control: {:?}", quadratic.as_ref().err());
    assert!(matches!(
        quadratic,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
