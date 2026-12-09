//! Pinned instruction and heap-byte measurements for full source emission.
#![forbid(unsafe_code)]
use std::{error::Error, fmt::Write as _};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, black_box,
    check_scaling,
};
use zed_codegen::{
    AtomTable,
    gpu::{GpuTarget, lower_gpu},
    mlir::{MlirLowerError, lower_mlir},
};
use zed_driver::{CompileConfig, compile_source};
use zed_intern::Interner;
use zed_verify::{karatsuba_2limb_cert, verify_bilinear_cert};
use zed_zir::{NodeId, NodeKind, PortOp, ZirModule};
#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;
type Input = (ZirModule, Interner, AtomTable);
fn program(n: usize) -> Result<Input, Box<dyn Error>> {
    let mut src = String::new();
    for i in 0..n {
        writeln!(src, "f{i}(x: int) -> int = x * 7 + {i};")?;
    }
    writeln!(src, "main() -> int = f{}(4);", n - 1)?;
    let unit = compile_source("scale.zed", &src, CompileConfig::default())?;
    Ok((
        unit.elaborated().ok_or("missing ZIR")?.module.clone(),
        unit.interner,
        unit.atoms,
    ))
}
fn lower(input: &Input, t: Option<GpuTarget>) -> Result<String, MlirLowerError> {
    let (z, n, a) = input;
    match t {
        None => lower_mlir(z, false),
        Some(t) => lower_gpu(z, n, *a, t, false, || {
            let c = karatsuba_2limb_cert();
            verify_bilinear_cert(&c)
                .map(|_| zed_verify::encode_bilinear_cert(&c))
                .map_err(|e| e.to_string())
        }),
    }
}
#[test]
fn all_targets_and_rejection() -> Result<(), Box<dyn Error>> {
    let mut small = program(64)?;
    let mut large = program(512)?;
    let targets = [None, Some(GpuTarget::Cuda), Some(GpuTarget::Spirv)];
    for target in targets {
        for input in [&small, &large] {
            assert!(!lower(input, target)?.is_empty());
        }
        let r = check_scaling(
            "numerical lowering",
            64,
            5,
            |n| if n == 64 { &small } else { &large },
            |x| lower(black_box(x), target).map(|s| s.len()),
        )?;
        r.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
        r.assert_bytes(BytesExpectation::MustAllocate)?;
        assert_eq!(r.metric, WorkMetric::RetiredInstructions);
        assert!(
            r.work_ratio <= 9.0 && r.bytes_ratio.is_some_and(|x| x <= 9.0),
            "{r:?}"
        );
        eprintln!("{target:?} {r:?}");
    }
    for (z, n, _) in [&mut small, &mut large] {
        z.nodes.get_mut(NodeId(0)).ok_or("empty")?.kind = NodeKind::PortCall {
            port: n.intern("process"),
            op: PortOp::Read,
        };
    }
    for target in targets {
        let r = check_scaling(
            "first unsupported node",
            64,
            11,
            |n| if n == 64 { &small } else { &large },
            |x| {
                matches!(
                    lower(black_box(x), target),
                    Err(MlirLowerError::Unsupported(..))
                )
            },
        )?;
        r.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
        r.assert_bytes(BytesExpectation::ExpectZero)?;
        eprintln!("{target:?} {r:?}");
    }
    let quadratic = check_scaling(
        "quadratic control",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0;
            for i in 0..n {
                for j in 0..n {
                    acc += black_box(i * j);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quadratic,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    Ok(())
}
