//! Optimizing native backend for scheduled ZIR functions and fork-join regions.
#![forbid(unsafe_code)]
mod control;
mod emit;
pub(crate) mod graph;
mod primitive;
pub(crate) mod runtime;
pub(crate) mod tools;
use crate::AtomTable;
use std::{fmt::Write as _, path::Path};
use thiserror::Error;
use zed_intern::Interner;
use zed_zir::{NodeId, NodeKind, ZirModule};

/// An input capability, verifier, filesystem or compiler failure.
#[derive(Debug, Error)]
pub enum MlirLowerError {
    /// Invalid entry, carrier, or region interface.
    #[error("invalid lowering input: {0}")]
    Invalid(&'static str),
    /// Invalid ZIR structure or schedule.
    #[error("invalid ZIR graph: {0}")]
    Graph(String),
    /// First unsupported node and its operation.
    #[error("unsupported operation {1:?} at {0}")]
    Unsupported(NodeId, NodeKind),
    /// External tool diagnostic.
    #[error("{0}")]
    Tool(String),
    /// Artifact I/O failure.
    #[error(transparent)]
    Io(#[from] std::io::Error),
}
/// Emit MLIR containing all elaborated functions, region transfers and runtime calls.
pub fn lower_mlir(z: &ZirModule, debug: bool) -> Result<String, MlirLowerError> {
    Ok(emit::module(&graph::program(z, debug)?))
}
/// Build an optimized, stripped native executable. Publish only after all verifiers succeed.
pub fn compile_mlir(
    z: &ZirModule,
    names: &Interner,
    atoms: AtomTable,
    debug: bool,
    path: &Path,
) -> Result<(), MlirLowerError> {
    let p = graph::program(z, debug)?;
    let tmp = tools::Scratch::for_output(path)?;
    tmp.write("module.mlir", &emit::module(&p))?;
    let mut rt = String::from(include_str!("mlir/native.inc"));
    rt.push_str(&runtime::operations(atoms));
    rt.push_str("FN W z_trace(W a,W n){int empty=-1;if(nanword(a))first_nan.compare_exchange_strong(empty,int(n.y));return a;}\n");
    rt.push_str(&emit::forks(&p));
    rt.push_str(&runtime::host(z, names, debug));
    let e = p.entry;
    let _ = writeln!(
        rt,
        "FN W zir{e}();int main(){{W v=zir{e}();origin(first_nan.load());if(!render(v,heap,0))return 2;puts(\"\");return 0;}}"
    );
    tmp.write("runtime.cpp", &rt)?;
    tmp.tool(
        "mlir-opt",
        &[
            "module.mlir",
            "--verify-roundtrip",
            "--canonicalize",
            "--lift-cf-to-scf",
            "--convert-scf-to-cf",
            "--convert-vector-to-llvm",
            "--convert-arith-to-llvm",
            "--finalize-memref-to-llvm",
            "--convert-cf-to-llvm",
            "--convert-func-to-llvm",
            "--reconcile-unrealized-casts",
            "-o",
            "lowered.mlir",
        ],
    )?;
    tmp.tool(
        "mlir-translate",
        &["--mlir-to-llvmir", "lowered.mlir", "-o", "module.ll"],
    )?;
    link(&tmp)?;
    tmp.publish(path)
}
fn link(tmp: &tools::Scratch) -> Result<(), MlirLowerError> {
    tmp.tool("llvm-as", &["module.ll", "-o", "module.bc"])?;
    tmp.tool(
        "clang++",
        &[
            "-std=c++17",
            "-O2",
            "-ffp-contract=off",
            "-emit-llvm",
            "-c",
            "runtime.cpp",
            "-o",
            "runtime.bc",
        ],
    )?;
    tmp.tool("llvm-link", &["module.bc", "runtime.bc", "-o", "linked.bc"])?;
    tmp.tool(
        "opt",
        &[
            "-passes=internalize,globaldce,default<O2>",
            "-internalize-public-api-list=main",
            "linked.bc",
            "-o",
            "opt.bc",
        ],
    )?;
    tmp.tool(
        "llc",
        &[
            "-O2",
            "--relocation-model=pic",
            "--filetype=obj",
            "opt.bc",
            "-o",
            "module.o",
        ],
    )?;
    tmp.tool(
        "clang++",
        &[
            "-pthread",
            "-s",
            "-fuse-ld=lld",
            "module.o",
            "-o",
            "artifact",
        ],
    )?;
    Ok(())
}
/// Execute an operation with a private temporary artifact path, removing it on return.
pub fn with_temporary_artifact<T, E: From<MlirLowerError>>(
    action: impl FnOnce(&Path) -> Result<T, E>,
) -> Result<T, E> {
    let tmp = tools::Scratch::new(&std::env::temp_dir())?;
    action(&tmp.0.join("program"))
}
