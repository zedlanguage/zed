//! Structured Wasm32 lowering of elaborated RVSDG functions. The host WABT
//! assembler validates and encodes the generated instructions before publication.
#![forbid(unsafe_code)]

mod control;
mod lower;
mod module;
mod prim;
mod simd;

use std::io::{self, Write};
use std::process::{Command, Output, Stdio};

use thiserror::Error;
use zed_intern::Interner;
use zed_zir::port_ops::OP_FS_READ;
use zed_zir::{ConstVal, NodeId, NodeKind, PortOp, ValueOrigin, ZirModule};

use crate::AtomTable;

/// Host interface of the generated module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WasmHost {
    /// Command module with WASI Preview 1 stdout, stderr and process exit.
    Wasi,
    /// Core module exporting main and memory. Effectful modules import zed.write.
    Standalone,
}

/// Recoverable compilation failure, including the offending ZIR operation.
#[derive(Debug, Error)]
pub enum WasmLowerError {
    /// The graph is malformed or lacks a required entry point.
    #[error("invalid Wasm input: {0}")]
    Invalid(&'static str),
    /// ZIR structural or scheduling validation failed.
    #[error("invalid ZIR: {0}")]
    Graph(String),
    /// This node requires an unavailable target operation.
    #[error("Wasm cannot lower {1:?} at {0}")]
    Unsupported(NodeId, NodeKind),
    /// Port and operation are outside the selected host interface.
    #[error("unsupported Wasm port {port} ({op:?}) at {node}")]
    Port {
        /// Operation location.
        node: NodeId,
        /// Interned port number.
        port: u32,
        /// Requested operation.
        op: PortOp,
    },
    /// The external binary assembler could not be started or reached.
    #[error("wat2wasm: {0}")]
    Tool(#[from] std::io::Error),
    /// The assembler rejected the generated module.
    #[error("Wasm validation failed: {0}")]
    Assembly(String),
}

/// Lowers a real ZIR graph and produces a validated WebAssembly binary.
/// No Zed interpreter or native runtime is linked into the artifact.
pub fn compile_wasm(
    zir: &ZirModule,
    names: &Interner,
    atoms: AtomTable,
    host: WasmHost,
) -> Result<Vec<u8>, WasmLowerError> {
    let wat = lower_wat(zir, names, atoms, host)?;
    assemble_wat(&wat)
}

fn assemble_wat(wat: &str) -> Result<Vec<u8>, WasmLowerError> {
    let out = pipe_input(
        Command::new("wat2wasm")
            .args(["-", "--output=-"])
            .stdout(Stdio::piped())
            .stderr(Stdio::piped()),
        wat.as_bytes(),
    )?;
    if !out.status.success() {
        return Err(WasmLowerError::Assembly(
            String::from_utf8_lossy(&out.stderr).into_owned(),
        ));
    }
    Ok(out.stdout)
}

/// Produces the complete WebAssembly text module, including its runtime and data.
pub fn lower_wat(
    zir: &ZirModule,
    names: &Interner,
    atoms: AtomTable,
    host: WasmHost,
) -> Result<String, WasmLowerError> {
    let entry = zir
        .entry
        .ok_or(WasmLowerError::Invalid("missing entry function"))?;
    for (id, node) in zir.nodes.iter_enumerated() {
        if let NodeKind::PortCall { port, op } = node.kind {
            let is_stdio = op == PortOp::Push
                && [atoms.stdout_port, atoms.stderr_port, atoms.stdio_port].contains(&port.0);
            let is_wasi_fs = is_wasi_fs_sync(zir, names, host, id, port, op);
            if !is_stdio && !is_wasi_fs {
                return Err(WasmLowerError::Port {
                    node: id,
                    port: port.0,
                    op,
                });
            }
        }
        if matches!(
            node.kind,
            NodeKind::Lambda { .. }
                | NodeKind::Apply {
                    target: zed_zir::ApplyTarget::Indirect
                }
                | NodeKind::DagSchedule { .. }
        ) {
            return Err(WasmLowerError::Unsupported(id, node.kind));
        }
    }
    if !zir.cryptosafe_funcs.is_empty() {
        return Err(WasmLowerError::Invalid("cryptosafe lowering unavailable"));
    }
    let plan = zed_zir::plan_module_rc(zir).map_err(|e| WasmLowerError::Graph(e.to_string()))?;
    module::emit(zir, &plan, names, atoms, host, entry)
}

fn is_wasi_fs_sync(
    zir: &ZirModule,
    names: &Interner,
    host: WasmHost,
    id: NodeId,
    port: zed_intern::SymId,
    op: PortOp,
) -> bool {
    if host != WasmHost::Wasi || op != PortOp::Sync || names.resolve(port) != Some("fs") {
        return false;
    }
    let Some(inputs) = zir.node_inputs(id) else {
        return false;
    };
    let Some(&op_val) = inputs.get(1) else {
        return false;
    };
    let ValueOrigin::NodeOutput { node: op_node, .. } =
        zir.values.as_slice()[op_val.0 as usize].origin
    else {
        return false;
    };
    let NodeKind::Const(cid) = zir.nodes.as_slice()[op_node.0 as usize].kind else {
        return false;
    };
    match zir.const_val(cid) {
        Some(ConstVal::Int(n)) if n.to_i64() == Some(0) => inputs.len() == 2,
        Some(ConstVal::Int(n)) if n.to_i64() == Some(i64::from(OP_FS_READ)) => inputs.len() == 3,
        _ => false,
    }
}

/// Executes a compiled WASI command with inherited stdout and stderr and the
/// specified guest argument vector. Returns the actual engine exit status.
pub fn run_wasi(
    bytes: &[u8],
    argv0: &std::path::Path,
    args: &[String],
) -> std::io::Result<std::process::ExitStatus> {
    let out = pipe_input(
        Command::new("wasmtime")
            .args(["run", "--argv0"])
            .arg(argv0)
            .arg("-")
            .args(args),
        bytes,
    )?;
    Ok(out.status)
}

// The assembler can emit more than a pipe buffer before it consumes its input.
// Drain its output while the writer feeds the module. Preserve tool diagnostics
// on a nonzero exit, including a tool that rejects its input early.
fn pipe_input(cmd: &mut Command, input: &[u8]) -> io::Result<Output> {
    let mut child = cmd.stdin(Stdio::piped()).spawn()?;
    let Some(mut pipe) = child.stdin.take() else {
        return Err(io::Error::other("missing child input pipe"));
    };
    let mut written = Ok(());
    let out = std::thread::scope(|scope| {
        scope.spawn(|| {
            written = pipe.write_all(input);
            drop(pipe);
        });
        child.wait_with_output()
    })?;
    if out.status.success() {
        written?;
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn assemble_wat_rejects_malformed_wat_with_assembly_error() {
        let err = assemble_wat("(module (func (i32.const nope)))").expect_err("invalid wat");
        assert!(matches!(err, WasmLowerError::Assembly(ref msg) if !msg.is_empty()));
    }
}
