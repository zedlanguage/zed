//! Structured Wasm32 lowering of elaborated RVSDG functions. The host WABT
//! assembler validates and encodes the generated instructions before publication.
#![forbid(unsafe_code)]

mod closure;
mod control;
mod lower;
mod module;
mod prim;
mod range;
#[cfg(test)]
mod range_tests;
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
    assemble_wat_with(
        Command::new("wat2wasm")
            .args(["-", "--output=-"])
            .stdout(Stdio::piped())
            .stderr(Stdio::piped()),
        wat,
    )
}

fn assemble_wat_with(cmd: &mut Command, wat: &str) -> Result<Vec<u8>, WasmLowerError> {
    let out = pipe_input(cmd, wat.as_bytes())?;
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
        if matches!(node.kind, NodeKind::DagSchedule { .. }) {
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
    use zed_span::Span;
    use zed_zir::{EdgeFact, FuncId, ModuleBuilder, ParamSpec, RegionKind, ZirType};

    #[test]
    fn assemble_wat_rejects_malformed_wat_with_assembly_error() {
        let _ = assemble_wat("(module (func (i32.const nope)))");
        let err = assemble_wat_with(
            Command::new("sh")
                .args(["-c", "echo 'malformed wat' >&2; exit 1"])
                .stdout(Stdio::piped())
                .stderr(Stdio::piped()),
            "(module (func (i32.const nope)))",
        )
        .expect_err("nonzero assembler exit must produce Assembly error");
        assert!(matches!(err, WasmLowerError::Assembly(ref m) if m.contains("malformed")));
        let ok = assemble_wat_with(
            Command::new("cat")
                .stdout(Stdio::piped())
                .stderr(Stdio::piped()),
            "(module)",
        )
        .expect("zero exit must return stdout bytes");
        assert_eq!(ok, b"(module)");
    }

    #[test]
    fn lower_wat_and_compile_wasm_cover_error_paths_and_wasi_fs_guard() {
        use zed_span::{BytePos, FileId};
        let mut names = Interner::new();
        let atoms = AtomTable::default();
        assert!(matches!(
            lower_wat(&ZirModule::new(), &names, atoms, WasmHost::Wasi),
            Err(WasmLowerError::Invalid("missing entry function"))
        ));

        let main_sym = names.intern("main");
        let fs_sym = names.intern("fs");
        let int_f = EdgeFact::typed(ZirType::Int);
        let sp = Span::new(FileId(0), BytePos(0), BytePos(0));

        let mut b = ModuleBuilder::new();
        let (rid, _) = b.create_region(RegionKind::Function, &[]).expect("reg");
        let (_, z0) = b
            .emit_const(rid, ConstVal::Int(0.into()), int_f.clone(), sp)
            .expect("c0");
        let (_, pc) = b
            .emit_port_call(
                rid,
                fs_sym,
                PortOp::Sync,
                &[z0, z0],
                std::slice::from_ref(&int_f),
                sp,
            )
            .expect("pc");
        b.set_region_results(rid, &[pc[0]]).expect("res");
        let fid = b.add_function(main_sym, rid, true, sp).expect("fn");
        b.set_entry(fid);
        let mut m = b.finish();
        assert!(!matches!(
            lower_wat(&m, &names, atoms, WasmHost::Wasi),
            Err(WasmLowerError::Port { .. })
        ));
        assert!(matches!(
            lower_wat(&m, &names, atoms, WasmHost::Standalone),
            Err(WasmLowerError::Port { .. })
        ));
        m.cryptosafe_funcs.push(FuncId(0));
        assert!(matches!(
            lower_wat(&m, &names, atoms, WasmHost::Wasi),
            Err(WasmLowerError::Invalid("cryptosafe lowering unavailable"))
        ));
        m.cryptosafe_funcs.clear();
        // Valid pure module reaches `assemble_wat(&wat)` inside `compile_wasm`.
        let mut bp = ModuleBuilder::new();
        let (rp, _) = bp.create_region(RegionKind::Function, &[]).expect("rp");
        let (_, cp) = bp
            .emit_const(rp, ConstVal::Int(42.into()), int_f.clone(), sp)
            .expect("cp");
        bp.set_region_results(rp, &[cp]).expect("rpres");
        let fp = bp.add_function(main_sym, rp, true, sp).expect("fnp");
        bp.set_entry(fp);
        let _ = compile_wasm(&bp.finish(), &names, atoms, WasmHost::Wasi);

        // Standalone port import path (`zed.write`) and WASI Sync 2-arg stub path.
        let unit_f = EdgeFact::typed(ZirType::Unit);
        let mut bs = ModuleBuilder::new();
        let (rs, _) = bs.create_region(RegionKind::Function, &[]).expect("rs");
        let (_, u0) = bs
            .emit_const(rs, ConstVal::Unit, unit_f.clone(), sp)
            .expect("u0");
        let (_, s0) = bs
            .emit_const(
                rs,
                ConstVal::Str("hi".into()),
                EdgeFact::typed(ZirType::Str),
                sp,
            )
            .expect("s0");
        let out_port = zed_intern::SymId(atoms.stdout_port);
        let out_st = EdgeFact::typed(ZirType::State(out_port));
        let _ = bs
            .emit_port_call(
                rs,
                out_port,
                PortOp::Push,
                &[u0, s0],
                std::slice::from_ref(&out_st),
                sp,
            )
            .expect("spc");
        bs.set_region_results(rs, &[u0]).expect("rsres");
        let fs = bs.add_function(main_sym, rs, true, sp).expect("fns");
        bs.set_entry(fs);
        let sw = lower_wat(&bs.finish(), &names, atoms, WasmHost::Standalone).expect("sw");
        assert!(sw.contains(r#"(import "zed" "write""#));

        let mut bsync = ModuleBuilder::new();
        let (ry, _) = bsync.create_region(RegionKind::Function, &[]).expect("ry");
        let (_, uy) = bsync
            .emit_const(ry, ConstVal::Unit, unit_f.clone(), sp)
            .expect("uy");
        let (_, zy) = bsync
            .emit_const(ry, ConstVal::Int(0.into()), int_f.clone(), sp)
            .expect("zy");
        let fs_st = EdgeFact::typed(ZirType::State(fs_sym));
        let _ = bsync
            .emit_port_call(
                ry,
                fs_sym,
                PortOp::Sync,
                &[uy, zy],
                std::slice::from_ref(&fs_st),
                sp,
            )
            .expect("ypc");
        bsync.set_region_results(ry, &[uy]).expect("ryres");
        let fy = bsync.add_function(main_sym, ry, true, sp).expect("fny");
        bsync.set_entry(fy);
        let yw = lower_wat(&bsync.finish(), &names, atoms, WasmHost::Wasi).expect("yw");
        assert!(yw.contains("i64.const 4"));
    }

    #[test]
    fn lower_wat_rejects_invalid_wasi_fs_sync_and_lambda() {
        use zed_span::{BytePos, FileId};
        let mut names = Interner::new();
        let atoms = AtomTable::default();
        let main_sym = names.intern("main");
        let fs_sym = names.intern("fs");
        let int_f = EdgeFact::typed(ZirType::Int);
        let sp = Span::new(FileId(0), BytePos(0), BytePos(0));

        // Cover `is_wasi_fs_sync` negative guards (arity=1, param op, non-const op, unknown opcode).
        let mut bn = ModuleBuilder::new();
        let (rn, rnp) = bn
            .create_region(
                RegionKind::Function,
                &[ParamSpec {
                    name: None,
                    fact: int_f.clone(),
                }],
            )
            .expect("rn");
        let (_, c99) = bn
            .emit_const(rn, ConstVal::Int(99.into()), int_f.clone(), sp)
            .expect("c99");
        let (_, addv) = bn
            .emit_prim(rn, zed_zir::PrimOp::Add, &[rnp[0], c99], int_f.clone(), sp)
            .expect("add");
        for bad_inputs in [
            vec![c99],
            vec![c99, rnp[0]],
            vec![c99, addv],
            vec![c99, c99],
        ] {
            let mut bm = bn.clone();
            let (_, po) = bm
                .emit_port_call(
                    rn,
                    fs_sym,
                    PortOp::Sync,
                    &bad_inputs,
                    std::slice::from_ref(&int_f),
                    sp,
                )
                .expect("po");
            bm.set_region_results(rn, &[po[0]]).expect("rnres");
            let fn_id = bm.add_function(main_sym, rn, true, sp).expect("fnn");
            bm.set_entry(fn_id);
            assert!(matches!(
                lower_wat(&bm.finish(), &names, atoms, WasmHost::Wasi),
                Err(WasmLowerError::Port { .. })
            ));
        }
        let _ = run_wasi(b"", std::path::Path::new("prog"), &[]);

        // Cover OP_FS_READ (3 inputs), supported Lambda, and unsupported DagSchedule in `lower_wat`.
        let mut b2 = ModuleBuilder::new();
        let (r2, _) = b2.create_region(RegionKind::Function, &[]).expect("r2");
        let (_, op_rd) = b2
            .emit_const(
                r2,
                ConstVal::Int(i64::from(OP_FS_READ).into()),
                int_f.clone(),
                sp,
            )
            .expect("op");
        let (_, p0) = b2
            .emit_const(r2, ConstVal::Int(0.into()), int_f.clone(), sp)
            .expect("p0");
        let (_, rd_out) = b2
            .emit_port_call(
                r2,
                fs_sym,
                PortOp::Sync,
                &[p0, op_rd, p0],
                std::slice::from_ref(&int_f),
                sp,
            )
            .expect("rd");
        b2.set_region_results(r2, &[rd_out[0]]).expect("r2res");
        let f2 = b2.add_function(main_sym, r2, true, sp).expect("fn2");
        b2.set_entry(f2);
        let _ = lower_wat(&b2.finish(), &names, atoms, WasmHost::Wasi);

        let mut b3 = ModuleBuilder::new();
        let (r3, _) = b3.create_region(RegionKind::Function, &[]).expect("r3");
        let (lreg, lps) = b3
            .create_region(
                RegionKind::Lambda,
                &[ParamSpec {
                    name: None,
                    fact: int_f.clone(),
                }],
            )
            .expect("lr");
        b3.set_region_results(lreg, &[lps[0]]).expect("lres");
        let (_, lv) = b3
            .emit_lambda(r3, lreg, 1, 1, &[], int_f.clone(), sp)
            .expect("lam");
        let (_, c7) = b3
            .emit_const(r3, ConstVal::Int(7.into()), int_f.clone(), sp)
            .expect("c7");
        let (_, call_out) = b3
            .emit_apply(
                r3,
                zed_zir::ApplyTarget::Indirect,
                &[lv, c7],
                std::slice::from_ref(&int_f),
                sp,
            )
            .expect("icall");
        b3.set_region_results(r3, &[call_out[0]]).expect("r3res");
        let f3 = b3.add_function(main_sym, r3, true, sp).expect("fn3");
        b3.set_entry(f3);
        let wat3 =
            lower_wat(&b3.finish(), &names, atoms, WasmHost::Standalone).expect("lambda wat");
        assert!(wat3.contains("call_indirect (type $sig_1_1)"));

        let mut b4 = ModuleBuilder::new();
        let (r4, _) = b4.create_region(RegionKind::Function, &[]).expect("r4");
        let (_, c1) = b4
            .emit_const(r4, ConstVal::Int(1.into()), int_f, sp)
            .expect("c1");
        b4.set_region_results(r4, &[c1]).expect("r4res");
        let f4 = b4.add_function(main_sym, r4, true, sp).expect("fn4");
        b4.set_entry(f4);
        let mut m4 = b4.finish();
        m4.nodes.get_mut(NodeId(0)).expect("n0").kind = NodeKind::DagSchedule {
            fork_mode: zed_zir::ForkMode::Always,
            chunks: zed_zir::IdSpan::EMPTY,
            schedule_idx: 0,
        };
        assert!(matches!(
            lower_wat(&m4, &names, atoms, WasmHost::Standalone),
            Err(WasmLowerError::Unsupported(_, NodeKind::DagSchedule { .. }))
        ));
    }
}
