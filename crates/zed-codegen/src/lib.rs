//! SSA Cranelift JIT and AOT ELF code generator for [`ZirGraph`].
//!
//! Values remain in native Cranelift SSA registers across uses rather than
//! spilling every intermediate value to a stack slot.

use std::path::Path;

use cranelift_codegen::ir::{AbiParam, InstBuilder, types};
use cranelift_codegen::isa::OwnedTargetIsa;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use thiserror::Error;
use zed_zir::{ZirGraph, ZirOp};

/// Code generation or linking error.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CodegenError {
    /// Input ZIR graph failed validation.
    #[error("invalid ZIR graph: {0}")]
    InvalidZir(#[from] zed_zir::ZirError),
    /// Host target ISA could not be constructed.
    #[error("unsupported host target: {0}")]
    Target(String),
    /// Cranelift lowering or compilation failed.
    #[error("cranelift backend error: {0}")]
    Backend(String),
    /// ZIR graph contains an operation not yet lowered to native i64 code.
    #[error("unsupported ZIR operation in native i64 backend: {0:?}")]
    UnsupportedOp(ZirOp),
    /// Root region has no return node.
    #[error("root ZIR region has no result node")]
    MissingResult,
}

/// Cranelift optimization level.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OptLevel {
    /// Fast compilation for developer edit-run loops (`opt_level = none`).
    Fast,
    /// Optimized code generation for release and benchmarks (`opt_level = speed`).
    Speed,
}

/// System linker selected for AOT executable linking.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LinkerKind {
    /// LLVM LLD (`-fuse-ld=lld`).
    Lld,
    /// Default system C compiler driver linker (`cc`).
    SystemDriver,
}

impl LinkerKind {
    /// Selects `ld.lld` when available on `PATH`, falling back to the system driver.
    #[must_use]
    pub fn detect() -> Self {
        let has_lld = std::env::var_os("PATH").is_some_and(|paths| {
            std::env::split_paths(&paths).any(|dir| Path::new(&dir).join("ld.lld").is_file())
        });
        if has_lld {
            Self::Lld
        } else {
            Self::SystemDriver
        }
    }
}

fn host_isa(opt: OptLevel) -> Result<OwnedTargetIsa, CodegenError> {
    let mut flag_builder = settings::builder();
    let level = match opt {
        OptLevel::Fast => "none",
        OptLevel::Speed => "speed",
    };
    flag_builder
        .set("opt_level", level)
        .map_err(|e| CodegenError::Target(e.to_string()))?;
    let isa_builder =
        cranelift_native::builder().map_err(|e| CodegenError::Target(e.to_owned()))?;
    isa_builder
        .finish(settings::Flags::new(flag_builder))
        .map_err(|e| CodegenError::Target(e.to_string()))
}

fn lower_root_i64<M: Module>(
    module: &mut M,
    graph: &ZirGraph,
) -> Result<cranelift_module::FuncId, CodegenError> {
    graph.validate()?;
    let root = graph.regions.first().ok_or(CodegenError::MissingResult)?;
    let result_id = root.result.ok_or(CodegenError::MissingResult)?;

    let mut sig = module.make_signature();
    sig.returns.push(AbiParam::new(types::I64));
    let func_id = module
        .declare_function("zed_root", Linkage::Export, &sig)
        .map_err(|e| CodegenError::Backend(e.to_string()))?;

    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    let mut fb_ctx = FunctionBuilderContext::new();
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
        let entry = builder.create_block();
        builder.switch_to_block(entry);
        builder.seal_block(entry);

        let mut values = Vec::with_capacity(root.nodes.len());
        for node in &root.nodes {
            let val = match (node.op, node.inputs.as_slice()) {
                (ZirOp::ConstI64(v), []) => builder.ins().iconst(types::I64, v),
                (ZirOp::ConstBool(b), []) => builder.ins().iconst(types::I64, i64::from(b)),
                (ZirOp::AddI64, [a, b]) => builder
                    .ins()
                    .iadd(values[a.0 as usize], values[b.0 as usize]),
                (ZirOp::SubI64, [a, b]) => builder
                    .ins()
                    .isub(values[a.0 as usize], values[b.0 as usize]),
                (ZirOp::MulI64, [a, b]) => builder
                    .ins()
                    .imul(values[a.0 as usize], values[b.0 as usize]),
                (op, _) => return Err(CodegenError::UnsupportedOp(op)),
            };
            values.push(val);
        }

        let ret_val = values[result_id.0 as usize];
        builder.ins().return_(&[ret_val]);
        builder.finalize(module.target_config());
    }

    module
        .define_function(func_id, &mut ctx)
        .map_err(|e| CodegenError::Backend(e.to_string()))?;
    module.clear_context(&mut ctx);
    Ok(func_id)
}

/// Compiles a pure `i64` [`ZirGraph`] with Cranelift JIT and executes `zed_root`.
pub fn eval_i64_jit(graph: &ZirGraph, opt: OptLevel) -> Result<i64, CodegenError> {
    let isa = host_isa(opt)?;
    let builder = JITBuilder::with_isa(isa, default_libcall_names());
    let mut module = JITModule::new(builder);
    let func_id = lower_root_i64(&mut module, graph)?;
    module
        .finalize_definitions()
        .map_err(|e| CodegenError::Backend(e.to_string()))?;

    let code_ptr = module.get_finalized_function(func_id);
    #[expect(
        unsafe_code,
        reason = "Cranelift JIT returns a finalized function pointer with ABI `extern \"C\" fn() -> i64`"
    )]
    // SAFETY: `zed_root` was compiled with signature `() -> i64` in the default
    // host calling convention and finalized above; `module` remains alive until
    // after the call returns.
    let result = unsafe {
        let entry: extern "C" fn() -> i64 = std::mem::transmute(code_ptr);
        entry()
    };
    Ok(result)
}

/// Compiles a pure `i64` [`ZirGraph`] into an AOT relocatable object file (`.o` bytes).
pub fn emit_object(graph: &ZirGraph, opt: OptLevel) -> Result<Vec<u8>, CodegenError> {
    let isa = host_isa(opt)?;
    let builder = ObjectBuilder::new(isa, "zed_unit", default_libcall_names())
        .map_err(|e| CodegenError::Backend(e.to_string()))?;
    let mut module = ObjectModule::new(builder);
    let _func_id = lower_root_i64(&mut module, graph)?;
    module
        .finish()
        .emit()
        .map_err(|e| CodegenError::Backend(e.to_string()))
}

#[cfg(test)]
mod tests {
    use object::{Object, ObjectSymbol};
    use zed_zir::{NodeId, ZirNode, ZirRegion};

    use super::*;

    fn sample_graph() -> ZirGraph {
        ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![
                    ZirNode {
                        op: ZirOp::ConstI64(6),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::ConstI64(7),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::MulI64,
                        inputs: vec![NodeId(0), NodeId(1)],
                    },
                ],
                result: Some(NodeId(2)),
            }],
        }
    }

    #[test]
    fn jit_compiles_and_executes_native_code() {
        let g = sample_graph();
        assert_eq!(eval_i64_jit(&g, OptLevel::Fast), Ok(42));
        assert_eq!(eval_i64_jit(&g, OptLevel::Speed), Ok(42));

        // Cover ConstBool, AddI64, SubI64
        let arithmetic = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![
                    ZirNode {
                        op: ZirOp::ConstI64(50),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::ConstI64(10),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::SubI64,
                        inputs: vec![NodeId(0), NodeId(1)],
                    },
                    ZirNode {
                        op: ZirOp::ConstBool(true),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::AddI64,
                        inputs: vec![NodeId(2), NodeId(3)],
                    },
                ],
                result: Some(NodeId(4)),
            }],
        };
        assert_eq!(eval_i64_jit(&arithmetic, OptLevel::Fast), Ok(41));

        // Cover error paths and linker detection
        let unsupported = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![ZirNode {
                    op: ZirOp::MakeTuple,
                    inputs: vec![],
                }],
                result: Some(NodeId(0)),
            }],
        };
        assert_eq!(
            eval_i64_jit(&unsupported, OptLevel::Fast),
            Err(CodegenError::UnsupportedOp(ZirOp::MakeTuple))
        );
        let no_result = ZirGraph {
            regions: vec![ZirRegion {
                nodes: vec![],
                result: None,
            }],
        };
        assert_eq!(
            eval_i64_jit(&no_result, OptLevel::Fast),
            Err(CodegenError::MissingResult)
        );
        let _linker = LinkerKind::detect();
    }

    #[test]
    fn aot_emits_valid_elf_object_with_zed_root_symbol() {
        let bytes = emit_object(&sample_graph(), OptLevel::Fast).unwrap();
        let file = object::File::parse(&*bytes).unwrap();
        let has_root = file
            .symbols()
            .any(|sym| sym.name().is_ok_and(|name| name == "zed_root"));
        assert!(has_root);
    }
}
