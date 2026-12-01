//! SSA Cranelift JIT and AOT ELF code generator for [`ZirGraph`] and [`zed_zir::ZirModule`].
//!
//! Values remain in native Cranelift SSA registers across uses rather than
//! spilling every intermediate value to a stack slot.

pub mod abi_map;
pub mod closure_gen;
pub mod coll_ops;
pub mod dwarf5;
pub mod jit;
pub mod lld_link;
pub mod match_gen;
mod match_plan;
pub mod obj_emit;
mod proof_fold;
pub mod proof_opts;
pub mod rt_archive;
pub mod rt_arith;
pub mod rt_atoms;
pub mod rt_cmp;
pub mod rt_coll;
pub mod rt_coll_map;
pub mod rt_coll_seq;
#[cfg(test)]
mod rt_coll_tests;
#[cfg(test)]
mod rt_oom_tests;
#[cfg(test)]
mod rt_record_tests;
pub mod rt_restitute;
#[cfg(test)]
mod rt_restitute_tests;
pub mod rt_shims;
pub mod rt_symbols;
#[cfg(test)]
mod rt_unit_tests;
mod ssa_coll;
pub mod ssa_ctrl;
mod ssa_entry;
pub mod ssa_lower;
pub mod ssa_prim;
mod ssa_restitute;
mod ssa_restitute_ops;
pub mod tail_call;
mod tail_lower;

use std::path::Path;

use cranelift_codegen::ir::{AbiParam, InstBuilder, types};
use cranelift_codegen::isa::OwnedTargetIsa;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use thiserror::Error;
use zed_intern::SymId;
use zed_zir::{FuncId, RcPlanError, ZirGraph, ZirOp};

pub use abi_map::{AtomTable, SsaVal, ValRepr};
pub use dwarf5::{DecodedLineEntry, DwarfSummary, inspect_dwarf5_lines};
pub use jit::{JitConfig, JitModule};
pub use lld_link::{LinkConfig, LinkedBinary, link_executable};
pub use match_gen::dump_module_clif;
pub use obj_emit::{
    AotConfig, AotObject, AotOutputMode, COMPILER_SYMBOL_DENYLIST, ElfSectionSummary,
    check_standalone_elf, decode_port_caps, emit_module_object, encode_port_caps,
    find_disallowed_symbols, inspect_elf_summary, list_elf_symbols,
};
pub use proof_opts::{ConstScalar, ModuleOptPlan, NodeOptInfo, OptStats, analyze_module_opts};
pub use rt_archive::{RuntimeArchive, RuntimeArchiveConfig, ensure_runtime_archive};
pub use tail_call::{FuncTailPlan, analyze_func_tail_calls};

/// Code generation or linking error.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CodegenError {
    /// Input ZIR graph failed validation.
    #[error("invalid ZIR graph: {0}")]
    InvalidZir(#[from] zed_zir::ZirError),
    /// Input ZIR Perceus RC plan failed balance verification.
    #[error("invalid ZIR RC plan: {0}")]
    InvalidRcPlan(#[from] RcPlanError),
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
    /// Module has no designated entry function.
    #[error("ZIR module has no designated entry function")]
    MissingEntry,
    /// Requested top-level function name was not found in the compiled module.
    #[error("compiled module contains no function named {name:?}")]
    MissingFunction {
        /// Missing interned function symbol.
        name: SymId,
    },
    /// Requested [`FuncId`] is out of bounds for the compiled module.
    #[error("invalid ZIR function handle {0}")]
    InvalidFuncId(FuncId),
    /// Caller supplied the wrong number of arguments for a JIT function call.
    #[error("function {func} expected {expected} argument(s), got {got}")]
    ArityMismatch {
        /// Invoked function handle.
        func: FuncId,
        /// Declared formal parameter count.
        expected: usize,
        /// Supplied argument count.
        got: usize,
    },
    /// Runtime heap error while preparing arguments for a JIT call.
    #[error("runtime error during JIT invocation: {0}")]
    Runtime(String),
    /// Filesystem or process I/O error during AOT emission or linking.
    #[error("AOT I/O error: {0}")]
    Io(String),
    /// DWARF5 debug-section emission or parsing error.
    #[error("DWARF5 debug error: {0}")]
    Dwarf(String),
    /// Runtime archive build or native LLD link failure.
    #[error("native link error: {0}")]
    Link(String),
}

impl From<cranelift_module::ModuleError> for CodegenError {
    fn from(err: cranelift_module::ModuleError) -> Self {
        Self::Backend(err.to_string())
    }
}

pub(crate) fn need<T>(opt: Option<T>, what: &'static str) -> Result<T, CodegenError> {
    opt.ok_or_else(|| CodegenError::Backend(what.to_owned()))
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
        Self::detect_in_paths(std::env::var_os("PATH").as_deref())
    }

    pub(crate) fn detect_in_paths(paths: Option<&std::ffi::OsStr>) -> Self {
        let has_lld = paths.is_some_and(|p| {
            std::env::split_paths(p).any(|dir| Path::new(&dir).join("ld.lld").is_file())
        });
        if has_lld {
            Self::Lld
        } else {
            Self::SystemDriver
        }
    }
}

pub(crate) fn target_err(err: impl std::fmt::Display) -> CodegenError {
    CodegenError::Target(err.to_string())
}

pub(crate) fn backend_err(err: impl std::fmt::Display) -> CodegenError {
    CodegenError::Backend(err.to_string())
}

pub(crate) fn io_err(err: impl std::fmt::Display) -> CodegenError {
    CodegenError::Io(err.to_string())
}

pub(crate) fn dwarf_err(err: impl std::fmt::Display) -> CodegenError {
    CodegenError::Dwarf(err.to_string())
}

pub(crate) fn link_err(err: impl std::fmt::Display) -> CodegenError {
    CodegenError::Link(err.to_string())
}

pub(crate) fn host_isa(opt: OptLevel) -> Result<OwnedTargetIsa, CodegenError> {
    host_isa_with_pic(opt, false)
}

pub(crate) fn host_isa_pic(opt: OptLevel) -> Result<OwnedTargetIsa, CodegenError> {
    host_isa_with_pic(opt, true)
}

fn host_isa_with_pic(opt: OptLevel, is_pic: bool) -> Result<OwnedTargetIsa, CodegenError> {
    let mut flag_builder = settings::builder();
    let level = match opt {
        OptLevel::Fast => "none",
        OptLevel::Speed => "speed",
    };
    flag_builder.set("opt_level", level).map_err(target_err)?;
    if is_pic {
        flag_builder.set("is_pic", "true").map_err(target_err)?;
    }
    let isa_builder = cranelift_native::builder().map_err(target_err)?;
    isa_builder
        .finish(settings::Flags::new(flag_builder))
        .map_err(target_err)
}

fn lower_root_i64<M: Module>(
    module: &mut M,
    graph: &ZirGraph,
) -> Result<cranelift_module::FuncId, CodegenError> {
    let root = graph.regions.first().ok_or(CodegenError::MissingResult)?;
    graph.validate()?;
    let result_id = root.result.ok_or(CodegenError::MissingResult)?;

    let mut sig = module.make_signature();
    sig.returns.push(AbiParam::new(types::I64));
    let func_id = module.declare_function("zed_root", Linkage::Export, &sig)?;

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

    module.define_function(func_id, &mut ctx)?;
    module.clear_context(&mut ctx);
    Ok(func_id)
}

/// Compiles a pure `i64` [`ZirGraph`] with Cranelift JIT and executes `zed_root`.
pub fn eval_i64_jit(graph: &ZirGraph, opt: OptLevel) -> Result<i64, CodegenError> {
    let isa = host_isa(opt)?;
    let builder = JITBuilder::with_isa(isa, default_libcall_names());
    let mut module = JITModule::new(builder);
    let func_id = lower_root_i64(&mut module, graph)?;
    module.finalize_definitions()?;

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
    let builder = ObjectBuilder::new(isa, "zed_unit", default_libcall_names())?;
    let mut module = ObjectModule::new(builder);
    let _func_id = lower_root_i64(&mut module, graph)?;
    module.finish().emit().map_err(backend_err)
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

    #[test]
    fn dwarf5_writer_and_srcloc_helpers_cover_constant_reloc_and_empty_funcs() {
        use cranelift_codegen::ir::{MaybeRelSourceLoc, RelSourceLoc, SourceLoc};
        use gimli::SectionId as GimliSection;
        use gimli::write::{Address, Writer};
        use zed_span::{BytePos, SourceMap, Span};

        // Cover resolve_mach_srcloc for both absolute and relative source locs
        let base = SourceLoc::new(10);
        assert_eq!(
            crate::ssa_entry::resolve_mach_srcloc(MaybeRelSourceLoc::abs(SourceLoc::new(4)), base),
            SourceLoc::new(4)
        );
        let rel = RelSourceLoc::from_base_offset(base, SourceLoc::new(15));
        assert_eq!(
            crate::ssa_entry::resolve_mach_srcloc(MaybeRelSourceLoc::rel(rel), base),
            SourceLoc::new(15)
        );

        // Cover ElfDwarfWriter Address::Constant and write_offset_at
        let mut w = crate::dwarf5::ElfDwarfWriter::new();
        w.write_address(Address::Constant(0x1234), 8).unwrap();
        w.write_offset_at(0, 12, GimliSection::DebugStr, 4).unwrap();
        assert_eq!(w.len(), 8);

        // Cover emit_dwarf5_sections zero-size skip and empty line_locs span fallback
        let isa = host_isa_pic(OptLevel::Fast).unwrap();
        let builder =
            ObjectBuilder::new(isa, "unit_dbg".to_owned(), default_libcall_names()).unwrap();
        let mut obj_mod = ObjectModule::new(builder);
        let sig = obj_mod.make_signature();
        let f_span = obj_mod
            .declare_function("f_span", Linkage::Local, &sig)
            .unwrap();
        let mut ctx = obj_mod.make_context();
        ctx.func.signature = sig;
        let mut fb_ctx = FunctionBuilderContext::new();
        {
            let mut fb = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
            let blk = fb.create_block();
            fb.switch_to_block(blk);
            fb.seal_block(blk);
            fb.ins().return_(&[]);
            fb.finalize(obj_mod.target_config());
        }
        obj_mod.define_function(f_span, &mut ctx).unwrap();
        let mut product = obj_mod.finish();
        let mut sm = SourceMap::new();
        let fid = sm
            .add_file("u.zed".to_owned(), "a\nb\n".to_owned())
            .unwrap();
        let dbg_funcs = vec![
            crate::ssa_entry::FuncDebugInfo {
                clif_id: f_span,
                name: "f_zero".to_owned(),
                span: Span::synthetic(),
                code_size: 0,
                line_locs: Vec::new(),
            },
            crate::ssa_entry::FuncDebugInfo {
                clif_id: f_span,
                name: "f_span".to_owned(),
                span: Span::new(fid, BytePos(2), BytePos(3)),
                code_size: 4,
                line_locs: Vec::new(),
            },
        ];
        let summary =
            crate::dwarf5::emit_dwarf5_sections(&mut product, &dbg_funcs, Some(&sm), ".", "u")
                .unwrap();
        assert_eq!(summary.functions, 1);
        assert_eq!(summary.line_rows, 1);
        assert_eq!(
            crate::lld_link::ensure_parent_dir(Path::new("bare_exe_name")),
            Ok(())
        );
    }
}
