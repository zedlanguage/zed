//! Exported C `main(argc, argv) -> i32` shim and `.rodata` [`AotCliSpec`]
//! emission for standalone AOT ELF objects (`R9-05/aot-cli-stdio`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, SourceLoc, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataDescription, FuncId as ClifFuncId, Linkage, Module};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{FuncId, ModuleRcPlan, OwnershipMode, ZirModule};

use crate::CodegenError;
use crate::abi_map::{aot_run_sig, make_sig};
use crate::obj_emit::{AotConfig, decode_port_caps, encode_port_caps};
use crate::rt_cli::AotCliSpec;
use crate::ssa_entry::extract_compiled_debug;
use crate::ssa_lower::FuncDebugInfo;

/// Builds an [`AotCliSpec`] when `entry_fid` takes `1` parameter (`main(m: MainArgs)`),
/// or `None` for 0-argument `main()` (and other arities).
#[must_use]
pub(crate) fn build_aot_cli_spec(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    entry_fid: FuncId,
    names: Option<&Interner>,
) -> Option<AotCliSpec> {
    let fdef = zir.funcs.get(entry_fid)?;
    let reg = zir.regions.get(fdef.body)?;
    if reg.params.len() != 1 {
        return None;
    }
    let param0_owned =
        u32::from(rc.func_params(entry_fid).first().copied() == Some(OwnershipMode::Owned));
    let sym = |name: &str| names.and_then(|i| i.get(name)).map_or(u32::MAX, |s| s.0);
    Some(AotCliSpec {
        entry_arity: 1,
        param0_owned,
        args_sym: sym("args"),
        env_sym: sym("env"),
        stderr_sym: sym("stderr"),
        stdin_sym: sym("stdin"),
        stdout_sym: sym("stdout"),
        reserved: 0,
    })
}

/// Emits exported C `main(argc: i32, argv: *const *const u8) -> i32` calling
/// `zed_aot_run(entry, stack_limit, caps_bits, output_mode, cli_spec, argc, argv)`.
pub(crate) fn emit_main_shim<M: Module>(
    obj_mod: &mut M,
    entry_wrapper: ClifFuncId,
    entry_span: Span,
    cli_spec: Option<AotCliSpec>,
    config: &AotConfig,
) -> Result<Option<FuncDebugInfo>, CodegenError> {
    if decode_port_caps(encode_port_caps(&config.port_caps)) != config.port_caps {
        return Err(CodegenError::UnencodableCaps);
    }
    let spec_did = if let Some(spec) = cli_spec {
        let did = obj_mod.declare_data("zed_aot_cli_spec", Linkage::Local, false, false)?;
        let mut desc = DataDescription::new();
        desc.set_align(8);
        desc.define(spec.to_le_bytes().to_vec().into_boxed_slice());
        obj_mod.define_data(did, &desc)?;
        Some(did)
    } else {
        None
    };
    let run_sig = aot_run_sig(obj_mod);
    let run_id = obj_mod.declare_function("zed_aot_run", Linkage::Import, &run_sig)?;

    let main_sig = make_sig(obj_mod, &[types::I32, types::I64], &[types::I32]);
    let main_id = obj_mod.declare_function("main", Linkage::Export, &main_sig)?;

    let mut ctx = obj_mod.make_context();
    ctx.func.signature = main_sig;
    let span_table = if entry_span.is_synthetic() {
        Vec::new()
    } else {
        vec![entry_span]
    };
    build_main_shim_ir(
        obj_mod,
        &mut ctx,
        entry_wrapper,
        run_id,
        spec_did,
        !span_table.is_empty(),
        config,
    );

    obj_mod.define_function(main_id, &mut ctx)?;
    let dbg = if config.emit_dwarf {
        extract_compiled_debug(main_id, "main".to_owned(), entry_span, &span_table, &ctx)
    } else {
        None
    };
    obj_mod.clear_context(&mut ctx);
    Ok(dbg)
}

fn build_main_shim_ir<M: Module>(
    obj_mod: &mut M,
    ctx: &mut cranelift_codegen::Context,
    entry_wrapper: ClifFuncId,
    run_id: ClifFuncId,
    spec_did: Option<cranelift_module::DataId>,
    has_span: bool,
    config: &AotConfig,
) {
    let target_cfg = obj_mod.target_config();
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
    if has_span {
        builder.set_srcloc(SourceLoc::new(0));
    }
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let params = builder.block_params(entry);
    let (argc_v, argv_v) = (params[0], params[1]);

    let wrap_ref = obj_mod.declare_func_in_func(entry_wrapper, builder.func);
    let run_ref = obj_mod.declare_func_in_func(run_id, builder.func);
    let entry_addr = builder.ins().func_addr(types::I64, wrap_ref);
    let stack_v = builder
        .ins()
        .iconst(types::I32, i64::from(config.stack_limit));
    let caps_v = builder
        .ins()
        .iconst(types::I32, i64::from(encode_port_caps(&config.port_caps)));
    let mode_v = builder.ins().iconst(types::I32, config.output_mode as i64);
    let spec_ptr = match spec_did {
        Some(did) => {
            let gv = obj_mod.declare_data_in_func(did, builder.func);
            builder.ins().symbol_value(types::I64, gv)
        }
        None => builder.ins().iconst(types::I64, 0),
    };
    let call = builder.ins().call(
        run_ref,
        &[
            entry_addr, stack_v, caps_v, mode_v, spec_ptr, argc_v, argv_v,
        ],
    );
    let code = builder.inst_results(call)[0];
    builder.ins().return_(&[code]);
    builder.finalize(target_cfg);
}
