//! Exported C `main(argc, argv) -> i32` shim and `.rodata` [`AotCliSpec`]
//! emission for standalone AOT ELF objects (`R9-05/aot-cli-stdio`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, SourceLoc, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataDescription, FuncId as ClifFuncId, Linkage, Module};
use zed_intern::Interner;
use zed_rt::ExitReclaimPolicy;
use zed_span::Span;
use zed_zir::{FuncId, ModuleRcPlan, OwnershipMode, ZirModule};

use crate::CodegenError;
use crate::abi_map::{AtomTable, aot_run_sig, make_sig};
use crate::dwarf5::{DwarfSummary, emit_dwarf5_sections_with_cfi};
use crate::obj_emit::{AotConfig, decode_port_caps, encode_port_caps};
use crate::rt_cli::{AotCliSpec, encode_output_mode_and_reclaim};
use crate::ssa_entry::extract_compiled_debug;
use crate::ssa_lower::FuncDebugInfo;
use zed_span::SourceMap;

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

fn encode_grant_table(
    caps: &zed_rt::PortCaps,
    limits: &zed_rt::MainLimits,
) -> Result<Vec<u8>, CodegenError> {
    let mut bytes = Vec::new();
    for (tag, names) in [
        (b'r', &caps.read_paths),
        (b'w', &caps.write_paths),
        (b'e', &caps.env_vars),
    ] {
        for name in names {
            bytes.push(tag);
            append_grant_string(&mut bytes, name)?;
        }
    }
    for grant in &caps.proc_spawn {
        bytes.push(b'p');
        append_grant_string(&mut bytes, &grant.executable)?;
        for env in &grant.allowed_env {
            append_grant_string(&mut bytes, env)?;
        }
        bytes.push(0);
    }
    for (tag, grants) in [(b'c', &caps.net_connect), (b'l', &caps.net_listen)] {
        for grant in grants {
            zed_rt::port_net::PortRange::new(grant.ports.start, grant.ports.end)
                .map_err(|_| CodegenError::UnencodableCaps)?;
            bytes.push(tag);
            append_grant_string(&mut bytes, &grant.host.encode_str())?;
            bytes.extend_from_slice(&grant.ports.start.to_le_bytes());
            bytes.extend_from_slice(&grant.ports.end.to_le_bytes());
        }
    }
    let norm_limits = zed_rt::MainLimits {
        max_steps: limits.max_steps,
        max_wall_ns: limits.max_wall_ns,
        max_heap_bytes: limits.max_heap_bytes,
        max_stack_depth: None,
    };
    if norm_limits.max_steps.is_some()
        || norm_limits.max_wall_ns.is_some()
        || norm_limits.max_heap_bytes.is_some()
    {
        if norm_limits.max_steps == Some(u64::MAX)
            || norm_limits.max_wall_ns == Some(u64::MAX)
            || norm_limits.max_heap_bytes == Some(usize::MAX)
        {
            return Err(CodegenError::UnencodableCaps);
        }
        bytes.push(b'M');
        bytes.extend_from_slice(&norm_limits.max_steps.unwrap_or(u64::MAX).to_le_bytes());
        bytes.extend_from_slice(&norm_limits.max_wall_ns.unwrap_or(u64::MAX).to_le_bytes());
        let heap = norm_limits.max_heap_bytes.map_or(u64::MAX, |v| v as u64);
        bytes.extend_from_slice(&heap.to_le_bytes());
    }
    let base = decode_port_caps(encode_port_caps(caps));
    let Some((decoded_caps, decoded_limits)) = crate::rt_cli::decode_grant_table(base, &bytes)
    else {
        return Err(CodegenError::UnencodableCaps);
    };
    if &decoded_caps != caps || decoded_limits != norm_limits {
        return Err(CodegenError::UnencodableCaps);
    }
    Ok(bytes)
}

fn append_grant_string(bytes: &mut Vec<u8>, value: &str) -> Result<(), CodegenError> {
    if value.as_bytes().contains(&0) || value.is_empty() {
        return Err(CodegenError::UnencodableCaps);
    }
    bytes.extend_from_slice(value.as_bytes());
    bytes.push(0);
    Ok(())
}

/// Emits exported C `main(argc: i32, argv: *const *const u8) -> i32` calling
/// `zed_aot_run(entry, stack_limit, caps_bits, output_mode, cli_spec, argc, argv)`.
pub(crate) fn emit_main_shim<M: Module>(
    obj_mod: &mut M,
    entry_wrapper: ClifFuncId,
    entry_span: Span,
    cli_spec: Option<AotCliSpec>,
    config: &AotConfig,
    exit_reclaim: ExitReclaimPolicy,
    has_foreign_imports: bool,
) -> Result<Option<FuncDebugInfo>, CodegenError> {
    let grants = encode_grant_table(&config.port_caps, &config.main_limits)?;
    let spec_did = if cli_spec.is_some() || !grants.is_empty() {
        let mut spec = cli_spec.unwrap_or(AotCliSpec {
            entry_arity: 0,
            param0_owned: 0,
            args_sym: u32::MAX,
            env_sym: u32::MAX,
            stderr_sym: u32::MAX,
            stdin_sym: u32::MAX,
            stdout_sym: u32::MAX,
            reserved: 0,
        });
        spec.reserved = u32::try_from(grants.len()).map_err(|_| CodegenError::UnencodableCaps)?;
        let mut bytes = spec.to_le_bytes().to_vec();
        bytes.extend_from_slice(&grants);
        let did = obj_mod.declare_data("zed_aot_cli_spec", Linkage::Local, false, false)?;
        let mut desc = DataDescription::new();
        desc.set_align(8);
        desc.define(bytes.into_boxed_slice());
        obj_mod.define_data(did, &desc)?;
        Some(did)
    } else {
        None
    };
    let run_sig = aot_run_sig(obj_mod);
    // Keep extended grant decoding, full StdPortHost, and FFI isolate worker out of scalar binaries.
    let runner = if grants.is_empty() && !config.port_caps.log && !has_foreign_imports {
        "zed_aot_run_scalar"
    } else {
        "zed_aot_run"
    };
    let run_id = obj_mod.declare_function(runner, Linkage::Import, &run_sig)?;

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
        exit_reclaim,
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

#[expect(
    clippy::too_many_arguments,
    reason = "main shim IR builder threads module, context, handles, span flag, AotConfig, and ExitReclaimPolicy"
)]
fn build_main_shim_ir<M: Module>(
    obj_mod: &mut M,
    ctx: &mut cranelift_codegen::Context,
    entry_wrapper: ClifFuncId,
    run_id: ClifFuncId,
    spec_did: Option<cranelift_module::DataId>,
    has_span: bool,
    config: &AotConfig,
    exit_reclaim: ExitReclaimPolicy,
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
    let eff_stack = config
        .main_limits
        .max_stack_depth
        .unwrap_or(config.stack_limit);
    let stack_v = builder.ins().iconst(types::I32, i64::from(eff_stack));
    let caps_v = builder
        .ins()
        .iconst(types::I32, i64::from(encode_port_caps(&config.port_caps)));
    let mode_bits = encode_output_mode_and_reclaim(config.output_mode as i32, exit_reclaim);
    let mode_v = builder.ins().iconst(types::I32, i64::from(mode_bits));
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

pub(crate) fn emit_dwarf_if_enabled(
    product: &mut cranelift_object::ObjectProduct,
    debug_funcs: &[FuncDebugInfo],
    sources: Option<&SourceMap>,
    config: &AotConfig,
    cie: Option<gimli::write::CommonInformationEntry>,
    unwinds: &zed_hash::FastHashMap<
        cranelift_module::FuncId,
        cranelift_codegen::isa::unwind::systemv::UnwindInfo,
    >,
) -> Result<DwarfSummary, CodegenError> {
    if !config.emit_dwarf {
        return Ok(DwarfSummary::default());
    }
    emit_dwarf5_sections_with_cfi(
        product,
        debug_funcs,
        sources,
        &config.comp_dir,
        &config.module_name,
        cie,
        unwinds,
    )
}

pub(crate) fn define_atoms_rodata<M: Module>(
    obj_mod: &mut M,
    atoms: AtomTable,
) -> Result<cranelift_module::DataId, CodegenError> {
    let atoms_did = obj_mod.declare_data("zed_atoms_table", Linkage::Local, false, false)?;
    let mut atoms_desc = DataDescription::new();
    atoms_desc.set_align(std::mem::align_of::<AtomTable>() as u64);
    atoms_desc.define(atoms.to_le_bytes().to_vec().into_boxed_slice());
    obj_mod.define_data(atoms_did, &atoms_desc)?;
    Ok(atoms_did)
}
