//! Fail-closed share-plan fallback tests for low-level [`lower_module`] and
//! [`has_no_sharing_roots`] / [`derive_share_roots`].
//!
//! Ensures malformed ZIR only falls back to `ShareMode::Local` when the module
//! and roots have zero parallel or inter-thread sharing roots, and fails closed
//! with `CodegenError::InvalidSharePlan(ShareError::InvalidZir(_))` whenever
//! any `#parallel` scan or inter-thread `PortCall` root is present.

#![forbid(unsafe_code)]

use std::error::Error;

use cranelift_codegen::settings::{self, Configurable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::default_libcall_names;
use zed_codegen::CodegenError;
use zed_codegen::abi_map::{AtomTable, declare_rt_symbols, register_rt_symbols};
use zed_codegen::proof_opts::analyze_module_opts;
use zed_codegen::ssa_lower::lower_module;
use zed_codegen::ssa_share::{derive_share_roots, has_no_sharing_roots};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ModuleRcPlan, NodeId, ParamSpec, PortOp,
    PrimOp, RegionId, RegionKind, ShareError, ShareRoots, ValueId, ZirModule, ZirType,
    plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_malformed_dup_else_module(
    with_par_scan: bool,
    with_port_call: bool,
) -> Result<(ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let unk = EdgeFact::typed(ZirType::Unknown);
    let ta = interner.intern("dup_a");
    let tb = interner.intern("dup_b");
    let tc = interner.intern("dup_c");
    let mut b = ModuleBuilder::new();
    let (fid, root, params) = b.begin_function(
        interner.intern("dup_else_share"),
        &[ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    if with_par_scan {
        let (_, fl) = b.emit_const(
            root,
            ConstVal::Int(Int::from((2i64 << 2) | (1i64 << 5))),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, unit_v) = b.emit_const(root, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
        let _ = b.emit_prim(
            root,
            PrimOp::PrefixScan,
            &[params[0], fl, unit_v],
            unk.clone(),
            sp,
        )?;
    }
    if with_port_call {
        let port_sym = interner.intern("stdout");
        let (_, st_in) = b.emit_const(
            root,
            ConstVal::Unit,
            EdgeFact::typed(ZirType::State(port_sym)),
            sp,
        )?;
        let _ = b.emit_port_call(
            root,
            port_sym,
            PortOp::Push,
            &[st_in, params[0]],
            &[EdgeFact::typed(ZirType::State(port_sym))],
            sp,
        )?;
    }
    let (ebody, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(ebody, &[params[0]])?;
    let mut earms = Vec::new();
    for (idx, sym) in [ta, tb, tc].into_iter().enumerate() {
        let (hr, _) = b.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(sym))))],
        )?;
        let (_, hv) = b.emit_const(hr, ConstVal::Int(Int::from(idx as i64)), unk.clone(), sp)?;
        b.set_region_results(hr, &[hv])?;
        earms.push(ElseArm {
            atom: sym,
            handler: hr,
        });
    }
    let (_, eout) = b.emit_else_handle(root, ebody, &earms, None, &[], &[unk], sp)?;
    b.set_region_results(root, &[eout[0]])?;
    let mut m = b.finish();
    let rc = plan_module_rc(&m)?;
    // Corrupt the third arm's atom to duplicate `ta`, triggering `ShareError::InvalidZir`.
    m.else_arm_pool[2].atom = ta;
    Ok((m, rc))
}

#[test]
fn lower_module_guards_local_fallback_and_fails_closed_on_sharing_roots() -> TestRes {
    let mut fb = settings::builder();
    fb.set("opt_level", "speed")?;
    let isa = cranelift_native::builder()?.finish(settings::Flags::new(fb))?;
    let mut jb = JITBuilder::with_isa(isa, default_libcall_names());
    register_rt_symbols(&mut jb);
    let mut jit = JITModule::new(jb);
    let rt_syms = declare_rt_symbols(&mut jit)?;
    let atoms = Box::new(AtomTable::default());
    let atoms_ptr = (&raw const *atoms) as usize as i64;

    // 1. Malformed ZIR with a `#parallel` PrefixScan root MUST fail closed in `lower_module`.
    let (m_par, rc_par) = build_malformed_dup_else_module(true, false)?;
    let opt_par = analyze_module_opts(&m_par, &rc_par, false);
    let res_par = lower_module(
        &m_par, &rc_par, &opt_par, &mut jit, rt_syms, *atoms, atoms_ptr,
    );
    assert!(matches!(
        res_par,
        Err(CodegenError::InvalidSharePlan(ShareError::InvalidZir(_)))
    ));

    // 2. Malformed ZIR with a `PortCall` node MUST fail closed in `lower_module`.
    let (m_port, rc_port) = build_malformed_dup_else_module(false, true)?;
    let opt_port = analyze_module_opts(&m_port, &rc_port, false);
    let res_port = lower_module(
        &m_port, &rc_port, &opt_port, &mut jit, rt_syms, *atoms, atoms_ptr,
    );
    assert!(matches!(
        res_port,
        Err(CodegenError::InvalidSharePlan(ShareError::InvalidZir(_)))
    ));

    // 3. Purely single-threaded malformed ZIR (zero parallel/port roots) still falls back
    //    to `ShareMode::Local` on the low-level `lower_module` entry point.
    let (m_plain, rc_plain) = build_malformed_dup_else_module(false, false)?;
    let opt_plain = analyze_module_opts(&m_plain, &rc_plain, false);
    let lowered = lower_module(
        &m_plain, &rc_plain, &opt_plain, &mut jit, rt_syms, *atoms, atoms_ptr,
    )?;
    assert_eq!(lowered.share_stats.shared_heap_values, 0);
    Ok(())
}

#[test]
fn has_no_sharing_roots_and_non_const_scan_flags_branches() -> TestRes {
    let (m_plain, _) = build_malformed_dup_else_module(false, false)?;
    let (m_port, _) = build_malformed_dup_else_module(false, true)?;

    let empty = ShareRoots::new();
    assert!(has_no_sharing_roots(&m_plain, &empty));
    assert!(!has_no_sharing_roots(&m_port, &empty));

    let mut no_ports = ShareRoots::new();
    no_ports.ports_share_values = false;
    assert!(has_no_sharing_roots(&m_port, &no_ports));

    assert!(!has_no_sharing_roots(
        &m_plain,
        &ShareRoots::new().with_parallel_region(RegionId(0))
    ));
    let mut with_node = ShareRoots::new();
    with_node.parallel_nodes.insert(NodeId(0));
    assert!(!has_no_sharing_roots(&m_plain, &with_node));
    assert!(!has_no_sharing_roots(
        &m_plain,
        &ShareRoots::new().with_parallel_func(FuncId(0))
    ));
    let mut with_val = ShareRoots::new();
    with_val.shared_values.insert(ValueId(0));
    assert!(!has_no_sharing_roots(&m_plain, &with_val));
    assert!(!has_no_sharing_roots(
        &m_plain,
        &ShareRoots::new().with_exported_parallel(true)
    ));

    // PrefixScan with a non-constant flags parameter exercises the `false` exit of
    // `is_parallel_scan_node`.
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let unk = EdgeFact::typed(ZirType::Unknown);
    let mut b = ModuleBuilder::new();
    let (fid, root, params) = b.begin_function(
        interner.intern("non_const_scan"),
        &[
            ParamSpec::new(unk.clone()),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, unit_v) = b.emit_const(root, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, out) = b.emit_prim(
        root,
        PrimOp::PrefixScan,
        &[params[0], params[1], unit_v],
        unk,
        sp,
    )?;
    b.set_region_results(root, &[out])?;
    let m_dyn = b.finish();
    assert!(derive_share_roots(&m_dyn).parallel_nodes.is_empty());
    Ok(())
}
