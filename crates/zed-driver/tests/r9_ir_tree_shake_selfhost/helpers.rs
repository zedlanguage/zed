//! Shared harness, ELF audit, hygiene checks, and Rust-to-Zed ZIR bridge
//! helpers for `r9_ir_tree_shake_selfhost`.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, emit_module_ddg_ranks,
    format_source_verified_with_mode, format_source_with_mode, inspect_elf64,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{FileId, Span};
use zed_stage::{TreeShakeRoots, executable_entry_roots, shake_residual_zir};
use zed_syntax::ast_eq::check_modules_structurally_equal_with_mode;
use zed_syntax::parse_module_with_mode;
use zed_verify::{Grade, verify_trace_order_cert};
use zed_zir::{
    ApplyTarget, ConstVal, DynamicPatchSpec, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec,
    PatchDomainPrune, PatchOpKind, PatchPlan, PatchTargetKind, PrimOp, RegionKind, ZirModule,
    ZirType, tree_shake_module, validate_module,
};

pub type TestRes = Result<(), Box<dyn Error>>;

pub const COMPILER_TS_FILES: [&str; 5] = [
    "zed/compiler/tree_shake/model.zed",
    "zed/compiler/tree_shake/reach.zed",
    "zed/compiler/tree_shake/cone.zed",
    "zed/compiler/tree_shake/compact.zed",
    "zed/compiler/tree_shake.zed",
];

pub const BOOTSTRAP_TS_FILES: [&str; 3] = [
    "zed/bootstrap_full/compiler/tree_shake/model.zed",
    "zed/bootstrap_full/compiler/tree_shake.zed",
    "zed/bootstrap_full/compiler/tree_shake/cone_plan.zed",
];

pub fn read_bootstrap_ts_src() -> Result<String, Box<dyn Error>> {
    Ok(format!(
        "{}\n\n{}",
        read_rel("zed/bootstrap_full/compiler/tree_shake/model.zed")?,
        read_rel("zed/bootstrap_full/compiler/tree_shake.zed")?,
    ))
}

pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    pub fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_ts_selfhost_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

pub fn dot_assign_pkg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

pub fn detect_external_mode(src: &str) -> SyntaxMode {
    if src.contains("initial .") {
        return SyntaxMode::DotAssign;
    }
    let mut i = Interner::new();
    let p = parse_module_with_mode(FileId(0), src, &mut i, SyntaxMode::DotAssign);
    if p.errors.is_empty() && !src.contains("\n    local ") && !src.contains("\n  local ") {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    }
}

pub fn link_compiler_tree_shake_src() -> Result<String, Box<dyn Error>> {
    let entry = repo_root().join("zed/compiler/tree_shake.zed");
    let ws = load_workspace_from_file(&entry, &dot_assign_pkg())?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

pub fn run_jit_canonical(tag: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let mode = detect_external_mode(src);
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile error:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "[{tag}] JIT leaked RC objects");
    Ok(out.canonical)
}

pub fn audit_stripped_elf_strict(tag: &str, elf_bytes: &[u8]) -> TestRes {
    let audit = check_standalone_elf(
        elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        audit.total_bytes
    );
    assert_eq!(audit.debug_bytes, 0, "[{tag}] retained debug bytes");
    assert!(
        extract_elf_rpaths(elf_bytes)?.is_empty(),
        "[{tag}] unexpected host RPATH/RUNPATH"
    );
    let info = inspect_elf64(elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.to_ascii_lowercase().contains(&bad.to_ascii_lowercase()),
                "[{tag}] disallowed compiler symbol `{sym}` matched `{bad}`"
            );
        }
    }
    Ok(())
}

pub fn assert_4way_and_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let mode = detect_external_mode(src);
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected, "[{tag}] output mismatch");
    assert!(rep.max_check_executions <= 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected, "[{tag}] JIT output mismatch");
    assert_eq!(jit_out.live_objects, 0, "[{tag}] JIT leaked RC objects");
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join("aot_bin")))?;
    audit_stripped_elf_strict(tag, &fs::read(&built.binary.path)?)
}

pub fn verify_zed_file_hygiene(rel: &str) -> TestRes {
    let abs = repo_root().join(rel);
    let src = fs::read_to_string(&abs)?;
    let loc = src.lines().count();
    assert!(loc <= 500, "{rel} exceeds 500 LOC ceiling ({loc})");
    for (idx, line) in src.lines().enumerate() {
        let cols = line.chars().count();
        assert!(cols <= 110, "{rel}:{} exceeds 110 cols ({cols})", idx + 1);
    }
    let mode = if rel.starts_with("zed/compiler/") {
        SyntaxMode::DotAssign
    } else {
        detect_external_mode(&src)
    };
    let mut i1 = Interner::new();
    let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, mode);
    assert!(p1.errors.is_empty(), "{rel} parse errors: {:?}", p1.errors);
    let fmt1 = format_source_verified_with_mode(rel, &src, mode)?.formatted;
    let fmt2 = format_source_with_mode(rel, &fmt1, mode)?.formatted;
    assert_eq!(fmt1, fmt2, "{rel} formatter is not idempotent");
    let mut i2 = Interner::new();
    let p2 = parse_module_with_mode(FileId(1), &fmt1, &mut i2, mode);
    assert!(p2.errors.is_empty(), "{rel} reparse errors");
    assert!(
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
            mode,
        )
        .is_ok(),
        "{rel} formatter altered AST"
    );
    Ok(())
}

pub fn verify_exec_trace_order_proved(tag: &str, src: &str) -> TestRes {
    let mode = detect_external_mode(src);
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let roots = executable_entry_roots(&res.residual_module, &[]);
    let (mut exec_res, _) = shake_residual_zir(res, &roots)?;
    let cert = emit_module_ddg_ranks(&mut exec_res.residual_module, &unit.interner)?;
    let rep = verify_trace_order_cert(&exec_res.residual_module, &cert, &unit.interner)?;
    assert_eq!(
        rep.grade,
        Grade::Proved,
        "[{tag}] TraceOrderCert not Proved"
    );
    Ok(())
}

// --- Rust `ZirModule` -> Pure-Zed `TsModule` / `BsTsModule` Exact Bridge ---

pub struct EncodedZir {
    pub entry: i64,
    pub funcs: Vec<(i64, i64, bool, bool, bool, bool)>,
    pub regions: Vec<(i64, i64, i64, bool)>,
    pub nodes: Vec<(i64, i64, i64, i64, i64, bool)>,
    pub child_regions: Vec<i64>,
    pub consts: Vec<i64>,
}

fn push_zir_child_regions(
    module: &ZirModule,
    kind: NodeKind,
    child_regions: &mut Vec<i64>,
) -> (i64, i64) {
    let start = child_regions.len() as i64;
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => {
            child_regions.push(i64::from(body.0));
        }
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            if let Some(r) = branches.checked_range(module.region_pool.len()) {
                for &rid in &module.region_pool[r] {
                    child_regions.push(i64::from(rid.0));
                }
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            child_regions.push(i64::from(body.0));
            if let Some(slice) = module.else_arms(arms) {
                for arm in slice {
                    child_regions.push(i64::from(arm.handler.0));
                }
            }
            if let Some(def) = default_arm {
                child_regions.push(i64::from(def.0));
            }
        }
        _ => {}
    }
    let len = (child_regions.len() as i64) - start;
    (start, len)
}

fn collect_patch_callees_by_region(module: &ZirModule) -> Vec<Vec<FuncId>> {
    let mut by_reg = vec![Vec::new(); module.regions.len()];
    for plan in &module.patch_plans {
        if let Some(spec) = &plan.dynamic_delta
            && let Some(callee) = spec.update_lambda
            && let Some(def) = module.values.get(spec.delta_src)
            && (def.region.0 as usize) < by_reg.len()
        {
            by_reg[def.region.0 as usize].push(callee);
        }
    }
    for plan in &module.splice_plans {
        if let Some(spec) = &plan.inner.dynamic_delta
            && let Some(callee) = spec.update_lambda
            && let Some(def) = module.values.get(spec.delta_src)
            && (def.region.0 as usize) < by_reg.len()
        {
            by_reg[def.region.0 as usize].push(callee);
        }
    }
    by_reg
}

pub fn encode_zir_module(module: &ZirModule) -> EncodedZir {
    let entry = module.entry.map_or(-1, |e| i64::from(e.0));
    let funcs = module
        .funcs
        .iter_enumerated()
        .map(|(fid, f)| {
            (
                i64::from(fid.0) + 100,
                i64::from(f.body.0),
                f.exported,
                f.exported,
                false,
                false,
            )
        })
        .collect();
    let patch_by_reg = collect_patch_callees_by_region(module);
    let mut regions = Vec::with_capacity(module.regions.len());
    let mut nodes = Vec::new();
    let mut child_regions = Vec::new();
    for (rid, reg) in module.regions.iter_enumerated() {
        let start = nodes.len() as i64;
        for &nid in &reg.nodes {
            let Some(nd) = module.nodes.get(nid) else {
                continue;
            };
            let (kind_id, target, full_scan) = match nd.kind {
                NodeKind::Const(cid) => (0, i64::from(cid.0), false),
                NodeKind::Apply {
                    target: ApplyTarget::Direct(fid),
                } => (3, i64::from(fid.0), false),
                NodeKind::Lambda { .. } => (5, -1, false),
                NodeKind::Gamma { .. } => (6, -1, false),
                NodeKind::Theta { .. } => (7, -1, false),
                NodeKind::ElseHandle { .. } => (8, -1, false),
                NodeKind::ParBool { full_scan, .. } => (9, -1, full_scan),
                NodeKind::ParFork { .. } => (10, -1, false),
                NodeKind::DagSchedule { .. } => (11, -1, false),
                NodeKind::Return => (15, -1, false),
                _ => (2, -1, false),
            };
            let (cs, cl) = push_zir_child_regions(module, nd.kind, &mut child_regions);
            nodes.push((i64::from(rid.0), kind_id, target, cs, cl, full_scan));
        }
        for &callee in &patch_by_reg[rid.0 as usize] {
            nodes.push((i64::from(rid.0), 12, i64::from(callee.0), 0, 0, false));
        }
        let end = nodes.len() as i64;
        regions.push((0, start, end, false));
    }
    let consts = (0..module.consts.len()).map(|i| (i as i64) + 1).collect();
    EncodedZir {
        entry,
        funcs,
        regions,
        nodes,
        child_regions,
        consts,
    }
}

pub fn fmt_fn_lit(use_facade: bool, f: (i64, i64, bool, bool, bool, bool)) -> String {
    let (nid, br, ex, xex, cr, sc) = f;
    if use_facade {
        format!("ts_mk_func({nid}, {br}, {ex}, {xex}, {cr}, {sc})")
    } else {
        format!(
            "BsTsFunc(name_id: {nid}, body_region: {br}, exported: {ex}, \
             explicit_export: {xex}, cryptosafe: {cr}, is_spec_clone: {sc})"
        )
    }
}

pub fn fmt_reg_lit(use_facade: bool, r: (i64, i64, i64, bool)) -> String {
    let (k, ns, ne, pr) = r;
    if use_facade {
        format!("ts_mk_region({k}, {ns}, {ne}, {pr})")
    } else {
        format!("BsTsRegion(kind: {k}, node_start: {ns}, node_end: {ne}, pruned_branch: {pr})")
    }
}

pub fn fmt_node_lit(use_facade: bool, n: (i64, i64, i64, i64, i64, bool)) -> String {
    let (r, k, t, cs, cl, fs_f) = n;
    if use_facade {
        format!("ts_mk_node({r}, {k}, {t}, {cs}, {cl}, {fs_f})")
    } else {
        format!(
            "BsTsNode(region: {r}, kind: {k}, target: {t}, \
             child_start: {cs}, child_len: {cl}, full_scan: {fs_f})"
        )
    }
}

pub fn fmt_equiv_lit(use_facade: bool, gid: i64, arm_fn: i64, sel: bool) -> String {
    if use_facade {
        format!("ts_mk_equiv({gid}, {arm_fn}, {sel})")
    } else {
        format!("BsTsEquivArm(equiv_id: {gid}, arm_func: {arm_fn}, live_selected: {sel})")
    }
}

pub fn format_encoded_module_lit(enc: &EncodedZir, use_facade: bool) -> String {
    let fs: Vec<String> = enc
        .funcs
        .iter()
        .map(|&f| fmt_fn_lit(use_facade, f))
        .collect();
    let rs: Vec<String> = enc
        .regions
        .iter()
        .map(|&r| fmt_reg_lit(use_facade, r))
        .collect();
    let ns: Vec<String> = enc
        .nodes
        .iter()
        .map(|&n| fmt_node_lit(use_facade, n))
        .collect();
    let chs: Vec<String> = enc.child_regions.iter().map(i64::to_string).collect();
    let cs: Vec<String> = enc.consts.iter().map(i64::to_string).collect();
    let (e, f_s, r_s, n_s, ch_s, c_s) = (
        enc.entry,
        fs.join(", "),
        rs.join(", "),
        ns.join(", "),
        chs.join(", "),
        cs.join(", "),
    );
    if use_facade {
        format!("ts_mk_module({e}, [{f_s}], [{r_s}], [{n_s}], [{ch_s}], [], [{c_s}], [], [], [])")
    } else {
        format!(
            "BsTsModule(entry: {e}, funcs: [{f_s}], regions: [{r_s}], nodes: [{n_s}], \
             child_regions: [{ch_s}], child_dead: [], const_pool: [{c_s}], str_pool: [], \
             equiv_off: [], equiv_arms: [])"
        )
    }
}

pub fn run_zed_module_shake_canonical(
    base_src: &str,
    use_facade: bool,
    shake_fn: &str,
    enc: &EncodedZir,
    policy: i64,
    explicit_roots: &[i64],
    strict_roots: bool,
) -> Result<String, Box<dyn Error>> {
    let mod_lit = format_encoded_module_lit(enc, use_facade);
    let roots_lit: Vec<String> = explicit_roots.iter().map(i64::to_string).collect();
    let lp = if detect_external_mode(base_src) == SyntaxMode::DotAssign {
        ""
    } else {
        "local "
    };
    let full = format!(
        "{base_src}\n\n\
         main() -> (bool, int, int, int, int, int, [int]) = {{\n\
             {lp}m = {mod_lit};\n\
             {lp}r = {shake_fn}(m, {policy}, [{}], {strict_roots});\n\
             (r.ok, r.stats.funcs_before, r.stats.funcs_after, r.stats.funcs_removed, \
              r.stats.regions_removed, r.module.entry, r.stats.func_remap)\n\
         }};\n",
        roots_lit.join(", ")
    );
    run_jit_canonical("ts_parity_bridge", &full)
}

pub fn rust_shake_expected_canonical(
    module: &ZirModule,
    roots: &TreeShakeRoots,
) -> Result<String, Box<dyn Error>> {
    let (shaken, stats) = tree_shake_module(module, roots)?;
    let entry_i = shaken.entry.map_or(-1, |e| i64::from(e.0));
    let remap_elems: Vec<String> = stats
        .func_remap
        .iter()
        .map(|opt| match opt {
            Some(fid) => format!("int:{}", fid.0),
            None => "int:-1".to_owned(),
        })
        .collect();
    Ok(format!(
        "tuple:(bool:true,int:{},int:{},int:{},int:{},int:{entry_i},array:[{}])",
        stats.funcs_before,
        stats.funcs_after,
        stats.funcs_removed,
        stats.regions_removed,
        remap_elems.join(",")
    ))
}

pub fn assert_3way_rust_zed_parity(
    tag: &str,
    compiler_src: &str,
    bootstrap_src: &str,
    module: &ZirModule,
    roots: &TreeShakeRoots,
) -> TestRes {
    let expected = rust_shake_expected_canonical(module, roots)?;
    let enc = encode_zir_module(module);
    let (policy, exp_roots): (i64, Vec<i64>) = match roots {
        TreeShakeRoots::EntryAndExported => (0, Vec::new()),
        TreeShakeRoots::Explicit(rs) => (2, rs.iter().map(|f| i64::from(f.0)).collect()),
    };
    let compiler_out = run_zed_module_shake_canonical(
        compiler_src,
        true,
        "ts_tree_shake_module",
        &enc,
        policy,
        &exp_roots,
        true,
    )?;
    let bootstrap_out = run_zed_module_shake_canonical(
        bootstrap_src,
        false,
        "bs_tree_shake_module",
        &enc,
        policy,
        &exp_roots,
        true,
    )?;
    assert_eq!(
        compiler_out, expected,
        "[{tag}] zed/compiler/tree_shake.zed diverged from Rust zed-zir"
    );
    assert_eq!(
        bootstrap_out, expected,
        "[{tag}] zed/bootstrap_full/compiler/tree_shake.zed diverged from Rust zed-zir"
    );
    Ok(())
}

// --- Synthetic Rust ZIR Builders for Exact 3-Way Parity ---

fn emit_dead_cycle_pair(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    int_f: &EdgeFact,
    sp: Span,
) -> TestRes {
    let (f0, r0, _) = b.begin_function(interner.intern("dead_cyc_a"), &[], false, sp)?;
    let (f1, r1, _) = b.begin_function(interner.intern("dead_cyc_b"), &[], false, sp)?;
    let (_, o0) = b.emit_apply(
        r0,
        ApplyTarget::Direct(f1),
        &[],
        std::slice::from_ref(int_f),
        sp,
    )?;
    b.set_region_results(r0, &[o0[0]])?;
    let (_, o1) = b.emit_apply(
        r1,
        ApplyTarget::Direct(f0),
        &[],
        std::slice::from_ref(int_f),
        sp,
    )?;
    b.set_region_results(r1, &[o1[0]])?;
    Ok(())
}

pub fn build_cyclic_dead_and_diamond_closure_zir(
    interner: &mut Interner,
) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    emit_dead_cycle_pair(&mut b, interner, &int_f, sp)?;
    let (f2, r2, _) = b.begin_function(interner.intern("shared_leaf"), &[], false, sp)?;
    let (_, c7) = b.emit_const(r2, ConstVal::Int(Int::from(7)), int_f.clone(), sp)?;
    b.set_region_results(r2, &[c7])?;
    let (f3, r3, _) = b.begin_function(interner.intern("patch_cb"), &[], false, sp)?;
    let (_, c9) = b.emit_const(r3, ConstVal::Int(Int::from(9)), int_f.clone(), sp)?;
    b.set_region_results(r3, &[c9])?;
    let (f4, r4, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    let (lam_a, _) = b.create_region(RegionKind::Lambda, &[])?;
    let (_, la_out) = b.emit_apply(
        lam_a,
        ApplyTarget::Direct(f2),
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(lam_a, &[la_out[0]])?;
    let (lam_b, _) = b.create_region(RegionKind::Lambda, &[])?;
    let (_, lb_out) = b.emit_apply(
        lam_b,
        ApplyTarget::Direct(f2),
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(lam_b, &[lb_out[0]])?;
    let (_, lv_a) = b.emit_lambda(r4, lam_a, 0, 1, &[], int_f.clone(), sp)?;
    let (_, lv_b) = b.emit_lambda(r4, lam_b, 0, 1, &[], int_f.clone(), sp)?;
    let (_, sum) = b.emit_prim(r4, PrimOp::Add, &[lv_a, lv_b], int_f.clone(), sp)?;
    b.set_region_results(r4, &[sum])?;
    b.set_entry(f4);
    let (_, r5, _) = b.begin_function(
        interner.intern("unused_prelude"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, c0) = b.emit_const(r5, ConstVal::Int(Int::from(0)), int_f, sp)?;
    b.set_region_results(r5, &[c0])?;
    let mut m = b.finish();
    let mut plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: false,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        Vec::new(),
        None,
        sp,
        interner,
    );
    let mut dyn_spec = DynamicPatchSpec::new(sum);
    dyn_spec.update_lambda = Some(f3);
    dyn_spec.may_contain_update = true;
    plan.dynamic_delta = Some(dyn_spec);
    m.patch_plans.push(plan);
    validate_module(&m)?;
    Ok(m)
}

pub fn build_multi_entry_library_zir(interner: &mut Interner) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (h_a, ra, _) = b.begin_function(interner.intern("helper_a"), &[], false, sp)?;
    let (_, c1) = b.emit_const(ra, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    b.set_region_results(ra, &[c1])?;
    let (h_b, rb, _) = b.begin_function(interner.intern("helper_b"), &[], false, sp)?;
    let (_, c2) = b.emit_const(rb, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    b.set_region_results(rb, &[c2])?;
    let (_, rdead, _) = b.begin_function(interner.intern("dead_priv"), &[], false, sp)?;
    let (_, c3) = b.emit_const(rdead, ConstVal::Int(Int::from(3)), int_f.clone(), sp)?;
    b.set_region_results(rdead, &[c3])?;
    let (_, re1, _) = b.begin_function(interner.intern("api_one"), &[], true, sp)?;
    let (_, o1) = b.emit_apply(
        re1,
        ApplyTarget::Direct(h_a),
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(re1, &[o1[0]])?;
    let (_, re2, _) = b.begin_function(interner.intern("api_two"), &[], true, sp)?;
    let (_, o2) = b.emit_apply(
        re2,
        ApplyTarget::Direct(h_b),
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(re2, &[o2[0]])?;
    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}
