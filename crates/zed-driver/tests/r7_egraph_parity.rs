//! End-to-end `R7-02a/egraph-scale` multi-spelling Zed surface convergence,
//! tiny-TCB `EGraphCert` + `TraceOrderCert` verification, direct native JIT
//! execution of `conv.canonical_module` (`live_objects() == 0`), and 4-way
//! differential parity tests (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{AotOutputMode, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    compile_source, emit_aot_object, inspect_elf64, link_aot_object, run_zir_jit,
    verify_differential,
};
use zed_num::{CanonF64, Int};
use zed_opt::egraph::cert::{CertEmitConfig, TraceOrderContext, emit_egraph_cert_with_trace_order};
use zed_opt::egraph::zir_bridge::{ZirConvergeConfig, converge_zir_func, lower_zir_func_to_egraph};
use zed_opt::egraph::{
    BackoffScheduler, DefaultCostModel, EGraph, ExtractConfig, SchedulerConfig, extract_acyclic,
    standard_algebraic_rules,
};
use zed_span::Span;
use zed_verify::Grade;
use zed_verify::egraph_verify::{
    CertLawFlags, VerifyPolicy, decode_egraph_cert, encode_egraph_cert, verify_egraph_cert,
    verify_egraph_cert_with_trace_order,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncDef, FuncId, IdSpan, Node, NodeKind, Region, RegionKind,
    ValueDef, ValueId, ValueOrigin, ZirModule, ZirType, alpha_hash_module, plan_module_rc,
    validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn find_func(
    unit: &CompiledUnit,
    module: &ZirModule,
    name: &str,
) -> Result<FuncId, Box<dyn Error>> {
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if unit.interner.resolve(fdef.name) == Some(name) {
            return Ok(fid);
        }
    }
    Err(format!("function `{name}` not found in ZirModule").into())
}

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const COMPILER_SYMBOL_DENYLIST: &[&str] = &[
    "zed_check",
    "zed_stage",
    "zed_syntax",
    "zed_opt",
    "zed_resolve",
    "cranelift",
];

fn assert_4way_parity(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, expected, "{tag}: kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected,
        "{tag}: pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "{tag}: post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag}: AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_dir: PathBuf = std::env::temp_dir().join(format!(
        "zed_r7_egraph_sym_{}_{}_{}",
        std::process::id(),
        seq,
        tag
    ));
    fs::create_dir_all(&tmp_dir)?;
    let exe_path = tmp_dir.join(tag);
    let build_cfg = BuildConfig {
        strip: true,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        output_mode: AotOutputMode::PrintResult,
        ..BuildConfig::new(&exe_path)
    };
    let obj = emit_aot_object(&unit, &build_cfg)?;
    let linked = link_aot_object(&obj, &build_cfg)?;
    let elf_bytes = fs::read(&linked.binary.path)?;
    let _ = fs::remove_dir_all(&tmp_dir);
    assert!(linked.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_info = inspect_elf64(&elf_bytes)?;
    for sym in elf_info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(elf_info.undefined.iter().map(String::as_str))
    {
        for forbidden in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.contains(forbidden),
                "{tag}: compiler symbol `{sym}` leaked into stripped AOT ELF"
            );
        }
    }
    Ok(())
}

/// Validates `canonical`, wraps its entry function with a 0-arg `main` passing
/// concrete `args`, plans RC via `plan_module_rc`, executes natively via
/// `run_zir_jit`, and asserts `live_objects == 0` and bit-exact output parity.
fn assert_canonical_module_exec_parity(
    tag: &str,
    canonical: &ZirModule,
    args: &[(ConstVal, ZirType)],
    unit: &CompiledUnit,
    expected: &str,
) -> TestRes {
    validate_module(canonical)?;
    let mut wrapped = canonical.clone();
    let target_fid = wrapped.entry.ok_or("missing canonical entry")?;
    let target_body = wrapped
        .funcs
        .get(target_fid)
        .ok_or("missing entry fn")?
        .body;
    let target_res = wrapped
        .regions
        .get(target_body)
        .ok_or("missing entry body")?
        .results[0];
    let res_fact = wrapped.edge_facts[target_res.0 as usize].clone();
    let sp = Span::synthetic();

    let main_rid = wrapped.regions.try_push(Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    })?;

    let mut arg_vids: Vec<ValueId> = Vec::with_capacity(args.len());
    let mut main_nodes = Vec::with_capacity(args.len() + 1);
    for (cv, ty) in args {
        let cid = wrapped.consts.try_push(cv.clone())?;
        let next_nid = zed_zir::NodeId(u32::try_from(wrapped.nodes.len())?);
        let vid = wrapped.values.try_push(ValueDef {
            region: main_rid,
            origin: ValueOrigin::NodeOutput {
                node: next_nid,
                index: 0,
            },
            name: None,
        })?;
        wrapped.edge_facts.push(EdgeFact::typed(ty.clone()));
        let out_start = u32::try_from(wrapped.value_pool.len())?;
        wrapped.value_pool.push(vid);
        let nid = wrapped.nodes.try_push(Node {
            region: main_rid,
            kind: NodeKind::Const(cid),
            inputs: IdSpan::new(0, 0),
            outputs: IdSpan::new(out_start, 1),
        })?;
        wrapped.node_spans.push(sp);
        main_nodes.push(nid);
        arg_vids.push(vid);
    }

    let call_nid_idx = zed_zir::NodeId(u32::try_from(wrapped.nodes.len())?);
    let call_vid = wrapped.values.try_push(ValueDef {
        region: main_rid,
        origin: ValueOrigin::NodeOutput {
            node: call_nid_idx,
            index: 0,
        },
        name: None,
    })?;
    wrapped.edge_facts.push(res_fact);
    let in_start = u32::try_from(wrapped.value_pool.len())?;
    wrapped.value_pool.extend_from_slice(&arg_vids);
    let out_start = u32::try_from(wrapped.value_pool.len())?;
    wrapped.value_pool.push(call_vid);
    let call_nid = wrapped.nodes.try_push(Node {
        region: main_rid,
        kind: NodeKind::Apply {
            target: ApplyTarget::Direct(target_fid),
        },
        inputs: IdSpan::new(in_start, u32::try_from(arg_vids.len())?),
        outputs: IdSpan::new(out_start, 1),
    })?;
    wrapped.node_spans.push(sp);
    main_nodes.push(call_nid);

    let mr = wrapped
        .regions
        .get_mut(main_rid)
        .ok_or("missing main reg")?;
    mr.nodes = main_nodes;
    mr.results = vec![call_vid];

    let main_sym = find_func(unit, &unit.elaborated().ok_or("elab")?.module, "main")?;
    let main_name = unit
        .elaborated()
        .ok_or("elab")?
        .module
        .funcs
        .get(main_sym)
        .ok_or("main")?
        .name;
    let main_fid = wrapped.funcs.try_push(FuncDef {
        name: main_name,
        body: main_rid,
        exported: true,
        span: sp,
    })?;
    wrapped.entry = Some(main_fid);

    let rc_plan = plan_module_rc(&wrapped)?;
    let out = run_zir_jit(
        &wrapped,
        &rc_plan,
        unit.atoms,
        &unit.interner,
        &RunConfig::default(),
        None,
    )?;
    assert_eq!(
        out.live_objects, 0,
        "{tag}: canonical_module JIT leaked heap objects"
    );
    assert_eq!(
        out.canonical, expected,
        "{tag}: converged canonical_module JIT output mismatch"
    );
    Ok(())
}

fn int_arg(v: i64) -> (ConstVal, ZirType) {
    (ConstVal::Int(Int::from(v)), ZirType::Int)
}

fn f64_arg(v: f64) -> (ConstVal, ZirType) {
    (ConstVal::F64(CanonF64::new(v)), ZirType::F64)
}

#[test]
fn multi_spelling_zed_programs_converge_verify_and_pass_4way_parity() -> TestRes {
    // 1. Multi-spelling integer polynomial factoring & AC reassociation (all evaluate to 42).
    let poly_spellings = [
        (
            "r7_eg_poly_a",
            "f(a: int, b: int, c: int) -> int = (a * b) + (a * c);\nmain() -> int = f(6, 3, 4);\n",
        ),
        (
            "r7_eg_poly_b",
            "f(a: int, b: int, c: int) -> int = a * (c + b);\nmain() -> int = f(6, 3, 4);\n",
        ),
        (
            "r7_eg_poly_c",
            "f(a: int, b: int, c: int) -> int = ((c * a) + 0) + ((1 * b) * a);\nmain() -> int = f(6, 3, 4);\n",
        ),
    ];
    let dist_cfg = ZirConvergeConfig {
        include_distributive: true,
        cert: CertEmitConfig {
            active_flags: CertLawFlags::EXACT_DEFAULT.with_bits(CertLawFlags::DISTRIBUTIVE_BIT),
            ..CertEmitConfig::default()
        },
        ..ZirConvergeConfig::default()
    };
    let dist_pol = VerifyPolicy::strict_default().allow_distributive();

    let mut poly_digests = Vec::new();
    let poly_args = [int_arg(6), int_arg(3), int_arg(4)];
    for (tag, src) in poly_spellings {
        let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
        assert!(
            !unit.has_errors(),
            "{tag}: {}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
        let zir = &unit.elaborated().ok_or("missing elaborated ZIR")?.module;
        let fid = find_func(&unit, zir, "f")?;
        let conv = converge_zir_func(zir, fid, &dist_cfg, &unit.interner)?;
        let decoded = decode_egraph_cert(&encode_egraph_cert(&conv.cert))?;
        assert_eq!(
            verify_egraph_cert(&decoded, &dist_pol)?.grade,
            Grade::Proved
        );
        assert_canonical_module_exec_parity(
            tag,
            &conv.canonical_module,
            &poly_args,
            &unit,
            "int:42",
        )?;
        poly_digests.push(conv.canonical_digest);
        assert_4way_parity(tag, src, "int:42")?;
    }
    assert_eq!(poly_digests[0], poly_digests[1]);
    assert_eq!(poly_digests[1], poly_digests[2]);

    // 2. Identities, double negation, self-subtraction, constant folding.
    let id_spellings = [
        (
            "r7_eg_id_a",
            "f(x: int, y: int) -> int = -(-((x + 0) * 1)) + (y - y) + (10 - 5);\nmain() -> int = f(37, 99);\n",
        ),
        (
            "r7_eg_id_b",
            "f(x: int, y: int) -> int = 5 + x;\nmain() -> int = f(37, 99);\n",
        ),
    ];
    let cfg = ZirConvergeConfig::default();
    let policy = VerifyPolicy::strict_default();
    let id_args = [int_arg(37), int_arg(99)];
    let mut id_digests = Vec::new();
    for (tag, src) in id_spellings {
        let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
        assert!(!unit.has_errors());
        let zir = &unit.elaborated().ok_or("missing elaborated ZIR")?.module;
        let fid = find_func(&unit, zir, "f")?;
        let conv = converge_zir_func(zir, fid, &cfg, &unit.interner)?;
        assert_eq!(
            verify_egraph_cert(&conv.cert, &policy)?.grade,
            Grade::Proved
        );
        assert_canonical_module_exec_parity(
            tag,
            &conv.canonical_module,
            &id_args,
            &unit,
            "int:42",
        )?;
        id_digests.push(conv.canonical_digest);
        assert_4way_parity(tag, src, "int:42")?;
    }
    assert_eq!(id_digests[0], id_digests[1]);

    // 3. Bitwise idempotence + commutativity spellings (`bitAnd`, `bitOr`, `bitXor`) & Int->Bool comparison.
    let bit_spellings = [
        (
            "r7_eg_bit_a",
            "f(a: int, b: int) -> int = bitOr(bitAnd(a, a), bitAnd(b, b)) + bitXor(a, a);\nmain() -> int = f(40, 2);\n",
        ),
        (
            "r7_eg_bit_b",
            "f(a: int, b: int) -> int = bitOr(b, a);\nmain() -> int = f(40, 2);\n",
        ),
    ];
    let bit_args = [int_arg(40), int_arg(2)];
    let mut bit_digests = Vec::new();
    for (tag, src) in bit_spellings {
        let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
        assert!(!unit.has_errors());
        let zir = &unit.elaborated().ok_or("missing elaborated ZIR")?.module;
        let fid = find_func(&unit, zir, "f")?;
        let conv = converge_zir_func(zir, fid, &cfg, &unit.interner)?;
        assert_eq!(
            verify_egraph_cert(&conv.cert, &policy)?.grade,
            Grade::Proved
        );
        assert_canonical_module_exec_parity(
            tag,
            &conv.canonical_module,
            &bit_args,
            &unit,
            "int:42",
        )?;
        bit_digests.push(conv.canonical_digest);
        assert_4way_parity(tag, src, "int:42")?;
    }
    assert_eq!(bit_digests[0], bit_digests[1]);

    let cmp_src = "f(a: int, b: int) -> bool = ((a + 0) + b) < 50;\nmain() -> bool = f(10, 20);\n";
    let cmp_unit = compile_source("r7_eg_cmp.zed", cmp_src, CompileConfig::default())?;
    assert!(!cmp_unit.has_errors());
    let cmp_zir = &cmp_unit
        .elaborated()
        .ok_or("missing elaborated ZIR")?
        .module;
    let cmp_conv = converge_zir_func(
        cmp_zir,
        find_func(&cmp_unit, cmp_zir, "f")?,
        &cfg,
        &cmp_unit.interner,
    )?;
    assert_eq!(
        verify_egraph_cert(&cmp_conv.cert, &policy)?.grade,
        Grade::Proved
    );
    assert_canonical_module_exec_parity(
        "r7_eg_cmp",
        &cmp_conv.canonical_module,
        &[int_arg(10), int_arg(20)],
        &cmp_unit,
        "bool:true",
    )?;
    assert_4way_parity("r7_eg_cmp", cmp_src, "bool:true")?;
    Ok(())
}

#[test]
fn cryptosafe_secret_and_strict_ieee_float_isolation_4way_parity() -> TestRes {
    // 1. Secret parameter: SecretSafe (k + 0) * 1 == k converges; PublicOnly k * 0 != 0 does NOT!
    let sec_a_src = "f(k: int) -> int = (k + 0) * 1;\nmain() -> int = f(42);\n";
    let sec_b_src = "f(k: int) -> int = k;\nmain() -> int = f(42);\n";
    let sec_z_src = "f(k: int) -> int = k * 0;\nmain() -> int = f(42);\n";
    let pub_z_src = "f(k: int) -> int = 0;\nmain() -> int = f(42);\n";

    let sec_cfg = ZirConvergeConfig {
        secret_params: vec![0],
        ..ZirConvergeConfig::default()
    };
    let sec_pol = VerifyPolicy::strict_default().with_secret_vars(vec![0]);

    let run_sec = |tag: &str, src: &str, expect: &str| -> Result<_, Box<dyn Error>> {
        let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
        assert!(!unit.has_errors());
        let zir = &unit.elaborated().ok_or("missing elaborated ZIR")?.module;
        let fid = find_func(&unit, zir, "f")?;
        let conv = converge_zir_func(zir, fid, &sec_cfg, &unit.interner)?;
        let rep = verify_egraph_cert(&conv.cert, &sec_pol)?;
        assert_eq!(rep.grade, Grade::Proved);
        assert_canonical_module_exec_parity(
            tag,
            &conv.canonical_module,
            &[int_arg(42)],
            &unit,
            expect,
        )?;
        assert_4way_parity(tag, src, expect)?;
        Ok((conv.canonical_digest, rep.root_is_secret))
    };

    let (da, sa) = run_sec("r7_eg_sec_a", sec_a_src, "int:42")?;
    let (db, sb) = run_sec("r7_eg_sec_b", sec_b_src, "int:42")?;
    let (dz, sz) = run_sec("r7_eg_sec_z", sec_z_src, "int:0")?;
    let (dp, _) = run_sec("r7_eg_pub_z", pub_z_src, "int:0")?;
    assert_eq!(da, db);
    assert!(sa && sb && sz);
    assert_ne!(dz, dp);

    // 2. Strict IEEE 754 non-associativity: (1e16 + -1e16) + 1.0 == 1.0 vs 1e16 + (-1e16 + 1.0) == 0.0!
    //    Both converged canonical modules execute directly via JIT with exact distinct bit patterns!
    let ieee_left = "f(a: f64, b: f64, c: f64) -> f64 = (a + b) + c;\nmain() -> f64 = f(10000000000000000.0, -10000000000000000.0, 1.0);\n";
    let ieee_right = "f(a: f64, b: f64, c: f64) -> f64 = a + (b + c);\nmain() -> f64 = f(10000000000000000.0, -10000000000000000.0, 1.0);\n";
    let cfg = ZirConvergeConfig::default();
    let policy = VerifyPolicy::strict_default();

    let u_l = compile_source("r7_eg_ieee_l.zed", ieee_left, CompileConfig::default())?;
    let u_r = compile_source("r7_eg_ieee_r.zed", ieee_right, CompileConfig::default())?;
    assert!(!u_l.has_errors());
    assert!(!u_r.has_errors());
    let zl = &u_l.elaborated().ok_or("missing elaborated ZIR")?.module;
    let zr = &u_r.elaborated().ok_or("missing elaborated ZIR")?.module;
    let cl = converge_zir_func(zl, find_func(&u_l, zl, "f")?, &cfg, &u_l.interner)?;
    let cr = converge_zir_func(zr, find_func(&u_r, zr, "f")?, &cfg, &u_r.interner)?;
    assert_ne!(cl.canonical_digest, cr.canonical_digest);
    assert_eq!(verify_egraph_cert(&cl.cert, &policy)?.grade, Grade::Proved);
    assert_eq!(verify_egraph_cert(&cr.cert, &policy)?.grade, Grade::Proved);

    let ieee_args = [f64_arg(1e16), f64_arg(-1e16), f64_arg(1.0)];
    assert_canonical_module_exec_parity(
        "r7_eg_ieee_l",
        &cl.canonical_module,
        &ieee_args,
        &u_l,
        "f64:0x3ff0000000000000",
    )?;
    assert_canonical_module_exec_parity(
        "r7_eg_ieee_r",
        &cr.canonical_module,
        &ieee_args,
        &u_r,
        "f64:0x0000000000000000",
    )?;
    assert_4way_parity("r7_eg_ieee_l", ieee_left, "f64:0x3ff0000000000000")?;
    assert_4way_parity("r7_eg_ieee_r", ieee_right, "f64:0x0000000000000000")?;

    // 3. Real compiler-emitted TraceOrderCert bridged with EGraphCert & verified in tiny TCB!
    let tr_src = "f(x: int) -> int = x + 0;\nmain() -> int = f(42);\n";
    let u_tr = compile_source("r7_eg_trace.zed", tr_src, CompileConfig::default())?;
    assert!(!u_tr.has_errors());
    let before_mod = &u_tr.elaborated().ok_or("missing elaborated ZIR")?.module;
    let before_trace = u_tr
        .pre_spec_trace_order_cert
        .as_ref()
        .ok_or("missing pre_spec_trace_order_cert")?;
    let fid = find_func(&u_tr, before_mod, "f")?;

    let mut eg = EGraph::new();
    let root = lower_zir_func_to_egraph(before_mod, fid, &mut eg, &[])?;
    let _ = eg.rebuild()?;
    let rules = standard_algebraic_rules();
    let _ = BackoffScheduler::new(SchedulerConfig::default())?.saturate(&mut eg, &rules)?;
    let ext = extract_acyclic(
        &eg,
        root,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;

    let after_src = "f(x: int) -> int = x;\nmain() -> int = f(42);\n";
    let u_after = compile_source(
        "egraph_trace_after.zed",
        after_src,
        CompileConfig::default(),
    )?;
    let after_mod = &u_after.elaborated().ok_or("missing after elab")?.module;
    let after_trace = u_after
        .pre_spec_trace_order_cert
        .as_ref()
        .ok_or("missing after trace_order_cert")?;
    let prov: Vec<_> = after_mod
        .ddg_ranks
        .iter()
        .filter_map(|ar| {
            before_mod
                .ddg_ranks
                .iter()
                .find(|br| br.version_rank == ar.version_rank)
                .map(|br| (ar.value, br.value))
        })
        .collect();
    assert_eq!(
        alpha_hash_module(before_mod, &u_tr.interner)?,
        before_trace.module_alpha_hash
    );
    let tctx = TraceOrderContext {
        before_module: before_mod,
        before_trace,
        after_module: after_mod,
        after_trace,
        value_provenance: &prov,
        interner: &u_tr.interner,
    };
    let tr_cert = emit_egraph_cert_with_trace_order(
        &eg,
        root,
        &ext,
        &rules,
        &CertEmitConfig::default(),
        &tctx,
    )?;
    let tr_rep = verify_egraph_cert_with_trace_order(
        &tr_cert,
        &policy,
        before_mod,
        before_trace,
        after_mod,
        after_trace,
        &u_tr.interner,
    )?;
    assert_eq!(tr_rep.grade, Grade::Proved);
    Ok(())
}
