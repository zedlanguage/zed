//! Certified `Theta` invariant subgraph hoisting (`hoist/**` + `hoist_check*.rs`)
//! integration, fail-closed barrier, 4-way `< 1 MB` stripped AOT ELF parity,
//! and Core-0 Hardware-PMU `1x -> 8x` scaling + retired-instruction reduction suite.

#![forbid(unsafe_code)]

use std::{cell::RefCell, error::Error, fs, process::Command};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, WorkMetric, black_box,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::hoist::{
    HoistDirective, HoistKind, HoistPlan, HoistRefusalReason, build_hoist_cert,
    hoist_invariant_subgraphs, hoist_theta_invariants,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_verify::{
    Grade, HoistCert, HoistCheckError, HoistStepCert, HoistStepKind, compute_hoist_cert_digest,
    verify_hoist_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, ParBoolOp, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirModule, ZirType, alpha_hash_module, plan_module_rc, validate_module,
    verify_rc_balance,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res<T> = Result<T, Box<dyn Error>>;
type TestRes = Res<()>;

const HOIST_4WAY_SRC: &str = r#"
local make_arr(n: int) -> [int] = loop i {
  initial out: [int] = []; while i < n; out' = out.push(i * 3 + 1); out'
};
local sum_nested(
  rows: int, cols: int, xs: [int], bs: Bytes, cfg: { stride: int, bias: int }, dims: (int, int),
) -> int = loop r {
  initial total = 0; while r < rows;
  row_sum = loop c {
    initial acc = 0; while c < cols;
    eff = cfg.stride * dims[1] + xs.len + bs.len;
    row_off = r * eff + cfg.bias;
    acc' = acc + row_off + c; acc'
  };
  total' = total + row_sum; total'
};
@cryptosafe
local cs_loop(n: int, k: int) -> int = loop i {
  initial acc = 0; while i < n; inv = k * k + 11; acc' = acc + inv + i; acc'
};
main() -> int = sum_nested(4, 8, make_arr(6), Bytes(1, 2, 3, 4), { stride: 5, bias: 17 }, (2, 3))
  + cs_loop(5, 7);
"#;

fn p(ty: ZirType) -> ParamSpec {
    ParamSpec::typed(None, ty)
}
fn ci(b: &mut ModuleBuilder, r: RegionId, v: i64) -> Res<ValueId> {
    let f = EdgeFact::typed(ZirType::Int);
    Ok(
        b.emit_const(r, ConstVal::Int(Int::from(v)), f, Span::synthetic())?
            .1,
    )
}

fn pi(b: &mut ModuleBuilder, r: RegionId, op: PrimOp, ins: &[ValueId]) -> Res<(NodeId, ValueId)> {
    let fi = EdgeFact::typed(ZirType::Int);
    Ok(b.emit_prim(r, op, ins, fi, Span::synthetic())?)
}

fn pb(b: &mut ModuleBuilder, r: RegionId, op: PrimOp, ins: &[ValueId]) -> Res<ValueId> {
    let fb = EdgeFact::typed(ZirType::Bool);
    Ok(b.emit_prim(r, op, ins, fb, Span::synthetic())?.1)
}

fn compile_zir_jit(module: &ZirModule) -> Res<JitModule> {
    validate_module(module)?;
    let rc_plan = plan_module_rc(module)?;
    verify_rc_balance(module, &rc_plan)?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    Ok(JitModule::compile(module, &rc_plan, cfg)?)
}

fn build_nested_chain_kernel() -> Res<(ZirModule, Interner, [NodeId; 5])> {
    let (mut intr, sp) = (Interner::new(), Span::synthetic());
    let s_stride = intr.intern("stride");
    let ta = ZirType::Array(Box::new(ZirType::Int));
    let trec = ZirType::Record(vec![(s_stride, ZirType::Int)]);
    let ttup = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let th_tys = [
        ZirType::Int,
        ZirType::Int,
        ZirType::Int,
        ta,
        ZirType::Bytes,
        trec,
        ttup,
    ];
    let th_facts: Vec<_> = th_tys.iter().cloned().map(EdgeFact::typed).collect();
    let th_ps: Vec<_> = th_tys.into_iter().map(p).collect();
    let mut b = ModuleBuilder::new();
    let (fid, r_fn, fp) = b.begin_function(intr.intern("row_kernel"), &th_ps[1..], true, sp)?;
    b.set_entry(fid);
    let c0 = ci(&mut b, r_fn, 0)?;
    let (r_out, op) = b.create_region(RegionKind::ThetaBody, &th_ps)?;
    let (oc1, oc0) = (ci(&mut b, r_out, 1)?, ci(&mut b, r_out, 0)?);
    let (r_in, ip) = b.create_region(RegionKind::ThetaBody, &th_ps)?;
    let (ic1, ic0, c_bias) = (
        ci(&mut b, r_in, 1)?,
        ci(&mut b, r_in, 0)?,
        ci(&mut b, r_in, 17)?,
    );
    let (n_alen, v_alen) = pi(&mut b, r_in, PrimOp::ArrayLen, &[ip[3]])?;
    let (n_blen, v_blen) = pi(&mut b, r_in, PrimOp::BytesLen, &[ip[4]])?;
    let (n_rget, v_rget) = pi(&mut b, r_in, PrimOp::RecordGet(s_stride), &[ip[5]])?;
    let (n_tget, v_tget) = pi(&mut b, r_in, PrimOp::TupleGet(1), &[ip[6]])?;
    let (_, v_eff) = pi(&mut b, r_in, PrimOp::Mul, &[v_rget, v_tget])?;
    let (_, v_lens) = pi(&mut b, r_in, PrimOp::Add, &[v_alen, v_blen])?;
    let (_, v_span) = pi(&mut b, r_in, PrimOp::Add, &[v_eff, v_lens])?;
    let (_, v_rmul) = pi(&mut b, r_in, PrimOp::Mul, &[ip[2], v_span])?;
    let (n_row, v_row) = pi(&mut b, r_in, PrimOp::Add, &[v_rmul, c_bias])?;
    let (_, v_t1) = pi(&mut b, r_in, PrimOp::Add, &[ip[1], v_row])?;
    let (_, v_acc) = pi(&mut b, r_in, PrimOp::Add, &[v_t1, ip[0]])?;
    let (_, v_cn) = pi(&mut b, r_in, PrimOp::Sub, &[ip[0], ic1])?;
    let v_ci = pb(&mut b, r_in, PrimOp::Gt, &[v_cn, ic0])?;
    b.set_region_results(
        r_in,
        &[v_ci, v_cn, v_acc, ip[2], ip[3], ip[4], ip[5], ip[6]],
    )?;
    let in_args = [op[2], op[1], op[0], op[3], op[4], op[5], op[6]];
    let (_, in_o) = b.emit_theta(r_out, r_in, &in_args, &th_facts, sp)?;
    let (_, v_rn) = pi(&mut b, r_out, PrimOp::Sub, &[op[0], oc1])?;
    let v_co = pb(&mut b, r_out, PrimOp::Gt, &[v_rn, oc0])?;
    b.set_region_results(
        r_out,
        &[v_co, v_rn, in_o[1], op[2], op[3], op[4], op[5], op[6]],
    )?;
    let out_args = [fp[0], c0, fp[1], fp[2], fp[3], fp[4], fp[5]];
    let (_, out_o) = b.emit_theta(r_fn, r_out, &out_args, &th_facts, sp)?;
    b.set_region_results(r_fn, &[out_o[1]])?;
    let m = b.finish();
    validate_module(&m)?;
    Ok((m, intr, [n_alen, n_blen, n_rget, n_tget, n_row]))
}

fn build_pure_scalar_chain_kernel() -> Res<(ZirModule, Interner)> {
    let (mut intr, sp) = (Interner::new(), Span::synthetic());
    let fi = EdgeFact::typed(ZirType::Int);
    let ps = vec![p(ZirType::Int); 4];
    let mut b = ModuleBuilder::new();
    let (fid, r_fn, fp) = b.begin_function(intr.intern("scalar_chain"), &ps[..3], true, sp)?;
    b.set_entry(fid);
    let c0 = ci(&mut b, r_fn, 0)?;
    let (r_th, tp) = b.create_region(RegionKind::ThetaBody, &ps)?;
    let (c1, c0_in, c7) = (
        ci(&mut b, r_th, 1)?,
        ci(&mut b, r_th, 0)?,
        ci(&mut b, r_th, 7)?,
    );
    let mut prev = tp[2];
    for step in 0..6 {
        let (_, m) = pi(&mut b, r_th, PrimOp::Mul, &[prev, tp[3]])?;
        let (_, a) = pi(
            &mut b,
            r_th,
            PrimOp::Add,
            &[m, if step % 2 == 0 { c7 } else { tp[2] }],
        )?;
        prev = a;
    }
    let (_, v_acc) = pi(&mut b, r_th, PrimOp::Add, &[tp[1], prev])?;
    let (_, v_i) = pi(&mut b, r_th, PrimOp::Sub, &[tp[0], c1])?;
    let v_k = pb(&mut b, r_th, PrimOp::Gt, &[v_i, c0_in])?;
    b.set_region_results(r_th, &[v_k, v_i, v_acc, tp[2], tp[3]])?;
    let (_, to) = b.emit_theta(r_fn, r_th, &[fp[0], c0, fp[1], fp[2]], &vec![fi; 4], sp)?;
    b.set_region_results(r_fn, &[to[1]])?;
    let m = b.finish();
    validate_module(&m)?;
    Ok((m, intr))
}

#[test]
fn hoist_cert_01_multi_node_chains_lengths_offsets_and_projections_verified() -> TestRes {
    let (module, intr, key_nodes) = build_nested_chain_kernel()?;
    let e = FastHashSet::default();
    let (outcome, plan) = hoist_theta_invariants(&module, &e, &e, &e, &e)?;
    assert_eq!(
        (
            outcome.report.refused_unsafe_count,
            outcome.report.witnesses.len()
        ),
        (0, 10)
    );
    let hoisted: FastHashSet<NodeId> = outcome.report.witnesses.iter().map(|w| w.node).collect();
    for nid in key_nodes {
        assert!(hoisted.contains(&nid), "expected {nid:?} hoisted");
    }
    let w_row = outcome
        .report
        .witnesses
        .iter()
        .find(|w| w.node == key_nodes[4])
        .ok_or("row")?;
    assert_eq!((w_row.from_depth, w_row.to_depth), (2, 1));
    let cert = build_hoist_cert(&module, &outcome, &plan, &intr)?;
    let audit = verify_hoist_cert(&module, &outcome.module, &cert, &intr)?;
    assert_eq!((audit.grade, audit.steps_verified), (Grade::Proved, 10));
    Ok(())
}

#[test]
fn hoist_cert_02_fail_closed_trap_effect_cryptosafe_and_tamper_barriers() -> TestRes {
    let (mut intr, sp) = (Interner::new(), Span::synthetic());
    let (s_ok, s_miss) = (intr.intern("ok"), intr.intern("missing"));
    let (fi, fb) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let trec = ZirType::Record(vec![(s_ok, ZirType::Int)]);
    let ttup = ZirType::Tuple(vec![ZirType::Int]);
    let (frec, ftup) = (EdgeFact::typed(trec.clone()), EdgeFact::typed(ttup.clone()));
    let ps = [p(ZirType::Int), p(trec), p(ttup)];
    let mut b = ModuleBuilder::new();
    let (fid, r_fn, fp) = b.begin_function(intr.intern("barriers"), &ps, true, sp)?;
    b.set_entry(fid);
    let (r_th, tp) = b.create_region(RegionKind::ThetaBody, &ps)?;
    let c1 = ci(&mut b, r_th, 1)?;
    let (n_oob, _) = pi(&mut b, r_th, PrimOp::TupleGet(5), &[tp[2]])?;
    let (n_mrg, _) = pi(&mut b, r_th, PrimOp::RecordGet(s_miss), &[tp[1]])?;
    let mut fimp = fi.clone();
    fimp.purity = zed_zir::Purity::Impure;
    let (n_st, _) = b.emit_prim(r_th, PrimOp::Add, &[tp[0], c1], fimp, sp)?;
    let vk = pb(&mut b, r_th, PrimOp::Gt, &[tp[0], c1])?;
    b.set_region_results(r_th, &[vk, tp[0], tp[1], tp[2]])?;
    let (_, to) = b.emit_theta(
        r_fn,
        r_th,
        &[fp[0], fp[1], fp[2]],
        &[fi.clone(), frec, ftup],
        sp,
    )?;
    let (r_pb, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (r_cs, ctp) = b.create_region(RegionKind::ThetaBody, &[p(ZirType::Int)])?;
    let (n_cs, v_cs) = pi(&mut b, r_cs, PrimOp::Add, &[ctp[0], ctp[0]])?;
    let vcsk = pb(&mut b, r_cs, PrimOp::Gt, &[v_cs, ctp[0]])?;
    b.set_region_results(r_cs, &[vcsk, ctp[0]])?;
    let (_, cso) = b.emit_theta(r_pb, r_cs, &[to[0]], std::slice::from_ref(&fi), sp)?;
    let pbv = pb(&mut b, r_pb, PrimOp::Gt, &[cso[0], fp[0]])?;
    b.set_region_results(r_pb, &[pbv])?;
    let (r_pb2, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let pbv2 = pb(&mut b, r_pb2, PrimOp::Gt, &[fp[0], fp[0]])?;
    b.set_region_results(r_pb2, &[pbv2])?;
    let (_, vpb) = b.emit_par_bool(r_fn, ParBoolOp::And, true, &[], &[r_pb, r_pb2], fb, sp)?;
    b.set_region_results(r_fn, &[vpb])?;
    let m = b.finish();
    validate_module(&m)?;

    let plan = HoistPlan {
        directives: [n_oob, n_mrg, n_st, n_cs]
            .into_iter()
            .map(|node| HoistDirective {
                node,
                kind: HoistKind::InitOnce,
            })
            .collect(),
        ..HoistPlan::default()
    };
    let out = hoist_invariant_subgraphs(&m, &plan)?;
    assert_eq!(
        (out.report.witnesses.len(), out.report.refusals.len()),
        (0, 4)
    );
    let rs: Vec<HoistRefusalReason> = out.report.refusals.iter().map(|r| r.reason).collect();
    for r in [
        HoistRefusalReason::FallibleInZeroTripLoop,
        HoistRefusalReason::ImpureNode,
        HoistRefusalReason::SecretOrCryptosafe,
    ] {
        assert!(rs.contains(&r));
    }

    let bh = alpha_hash_module(&m, &intr)?;
    let forge = |node: NodeId, from: RegionId, to_r: RegionId, remapped: usize| {
        let s = HoistStepCert {
            node,
            from_region: from,
            to_region: to_r,
            from_depth: 1,
            to_depth: 0,
            kind: HoistStepKind::InitOnce,
            remapped_inputs: remapped,
        };
        let cert_digest = compute_hoist_cert_digest(bh, bh, &[s], &[], &[]);
        HoistCert {
            before_hash: bh,
            after_hash: bh,
            steps: vec![s],
            known_non_zero_trip_loops: vec![],
            discharged_fallible_nodes: vec![],
            cert_digest,
        }
    };
    let cases = [
        (
            n_oob,
            r_th,
            r_fn,
            1,
            HoistCheckError::FallibleInZeroTripLoop(n_oob),
        ),
        (
            n_mrg,
            r_th,
            r_fn,
            1,
            HoistCheckError::FallibleInZeroTripLoop(n_mrg),
        ),
        (n_st, r_th, r_fn, 1, HoistCheckError::ImpureNode(n_st)),
        (n_cs, r_cs, r_pb, 2, HoistCheckError::CryptosafeNode(n_cs)),
    ];
    for (n, fr, tr, rm, exp) in cases {
        assert_eq!(
            verify_hoist_cert(&m, &m, &forge(n, fr, tr, rm), &intr),
            Err(exp)
        );
    }
    let mut bad = forge(n_oob, r_th, r_fn, 1);
    bad.cert_digest = zed_hash::Digest::from_bytes([0x5A; 32]);
    assert_eq!(
        verify_hoist_cert(&m, &m, &bad, &intr),
        Err(HoistCheckError::CertDigestMismatch)
    );
    Ok(())
}

#[test]
fn hoist_cert_03_four_way_differential_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let rep = verify_differential_with_mode(
        "hoist_4way.zed",
        HOIST_4WAY_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(
        [
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        ],
        [&rep.kernel_canonical; 3]
    );

    let cu = compile_source_with_mode(
        "hoist_4way.zed",
        HOIST_4WAY_SRC,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    assert!(!cu.diagnostics.has_errors());
    let res = cu.residual().ok_or("missing residual")?;
    let out_dir = std::env::temp_dir().join(format!("zed_hoist_aot_{}", std::process::id()));
    fs::create_dir_all(&out_dir)?;
    let exe_path = out_dir.join("hoist_4way_bin");
    let mut aot = AotConfig::default();
    (aot.opt_level, aot.atoms, aot.output_mode) =
        (OptLevel::Speed, cu.atoms, AotOutputMode::PrintResult);
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &aot,
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    link_executable(&obj, &link_cfg)?;
    let elf_bytes = fs::read(&exe_path)?;
    eprintln!(
        "[aot] stripped_elf_bytes={} canonical={}",
        elf_bytes.len(),
        rep.kernel_canonical
    );
    assert!((elf_bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES);
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(elf.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    assert!(
        elf.defined
            .iter()
            .all(|s| COMPILER_SYMBOL_DENYLIST.iter().all(|d| !s.name.contains(d)))
    );
    let out = Command::new(&exe_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn hoist_cert_04_core0_pmu_retired_instruction_reduction_and_1x_to_8x_zero_heap() -> TestRes {
    let (before, intr) = build_pure_scalar_chain_kernel()?;
    let e = FastHashSet::default();
    let (outcome, plan) = hoist_theta_invariants(&before, &e, &e, &e, &e)?;
    assert_eq!(outcome.report.witnesses.len(), 13);
    let cert = build_hoist_cert(&before, &outcome, &plan, &intr)?;
    assert_eq!(
        verify_hoist_cert(&before, &outcome.module, &cert, &intr)?.grade,
        Grade::Proved
    );

    let (jit_before, jit_after) = (compile_zir_jit(&before)?, compile_zir_jit(&outcome.module)?);
    let fid = before.entry.ok_or("missing entry")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let (an, ax, ay) = (OwnedWord::int(256), OwnedWord::int(3), OwnedWord::int(5));
    let wb = jit_before.call_func_owned(fid, &mut ctx, &[&an, &ax, &ay])?;
    let wa = jit_after.call_func_owned(fid, &mut ctx, &[&an, &ax, &ay])?;
    assert_eq!(wb.as_int(), wa.as_int());
    ctx.heap.release(wb)?;
    ctx.heap.release(wa)?;
    assert_eq!(ctx.heap.live_objects(), 0);

    let run_scale = |name: &str, jit: &JitModule| {
        check_scaling(
            name,
            4_096,
            5,
            |n| {
                (
                    RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
                    OwnedWord::int(n as i64),
                    OwnedWord::int(3),
                    OwnedWord::int(5),
                )
            },
            |(cc, nw, xw, yw)| {
                let mut c = cc.borrow_mut();
                let w = jit
                    .call_func_owned(fid, &mut c, &[nw, xw, yw])
                    .unwrap_or_else(|_| OwnedWord::int(0));
                let v = w.as_int().unwrap_or(0);
                let _ = c.heap.release(w);
                black_box(v)
            },
        )
    };
    let rep_before = run_scale("theta_chain_unhoisted", &jit_before)?;
    let rep_after = run_scale("theta_chain_hoisted", &jit_after)?;
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep_before.metric, WorkMetric::RetiredInstructions);
        assert_eq!(rep_after.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "[pmu] unhoisted_8x={} hoisted_8x={} ratio_before={:.2}x ratio_after={:.2}x",
        rep_before.work_large, rep_after.work_large, rep_before.work_ratio, rep_after.work_ratio
    );
    assert!(rep_after.work_large < rep_before.work_large);
    rep_after.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(rep_after.work_ratio <= PREFERRED_RATIO);
    rep_after.assert_bytes(BytesExpectation::ExpectZero)?;
    let quad = check_scaling(
        "hoist_cert_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut a = 0u64;
            for i in 0..n {
                for j in 0..n {
                    a = a.wrapping_add(black_box((i * 17 + j) as u64));
                }
            }
            black_box(a)
        },
    );
    assert!(quad.is_err(), "O(n^2) negative control MUST fail closed");
    Ok(())
}
