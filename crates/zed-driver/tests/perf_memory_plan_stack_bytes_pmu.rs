//! End-to-end promotion audit, fail-closed TCB negative controls, 4-way `< 1 MB`
//! stripped AOT ELF parity under `ZED_RT_ASSERT_UNIQUE=1`, and Core-0 Hardware-PMU
//! `1x -> 8x` scaling suite for UMP `StaticMemoryPlan` precision.

#![forbid(unsafe_code)]

use zed_zir::PrimOp::*;
use zed_zir::memory_plan::MAX_STACK_LOCAL_TUPLE_ARITY;

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_verify::{
    Grade, MemoryPlanCertError, build_memory_plan_cert, verify_memory_plan_cert,
    verify_region_arena_placements,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ModuleRcPlan, ParBoolOp, ParamSpec,
    PortOp, PrimOp, RegionId, RegionKind, StaticCard, StaticPlacement, ValueId, ZirModule, ZirType,
    plan_module_rc, plan_region_arenas, plan_static_memory, validate_module, verify_rc_balance,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res<T = ()> = Result<T, Box<dyn Error>>;
type SynthOut = (
    ZirModule,
    ModuleRcPlan,
    Interner,
    Vec<ValueId>,
    Vec<ValueId>,
);

fn tf(t: ZirType) -> EdgeFact {
    EdgeFact::typed(t)
}
fn ep(
    m: &mut ModuleBuilder,
    r: RegionId,
    op: PrimOp,
    ins: &[ValueId],
    f: &EdgeFact,
) -> Res<ValueId> {
    Ok(m.emit_prim(r, op, ins, f.clone(), Span::synthetic())?.1)
}
fn ek(m: &mut ModuleBuilder, r: RegionId, cv: ConstVal, f: &EdgeFact) -> Res<ValueId> {
    Ok(m.emit_const(r, cv, f.clone(), Span::synthetic())?.1)
}
fn eka(m: &mut ModuleBuilder, r: RegionId, s: zed_intern::SymId) -> Res<ValueId> {
    ek(m, r, ConstVal::Atom(s), &tf(ZirType::Atom(Some(s))))
}

const WORKLOAD_SRC: &str = r#"
struct PacketMeta { tag: int, len: int, crc: int }
struct WireFrame grammar {
  magic: u16 with endian(#big)
  seq: u32 with endian(#little)
  ts: u64 with endian(#big)
}
bench_ump_wave(n: int[0..=100000]) -> int = loop i {
  initial .acc = 0;
  while i < n;
  meta = PacketMeta(tag: i mod 17, len: 14, crc: i * 3 + 7);
  pick = if (i mod 2) == 0 { meta.tag + meta.crc } else { meta.len + meta.crc };
  tup_s = (pick, meta.len, (i * 7) mod 256, i mod 13);
  t_sum = tup_s[0] + tup_s[1] + tup_s[2] + tup_s[3];
  wire = WireFrame(magic: 0x5A4C, seq: i, ts: i * 100).serializeBytes;
  dec = WireFrame.parseBytes(wire)
    else #syntaxError(_) -> WireFrame(magic: 0, seq: 0, ts: 0);
  acc' = (acc + t_sum + dec.seq + (dec.ts mod 97)) mod 1000003;
}.acc;
bench_bad_frame() -> int {
  raw_buf = Bytes(0x5A, 0x4C, 1, 2, 3, 4, 7, 9);
  s_buf = "0123456789ab".bytes();
  b_head = (raw_buf[6] else #outOfBounds -> 0) + raw_buf.len + s_buf.len;
  dec = WireFrame.parseBytes(Bytes(0x5A, 0x4C, 0x99))
    else #syntaxError(_) -> WireFrame(magic: 11, seq: 22, ts: 33);
  dec.magic * 1000 + dec.seq * 100 + dec.ts * 10 + b_head
}
main() -> int = bench_ump_wave(48) + bench_bad_frame();
"#;

fn compile_at(tag: &str, src: &str, level: MiddleEndLevel) -> Res<CompiledUnit> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::at(level), DotAssign)?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(unit)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Res<FuncId> {
    let res = unit.residual().ok_or("missing residual")?;
    let sym = unit.interner.get(name).ok_or("missing symbol")?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == sym).then_some(fid))
        .ok_or_else(|| "missing func".into())
}

fn build_synthetic_promotion_module(blocks: usize) -> Res<SynthOut> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let (f_a, f_b, err) = (it.intern("a"), it.intern("b"), it.intern("syntaxError"));
    let (int_f, bool_f) = (tf(ZirType::Int), tf(ZirType::Bool));
    let (bytes_f, str_f) = (tf(ZirType::Bytes), tf(ZirType::Str));
    let rec_ty = ZirType::Record(vec![(f_a, ZirType::Int), (f_b, ZirType::Int)]);
    let rec_f = tf(rec_ty.clone());
    let gram_f = tf(ZirType::Union(vec![rec_ty, ZirType::Atom(Some(err))]));
    let small_f = tf(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let wide_n = MAX_STACK_LOCAL_TUPLE_ARITY + 2;
    let wide_f = tf(ZirType::Tuple(vec![ZirType::Bool; wide_n]));

    let mut mb = ModuleBuilder::new();
    let m = &mut mb;
    let (fid, r0, ps) =
        m.begin_function(it.intern("sw"), &[ParamSpec::new(bool_f.clone())], true, sp)?;
    m.set_entry(fid);
    let (ka, kb) = (eka(m, r0, f_a)?, eka(m, r0, f_b)?);
    let c1 = ek(m, r0, ConstVal::Int(Int::from(7)), &int_f)?;
    let kb_true = ek(m, r0, ConstVal::Bool(true), &bool_f)?;
    let ridx = ek(m, r0, ConstVal::Int(Int::from(0)), &int_f)?;
    let blob = ek(m, r0, ConstVal::Bytes(vec![1, 2, 3, 4]), &bytes_f)?;
    let s_lit = ek(m, r0, ConstVal::Str("0123456789abcdef_p".into()), &str_f)?;
    let i_outs = std::slice::from_ref(&int_f);

    let (mut stack_v, mut arena_v, mut acc) = (Vec::new(), Vec::new(), c1);
    for _ in 0..blocks {
        let rec = ep(m, r0, RecordMake, &[ka, acc, kb, c1], &rec_f)?;
        let (b0, _) = m.create_region(RegionKind::GammaBranch, &[])?;
        let ra = ep(m, b0, RecordGet(f_a), &[rec], &int_f)?;
        m.set_region_results(b0, &[ra])?;
        let (b1, _) = m.create_region(RegionKind::GammaBranch, &[])?;
        let rb = ep(m, b1, RecordGet(f_b), &[rec], &int_f)?;
        m.set_region_results(b1, &[rb])?;
        let (_, g_out) = m.emit_gamma(r0, ps[0], &[], &[b0, b1], i_outs, sp)?;

        let b_mk = ep(m, r0, BytesMake, &[c1, c1, c1], &bytes_f)?;
        let b_sb = ep(m, r0, StrBytes, &[s_lit], &bytes_f)?;
        let l_sb = ep(m, r0, BytesLen, &[b_sb], &int_f)?;
        let g_rec = ep(m, r0, RecordMake, &[ka, g_out[0], kb, l_sb], &rec_f)?;
        let ser_b = ep(m, r0, GrammarSerialize, &[blob, ridx, g_rec], &bytes_f)?;
        let parsed = ep(m, r0, GrammarParse, &[blob, ridx, ser_b], &gram_f)?;
        let recov = ep(
            m,
            r0,
            GrammarParseRecover,
            &[blob, ridx, ser_b, ridx],
            &gram_f,
        )?;
        let pf0 = ep(m, r0, RecordGet(f_a), &[parsed], &int_f)?;
        let pf1 = ep(m, r0, RecordGet(f_b), &[recov], &int_f)?;
        let p_sum = ep(m, r0, Add, &[pf0, pf1], &int_f)?;
        let tup_s = ep(m, r0, TupleMake, &[p_sum, l_sb], &small_f)?;
        let ts0 = ep(m, r0, TupleGet(0), &[tup_s], &int_f)?;
        let tup_w = ep(m, r0, TupleMake, &vec![kb_true; wide_n], &wide_f)?;
        let _tw0 = ep(m, r0, TupleGet(0), &[tup_w], &bool_f)?;
        let b_len = ep(m, r0, BytesLen, &[b_mk], &int_f)?;
        acc = ep(m, r0, Add, &[ts0, b_len], &int_f)?;
        stack_v.extend([rec, b_mk, b_sb, g_rec, ser_b, parsed, recov, tup_s]);
        arena_v.push(tup_w);
    }

    m.set_region_results(r0, &[acc])?;
    let m = mb.finish();
    validate_module(&m)?;
    let rc = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc)?;
    Ok((m, rc, it, stack_v, arena_v))
}

#[test]
fn test_01_promotion_counts_and_ump_certification_stack_and_arena() -> Res {
    let (m, rc, it, stack_v, arena_v) = build_synthetic_promotion_module(2)?;
    let mut plan = plan_static_memory(&m, &rc)?;
    for &v in &stack_v {
        assert!(plan.card(v) == StaticCard::Unique && plan.placement(v).is_stack_local());
    }
    for &v in &arena_v {
        assert!(plan.card(v) == StaticCard::Unique && plan.placement(v) == StaticPlacement::Heap);
    }
    let arena = plan_region_arenas(&m, &rc, &mut plan);
    assert!(arena_v.iter().all(|&v| plan.placement(v).is_region_arena()));
    let cert = build_memory_plan_cert(&m, &it, &plan)?;
    let audit = verify_memory_plan_cert(&m, &it, &rc, &plan, &cert)?;
    assert_eq!(audit.grade, Grade::Proved);
    assert!(audit.stack_local_verified >= stack_v.len());
    assert_eq!(audit.region_arena_verified, arena.promoted_values);

    for level in [MiddleEndLevel::Off, MiddleEndLevel::Release] {
        let cu = compile_at("wcert", WORKLOAD_SRC, level)?;
        let res = cu.residual().ok_or("missing residual")?;
        let (rm, rrc) = (&res.residual_module, &res.residual_rc_plan);
        let mut wp = plan_static_memory(rm, rrc)?;
        let _ = plan_region_arenas(rm, rrc, &mut wp);
        let wc = build_memory_plan_cert(rm, &cu.interner, &wp)?;
        let wa = verify_memory_plan_cert(rm, &cu.interner, rrc, &wp, &wc)?;
        assert!(
            wa.grade == Grade::Proved && wa.stack_local_verified + wa.region_arena_verified >= 2
        );
    }
    Ok(())
}

#[test]
fn test_02_fail_closed_negative_controls_reject_every_escape_and_alias() -> Res {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let (f_x, ok_sym, port_sym) = (it.intern("x"), it.intern("ok"), it.intern("sink"));
    let (int_f, bool_f) = (tf(ZirType::Int), tf(ZirType::Bool));
    let (bytes_f, str_f, unk_f) = (tf(ZirType::Bytes), tf(ZirType::Str), EdgeFact::unknown());
    let rec_f = tf(ZirType::Record(vec![(f_x, ZirType::Int)]));
    let tok_f = tf(ZirType::Union(vec![
        ZirType::Str,
        ZirType::Atom(Some(ok_sym)),
    ]));
    let wide_n = MAX_STACK_LOCAL_TUPLE_ARITY + 1;
    let wide_f = tf(ZirType::Tuple(vec![ZirType::Int; wide_n]));

    let mut mb = ModuleBuilder::new();
    let m = &mut mb;
    let (h_fid, hr, hps) = m.begin_function(
        it.intern("snk"),
        &[ParamSpec::new(bytes_f.clone())],
        false,
        sp,
    )?;
    let hlen = ep(m, hr, BytesLen, &[hps[0]], &int_f)?;
    m.set_region_results(hr, &[hlen])?;

    let (cfid, cr, _) = m.begin_function(it.intern("cb"), &[], true, sp)?;
    m.record_cryptosafe(cfid);
    let cc1 = ek(m, cr, ConstVal::Int(Int::from(1)), &int_f)?;
    let cb = ep(m, cr, BytesMake, &[cc1], &bytes_f)?;
    let cbl = ep(m, cr, BytesLen, &[cb], &int_f)?;
    m.set_region_results(cr, &[cbl])?;

    let mp = [ParamSpec::new(unk_f.clone()), ParamSpec::new(str_f)];
    let (mfid, mr, mps) = m.begin_function(it.intern("nm"), &mp, true, sp)?;
    m.set_entry(mfid);
    let kx = eka(m, mr, f_x)?;
    let c0 = ek(m, mr, ConstVal::Int(Int::from(0)), &int_f)?;
    let c4 = ek(m, mr, ConstVal::Int(Int::from(4)), &int_f)?;
    let blob = ek(m, mr, ConstVal::Bytes(vec![1, 2]), &bytes_f)?;
    let kt = ek(m, mr, ConstVal::Bool(true), &bool_f)?;
    let i_outs = std::slice::from_ref(&int_f);

    let esc_rec = ep(m, mr, RecordMake, &[kx, c4], &rec_f)?;
    let wrapped = ep(m, mr, AtomWrap(ok_sym), &[esc_rec], &unk_f)?;
    let esc_b0 = ep(m, mr, BytesMake, &[c4, c4], &bytes_f)?;
    let esc_slice = ep(m, mr, BytesSlice, &[esc_b0, c0, c4], &bytes_f)?;
    let app_b = ep(m, mr, BytesMake, &[c4], &bytes_f)?;
    let (_, app_r) = m.emit_apply(mr, ApplyTarget::Direct(h_fid), &[app_b], i_outs, sp)?;
    let wide_t = ep(m, mr, TupleMake, &vec![c4; wide_n], &wide_f)?;
    let wt0 = ep(m, mr, TupleGet(0), &[wide_t], &int_f)?;
    let tok_p = ep(m, mr, GrammarParse, &[blob, c0, mps[1]], &tok_f)?;
    let _ = ep(m, mr, IsAnyAtom, &[tok_p], &bool_f)?;
    let atom_b = ep(m, mr, BytesMake, &[mps[0]], &unk_f)?;
    let _ = ep(m, mr, IsAnyAtom, &[atom_b], &bool_f)?;

    let (pb0, _) = m.create_region(RegionKind::ParBoolBranch, &[])?;
    let par_b = ep(m, pb0, BytesMake, &[c4], &bytes_f)?;
    let par_l = ep(m, pb0, BytesLen, &[par_b], &int_f)?;
    let par_c = ep(m, pb0, Gt, &[par_l, c0], &bool_f)?;
    m.set_region_results(pb0, &[par_c])?;
    let (pb1, _) = m.create_region(RegionKind::ParBoolBranch, &[])?;
    m.set_region_results(pb1, &[kt])?;
    let _ = m.emit_par_bool(mr, ParBoolOp::And, true, &[], &[pb0, pb1], bool_f, sp)?;

    let uk = ek(m, mr, ConstVal::Unit, &tf(ZirType::Unit))?;
    let st_f = tf(ZirType::State(port_sym));
    let port_b = ep(m, mr, BytesMake, &[c4], &bytes_f)?;
    let (_, port_s) = m.emit_port_call(mr, port_sym, PortOp::Push, &[uk, port_b], &[st_f], sp)?;
    let sum = ep(m, mr, Add, &[app_r[0], wt0], &int_f)?;
    m.set_region_results(mr, &[wrapped, esc_slice, sum, port_s[0]])?;

    let m = mb.finish();
    validate_module(&m)?;
    let rc = plan_module_rc(&m)?;
    let mut plan = plan_static_memory(&m, &rc)?;
    let _ = plan_region_arenas(&m, &rc, &mut plan);
    let cert_ok = build_memory_plan_cert(&m, &it, &plan)?;
    assert_eq!(
        verify_memory_plan_cert(&m, &it, &rc, &plan, &cert_ok)?.grade,
        Grade::Proved
    );

    let bad8 = [
        (esc_rec, mr),
        (esc_b0, mr),
        (app_b, mr),
        (tok_p, mr),
        (atom_b, mr),
        (cb, cr),
        (par_b, pb0),
        (port_b, mr),
    ];
    for (vid, reg) in bad8.into_iter().chain([(wide_t, mr), (c4, mr)]) {
        assert!(!plan.placement(vid).is_stack_local());
        let mut bad = plan.clone();
        let sl = StaticPlacement::StackLocal {
            enclosing_region: reg,
        };
        bad.value_placement.insert(vid, sl);
        let cert = build_memory_plan_cert(&m, &it, &bad)?;
        let err = verify_memory_plan_cert(&m, &it, &rc, &bad, &cert);
        assert!(
            matches!(err, Err(MemoryPlanCertError::UnsoundPlacementClaim { value, .. }) if value == vid)
        );
    }
    for (vid, reg) in bad8 {
        assert!(!plan.placement(vid).is_region_arena());
        let mut bad_a = plan.clone();
        let ra = StaticPlacement::RegionArena {
            enclosing_region: reg,
        };
        bad_a.value_placement.insert(vid, ra);
        assert!(verify_region_arena_placements(&m, &rc, &bad_a).is_err());
    }
    Ok(())
}

#[test]
fn test_03_four_way_parity_and_stripped_aot_elf_under_assert_unique() -> Res {
    let oc = OracleConfig::default();
    let rep = verify_differential_with_mode("mp_4way", WORKLOAD_SRC, &oc, DotAssign)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let cu = compile_at("mp_aot", WORKLOAD_SRC, MiddleEndLevel::Release)?;
    let res = cu.residual().ok_or("missing residual")?;
    let out_dir = std::env::temp_dir().join("zed_perf_mp_stack_bytes_aot");
    fs::create_dir_all(&out_dir)?;
    let exe_path = out_dir.join("mp_stack_bytes_bin");
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        atoms: cu.atoms,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let (rm, rrc) = (&res.residual_module, &res.residual_rc_plan);
    let obj = emit_module_object(rm, rrc, None, None, &aot_cfg)?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    link_executable(&obj, &link_cfg)?;

    let elf_bytes = fs::read(&exe_path)?;
    assert!((elf_bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let elf = inspect_elf64(&elf_bytes)?;
    assert_eq!(elf.debug_bytes, 0);
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    for sym in &elf.defined {
        assert!(
            COMPILER_SYMBOL_DENYLIST
                .iter()
                .all(|d| !sym.name.contains(d))
        );
    }
    let run = Command::new(&exe_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(run.status.success() && String::from_utf8(run.stdout)?.trim() == rep.kernel_canonical);
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

fn check_pmu_linear(label: &str, rep: &ScalingReport, bytes: BytesExpectation) -> Res {
    eprintln!(
        "[perf_mp] {label}: {:?} work={:.2}x bytes={:?}",
        rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
    rep.assert_bytes(bytes)?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO && rep.bytes_ratio.is_none_or(|b| b < HARD_LIMIT_RATIO)
    );
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!("[perf_mp] note: {label} {:.2}x > preferred", rep.work_ratio);
    }
    Ok(())
}

#[test]
fn test_04_core0_pmu_scaling_1x_to_8x_zero_heap_and_negative_controls() -> Res {
    let cu = compile_at("mp_pmu_rel", WORKLOAD_SRC, MiddleEndLevel::Release)?;
    let res = cu.residual().ok_or("missing residual")?;
    let jcfg = JitConfig {
        atoms: cu.atoms,
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let wave_fid = find_func(&cu, "bench_ump_wave")?;

    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    {
        let mut c = ctx.borrow_mut();
        c.heap.set_assert_unique_poison(true);
        let w = jit.call_func_owned(wave_fid, &mut c, &[&OwnedWord::int(8)])?;
        c.heap.release(w)?;
        assert_eq!(c.heap.unique_poison_trips() + c.heap.live_objects(), 0);
    }

    let (arg_s, arg_l) = (OwnedWord::int(256), OwnedWord::int(2048));
    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let run_jit = |&arg: &&OwnedWord| {
        let mut c = ctx.borrow_mut();
        let w = jit
            .call_func_owned(wave_fid, &mut c, &[arg])
            .unwrap_or(OwnedWord::int(-1));
        let v = w.as_int().unwrap_or(-1);
        let _ = c.heap.release(w);
        black_box(v)
    };
    let pick_arg = |n| if n == 256 { &arg_s } else { &arg_l };
    let rep_exec = check_scaling_allocating("ump_exec", 256, reps, pick_arg, run_jit)?;
    assert_eq!(
        ctx.borrow().heap.unique_poison_trips() + ctx.borrow().heap.live_objects(),
        0
    );
    check_pmu_linear("ump_exec", &rep_exec, BytesExpectation::MustAllocate)?;

    let (m_s, rc_s, it_s, _, _) = build_synthetic_promotion_module(32)?;
    let (m_l, rc_l, it_l, _, _) = build_synthetic_promotion_module(256)?;
    let run_plan = |&(m, rc, it): &(&ZirModule, &ModuleRcPlan, &Interner)| {
        let mut p = plan_static_memory(m, rc).unwrap_or_default();
        let ar = plan_region_arenas(m, rc, &mut p);
        let ok = build_memory_plan_cert(m, it, &p)
            .and_then(|c| verify_memory_plan_cert(m, it, rc, &p, &c))
            .map_or(0, |r| r.stack_local_verified + r.region_arena_verified);
        black_box(ok + ar.promoted_values)
    };
    let (ts, tl) = ((&m_s, &rc_s, &it_s), (&m_l, &rc_l, &it_l));
    let pick_m = |n| if n == 32 { ts } else { tl };
    let rep_plan = check_scaling_allocating("ump_plan", 32, reps, pick_m, run_plan)?;
    check_pmu_linear("ump_plan", &rep_plan, BytesExpectation::MustAllocate)?;

    let p_s = plan_static_memory(&m_s, &rc_s)?;
    let p_l = plan_static_memory(&m_l, &rc_l)?;
    let pick_p = |n| if n == 32 { &p_s } else { &p_l };
    let run_o1 = |&p: &&zed_zir::StaticMemoryPlan| {
        let mut h = 0usize;
        for k in 0..16u32 {
            h += usize::from(p.placement(ValueId(k)).is_stack_local());
        }
        black_box(h)
    };
    let rep_o1 = check_scaling("ump_o1", 32, reps, pick_p, run_o1)?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(rep_o1.work_ratio <= 1.5);

    let run_quad = |&n: &usize| {
        let mut s = 0u64;
        for i in 0..n as u64 {
            for j in 0..n as u64 {
                s = s.wrapping_add(black_box(i ^ j));
            }
        }
        black_box(s)
    };
    let nq = check_scaling("neg_q", 64, 3, |n| n, run_quad);
    assert!(matches!(nq, Err(BenchError::WorkLimitExceeded { .. })));
    let run_alloc = |&n: &usize| black_box(vec![1u64; black_box(n)].len());
    let neg_a = check_scaling_allocating("neg_a", 64, 3, |n| n, run_alloc)?;
    let na = neg_a.assert_bytes(BytesExpectation::ExpectZero);
    assert!(matches!(na, Err(BenchError::UnexpectedAllocation { .. })));
    assert!(rep_o1.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
