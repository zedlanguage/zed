//! Wave 7d Part 2 end-to-end JIT & AOT regression tests for binary `#errs`
//! merging, port capability error translation, native `f32` parity, flat array
//! preflight, multi-payload atoms, archive cache keys, safe LLD dash paths,
//! and `Or`-DAG switch collapsing.

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, CodegenError, JitConfig, JitModule, LinkConfig,
    LinkerKind, OptLevel, RuntimeArchiveCache, RuntimeArchiveConfig, analyze_module_opts,
    emit_module_object, ensure_runtime_archive, inspect_dwarf5_lines, link_executable,
    link_executable_with_cache, rt_atoms, rt_cmp,
};
use zed_intern::Interner;
use zed_num::{CanonF32, Int};
use zed_rt::{OwnedWord, PortCaps, RtContext, StdPortHost, Word, builtin_atom};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder, ParamSpec,
    PortOp, PrimOp, RegionKind, ZirModule, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("zed-w7d-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn bounded_i64(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn compile_pair(
    module: &ZirModule,
    atoms: AtomTable,
) -> Result<(JitModule, JitModule), Box<dyn Error>> {
    let rc = plan_module_rc(module)?;
    let on = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let off = JitModule::compile(
        module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            atoms,
        },
    )?;
    Ok((on, off))
}

#[test]
fn binary_prim_merges_two_failure_atoms_into_errs_set_via_jit() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let e1 = interner.intern("e1");
    let e2 = interner.intern("e2");
    let sp = Span::synthetic();
    let unk = EdgeFact::unknown();

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        interner.intern("add_any"),
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[ps[0], ps[1]], unk, sp)?;
    b.set_region_results(rid, &[sum])?;
    let m = b.finish();
    let (jit_on, jit_off) = compile_pair(&m, atoms)?;
    let mut rt = RtContext::default();

    #[expect(unsafe_code, reason = "test exercises unsafe raw-Word JIT/RtHeap APIs")]
    // SAFETY: All Words come from `rt.heap` or are immediate atoms.
    unsafe {
        for jit in [&jit_on, &jit_off] {
            let merged = jit.call_func(fid, &mut rt, &[Word::atom(e1.0), Word::atom(e2.0)])?;
            let (mtag, mpay) = rt.heap.atom_payload_parts(merged)?;
            assert_eq!(mtag, atoms.errs);
            assert_eq!(rt.heap.pset_len(mpay)?, 2);
            assert!(rt.heap.pset_contains(mpay, Word::atom(e1.0))?);
            assert!(rt.heap.pset_contains(mpay, Word::atom(e2.0))?);
            rt.heap.dec_rc(merged)?;
            let same = jit.call_func(fid, &mut rt, &[Word::atom(e1.0), Word::atom(e1.0)])?;
            assert_eq!(same, Word::atom(e1.0));
            let msg = rt.heap.alloc_rope_str("detail")?;
            let ha = rt.heap.alloc_atom_payload(e1.0, msg)?;
            rt.heap.dec_rc(msg)?;
            let mh = jit.call_func(fid, &mut rt, &[ha, Word::atom(e2.0)])?;
            let (htag, hpay) = rt.heap.atom_payload_parts(mh)?;
            assert_eq!(htag, atoms.errs);
            assert_eq!(rt.heap.pset_len(hpay)?, 2);
            rt.heap.dec_rc(mh)?;
            rt.heap.dec_rc(ha)?;
            assert_eq!(rt.heap.live_objects(), 0);
        }
    }
    Ok(())
}

#[test]
fn port_calls_translate_builtin_atoms_and_reject_unknown_port_symbols() -> TestRes {
    let mut interner = Interner::new();
    for i in 0..20 {
        let _ = interner.intern(&format!("pad_{i}"));
    }
    let atoms = AtomTable::from_interner(&mut interner);
    assert_ne!(atoms.permission_denied, builtin_atom::PERMISSION_DENIED);
    assert_ne!(atoms.permission_denied, atoms.empty);

    let sp = Span::synthetic();
    let stdin_sym = interner.intern("stdin");
    let clock_sym = interner.intern("clock");
    let stdin_st = EdgeFact::typed(ZirType::State(stdin_sym));
    let clock_st = EdgeFact::typed(ZirType::State(clock_sym));
    let mut b = ModuleBuilder::new();
    let (fid_rd, rid_rd, p_rd) = b.begin_function(
        interner.intern("read_denied"),
        &[ParamSpec::new(stdin_st.clone())],
        true,
        sp,
    )?;
    let (_, rd_outs) = b.emit_port_call(
        rid_rd,
        stdin_sym,
        PortOp::Read,
        &[p_rd[0]],
        &[EdgeFact::unknown(), stdin_st],
        sp,
    )?;
    b.set_region_results(rid_rd, &[rd_outs[0]])?;

    let (fid_sy, rid_sy, p_sy) = b.begin_function(
        interner.intern("clock_denied"),
        &[ParamSpec::new(clock_st.clone())],
        true,
        sp,
    )?;
    let (_, sy_outs) = b.emit_port_call(
        rid_sy,
        clock_sym,
        PortOp::Sync,
        &[p_sy[0]],
        &[clock_st, EdgeFact::unknown()],
        sp,
    )?;
    b.set_region_results(rid_sy, &[sy_outs[1]])?;

    let m = b.finish();
    let (jit_on, jit_off) = compile_pair(&m, atoms)?;
    let mut rt = RtContext::default().with_ports(Box::new(StdPortHost::new(PortCaps::default())));
    for jit in [&jit_on, &jit_off] {
        let u = OwnedWord::unit();
        assert_eq!(
            jit.call_func_owned(fid_rd, &mut rt, &[&u])?.as_atom(),
            Some(atoms.permission_denied)
        );
        assert_eq!(
            jit.call_func_owned(fid_sy, &mut rt, &[&u])?.as_atom(),
            Some(atoms.permission_denied)
        );
        assert_eq!(rt.heap.live_objects(), 0);
    }

    // Unknown port symbols on Push / Read / Sync fail at compile time with CodegenError::Backend.
    let bad_port = interner.intern("bogus_port");
    let bad_st = EdgeFact::typed(ZirType::State(bad_port));
    for op in [PortOp::Push, PortOp::Read, PortOp::Sync] {
        let mut bx = ModuleBuilder::new();
        let (_, rx, px) = bx.begin_function(
            interner.intern("bad_p"),
            &[ParamSpec::new(bad_st.clone())],
            true,
            sp,
        )?;
        let (_, smsg) = bx.emit_const(
            rx,
            ConstVal::Str("x".to_owned()),
            EdgeFact::typed(ZirType::Str),
            sp,
        )?;
        let (inputs, out_facts): (Vec<_>, Vec<_>) = match op {
            PortOp::Push => (vec![px[0], smsg], vec![bad_st.clone()]),
            PortOp::Read => (vec![px[0]], vec![EdgeFact::unknown(), bad_st.clone()]),
            PortOp::Sync => (vec![px[0]], vec![bad_st.clone(), EdgeFact::unknown()]),
        };
        let (_, ox) = bx.emit_port_call(rx, bad_port, op, &inputs, &out_facts, sp)?;
        bx.set_region_results(rx, &[ox[0]])?;
        let mx = bx.finish();
        let rcx = plan_module_rc(&mx)?;
        assert!(
            matches!(
                JitModule::compile(
                    &mx,
                    &rcx,
                    JitConfig {
                        atoms,
                        ..JitConfig::default()
                    }
                ),
                Err(CodegenError::Backend(_))
            ),
            "unknown port should be rejected for {op:?}"
        );
    }
    Ok(())
}

#[test]
fn f32_arithmetic_and_folding_round_in_ieee_f32_across_opts_on_and_off() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let f32_f = EdgeFact::typed(ZirType::F32);
    let mut b = ModuleBuilder::new();

    let (fid_add, r_add, p_add) = b.begin_function(
        interner.intern("f32_add"),
        &[ParamSpec::new(f32_f.clone()), ParamSpec::new(f32_f.clone())],
        true,
        sp,
    )?;
    let (_, sum) = b.emit_prim(r_add, PrimOp::Add, &[p_add[0], p_add[1]], f32_f.clone(), sp)?;
    b.set_region_results(r_add, &[sum])?;

    let (fid_div, r_div, p_div) = b.begin_function(
        interner.intern("f32_div"),
        &[ParamSpec::new(f32_f.clone()), ParamSpec::new(f32_f.clone())],
        true,
        sp,
    )?;
    let (_, quot) = b.emit_prim(r_div, PrimOp::Div, &[p_div[0], p_div[1]], f32_f.clone(), sp)?;
    b.set_region_results(r_div, &[quot])?;

    let (fid_un, r_un, p_un) = b.begin_function(
        interner.intern("f32_un"),
        &[ParamSpec::new(f32_f.clone())],
        true,
        sp,
    )?;
    let (_, neg) = b.emit_prim(r_un, PrimOp::Neg, &[p_un[0]], f32_f.clone(), sp)?;
    let (_, abs) = b.emit_prim(r_un, PrimOp::Abs, &[neg], f32_f.clone(), sp)?;
    b.set_region_results(r_un, &[abs])?;

    let (fid_fold, r_fold, _) = b.begin_function(interner.intern("f32_fold"), &[], true, sp)?;
    let (_, c1) = b.emit_const(r_fold, ConstVal::F32(CanonF32::new(1.0)), f32_f.clone(), sp)?;
    let (_, c3) = b.emit_const(r_fold, ConstVal::F32(CanonF32::new(3.0)), f32_f.clone(), sp)?;
    let (_, cf) = b.emit_prim(r_fold, PrimOp::Div, &[c1, c3], f32_f.clone(), sp)?;
    b.set_region_results(r_fold, &[cf])?;

    // Also cover f32 binary ops (sub, mul, rem) + 0.0/0.0 NaN canonicalization + cmp.
    let (fid_ops, r_ops, p_ops) = b.begin_function(
        interner.intern("f32_ops"),
        &[ParamSpec::new(f32_f.clone()), ParamSpec::new(f32_f.clone())],
        true,
        sp,
    )?;
    let (_, sub) = b.emit_prim(r_ops, PrimOp::Sub, &[p_ops[0], p_ops[1]], f32_f.clone(), sp)?;
    let (_, mul) = b.emit_prim(r_ops, PrimOp::Mul, &[sub, p_ops[1]], f32_f.clone(), sp)?;
    let (_, rem) = b.emit_prim(r_ops, PrimOp::Mod, &[mul, p_ops[0]], f32_f.clone(), sp)?;
    let (_, zero_f) = b.emit_const(r_ops, ConstVal::F32(CanonF32::new(0.0)), f32_f.clone(), sp)?;
    let (_, nan_v) = b.emit_prim(r_ops, PrimOp::Div, &[zero_f, zero_f], f32_f, sp)?;
    let (_, lt_v) = b.emit_prim(
        r_ops,
        PrimOp::Lt,
        &[p_ops[1], p_ops[0]],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, tup) = b.emit_prim(
        r_ops,
        PrimOp::TupleMake,
        &[rem, nan_v, lt_v],
        EdgeFact::unknown(),
        sp,
    )?;
    b.set_region_results(r_ops, &[tup])?;

    let m = b.finish();
    let (jit_on, jit_off) = compile_pair(&m, atoms)?;
    let mut rt = RtContext::default();

    let big = f64::from(16_777_216.0_f32);
    let expected_third = f64::from(1.0_f32 / 3.0_f32);
    let fs = [big, 1.0, 3.0, 7.0, 2.0, 9.0].map(OwnedWord::f64);
    let checks: &[(_, &[&OwnedWord], f64)] = &[
        (fid_add, &[&fs[0], &fs[1]], big),
        (fid_div, &[&fs[1], &fs[2]], expected_third),
        (fid_un, &[&fs[5]], 9.0),
        (fid_fold, &[], expected_third),
    ];
    for jit in [&jit_on, &jit_off] {
        for &(fid, args, exp) in checks {
            assert_eq!(jit.call_func_owned(fid, &mut rt, args)?.as_f64(), Some(exp));
        }
        let pair = jit.call_func_owned(fid_ops, &mut rt, &[&fs[3], &fs[4]])?;
        let items = rt.heap.inspect_tuple_items(pair.as_ref(&rt.heap)?)?;
        assert_eq!(items[0].as_f64(), Some(3.0));
        assert!(items[1].as_f64().is_some_and(f64::is_nan));
        assert_eq!(items[2].as_bool(), Some(true));
        rt.heap.release(pair)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn multi_payload_atom_preserves_arity_distinct_from_single_tuple_payload() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let pair_sym = interner.intern("pair");
    let sp = Span::synthetic();
    let unk = EdgeFact::unknown();

    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(interner.intern("make_atoms"), &[], true, sp)?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), bounded_i64(2, 2), sp)?;
    let (_, multi) = b.emit_prim(rid, PrimOp::AtomWrap(pair_sym), &[c1, c2], unk.clone(), sp)?;
    let (_, tup) = b.emit_prim(rid, PrimOp::TupleMake, &[c1, c2], unk.clone(), sp)?;
    let (_, single) = b.emit_prim(rid, PrimOp::AtomWrap(pair_sym), &[tup], unk.clone(), sp)?;
    let (_, eq) = b.emit_prim(
        rid,
        PrimOp::Eq,
        &[multi, single],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (_, pay) = b.emit_prim(rid, PrimOp::AtomPayload, &[multi], unk.clone(), sp)?;
    let (_, second) = b.emit_prim(rid, PrimOp::TupleGet(1), &[pay], unk.clone(), sp)?;
    let (_, res) = b.emit_prim(
        rid,
        PrimOp::TupleMake,
        &[multi, single, eq, second],
        unk,
        sp,
    )?;
    b.set_region_results(rid, &[res])?;
    let m = b.finish();
    let (jit_on, jit_off) = compile_pair(&m, atoms)?;
    let mut rt = RtContext::default();

    #[expect(unsafe_code, reason = "test exercises unsafe raw-Word JIT/RtHeap APIs")]
    // SAFETY: All Words come from `rt.heap` or are immediate values.
    unsafe {
        for jit in [&jit_on, &jit_off] {
            let out = jit.call_func(fid, &mut rt, &[])?;
            let items = rt.heap.tuple_items(out)?;
            assert_eq!(items[2], Word::bool(false));
            assert_eq!(items[3], Word::int(2));
            assert!(!rt_cmp::word_surface_eq(&rt, items[0], items[1]));
            assert_eq!(
                rt_cmp::format_word_canonical(&rt, items[0]),
                format!("atom:{}(int:1,int:2)", pair_sym.0)
            );
            assert_eq!(
                rt_cmp::format_word_canonical(&rt, items[1]),
                format!("atom:{}(tuple:(int:1,int:2))", pair_sym.0)
            );
            assert_eq!(
                rt_atoms::decode_atom_payload(&rt, items[0]),
                Some((pair_sym.0, vec![Word::int(1), Word::int(2)]))
            );
            rt.heap.dec_rc(out)?;
            assert_eq!(rt.heap.live_objects(), 0);
        }
        let bare = rt_atoms::encode_atom_payload(&mut rt, pair_sym.0, &[])?;
        assert_eq!(bare, Word::atom(pair_sym.0));
        assert_eq!(
            rt_atoms::decode_atom_payload(&rt, bare),
            Some((pair_sym.0, vec![]))
        );
        let one = rt_atoms::encode_atom_payload(&mut rt, pair_sym.0, &[Word::int(9)])?;
        assert_eq!(
            rt_atoms::decode_atom_payload(&rt, one),
            Some((pair_sym.0, vec![Word::int(9)]))
        );
        rt.heap.dec_rc(one)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn archive_cache_link_dash_path_and_or_dag_diamond_switch() -> TestRes {
    let tmp = TempDirGuard::new("arch_dash")?;

    // 1. RuntimeArchiveCache warm hit + invalidate.
    let mut cache = RuntimeArchiveCache::default();
    let cfg = RuntimeArchiveConfig::default();
    let first = cache.ensure(&cfg)?;
    let second = cache.ensure(&cfg)?;
    assert!(second.cached_hit);
    assert_eq!(first.cache_key, second.cache_key);
    cache.invalidate();
    let third = cache.ensure(&cfg)?;
    assert!(third.cached_hit);
    assert_eq!(first.cache_key, third.cache_key);
    // Switching workspace_root on an active cache exercises the non-matching cache branch + rustc_ver reuse.
    assert!(matches!(
        cache.ensure(&RuntimeArchiveConfig {
            cache_dir: Some(tmp.0.join("alt_cache")),
            workspace_root: Some(tmp.0.join("no_such_ws")),
        }),
        Err(CodegenError::Io(_))
    ));

    // 2. link_executable_with_cache safely handles a `-leading-dash` filename!
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, c) = b.emit_const(rid, ConstVal::Int(Int::from(73)), bounded_i64(73, 73), sp)?;
    b.set_region_results(rid, &[c])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let obj = emit_module_object(
        &m,
        &rc,
        None,
        Some(&interner),
        &AotConfig {
            atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;

    let dash_exe = tmp.0.join("-dash-output-bin");
    let linked = link_executable_with_cache(&obj, &LinkConfig::new(&dash_exe), &mut cache)?;
    assert!(linked.archive_cache_hit);
    let run = Command::new(&linked.path).output()?;
    assert_eq!(run.status.code(), Some(0));
    assert_eq!(String::from_utf8(run.stdout)?.trim(), "int:73");

    // 3. Or-DAG diamond sharing in match_plan compiles and evaluates accurately.
    let mut b_or = ModuleBuilder::new();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (f_or, r_or, p_or) = b_or.begin_function(
        interner.intern("or_diamond"),
        &[ParamSpec::new(bounded_i64(0, 100))],
        true,
        sp,
    )?;
    let (_, k1) = b_or.emit_const(r_or, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    let (_, k2) = b_or.emit_const(r_or, ConstVal::Int(Int::from(2)), bounded_i64(2, 2), sp)?;
    let (_, k3) = b_or.emit_const(r_or, ConstVal::Int(Int::from(3)), bounded_i64(3, 3), sp)?;
    let (_, eq1) = b_or.emit_prim(r_or, PrimOp::Eq, &[p_or[0], k1], bool_f.clone(), sp)?;
    let (_, eq1_dup) = b_or.emit_prim(r_or, PrimOp::Eq, &[p_or[0], k1], bool_f.clone(), sp)?;
    let (_, eq2) = b_or.emit_prim(r_or, PrimOp::Eq, &[p_or[0], k2], bool_f.clone(), sp)?;
    let (_, eq3) = b_or.emit_prim(r_or, PrimOp::Eq, &[p_or[0], k3], bool_f.clone(), sp)?;
    let (_, d0) = b_or.emit_prim(r_or, PrimOp::Or, &[eq1, eq1_dup], bool_f.clone(), sp)?;
    let (_, d1) = b_or.emit_prim(r_or, PrimOp::Or, &[d0, eq2], bool_f.clone(), sp)?;
    let (_, d2) = b_or.emit_prim(r_or, PrimOp::Or, &[d1, eq3], bool_f.clone(), sp)?;
    let (_, diam) = b_or.emit_prim(r_or, PrimOp::Or, &[d1, d2], bool_f, sp)?;
    let (bf, _) = b_or.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z0) = b_or.emit_const(bf, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
    b_or.set_region_results(bf, &[z0])?;
    let (bt, _) = b_or.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z1) = b_or.emit_const(bt, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    b_or.set_region_results(bt, &[z1])?;
    let (_, gg) = b_or.emit_gamma(r_or, diam, &[], &[bf, bt], &[bounded_i64(0, 1)], sp)?;
    b_or.set_region_results(r_or, &[gg[0]])?;
    let m_or = b_or.finish();
    let (jit_or, _) = compile_pair(&m_or, atoms)?;
    let mut rt = RtContext::default();
    for (inp, expect) in [(0, 0), (1, 1), (2, 1), (3, 1), (4, 0)] {
        let arg = OwnedWord::int(inp);
        assert_eq!(
            jit_or.call_func_owned(f_or, &mut rt, &[&arg])?.as_int(),
            Some(expect)
        );
    }
    Ok(())
}

#[test]
fn taint_propagates_through_gamma_fwd_theta_else_default_and_jit_closure_scan_covers_all_containers()
-> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk = EdgeFact::unknown();

    let mut b = ModuleBuilder::new();
    let (fid_rec, rid_rec, p_rec) = b.begin_function(
        interner.intern("taint_src"),
        &[ParamSpec::new(bounded_i64(0, 100))],
        true,
        sp,
    )?;
    let (_, rz) = b.emit_const(rid_rec, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
    let (_, r1) = b.emit_const(rid_rec, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    let (_, done) = b.emit_prim(rid_rec, PrimOp::Eq, &[p_rec[0], rz], bool_f.clone(), sp)?;
    let (br_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, rn) = b.emit_prim(br_r, PrimOp::Sub, &[p_rec[0], r1], bounded_i64(-1, 100), sp)?;
    let (_, rc_v) = b.emit_apply(
        br_r,
        ApplyTarget::Direct(fid_rec),
        &[rn],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let (_, one_f) = b.emit_const(
        br_r,
        ConstVal::F64(zed_num::CanonF64::new(1.0)),
        f64_f.clone(),
        sp,
    )?;
    let (_, sum_r) = b.emit_prim(br_r, PrimOp::Add, &[rc_v[0], one_f], f64_f.clone(), sp)?;
    b.set_region_results(br_r, &[sum_r])?;
    let (br_b, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, zf) = b.emit_const(
        br_b,
        ConstVal::F64(zed_num::CanonF64::new(0.0)),
        f64_f.clone(),
        sp,
    )?;
    b.set_region_results(br_b, &[zf])?;
    let (_, gr) = b.emit_gamma(
        rid_rec,
        done,
        &[],
        &[br_r, br_b],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    b.set_region_results(rid_rec, &[gr[0]])?;

    let (fid_flow, rid_flow, p_flow) = b.begin_function(
        interner.intern("taint_flow"),
        &[
            ParamSpec::new(bounded_i64(0, 100)),
            ParamSpec::new(bool_f.clone()),
        ],
        true,
        sp,
    )?;
    let (_, tv) = b.emit_apply(
        rid_flow,
        ApplyTarget::Direct(fid_rec),
        &[p_flow[0]],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let (gb0, gbp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f64_f.clone())])?;
    let (_, lp0) = b.emit_load_param(gb0, 0, f64_f.clone(), sp)?;
    b.set_region_results(gb0, &[lp0])?;
    let _ = gbp0;
    let (gb1, gbp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f64_f.clone())])?;
    b.set_region_results(gb1, &[gbp1[0]])?;
    let (_, gf_out) = b.emit_gamma(
        rid_flow,
        p_flow[1],
        &[tv[0]],
        &[gb0, gb1],
        std::slice::from_ref(&f64_f),
        sp,
    )?;

    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f64_f.clone())])?;
    let (_, cfalse) = b.emit_const(tb, ConstVal::Bool(false), bool_f, sp)?;
    b.set_region_results(tb, &[cfalse, tp[0]])?;
    let (_, th_out) = b.emit_theta(rid_flow, tb, &[gf_out[0]], std::slice::from_ref(&f64_f), sp)?;

    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f64_f.clone())])?;
    b.set_region_results(eb, &[ep[0]])?;
    let other_sym = interner.intern("other");
    let (eh_arm, ehp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(other_sym)))),
            ParamSpec::new(f64_f.clone()),
        ],
    )?;
    b.set_region_results(eh_arm, &[ehp[1]])?;
    let (eh_def, edp) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(unk.clone()), ParamSpec::new(f64_f)],
    )?;
    b.set_region_results(eh_def, &[edp[0]])?;
    let (_, eh_out) = b.emit_else_handle(
        rid_flow,
        eb,
        &[ElseArm {
            atom: other_sym,
            handler: eh_arm,
        }],
        Some(eh_def),
        &[th_out[0]],
        std::slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(rid_flow, &[eh_out[0]])?;

    let (fid_scan, rid_scan, p_scan) = b.begin_function(
        interner.intern("scan_containers"),
        &[ParamSpec::new(bounded_i64(0, 3))],
        true,
        sp,
    )?;
    let (lb, lbp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk.clone())])?;
    b.set_region_results(lb, &[lbp[0]])?;
    let _unused_clo = b.emit_lambda(rid_scan, lb, 1, 1, &[], unk.clone(), sp)?;
    let (_, k1) = b.emit_const(rid_scan, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    let (_, sk) = b.emit_const(
        rid_scan,
        ConstVal::Str("k".to_owned()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let mut sbrs = Vec::new();
    for mode in 0..4_usize {
        let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let out = match mode {
            0 => k1,
            1 => b.emit_prim(br, PrimOp::SetMake, &[k1], unk.clone(), sp)?.1,
            2 => {
                b.emit_prim(br, PrimOp::MapMake, &[sk, k1], unk.clone(), sp)?
                    .1
            }
            _ => {
                let (_, sub) = b.emit_prim(br, PrimOp::TupleMake, &[sk], unk.clone(), sp)?;
                b.emit_prim(br, PrimOp::TupleMake, &[sub, sub], unk.clone(), sp)?
                    .1
            }
        };
        b.set_region_results(br, &[out])?;
        sbrs.push(br);
    }
    let (_, sg) = b.emit_gamma(
        rid_scan,
        p_scan[0],
        &[],
        &sbrs,
        std::slice::from_ref(&unk),
        sp,
    )?;
    b.set_region_results(rid_scan, &[sg[0]])?;

    let m = b.finish();
    let (jit_on, _) = compile_pair(&m, atoms)?;
    let mut rt = RtContext::new(4);
    let (i2, i20, bf) = (
        OwnedWord::int(2),
        OwnedWord::int(20),
        OwnedWord::bool(false),
    );
    assert_eq!(
        jit_on
            .call_func_owned(fid_flow, &mut rt, &[&i2, &bf])?
            .as_f64(),
        Some(2.0)
    );
    assert_eq!(
        jit_on
            .call_func_owned(fid_flow, &mut rt, &[&i20, &bf])?
            .as_atom(),
        Some(atoms.stack_overflow)
    );
    for mode in 0..4_i64 {
        let m_arg = OwnedWord::int(mode);
        let w = jit_on.call_func_owned(fid_scan, &mut rt, &[&m_arg])?;
        rt.heap.release(w)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn proof_fold_f32_consts_and_dwarf5_reader_edge_cases() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f32_f = EdgeFact::typed(ZirType::F32);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let (_, rid, _) = b.begin_function(interner.intern("f32_fold"), &[], true, sp)?;
    let (_, a) = b.emit_const(rid, ConstVal::F32(CanonF32::new(-4.0)), f32_f.clone(), sp)?;
    let (_, c) = b.emit_const(rid, ConstVal::F32(CanonF32::new(2.0)), f32_f.clone(), sp)?;
    let (_, n) = b.emit_prim(rid, PrimOp::Neg, &[a], f32_f.clone(), sp)?;
    let (_, ab) = b.emit_prim(rid, PrimOp::Abs, &[a], f32_f.clone(), sp)?;
    let (_, add) = b.emit_prim(rid, PrimOp::Add, &[n, c], f32_f.clone(), sp)?;
    let (_, sub) = b.emit_prim(rid, PrimOp::Sub, &[ab, c], f32_f.clone(), sp)?;
    let (_, mul) = b.emit_prim(rid, PrimOp::Mul, &[add, sub], f32_f.clone(), sp)?;
    let (_, div) = b.emit_prim(rid, PrimOp::Div, &[mul, c], f32_f.clone(), sp)?;
    let (_, rem) = b.emit_prim(rid, PrimOp::Mod, &[mul, c], f32_f, sp)?;
    let (_, eq) = b.emit_prim(rid, PrimOp::Eq, &[add, sub], bool_f.clone(), sp)?;
    let (_, ne) = b.emit_prim(rid, PrimOp::Ne, &[add, sub], bool_f.clone(), sp)?;
    let (_, lt) = b.emit_prim(rid, PrimOp::Lt, &[sub, add], bool_f.clone(), sp)?;
    let (_, le) = b.emit_prim(rid, PrimOp::Le, &[sub, add], bool_f.clone(), sp)?;
    let (_, gt) = b.emit_prim(rid, PrimOp::Gt, &[add, sub], bool_f.clone(), sp)?;
    let (_, ge) = b.emit_prim(rid, PrimOp::Ge, &[add, sub], bool_f, sp)?;
    let (_, not_f) = b.emit_prim(rid, PrimOp::Not, &[a], EdgeFact::unknown(), sp)?;
    let (_, pow_f) = b.emit_prim(rid, PrimOp::Pow, &[a, c], EdgeFact::unknown(), sp)?;
    let (_, tup) = b.emit_prim(
        rid,
        PrimOp::TupleMake,
        &[div, rem, eq, ne, lt, le, gt, ge, not_f, pow_f],
        EdgeFact::unknown(),
        sp,
    )?;
    b.set_region_results(rid, &[tup])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let plan = analyze_module_opts(&m, &rc, true);
    assert!(plan.stats.const_folded >= 12);

    // 1. DWARF5 reader skips SymbolKind::Data and non-32/64-bit relocations in relocatable .o.
    let mut ro = object::write::Object::new(
        object::BinaryFormat::Elf,
        object::Architecture::X86_64,
        object::Endianness::Little,
    );
    let text_sec = ro.add_section(Vec::new(), b".text".to_vec(), object::SectionKind::Text);
    ro.append_section_data(text_sec, &[0x90u8; 8], 16);
    let text_sym = ro.add_symbol(object::write::Symbol {
        name: b"t_sym".to_vec(),
        value: 0,
        size: 8,
        kind: object::SymbolKind::Text,
        scope: object::SymbolScope::Compilation,
        weak: false,
        section: object::write::SymbolSection::Section(text_sec),
        flags: object::SymbolFlags::None,
    });
    let data_sec = ro.add_section(Vec::new(), b".data".to_vec(), object::SectionKind::Data);
    ro.append_section_data(data_sec, &[0u8; 8], 8);
    let data_sym = ro.add_symbol(object::write::Symbol {
        name: b"d_sym".to_vec(),
        value: 0,
        size: 8,
        kind: object::SymbolKind::Data,
        scope: object::SymbolScope::Compilation,
        weak: false,
        section: object::write::SymbolSection::Section(data_sec),
        flags: object::SymbolFlags::None,
    });
    let dbg_sec = ro.add_section(
        Vec::new(),
        b".debug_info".to_vec(),
        object::SectionKind::Debug,
    );
    // Minimal DWARF5 compilation unit with no DW_AT_stmt_list (covers `line_program == None`).
    let mut v5_cu = Vec::new();
    v5_cu.extend_from_slice(&9u32.to_le_bytes());
    v5_cu.extend_from_slice(&5u16.to_le_bytes());
    v5_cu.push(1); // DW_UT_compile
    v5_cu.push(8); // address_size
    v5_cu.extend_from_slice(&0u32.to_le_bytes());
    v5_cu.push(1); // abbrev code 1: DW_TAG_compile_unit with no attributes
    ro.append_section_data(dbg_sec, &v5_cu, 1);
    let abbrev_sec = ro.add_section(
        Vec::new(),
        b".debug_abbrev".to_vec(),
        object::SectionKind::Debug,
    );
    ro.append_section_data(abbrev_sec, &[1, 0x11, 0, 0, 0, 0], 1);
    for (sym, size) in [(data_sym, 64), (text_sym, 16)] {
        ro.add_relocation(
            dbg_sec,
            object::write::Relocation {
                offset: 0,
                symbol: sym,
                addend: 0,
                flags: object::write::RelocationFlags::Generic {
                    kind: object::write::RelocationKind::Absolute,
                    encoding: object::write::RelocationEncoding::Generic,
                    size,
                },
            },
        )?;
    }
    assert!(inspect_dwarf5_lines(&ro.write()?)?.is_empty());

    // 2. Non-v5 DWARF compilation unit triggers strict DWARF version 5 error.
    let mut ro_v4 = object::write::Object::new(
        object::BinaryFormat::Elf,
        object::Architecture::X86_64,
        object::Endianness::Little,
    );
    let d4_sec = ro_v4.add_section(
        Vec::new(),
        b".debug_info".to_vec(),
        object::SectionKind::Debug,
    );
    let mut v4_cu = Vec::new();
    v4_cu.extend_from_slice(&8u32.to_le_bytes());
    v4_cu.extend_from_slice(&4u16.to_le_bytes());
    v4_cu.extend_from_slice(&0u32.to_le_bytes());
    v4_cu.push(8);
    v4_cu.push(0);
    ro_v4.append_section_data(d4_sec, &v4_cu, 1);
    let a4_sec = ro_v4.add_section(
        Vec::new(),
        b".debug_abbrev".to_vec(),
        object::SectionKind::Debug,
    );
    ro_v4.append_section_data(a4_sec, &[0u8], 1);
    assert!(matches!(
        inspect_dwarf5_lines(&ro_v4.write()?),
        Err(CodegenError::Dwarf(msg)) if msg.contains("found 4")
    ));
    Ok(())
}

#[test]
fn lld_link_and_rt_archive_cache_and_error_paths() -> TestRes {
    let dir = TempDirGuard::new("link_arch_paths")?;

    // 1. RuntimeArchiveCache: cold -> hit -> invalidate (reuses rustc_ver) -> alternate cache_dir.
    let mut cache = RuntimeArchiveCache::default();
    let default_cfg = RuntimeArchiveConfig::default();
    let a1 = cache.ensure(&default_cfg)?;
    let a2 = cache.ensure(&default_cfg)?;
    assert!(a2.cached_hit);
    cache.invalidate();
    let a3 = cache.ensure(&default_cfg)?;
    assert_eq!(a3.archive_path, a1.archive_path);

    let alt_cache = dir.0.join("alt_cache");
    let alt_entry = alt_cache.join(format!("zed-aot-rt-{}", &a1.cache_key[..16]));
    fs::create_dir_all(&alt_entry)?;
    fs::copy(&a1.archive_path, alt_entry.join("libzed_aot_rt.a"))?;
    let alt_cfg = RuntimeArchiveConfig {
        cache_dir: Some(alt_cache),
        workspace_root: None,
    };
    let a4 = cache.ensure(&alt_cfg)?;
    assert!(a4.cached_hit);
    fs::write(&a4.archive_path, b"")?;
    let a5 = cache.ensure(&alt_cfg)?;
    assert!(!a5.cached_hit);
    fs::remove_file(&a5.archive_path)?;
    fs::create_dir(&a5.archive_path)?;
    assert!(matches!(cache.ensure(&alt_cfg), Err(CodegenError::Io(_))));

    // 2. Fake workspace root covers missing dir, nested subdir + non-.rs skip, missing Cargo.lock,
    //    and offline cargo build failure inside build_archive_into.
    let missing_cfg = RuntimeArchiveConfig {
        cache_dir: Some(dir.0.join("miss_cache")),
        workspace_root: Some(dir.0.join("no_such_ws")),
    };
    assert!(matches!(
        cache.ensure(&missing_cfg),
        Err(CodegenError::Io(_))
    ));
    assert!(matches!(
        ensure_runtime_archive(&missing_cfg),
        Err(CodegenError::Io(_))
    ));

    let fake_ws = dir.0.join("fake_ws");
    fs::create_dir_all(fake_ws.join("crates/zed-rt/src/sub"))?;
    fs::create_dir_all(fake_ws.join("crates/zed-num/src"))?;
    fs::create_dir_all(fake_ws.join("crates/zed-codegen/src"))?;
    fs::write(fake_ws.join("crates/zed-rt/src/lib.rs"), "")?;
    fs::write(fake_ws.join("crates/zed-rt/src/sub/mod.rs"), "")?;
    fs::write(fake_ws.join("crates/zed-rt/src/README.txt"), "skip")?;
    fs::write(fake_ws.join("crates/zed-num/src/lib.rs"), "")?;
    fs::write(fake_ws.join("crates/zed-rt/Cargo.toml"), "broken = [")?;
    fs::write(fake_ws.join("crates/zed-num/Cargo.toml"), "broken = [")?;
    for f in [
        "rt_shims.rs",
        "rt_atoms.rs",
        "rt_arith.rs",
        "rt_cmp.rs",
        "rt_coll.rs",
        "rt_coll_seq.rs",
        "rt_coll_map.rs",
        "rt_restitute.rs",
        "rt_join_seq.rs",
        "rt_join_seq_ops.rs",
        "rt_join_scan.rs",
        "rt_join_scan_par.rs",
        "rt_join_ops.rs",
        "rt_join_nway.rs",
    ] {
        fs::write(fake_ws.join("crates/zed-codegen/src").join(f), "")?;
    }
    let fake_cfg = RuntimeArchiveConfig {
        cache_dir: Some(dir.0.join("fake_cache")),
        workspace_root: Some(fake_ws.clone()),
    };
    assert!(matches!(
        ensure_runtime_archive(&fake_cfg),
        Err(CodegenError::Io(_))
    ));
    fs::write(fake_ws.join("Cargo.lock"), "version = 4\n")?;
    assert!(matches!(
        ensure_runtime_archive(&fake_cfg),
        Err(CodegenError::Link(_))
    ));
    let blocker = dir.0.join("not_a_dir");
    fs::write(&blocker, b"x")?;
    assert!(matches!(
        ensure_runtime_archive(&RuntimeArchiveConfig {
            cache_dir: Some(blocker.clone()),
            workspace_root: Some(fake_ws.clone()),
        }),
        Err(CodegenError::Io(_))
    ));
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(
            dir.0.join("missing_sym_target"),
            fake_ws.join("crates/zed-rt/src/dangling.rs"),
        )?;
        assert!(matches!(
            ensure_runtime_archive(&fake_cfg),
            Err(CodegenError::Io(_))
        ));
    }

    // 3. lld_link: SystemDriver path, corrupt object link failure, and uncreatable parent dir.
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, rid, _) = b.begin_function(interner.intern("main"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, k7) = b.emit_const(rid, ConstVal::Int(Int::from(7)), bounded_i64(7, 7), sp)?;
    b.set_region_results(rid, &[k7])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let obj = emit_module_object(
        &m,
        &rc,
        None,
        Some(&interner),
        &AotConfig {
            atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let mut sys_cfg = LinkConfig::new(dir.0.join("sysdrv_exe"));
    sys_cfg.linker = LinkerKind::SystemDriver;
    let linked = link_executable_with_cache(&obj, &sys_cfg, &mut cache)?;
    assert_eq!(linked.linker_used, LinkerKind::SystemDriver);

    let mut bad_obj = obj;
    bad_obj.bytes = b"not-an-elf-object".to_vec();
    let bad_cfg = LinkConfig::new(dir.0.join("bad_exe"));
    assert!(matches!(
        link_executable_with_cache(&bad_obj, &bad_cfg, &mut cache),
        Err(CodegenError::Link(_))
    ));

    let blocked_cfg = LinkConfig::new(blocker.join("sub/exe"));
    assert!(matches!(
        link_executable_with_cache(&bad_obj, &blocked_cfg, &mut cache),
        Err(CodegenError::Io(_))
    ));
    let mut bad_arch_cfg = LinkConfig::new(dir.0.join("no_arch_exe"));
    bad_arch_cfg.archive = missing_cfg;
    assert!(matches!(
        link_executable(&bad_obj, &bad_arch_cfg),
        Err(CodegenError::Io(_))
    ));
    assert!(matches!(
        link_executable_with_cache(&bad_obj, &bad_arch_cfg, &mut cache),
        Err(CodegenError::Io(_))
    ));
    Ok(())
}
