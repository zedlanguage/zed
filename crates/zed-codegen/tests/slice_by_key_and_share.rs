//! `SeqSliceByKey` `O(log n)` codegen scaling across `PMap`, `PSet`,
//! `PamSeq`, and key-fn `PamSeq` for empty/singleton/wide ranges, plus
//! `SharePlan` CLIF atomic/non-atomic RC specialization and `PromoteSite`
//! emission across JIT and standalone AOT ELF.

use std::cell::RefCell;
use std::error::Error;
use std::process::Command;

use cranelift_codegen::settings::{self, Configurable};
use cranelift_module::{DataDescription, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget};
use zed_benchkit::{BytesExpectation, CountingAllocator, ScalingReport, check_scaling};
use zed_codegen::proof_opts::analyze_module_opts;
use zed_codegen::rt_symbols::declare_rt_symbols;
use zed_codegen::ssa_lower::lower_module_aot;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, CodegenError, JitConfig,
    JitModule, LinkConfig, OptLevel, check_standalone_elf, dump_module_clif,
    dump_module_clif_with_share_roots, emit_module_object, emit_module_object_with_share_roots,
    find_disallowed_symbols, link_executable,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{PortCaps, RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ModuleRcPlan, ParamSpec, PortOp, PrimOp, RcKind,
    RegionKind, ShareRoots, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SLICE_FLAG_HAS_KEY_FN: i64 = 2;
const SLICE_FLAG_INCLUSIVE_HI: i64 = 8;
const SCAN_PAR_INT_ADD_FLAGS: i64 = (2 << 2) | (1 << 5);
const OLOGN_MAX_RATIO: f64 = 2.0;

fn assert_ratio(
    rep: &ScalingReport,
    max_work: f64,
    expected_bytes: BytesExpectation,
    max_bytes: f64,
) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert!(
        rep.assert_bytes(expected_bytes).is_ok(),
        "{} failed bytes expectation {:?}: {rep:?}",
        rep.name,
        expected_bytes
    );
    assert!(
        rep.work_ratio <= max_work,
        "{} exceeded {:.2}x work ratio: {:.2}x",
        rep.name,
        max_work,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} exceeded {:.2}x bytes ratio: {:.2}x",
            rep.name,
            max_bytes,
            br
        );
    }
}

fn compile_slice_by_key_jit(flags: i64) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let specs = vec![
        ParamSpec::new(EdgeFact::unknown()),
        ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ParamSpec::new(EdgeFact::typed(ZirType::Int)),
    ];
    let (fid, root, params) = b.begin_function(interner.intern("slice_key"), &specs, true, sp)?;
    b.set_entry(fid);
    let (_, fl_v) = b.emit_const(
        root,
        ConstVal::Int(Int::from(flags)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, res) = b.emit_prim(
        root,
        PrimOp::SeqSliceByKey,
        &[params[0], fl_v, params[1], params[2]],
        EdgeFact::unknown(),
        sp,
    )?;
    b.set_region_results(root, &[res])?;
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok((jit, fid))
}

fn compile_key_fn_jit() -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, root, params) = b.begin_function(
        interner.intern("slice_key_fn"),
        &[
            ParamSpec::new(EdgeFact::unknown()),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (lam_reg, lam_params) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    let (_, two) = b.emit_const(
        lam_reg,
        ConstVal::Int(Int::from(2)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, doubled) = b.emit_prim(
        lam_reg,
        PrimOp::Mul,
        &[lam_params[0], two],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(lam_reg, &[doubled])?;
    let (_, kf_v) = b.emit_lambda(root, lam_reg, 1, 1, &[], EdgeFact::unknown(), sp)?;
    let (_, fl_v) = b.emit_const(
        root,
        ConstVal::Int(Int::from(SLICE_FLAG_HAS_KEY_FN | SLICE_FLAG_INCLUSIVE_HI)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, res) = b.emit_prim(
        root,
        PrimOp::SeqSliceByKey,
        &[params[0], fl_v, params[1], params[2], kf_v],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, res_len) = b.emit_prim(
        root,
        PrimOp::ArrayLen,
        &[res],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(root, &[res_len])?;
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let jit = JitModule::compile(
        &zir,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok((jit, fid))
}

#[test]
#[expect(
    unsafe_code,
    reason = "PMU 1x -> 8x scaling benchmarks for codegen O(log n) sliceByKey"
)]
fn codegen_slice_by_key_empty_singleton_wide_ologn_pmu() -> TestRes {
    let (jit_inc, fid_inc) = compile_slice_by_key_jit(SLICE_FLAG_INCLUSIVE_HI)?;
    let (jit_kf, fid_kf) = compile_key_fn_jit()?;

    // SAFETY: All words belong to each fixture's `RtContext` and are released on drop.
    unsafe {
        struct CollCtx {
            ctx: RefCell<RtContext>,
            coll: Word,
            n: i64,
        }
        impl Drop for CollCtx {
            fn drop(&mut self) {
                // SAFETY: `self.coll` is owned by `self.ctx.heap` and released once on drop.
                unsafe {
                    let c = self.ctx.get_mut();
                    let _ = c.heap.dec_rc(self.coll);
                    assert_eq!(c.heap.live_objects(), 0);
                }
            }
        }
        let make_pmap = |n: usize| {
            let mut ctx = RtContext::new(256);
            let mut m = ctx.heap.alloc_pmap_empty().unwrap();
            for i in 0..n as i64 {
                m = ctx
                    .heap
                    .pmap_insert(m, Word::int(i * 2), Word::int(i))
                    .unwrap();
            }
            CollCtx {
                ctx: RefCell::new(ctx),
                coll: m,
                n: n as i64,
            }
        };
        let make_pset = |n: usize| {
            let mut ctx = RtContext::new(256);
            let mut s = ctx.heap.alloc_pset_empty().unwrap();
            for i in 0..n as i64 {
                s = ctx.heap.pset_insert(s, Word::int(i * 2)).unwrap();
            }
            CollCtx {
                ctx: RefCell::new(ctx),
                coll: s,
                n: n as i64,
            }
        };
        let make_pam = |n: usize| {
            let mut ctx = RtContext::new(256);
            let items: Vec<Word> = (0..n as i64).map(Word::int).collect();
            let seq = ctx.heap.alloc_pam_seq(&items).unwrap();
            CollCtx {
                ctx: RefCell::new(ctx),
                coll: seq,
                n: n as i64,
            }
        };

        // PMap empty, singleton, wide
        for (name, range_fn) in [
            (
                "cg_pmap_slice_empty_ologn",
                (|n: i64| (n * 2 + 10, n * 2 + 20)) as fn(i64) -> (i64, i64),
            ),
            ("cg_pmap_slice_singleton_ologn", |n| (n, n)),
            ("cg_pmap_slice_wide_ologn", |n| (n / 2, (3 * n) / 2)),
        ] {
            let rep = check_scaling(name, 4_096, 5, make_pmap, |f: &CollCtx| {
                let mut c = f.ctx.borrow_mut();
                let (lo, hi) = range_fn(f.n);
                let mut acc = 0u64;
                for _ in 0..16 {
                    let out = jit_inc
                        .call_func(fid_inc, &mut c, &[f.coll, Word::int(lo), Word::int(hi)])
                        .unwrap();
                    acc += c.heap.pmap_len(out).unwrap();
                    c.heap.dec_rc(out).unwrap();
                }
                acc
            })?;
            assert_ratio(
                &rep,
                OLOGN_MAX_RATIO,
                BytesExpectation::MustAllocate,
                OLOGN_MAX_RATIO,
            );
        }

        // PSet singleton
        let r_pset = check_scaling(
            "cg_pset_slice_singleton_ologn",
            4_096,
            5,
            make_pset,
            |f: &CollCtx| {
                let mut c = f.ctx.borrow_mut();
                let mut acc = 0u64;
                for _ in 0..16 {
                    let out = jit_inc
                        .call_func(fid_inc, &mut c, &[f.coll, Word::int(f.n), Word::int(f.n)])
                        .unwrap();
                    acc += c.heap.pset_len(out).unwrap();
                    c.heap.dec_rc(out).unwrap();
                }
                acc
            },
        )?;
        assert_ratio(
            &r_pset,
            OLOGN_MAX_RATIO,
            BytesExpectation::MustAllocate,
            OLOGN_MAX_RATIO,
        );

        // PamSeq (identity): empty, singleton, wide — all O(log n) single-pass descent + WB split
        for (name, range_fn) in [
            (
                "cg_pam_slice_empty_ologn",
                (|n: i64| (n + 10, n + 20)) as fn(i64) -> (i64, i64),
            ),
            ("cg_pam_slice_singleton_ologn", |n| (n / 2, n / 2)),
            ("cg_pam_slice_wide_ologn", |n| (n / 4, (3 * n) / 4)),
        ] {
            let rep = check_scaling(name, 4_096, 5, make_pam, |f: &CollCtx| {
                let mut c = f.ctx.borrow_mut();
                let (lo, hi) = range_fn(f.n);
                let mut acc = 0u64;
                for _ in 0..16 {
                    let out = jit_inc
                        .call_func(fid_inc, &mut c, &[f.coll, Word::int(lo), Word::int(hi)])
                        .unwrap();
                    acc += c.heap.pam_seq_len(out).unwrap();
                    c.heap.dec_rc(out).unwrap();
                }
                acc
            })?;
            assert_ratio(
                &rep,
                OLOGN_MAX_RATIO,
                BytesExpectation::MustAllocate,
                OLOGN_MAX_RATIO,
            );
        }

        // PamSeq WITH key_fn closure `(x) -> x * 2`: empty, singleton, wide — all O(log n)!
        for (name, range_fn) in [
            (
                "cg_pam_keyfn_slice_empty_ologn",
                (|n: i64| (n * 2 + 10, n * 2 + 20)) as fn(i64) -> (i64, i64),
            ),
            ("cg_pam_keyfn_slice_singleton_ologn", |n| (n, n)),
            ("cg_pam_keyfn_slice_wide_ologn", |n| (n / 2, (3 * n) / 2)),
        ] {
            let rep = check_scaling(name, 4_096, 5, make_pam, |f: &CollCtx| {
                let mut c = f.ctx.borrow_mut();
                let (lo, hi) = range_fn(f.n);
                let mut acc = 0u64;
                for _ in 0..16 {
                    let out = jit_kf
                        .call_func(fid_kf, &mut c, &[f.coll, Word::int(lo), Word::int(hi)])
                        .unwrap();
                    acc += out.as_int().unwrap_or(0) as u64;
                }
                acc
            })?;
            assert_ratio(
                &rep,
                OLOGN_MAX_RATIO,
                BytesExpectation::MustAllocate,
                OLOGN_MAX_RATIO,
            );
        }

        // Negative control: linear scan fallback on flat `Array` MUST exceed 2.0x (> 4.0x)!
        let make_arr = |n: usize| {
            let mut ctx = RtContext::new(256);
            let items: Vec<Word> = (0..n as i64).map(Word::int).collect();
            let arr = ctx.heap.alloc_array(&items).unwrap();
            CollCtx {
                ctx: RefCell::new(ctx),
                coll: arr,
                n: n as i64,
            }
        };
        let neg_rep = check_scaling(
            "cg_array_linear_slice_negative_control",
            2_048,
            3,
            make_arr,
            |f: &CollCtx| {
                let mut c = f.ctx.borrow_mut();
                let out = jit_inc
                    .call_func(
                        fid_inc,
                        &mut c,
                        &[f.coll, Word::int(f.n / 2), Word::int(f.n / 2)],
                    )
                    .unwrap();
                let len = c.heap.pam_seq_len(out).unwrap();
                c.heap.dec_rc(out).unwrap();
                len
            },
        )?;
        assert!(
            neg_rep.work_ratio > 4.0,
            "negative control failed: linear array scan should exceed 4.0x, got {:.2}x",
            neg_rep.work_ratio
        );
    }
    Ok(())
}

fn build_local_tuple_module() -> Result<(ZirModule, ModuleRcPlan, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let (fid, root, _) = b.begin_function(interner.intern("local_only"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, a) = b.emit_const(
        root,
        ConstVal::Int(Int::from(10)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c) = b.emit_const(
        root,
        ConstVal::Int(Int::from(20)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, t) = b.emit_prim(
        root,
        PrimOp::TupleMake,
        &[a, c],
        EdgeFact::typed(tup_ty.clone()),
        sp,
    )?;
    let (_, p) = b.emit_prim(
        root,
        PrimOp::TupleMake,
        &[t, t],
        EdgeFact::typed(ZirType::Tuple(vec![tup_ty.clone(), tup_ty])),
        sp,
    )?;
    b.set_region_results(root, &[p])?;
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    Ok((zir, rc, atoms))
}

fn build_port_escape_module() -> Result<(ZirModule, ModuleRcPlan, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let stdout_sym = interner.intern("stdout");
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, root, _) = b.begin_function(interner.intern("port_escape"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, st0) = b.emit_const(root, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, msg) = b.emit_const(
        root,
        ConstVal::Str("port-escape-heap-str".into()),
        EdgeFact::typed(ZirType::Str),
        sp,
    )?;
    let (_, _st_out) = b.emit_port_call(
        root,
        stdout_sym,
        PortOp::Push,
        &[st0, msg],
        &[EdgeFact::typed(ZirType::State(stdout_sym))],
        sp,
    )?;
    b.set_region_results(root, &[msg])?;
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    Ok((zir, rc, atoms))
}

fn build_parallel_scan_module() -> Result<(ZirModule, ModuleRcPlan, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, root, _) = b.begin_function(interner.intern("par_scan_entry"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, v1) = b.emit_const(
        root,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, v2) = b.emit_const(
        root,
        ConstVal::Int(Int::from(2)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, v3) = b.emit_const(
        root,
        ConstVal::Int(Int::from(3)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, arr) = b.emit_prim(
        root,
        PrimOp::SeqMake,
        &[v1, v2, v3],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, fl) = b.emit_const(
        root,
        ConstVal::Int(Int::from(SCAN_PAR_INT_ADD_FLAGS)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, dummy_fn) = b.emit_const(root, ConstVal::Unit, EdgeFact::unknown(), sp)?;
    let (_, scanned) = b.emit_prim(
        root,
        PrimOp::PrefixScan,
        &[arr, fl, dummy_fn],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, out) = b.emit_prim(
        root,
        PrimOp::TupleMake,
        &[arr, arr, scanned],
        EdgeFact::unknown(),
        sp,
    )?;
    b.set_region_results(root, &[out])?;
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    Ok((zir, rc, atoms))
}

fn elf_reloc_symbol_names(elf_bytes: &[u8]) -> Result<Vec<String>, Box<dyn Error>> {
    let file = object::File::parse(elf_bytes)?;
    let mut out = Vec::new();
    for sec in file.sections() {
        for (_, reloc) in sec.relocations() {
            if let RelocationTarget::Symbol(idx) = reloc.target()
                && let Ok(sym) = file.symbol_by_index(idx)
                && let Ok(name) = sym.name()
            {
                out.push(name.to_owned());
            }
        }
    }
    Ok(out)
}

#[test]
#[expect(
    unsafe_code,
    reason = "verifying JIT execution and zero leaks on SharePlan codegen"
)]
fn share_plan_clif_specialization_jit_and_aot_linkage() -> TestRes {
    // 1. Strictly thread-local module -> ONLY non-atomic RC (`u0:0` = zed_rt_inc_rc),
    //    ZERO promote (`u0:2`) or atomic RC (`u0:3`/`u0:4`) in CLIF and ELF relocations!
    let (l_zir, l_rc, l_atoms) = build_local_tuple_module()?;
    let l_clif = dump_module_clif(&l_zir, &l_rc, l_atoms, OptLevel::Fast, true)?;
    assert!(
        l_clif.contains("= u0:0 "),
        "expected non-atomic zed_rt_inc_rc (u0:0) in local module CLIF:\n{l_clif}"
    );
    assert!(
        !l_clif.contains("= u0:2 ") && !l_clif.contains("= u0:3 ") && !l_clif.contains("= u0:4 "),
        "thread-local module must not emit promote/atomic RC calls:\n{l_clif}"
    );
    let l_obj = emit_module_object(
        &l_zir,
        &l_rc,
        None,
        None,
        &AotConfig {
            atoms: l_atoms,
            emit_dwarf: false,
            emit_main: false,
            ..AotConfig::default()
        },
    )?;
    let l_relocs = elf_reloc_symbol_names(&l_obj.bytes)?;
    assert!(
        l_relocs.iter().any(|s| s == "zed_rt_inc_rc"),
        "missing zed_rt_inc_rc relocation: {l_relocs:?}"
    );
    assert!(
        !l_relocs.iter().any(|s| s.contains("_rc_atomic")),
        "thread-local ELF must not relocate atomic RC symbols: {l_relocs:?}"
    );
    let l_jit = JitModule::compile(
        &l_zir,
        &l_rc,
        JitConfig {
            atoms: l_atoms,
            ..JitConfig::default()
        },
    )?;
    assert_eq!(l_jit.share_stats().promote_sites, 0);
    assert_eq!(l_jit.share_stats().shared_heap_values, 0);
    // SAFETY: `out` is returned owned by `l_jit` inside `ctx.heap` and released immediately.
    unsafe {
        let mut ctx = RtContext::new(64);
        let out = l_jit.call_entry(&mut ctx)?;
        assert!(!ctx.heap.is_atomic_rc(out)?);
        ctx.heap.dec_rc(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    // 2. Port-escaping module -> emits zed_rt_promote_rc_atomic (u0:2) + inc/dec_rc_atomic (u0:3/u0:4)!
    let (p_zir, p_rc, p_atoms) = build_port_escape_module()?;
    let p_clif = dump_module_clif(&p_zir, &p_rc, p_atoms, OptLevel::Fast, true)?;
    assert!(
        p_clif.contains("= u0:2 "),
        "expected zed_rt_promote_rc_atomic (u0:2) on port escape:\n{p_clif}"
    );
    assert!(
        p_clif.contains("= u0:3 ") && p_clif.contains("= u0:4 "),
        "expected atomic inc/dec (u0:3/u0:4) on port-escaping value:\n{p_clif}"
    );
    let p_obj = emit_module_object(
        &p_zir,
        &p_rc,
        None,
        None,
        &AotConfig {
            atoms: p_atoms,
            emit_dwarf: false,
            emit_main: false,
            ..AotConfig::default()
        },
    )?;
    let p_relocs = elf_reloc_symbol_names(&p_obj.bytes)?;
    assert!(
        p_relocs.iter().any(|s| s == "zed_rt_promote_rc_atomic"),
        "missing zed_rt_promote_rc_atomic relocation: {p_relocs:?}"
    );
    assert!(
        p_relocs.iter().any(|s| s == "zed_rt_inc_rc_atomic"),
        "missing zed_rt_inc_rc_atomic relocation: {p_relocs:?}"
    );
    assert!(
        p_relocs.iter().any(|s| s == "zed_rt_dec_rc_atomic"),
        "missing zed_rt_dec_rc_atomic relocation: {p_relocs:?}"
    );

    // 3. Auto-derived `#parallel` Blelloch PrefixScan -> promotes input + emits atomic RC + AOT ELF!
    let (s_zir, s_rc, s_atoms) = build_parallel_scan_module()?;
    let s_clif = dump_module_clif(&s_zir, &s_rc, s_atoms, OptLevel::Fast, true)?;
    assert!(
        s_clif.contains("= u0:2 "),
        "expected zed_rt_promote_rc_atomic (u0:2) on #parallel PrefixScan:\n{s_clif}"
    );
    assert!(
        s_clif.contains("= u0:3 "),
        "expected zed_rt_inc_rc_atomic (u0:3) on #parallel PrefixScan input:\n{s_clif}"
    );
    let s_jit = JitModule::compile(
        &s_zir,
        &s_rc,
        JitConfig {
            atoms: s_atoms,
            ..JitConfig::default()
        },
    )?;
    assert!(s_jit.share_stats().promote_sites >= 1);
    // SAFETY: `out` is returned owned by `s_jit` inside `ctx.heap` and released immediately.
    unsafe {
        let mut ctx = RtContext::new(64);
        let out = s_jit.call_entry(&mut ctx)?;
        let items = ctx.heap.tuple_items(out)?.to_vec();
        assert!(
            ctx.heap.is_atomic_rc(items[0])?,
            "parallel scan input must be promoted atomic"
        );
        ctx.heap.dec_rc(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    // 4. Explicit `ShareRoots` override + standalone AOT ELF build & execution
    let mut custom_roots = ShareRoots::new().with_exported_parallel(true);
    if let Some((fid, _)) = l_zir.funcs.iter_enumerated().next() {
        custom_roots = custom_roots.with_parallel_func(fid);
    }
    let custom_clif = dump_module_clif_with_share_roots(
        &l_zir,
        &l_rc,
        l_atoms,
        OptLevel::Fast,
        true,
        &custom_roots,
    )?;
    assert!(
        custom_clif.contains("= u0:3 "),
        "explicit parallel_func ShareRoots must specialize RC to atomic (u0:3):\n{custom_clif}"
    );
    let aot_cfg = AotConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: s_atoms,
        emit_dwarf: false,
        emit_main: true,
        stack_limit: 256,
        port_caps: PortCaps::default(),
        main_limits: zed_rt::MainLimits::unbounded(),
        output_mode: AotOutputMode::PrintResult,
        comp_dir: ".".into(),
        module_name: "r3_share_aot".into(),
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let aot_obj = emit_module_object_with_share_roots(
        &s_zir,
        &s_rc,
        None,
        None,
        &aot_cfg,
        &zed_codegen::derive_share_roots(&s_zir),
    )?;
    assert!(aot_obj.share_stats.promote_sites >= 1);
    let tmp_dir = std::env::temp_dir().join(format!("zed_share_plan_aot_{}", std::process::id()));
    let _ = std::fs::create_dir_all(&tmp_dir);
    let exe_path = tmp_dir.join("r3_share_aot_bin");
    let linked = link_executable(&aot_obj, &LinkConfig::new(&exe_path))?;
    let elf_bytes = std::fs::read(&linked.path)?;
    assert!(
        elf_bytes.len() < 1_048_576,
        "stripped AOT ELF must be < 1 MB"
    );
    check_standalone_elf(&elf_bytes, COMPILER_SYMBOL_DENYLIST, Some(1_048_576))?;
    assert!(find_disallowed_symbols(&elf_bytes, COMPILER_SYMBOL_DENYLIST)?.is_empty());
    let run_out = Command::new(&linked.path).output()?;
    assert_eq!(
        run_out.status.code(),
        Some(0),
        "AOT binary exited non-zero (leak or error)"
    );
    let stdout = String::from_utf8(run_out.stdout)?;
    assert!(
        stdout.contains("1") && stdout.contains("3") && stdout.contains("6"),
        "unexpected output: {stdout}"
    );
    let _ = std::fs::remove_dir_all(&tmp_dir);
    Ok(())
}

#[test]
#[expect(
    unsafe_code,
    reason = "inspecting returned Word on RtContext heap from compiled JIT entry"
)]
fn share_plan_jit_roots_region_exit_invalid_zir_and_aot_direct() -> TestRes {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, _) = b.begin_function(interner.intern("main"), &[], false, sp)?;
    b.set_entry(fid);
    let (_, c1) = b.emit_const(
        body,
        ConstVal::Int(Int::from(11)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, c2) = b.emit_const(
        body,
        ConstVal::Int(Int::from(22)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let (_, outer_tup) = b.emit_prim(
        body,
        PrimOp::TupleMake,
        &[c1, c2],
        EdgeFact::typed(tup_ty.clone()),
        sp,
    )?;
    let (_, cond) = b.emit_const(
        body,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    let (then_reg, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (else_reg, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    // Both parallel branches return the outer-region tuple directly -> region-exit PromoteSite (`node: None`)!
    b.set_region_results(then_reg, &[outer_tup])?;
    b.set_region_results(else_reg, &[outer_tup])?;
    let (_, g_outs) = b.emit_gamma(
        body,
        cond,
        &[],
        &[then_reg, else_reg],
        &[EdgeFact::typed(tup_ty)],
        sp,
    )?;
    b.set_region_results(body, &g_outs)?;
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let atoms = AtomTable::from_interner(&mut interner);

    let roots = ShareRoots::new()
        .with_parallel_region(then_reg)
        .with_parallel_region(else_reg);
    let jit = JitModule::compile_with_share_roots(
        &zir,
        &rc,
        JitConfig {
            atoms,
            ..JitConfig::default()
        },
        &roots,
    )?;
    assert_eq!(jit.share_plan().rc_kind(&zir, outer_tup), RcKind::Atomic);
    assert!(
        jit.share_plan()
            .promote_to_atomic
            .iter()
            .any(|s| s.node.is_none() && s.value == outer_tup),
        "expected region-exit PromoteSite with node=None"
    );
    // SAFETY: `out` is returned owned in `ctx.heap` and released immediately.
    unsafe {
        let mut ctx = RtContext::new(64);
        let out = jit.call_entry(&mut ctx)?;
        assert!(ctx.heap.is_atomic_rc(out)?);
        ctx.heap.dec_rc(out)?;
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    // Exercise `lower_module_aot` directly on an `ObjectModule`.
    let opt = analyze_module_opts(&zir, &rc, true);
    let mut flag_builder = settings::builder();
    flag_builder.set("is_pic", "true")?;
    let isa = cranelift_native::builder()
        .map_err(std::io::Error::other)?
        .finish(settings::Flags::new(flag_builder))?;
    let mut obj_mod = ObjectModule::new(ObjectBuilder::new(
        isa,
        "direct_aot_test".to_owned(),
        default_libcall_names(),
    )?);
    let rt = declare_rt_symbols(&mut obj_mod)?;
    let atoms_did = obj_mod.declare_data("zed_atoms_direct", Linkage::Local, false, false)?;
    let mut desc = DataDescription::new();
    desc.set_align(std::mem::align_of::<AtomTable>() as u64);
    desc.define(atoms.to_le_bytes().to_vec().into_boxed_slice());
    obj_mod.define_data(atoms_did, &desc)?;
    let lowered = lower_module_aot(
        &zir,
        &rc,
        &opt,
        &mut obj_mod,
        rt,
        atoms,
        atoms_did,
        Some(&interner),
        false,
    )?;
    assert!(lowered.funcs.get(fid).is_some());

    // Strict share analysis rejects invalid ShareRoots (`FuncId(999)`) via `CodegenError::InvalidSharePlan`.
    let bad_roots = ShareRoots::new().with_parallel_func(FuncId(999));
    let err = JitModule::compile_with_share_roots(
        &zir,
        &rc,
        JitConfig {
            atoms,
            ..JitConfig::default()
        },
        &bad_roots,
    );
    assert!(
        matches!(err, Err(CodegenError::InvalidSharePlan(_))),
        "expected InvalidSharePlan on out-of-bounds ShareRoots"
    );

    // Confirm zero non-atomic `zed_rt_inc_rc`/`zed_rt_dec_rc` (`u0:0`/`u0:1`) on `RcKind::Atomic`
    // values through Gamma short-circuit, entry wrapper tag-mismatch, and indirect-call paths!
    let mut b2 = ModuleBuilder::new();
    let (fid2, body2, p2) = b2.begin_function(
        interner.intern("par_gamma_entry"),
        &[
            ParamSpec::new(EdgeFact::unknown()),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(EdgeFact::typed(ZirType::Tuple(vec![
                ZirType::Int,
                ZirType::Int,
            ]))),
        ],
        true,
        sp,
    )?;
    b2.set_entry(fid2);
    let (t2, t2_p) = b2.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Tuple(vec![
            ZirType::Int,
            ZirType::Int,
        ])))],
    )?;
    let (e2, e2_p) = b2.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Tuple(vec![
            ZirType::Int,
            ZirType::Int,
        ])))],
    )?;
    b2.set_region_results(t2, &[t2_p[0]])?;
    b2.set_region_results(e2, &[e2_p[0]])?;
    let (_, g2_out) = b2.emit_gamma(
        body2,
        p2[0],
        &[p2[2]],
        &[t2, e2],
        &[EdgeFact::unknown()],
        sp,
    )?;
    b2.set_region_results(body2, &g2_out)?;
    let zir2 = b2.finish();
    let rc2 = plan_module_rc(&zir2)?;
    let roots2 = ShareRoots::new()
        .with_parallel_func(fid2)
        .with_exported_parallel(true);
    let clif2 =
        dump_module_clif_with_share_roots(&zir2, &rc2, atoms, OptLevel::Fast, true, &roots2)?;
    assert!(
        !clif2.contains("= u0:0 ") && !clif2.contains("= u0:1 "),
        "parallel Gamma + entry wrapper must never declare non-atomic inc_rc (u0:0) or dec_rc (u0:1):\n{clif2}"
    );
    assert!(
        clif2.contains("= u0:3 ") && clif2.contains("= u0:4 "),
        "parallel Gamma + entry wrapper must emit atomic inc_rc_atomic (u0:3) and dec_rc_atomic (u0:4):\n{clif2}"
    );
    Ok(())
}
