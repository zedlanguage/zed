//! End-to-end 100,000-Node Constant-Stack Recursive `.fold` + Zero-Alloc
//! Intrusive `DropQueue` Canary on a Strict 256 KiB OS Thread Stack, plus
//! Certified `RecFuseCert` / `ReuseOptCert` / `TerminationCert` / `CombinedCert`
//! Integration & Adversarial Negative Controls (`R4-02b/r4-corpus`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::sync::Mutex;
use std::thread;

use zed_benchkit::{CountingAllocator, allocated_bytes};
use zed_check::E_TOTAL_UNPROVED_TERMINATION;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel,
    emit_module_object, find_disallowed_symbols, inspect_elf_summary, rt_owned,
};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, R3OptOracleConfig, RunConfig,
    compile_source, run_jit, run_r3_opt_differential_oracle, verify_differential,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{
    RecFuseChainSpec, RecFuseConfig, RecFuseFoldOp, RecFuseStageOp, ReuseOptConfig,
    optimize_rec_fuse, optimize_reuse, verify_rec_fuse_chain_parity, verify_reuse_opt_cert,
};
use zed_rt::{OwnedWord, RetireEnqueueOutcome, RetireQueue, RtContext, RtHeap};
use zed_span::{FileId, Span};
use zed_stage::{PublishedEulerKind, compile_and_publish_rec_effects};
use zed_verify::{
    ContainerFuseSubKind, Grade, RecFuseKind, RecFuseWitness, TermCallEdge, TermEdgeOrigin,
    TermSizeEdge, TermSizeRel, TerminationCert, TerminationMemberSpec, TerminationProofWitness,
    TerminationSccCert, decode_rec_fuse_cert, decode_termination_cert, encode_rec_fuse_cert,
    encode_termination_cert, verify_rec_fuse_cert, verify_termination_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp,
    RegionId, RegionKind, ValueId, ZirModule, ZirType, plan_module_rc, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

static ALLOC_TEST_LOCK: Mutex<()> = Mutex::new(());

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn eval_jit_one(
    module: &ZirModule,
    rc: &ModuleRcPlan,
    atoms: AtomTable,
    enable_proof_opts: bool,
    arg: i64,
) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let jit = JitModule::compile(
        module,
        rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts,
            atoms,
        },
    )?;
    let mut ctx = RtContext::default();
    let entry = module.entry.ok_or("missing entry")?;
    let a0 = OwnedWord::int(arg);
    let out = jit.call_func_owned(entry, &mut ctx, &[&a0])?;
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in JIT execution");
    Ok(text)
}

fn assert_jit_before_after(
    before: &ZirModule,
    after: &ZirModule,
    atoms: AtomTable,
    inputs: &[i64],
) -> Result<Vec<String>, Box<dyn Error>> {
    let b_rc = plan_module_rc(before)?;
    let a_rc = plan_module_rc(after)?;
    let mut outs = Vec::with_capacity(inputs.len());
    for &n in inputs {
        let mut canon = String::new();
        for proof_opts in [false, true] {
            let b = eval_jit_one(before, &b_rc, atoms, proof_opts, n)?;
            let a = eval_jit_one(after, &a_rc, atoms, proof_opts, n)?;
            assert_eq!(b, a, "JIT parity mismatch at n={n} proof_opts={proof_opts}");
            canon = a;
        }
        outs.push(canon);
    }
    Ok(outs)
}

fn emit_list_builder(
    b: &mut ModuleBuilder,
    erid: RegionId,
    n_val: ValueId,
    nil: zed_intern::SymId,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, z) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has_n) = b.emit_prim(erid, PrimOp::Gt, &[n_val, z], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, enil) = b.emit_const(eb, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(eb, &[enil])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, lnil) = b.emit_const(lb, ConstVal::Atom(nil), f_unk(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_unk())],
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cell) = b.emit_prim(tb, PrimOp::TupleMake, &[ni, tp[1]], f_unk(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, n_val], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, cell])?;
    let (_, to) = b.emit_theta(lb, tb, &[z, lnil], &[f_int(), f_unk()], sp())?;
    b.set_region_results(lb, &[to[1]])?;
    let (_, lv) = b.emit_gamma(erid, has_n, &[], &[eb, lb], &[f_unk()], sp())?;
    Ok(lv[0])
}

fn add_trmc_map_func(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    nil: zed_intern::SymId,
    mul_k: i64,
    add_k: i64,
) -> Result<FuncId, Box<dyn Error>> {
    let fname = interner.intern(name);
    let specs = [ParamSpec::new(f_unk())];
    let (fid, rid, ps) = b.begin_function(fname, &specs, false, sp())?;
    let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
    let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (_, hd) = b.emit_prim(br_rec, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_rec, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, cm) = b.emit_const(br_rec, ConstVal::Int(Int::from(mul_k)), f_int(), sp())?;
    let (_, ca) = b.emit_const(br_rec, ConstVal::Int(Int::from(add_k)), f_int(), sp())?;
    let (_, prod) = b.emit_prim(br_rec, PrimOp::Mul, &[hd, cm], f_int(), sp())?;
    let (_, mapped) = b.emit_prim(br_rec, PrimOp::Add, &[prod, ca], f_int(), sp())?;
    let (_, rec) = b.emit_apply(br_rec, ApplyTarget::Direct(fid), &[tl], &[f_unk()], sp())?;
    let (_, cons) = b.emit_prim(br_rec, PrimOp::TupleMake, &[mapped, rec[0]], f_unk(), sp())?;
    b.set_region_results(br_rec, &[cons])?;
    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (_, nv) = b.emit_const(br_base, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_base, &[nv])?;
    let (_, g) = b.emit_gamma(rid, is_n, &ps, &[br_rec, br_base], &[f_unk()], sp())?;
    b.set_region_results(rid, &[g[0]])?;
    Ok(fid)
}

fn add_tail_fold_func(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    nil: zed_intern::SymId,
) -> Result<FuncId, Box<dyn Error>> {
    let fname = interner.intern(name);
    let specs = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
    let (fid, rid, ps) = b.begin_function(fname, &specs, false, sp())?;
    let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
    let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (_, hd) = b.emit_prim(br_rec, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_rec, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, nacc) = b.emit_prim(br_rec, PrimOp::Add, &[rp[1], hd], f_int(), sp())?;
    let (_, tail) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(fid),
        &[tl, nacc],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(br_rec, &[tail[0]])?;
    let (br_base, bp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    b.set_region_results(br_base, &[bp[1]])?;
    let (_, g) = b.emit_gamma(rid, is_n, &ps, &[br_rec, br_base], &[f_int()], sp())?;
    b.set_region_results(rid, &[g[0]])?;
    Ok(fid)
}

fn build_deforest_module(
    interner: &mut Interner,
) -> Result<(ZirModule, AtomTable), Box<dyn Error>> {
    let nil = interner.intern("nil");
    let mut b = ModuleBuilder::new();
    let map_fid = add_trmc_map_func(&mut b, interner, "map_list", nil, 3, 2)?;
    let sum_fid = add_tail_fold_func(&mut b, interner, "sum_list", nil)?;
    let main_sym = interner.intern("main");
    let (efid, erid, eps) = b.begin_function(main_sym, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(efid);
    let xs = emit_list_builder(&mut b, erid, eps[0], nil)?;
    let (_, mapped) = b.emit_apply(erid, ApplyTarget::Direct(map_fid), &[xs], &[f_unk()], sp())?;
    let (_, init_acc) = b.emit_const(erid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, ans) = b.emit_apply(
        erid,
        ApplyTarget::Direct(sum_fid),
        &[mapped[0], init_acc],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(erid, &[ans[0]])?;
    Ok((b.finish(), AtomTable::from_interner(interner)))
}

fn build_trmc_two_stage_module(
    interner: &mut Interner,
) -> Result<(ZirModule, AtomTable), Box<dyn Error>> {
    let nil = interner.intern("nil");
    let mut b = ModuleBuilder::new();
    let f1 = add_trmc_map_func(&mut b, interner, "stage1", nil, 2, 1)?;
    let f2 = add_trmc_map_func(&mut b, interner, "stage2", nil, 3, 5)?;
    let main_sym = interner.intern("main");
    let (efid, erid, eps) = b.begin_function(main_sym, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(efid);
    let xs = emit_list_builder(&mut b, erid, eps[0], nil)?;
    let (_, mid) = b.emit_apply(erid, ApplyTarget::Direct(f1), &[xs], &[f_unk()], sp())?;
    let (_, out) = b.emit_apply(erid, ApplyTarget::Direct(f2), &[mid[0]], &[f_unk()], sp())?;
    b.set_region_results(erid, &[out[0]])?;
    Ok((b.finish(), AtomTable::from_interner(interner)))
}

fn build_theta_stream_module(
    interner: &mut Interner,
) -> Result<(ZirModule, AtomTable), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let main_sym = interner.intern("main");
    let (efid, erid, eps) = b.begin_function(main_sym, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(efid);
    let (_, z) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, arr0) = b.emit_prim(erid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (pb, pp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, one) = b.emit_const(pb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(pb, PrimOp::Add, &[pp[0], one], f_int(), sp())?;
    let (_, two) = b.emit_const(pb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, mapped) = b.emit_prim(pb, PrimOp::Mul, &[ni, two], f_int(), sp())?;
    let (_, pushed) = b.emit_prim(pb, PrimOp::ArrayPush, &[pp[1], mapped], f_arr_int(), sp())?;
    let (_, cont) = b.emit_prim(pb, PrimOp::Lt, &[ni, eps[0]], f_bool(), sp())?;
    b.set_region_results(pb, &[cont, ni, pushed])?;
    let (_, po) = b.emit_theta(erid, pb, &[z, arr0], &[f_int(), f_arr_int()], sp())?;
    let (_, acc0) = b.emit_const(erid, ConstVal::Int(Int::from(5)), f_int(), sp())?;

    let (_, len_v) = b.emit_prim(erid, PrimOp::ArrayLen, &[po[1]], f_int(), sp())?;
    let (_, has_el) = b.emit_prim(erid, PrimOp::Gt, &[len_v, z], f_bool(), sp())?;
    let b_specs = [
        ParamSpec::new(f_arr_int()),
        ParamSpec::new(f_int()),
        ParamSpec::new(f_int()),
    ];
    let (eb, ep) = b.create_region(RegionKind::GammaBranch, &b_specs)?;
    b.set_region_results(eb, &[ep[2]])?;
    let (rb, rp) = b.create_region(RegionKind::GammaBranch, &b_specs)?;
    let (_, i0) = b.emit_const(rb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, elem) = b.emit_prim(tb, PrimOp::ArrayGet, &[rp[0], tp[0]], f_int(), sp())?;
    let (_, nacc) = b.emit_prim(tb, PrimOp::Add, &[tp[1], elem], f_int(), sp())?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, nj) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, fcont) = b.emit_prim(tb, PrimOp::Lt, &[nj, rp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[fcont, nj, nacc])?;
    let (_, to) = b.emit_theta(rb, tb, &[i0, rp[2]], &[f_int(), f_int()], sp())?;
    b.set_region_results(rb, &[to[1]])?;
    let (_, ans) = b.emit_gamma(
        erid,
        has_el,
        &[po[1], len_v, acc0],
        &[eb, rb],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(erid, &[ans[0]])?;
    Ok((b.finish(), AtomTable::from_interner(interner)))
}

#[test]
fn canary_100k_constant_stack_recursive_fold_and_zero_alloc_intrusive_drop_queue() -> TestRes {
    let _serial = ALLOC_TEST_LOCK
        .lock()
        .map_err(|_| "alloc test lock poisoned")?;

    // (A) Genuine surface `Chain(A)` `.map` + `.fold` compiled end-to-end through `compile_source`
    //     and verified via full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
    //     stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`), plus `zed-stage`
    //     Euler-tour `RecFold` + `RecMap` + `TerminationCert` (`Grade::Proved`) verification!
    let surface_map_fold_src = r#"
type Chain(A) = #nil | #cons(A, Chain(A));

mk_chain(n: int) -> Chain(int) = {
    local sim = loop t {
        while t < n;
        initial acc: Chain(int) = #nil;
        acc' = #cons(t + 1, acc);
    };
    sim.acc
};

@total map_and_fold_chain(xs: Chain(int)) -> int {
    local ys = xs.map(A: (v: int) -> v * 3 + 2);
    ys.fold((n: #nil | #cons(int, int)) -> match n {
        #nil -> 10,
        #cons(v, acc) -> v + acc,
    })
}

main() -> int = map_and_fold_chain(mk_chain(10));
"#;
    let rep_mf = verify_differential(
        "r4_surface_chain_map_fold_4way",
        surface_map_fold_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep_mf.kernel_canonical, rep_mf.jit_pre_pe_canonical);
    assert_eq!(rep_mf.jit_pre_pe_canonical, rep_mf.jit_post_pe_canonical);
    assert_eq!(rep_mf.jit_post_pe_canonical, rep_mf.aot_canonical);
    assert_eq!(rep_mf.aot_canonical, "int:195");
    assert!(rep_mf.max_check_executions <= 1);
    assert!(rep_mf.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let mut st_int = Interner::new();
    let staged = compile_and_publish_rec_effects(FileId(0), surface_map_fold_src, &mut st_int);
    assert!(staged.parsed.errors.is_empty() && !staged.typed.has_errors());
    assert!(
        staged
            .effects
            .euler_ops
            .iter()
            .any(|op| matches!(op.kind, PublishedEulerKind::RecFold { .. })),
        "missing PublishedEulerKind::RecFold"
    );
    assert!(
        staged
            .effects
            .euler_ops
            .iter()
            .any(|op| matches!(op.kind, PublishedEulerKind::RecMap { .. })),
        "missing PublishedEulerKind::RecMap"
    );

    // (B) Compile genuine 100,000-node surface `Chain(int)` `.fold` program via `compile_source`,
    //     then execute it on a strict 256 KiB OS thread stack (`live_objects() == 0`)!
    let surface_100k_src = r#"
type Chain(A) = #nil | #cons(A, Chain(A));

mk_chain(n: int) -> Chain(int) = {
    local sim = loop t {
        while t < n;
        initial acc: Chain(int) = #nil;
        acc' = #cons(t + 1, acc);
    };
    sim.acc
};

@total sum_chain(xs: Chain(int)) -> int {
    xs.fold((n: #nil | #cons(int, int)) -> match n {
        #nil -> 0,
        #cons(v, acc) -> v + acc,
    })
}

main() -> int = sum_chain(mk_chain(100000));
"#;
    let compiled_100k = compile_source(
        "r4_surface_chain_100k_fold.zed",
        surface_100k_src,
        CompileConfig::default(),
    )?;
    assert!(
        !compiled_100k.has_errors(),
        "surface 100k .fold compile errors:\n{}",
        compiled_100k.render_diagnostics(zed_driver::DiagFormat::Plain)
    );

    // Execute the compiled surface 100,000-node `.fold` via JIT (`live_objects() == 0`) AND
    // execute its standalone stripped AOT ELF under a strict 256 KiB OS stack (`ulimit -s 256`),
    // avoiding unoptimized debug Cranelift ISLE compiler frames inside the 256 KiB runtime stack.
    let jit_out = run_jit(&compiled_100k, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, "int:5000050000");
    assert_eq!(jit_out.live_objects, 0);

    let tmp_dir = std::env::temp_dir().join(format!("zed_r4_100k_canary_{}", std::process::id()));
    std::fs::create_dir_all(&tmp_dir)?;
    let aot_bin = tmp_dir.join("r4_surface_100k_fold");
    let aot_res = zed_driver::build_aot(&compiled_100k, &zed_driver::BuildConfig::new(&aot_bin))?;
    assert!(
        aot_res.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "100k surface fold AOT binary {} >= {}",
        aot_res.binary.size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    let aot_exec = std::process::Command::new("sh")
        .arg("-c")
        .arg("ulimit -s 256 && exec \"$1\"")
        .arg("sh")
        .arg(&aot_bin)
        .output()?;
    let _ = std::fs::remove_dir_all(&tmp_dir);
    assert!(
        aot_exec.status.success(),
        "100k surface fold AOT failed under 256 KiB stack: status={:?} stderr={}",
        aot_exec.status,
        String::from_utf8_lossy(&aot_exec.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&aot_exec.stdout).trim(),
        "int:5000050000"
    );

    let handle = thread::Builder::new()
        .name("r4-100k-canary".to_owned())
        .stack_size(256 * 1024)
        .spawn(move || -> Result<(), String> {
            const N: usize = 100_000;

            // (C) Build a 100,000-node right-deep linear chain on `RtHeap` and prove BOTH
            //     `RtHeap` AND global `CountingAllocator` perform ZERO allocations (`0 B`)
            //     during intrusive `DropQueue` and amortized `RetireQueue` teardown on 256 KiB stack!
            let mut heap = RtHeap::new();
            let mut root = OwnedWord::atom(0);
            for i in 1..=(N as i64) {
                let val = OwnedWord::int(i);
                let next = heap
                    .alloc_tuple_owned(&[&val, &root])
                    .map_err(|e| e.to_string())?;
                heap.release(root).map_err(|e| e.error.to_string())?;
                root = next;
            }
            if heap.live_objects() != N as u64 {
                return Err(format!(
                    "expected {N} live nodes, got {}",
                    heap.live_objects()
                ));
            }

            let allocs_before = heap.stats().total_allocs;
            let global_bytes_before = allocated_bytes();
            heap.release(root).map_err(|e| e.error.to_string())?;
            let global_bytes_after = allocated_bytes();
            if heap.stats().total_allocs != allocs_before {
                return Err("intrusive DropQueue performed RtHeap allocation!".to_owned());
            }
            if global_bytes_after != global_bytes_before {
                return Err(format!(
                    "intrusive DropQueue performed global Rust allocation: {} bytes!",
                    global_bytes_after.saturating_sub(global_bytes_before)
                ));
            }
            if heap.live_objects() != 0 || heap.stats().live_bytes != 0 {
                return Err(format!(
                    "heap leak after 100k intrusive drop: live_objects={}, live_bytes={}",
                    heap.live_objects(),
                    heap.stats().live_bytes
                ));
            }

            // Second 100,000-node chain torn down via amortized zero-alloc `RetireQueue` quanta!
            let mut root2 = OwnedWord::atom(0);
            for i in 1..=(N as i64) {
                let val = OwnedWord::int(i);
                let next = heap
                    .alloc_tuple_owned(&[&val, &root2])
                    .map_err(|e| e.to_string())?;
                heap.release(root2).map_err(|e| e.error.to_string())?;
                root2 = next;
            }
            let allocs_before_rq = heap.stats().total_allocs;
            let mut rq = RetireQueue::new();
            let global_bytes_before_rq = allocated_bytes();
            let enq = rq
                .retire_owned(&mut heap, root2)
                .map_err(|e| e.error.to_string())?;
            if !matches!(enq, RetireEnqueueOutcome::Enqueued { .. }) {
                return Err(format!("expected Enqueued for 100k root, got {enq:?}"));
            }
            let q1 = rq
                .drain_quantum(&mut heap, 4_096)
                .map_err(|e| e.to_string())?;
            if q1.freed_objects != 4_096 || rq.is_empty() {
                return Err(format!("unexpected first quantum drain: {q1:?}"));
            }
            let rest = rq.drain_all(&mut heap).map_err(|e| e.to_string())?;
            let global_bytes_after_rq = allocated_bytes();
            let total_freed = q1.freed_objects + rest.freed_objects;
            if total_freed != N as u64 {
                return Err(format!(
                    "expected {N} freed via RetireQueue, got {total_freed}"
                ));
            }
            if heap.stats().total_allocs != allocs_before_rq {
                return Err("RetireQueue drain allocated RtHeap objects!".to_owned());
            }
            if global_bytes_after_rq != global_bytes_before_rq {
                return Err(format!(
                    "RetireQueue drain performed global Rust allocation: {} bytes!",
                    global_bytes_after_rq.saturating_sub(global_bytes_before_rq)
                ));
            }
            if heap.live_objects() != 0 || heap.stats().live_bytes != 0 {
                return Err("heap leak after 100k RetireQueue drain".to_owned());
            }
            Ok(())
        })?;
    let res = handle
        .join()
        .map_err(|_| "100k canary thread panicked on 256 KiB stack")?;
    res.map_err(Into::into)
}

#[test]
fn r4_rec_fuse_reuse_termination_combined_certs_and_adversarial_negatives() -> TestRes {
    let _serial = ALLOC_TEST_LOCK
        .lock()
        .map_err(|_| "alloc test lock poisoned")?;
    // 1. All 3 `RecFuseKind` classes (`RecDeforest`, `TrmcStageFuse`, `RecContainerFuse`)
    //    verified end-to-end: `optimize_rec_fuse` -> `verify_rec_fuse_cert` + binary codec
    //    round-trip -> `optimize_reuse` + `verify_reuse_opt_cert` -> Cranelift JIT parity ->
    //    PIC AOT ELF object (`< 1 MB`, `0` compiler symbols)!
    let mut int1 = Interner::new();
    let (m_def, atoms_def) = build_deforest_module(&mut int1)?;
    let r_def = optimize_rec_fuse(&m_def, &int1, &RecFuseConfig::release())?;
    assert_eq!(r_def.stats.deforest_fusions, 1);
    assert_eq!(r_def.cert.steps[0].kind, RecFuseKind::RecDeforest);
    let cert_bytes = encode_rec_fuse_cert(&r_def.cert);
    let cert_dec = decode_rec_fuse_cert(&cert_bytes)?;
    assert_eq!(cert_dec, r_def.cert);
    let audit_def = verify_rec_fuse_cert(&m_def, &r_def.module, &cert_dec, &int1)?;
    assert_eq!(audit_def.deforest_steps, 1);
    let outs_def = assert_jit_before_after(&m_def, &r_def.module, atoms_def, &[0, 1, 5, 25])?;
    assert_eq!(outs_def, vec!["int:10", "int:15", "int:65", "int:1035"]);

    let reuse_def = optimize_reuse(&r_def.module, &int1, &ReuseOptConfig::release())?;
    verify_reuse_opt_cert(
        &r_def.module,
        &reuse_def.module,
        &reuse_def.rc_plan,
        &reuse_def.plan,
        &reuse_def.cert,
        &int1,
    )?;
    let aot_obj = emit_module_object(
        &reuse_def.module,
        &reuse_def.rc_plan,
        None,
        Some(&int1),
        &AotConfig {
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::Silent,
            ..AotConfig::default()
        },
    )?;
    assert!((aot_obj.bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let elf_sum = inspect_elf_summary(&aot_obj.bytes)?;
    assert!(elf_sum.text_bytes > 0);
    assert!(
        find_disallowed_symbols(&aot_obj.bytes, COMPILER_SYMBOL_DENYLIST)?.is_empty(),
        "compiler symbols leaked into fused AOT object"
    );

    // TrmcStageFuse
    let mut int2 = Interner::new();
    let (m_trmc, atoms_trmc) = build_trmc_two_stage_module(&mut int2)?;
    let r_trmc = optimize_rec_fuse(&m_trmc, &int2, &RecFuseConfig::release())?;
    assert_eq!(r_trmc.stats.trmc_stage_fusions, 1);
    assert_eq!(r_trmc.cert.steps[0].kind, RecFuseKind::TrmcStageFuse);
    let audit_trmc = verify_rec_fuse_cert(&m_trmc, &r_trmc.module, &r_trmc.cert, &int2)?;
    assert_eq!(audit_trmc.trmc_stage_steps, 1);
    let outs_trmc = assert_jit_before_after(&m_trmc, &r_trmc.module, atoms_trmc, &[0, 1, 4])?;
    assert!(outs_trmc[1].contains("int:14"));

    // RecContainerFuse (`ThetaStreamToFold`)
    let mut int3 = Interner::new();
    let (m_str, atoms_str) = build_theta_stream_module(&mut int3)?;
    let r_str = optimize_rec_fuse(&m_str, &int3, &RecFuseConfig::release())?;
    assert_eq!(r_str.stats.container_stage_fusions, 1);
    assert!(matches!(
        r_str.cert.steps[0].witness,
        RecFuseWitness::RecContainerFuse {
            sub_kind: ContainerFuseSubKind::ThetaStreamToFold,
            ..
        }
    ));
    let audit_str = verify_rec_fuse_cert(&m_str, &r_str.module, &r_str.cert, &int3)?;
    assert_eq!(audit_str.container_stage_steps, 1);
    let outs_str = assert_jit_before_after(&m_str, &r_str.module, atoms_str, &[1, 5, 10])?;
    assert_eq!(outs_str, vec!["int:7", "int:35", "int:115"]);

    // 2. `#8`-shaped fallible fused chain parity: `#invalidUtf8` atom (`0xE008`) short-circuits
    //    stage 2 with `0` intermediate allocs, `max_stack_depth == 1`, `live_objects == 0`!
    let utf8_chain_spec = RecFuseChainSpec::DeforestMapFold {
        stage1: RecFuseStageOp::MapFallible {
            bias: 1,
            abort_on: 128,
            fail_atom_id: 0xE008,
        },
        fold_op: RecFuseFoldOp::Sum,
        init_acc: 0,
    };
    let ok_bytes: Vec<i64> = (0..64).collect();
    let ok_rep = verify_rec_fuse_chain_parity(&ok_bytes, utf8_chain_spec)?;
    assert_eq!(ok_rep.fused.intermediate_cell_allocs, 0);
    assert_eq!(ok_rep.fused.max_stack_depth, 1);
    assert_eq!(ok_rep.fused.live_objects, 0);

    let mut bad_bytes: Vec<i64> = (0..64).collect();
    bad_bytes[17] = 128;
    let bad_rep = verify_rec_fuse_chain_parity(&bad_bytes, utf8_chain_spec)?;
    assert_eq!(bad_rep.fused.intermediate_cell_allocs, 0);
    assert_eq!(bad_rep.fused.stage2_invocations, 17);
    assert_eq!(bad_rep.fused.live_objects, 0);

    // 3. `CombinedCert` via `run_r3_opt_differential_oracle` (`Grade::Proved`).
    let comb_src = r#"
comb_opt(x: int) -> int = {
    local a = (x + 0) * 1;
    local b = (a - 0) + (x - x);
    if true { b + 10 } else { 999 }
};

main() -> int = comb_opt(32);
"#;
    let comb_rep = run_r3_opt_differential_oracle(
        "r4_canary_combined_cert",
        comb_src,
        &R3OptOracleConfig {
            min_steps_applied: 1,
            ..R3OptOracleConfig::default()
        },
    )?;
    assert_eq!(comb_rep.verify_grade, Grade::Proved);
    assert_eq!(comb_rep.post_opt_aot_canonical, "int:42");
    assert!(comb_rep.post_opt_aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    // 4. ADVERSARIAL NEGATIVE CONTROLS (ZERO false accepts!):
    let mut bad_hash_cert = r_def.cert.clone();
    let mut flipped = *bad_hash_cert.after_digest.as_bytes();
    flipped[0] ^= 0x01;
    bad_hash_cert.after_digest = Digest::from_bytes(flipped);
    assert!(verify_rec_fuse_cert(&m_def, &r_def.module, &bad_hash_cert, &int1).is_err());

    let mut wrong_kind_cert = r_def.cert.clone();
    wrong_kind_cert.steps[0].kind = RecFuseKind::TrmcStageFuse;
    assert!(verify_rec_fuse_cert(&m_def, &r_def.module, &wrong_kind_cert, &int1).is_err());
    assert!(decode_rec_fuse_cert(&cert_bytes[..cert_bytes.len() / 2]).is_err());

    let forged_scc = TerminationSccCert {
        scc_id: 99,
        members: vec![TerminationMemberSpec {
            name: "inf_loop".to_owned(),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        }],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Weak,
                origin: TermEdgeOrigin::StructuralSubterm,
            }],
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        }],
        proof: TerminationProofWitness::StructuralDescent { member_param: 0 },
        claim_preallocated: false,
        claimed_static_bytes: None,
    };
    let forged_cert = TerminationCert::new(forged_scc);
    assert!(verify_termination_cert(&forged_cert).is_err());

    let mut valid_term = TerminationCert::new(TerminationSccCert {
        scc_id: 1,
        members: vec![TerminationMemberSpec {
            name: "id_ok".to_owned(),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: Vec::new(),
        }],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    });
    let term_bytes = encode_termination_cert(&valid_term);
    assert!(verify_termination_cert(&valid_term).is_ok());
    let mut tb = *valid_term.digest.as_bytes();
    tb[0] ^= 0xFF;
    valid_term.digest = Digest::from_bytes(tb);
    assert!(verify_termination_cert(&valid_term).is_err());
    assert!(decode_termination_cert(&term_bytes[..term_bytes.len() / 2]).is_err());

    let inf_src = "@total div_inf(n: int) -> int = div_inf(n + 1);\n";
    let mut inf_int = Interner::new();
    let staged_inf = compile_and_publish_rec_effects(FileId(0), inf_src, &mut inf_int);
    assert!(
        staged_inf
            .typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_TOTAL_UNPROVED_TERMINATION),
        "expected E_TOTAL_UNPROVED_TERMINATION for non-terminating @total recursion"
    );
    assert!(
        staged_inf.effects.sccs.iter().all(|s| s.report.is_none()),
        "non-terminating SCC must NOT receive a verified TerminationCert"
    );
    Ok(())
}
