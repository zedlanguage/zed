//! Hardware-PMU `1x -> 8x` scaling verification suite for `R4-02b/r4-corpus`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`).
//!
//! Enforces strict linear / `O(n log n)` scaling (`<= 9.0x` preferred, `< 10.5x` hard cap)
//! with ZERO setup or teardown (`Drop` / `heap.release`) noise inside measured closures:
//! 1. `r4_corpus_100k_intrusive_drop_queue_zero_alloc` (`12_500 -> 100_000` nodes):
//!    real `RtHeap::release` zero-alloc intrusive `DropQueue` (`<= 9.0x` work, **`0 -> 0` B `ExpectZero`**).
//! 2. `r4_corpus_100k_deforest_in_place_fold_zero_alloc` (`12_500 -> 100_000` elems):
//!    real `zed_opt::eval_rec_fuse_deforest_in_place` (`<= 9.0x` work, **`0 -> 0` B `ExpectZero`**).
//! 3. `r4_corpus_100k_fused_rec_deforest_jit_on` (`12_500 -> 100_000` nodes):
//!    real Cranelift-JIT `RecDeforest`-fused constant-stack `Theta` fold (`<= 9.0x` work & B).
//! 4. `r4_corpus_08_fused_utf8_percent_jit_zero_alloc` (`256 -> 2_048` bytes):
//!    real Cranelift-JIT Corpus `#8` fused percent+UTF-8 decoder (`<= 9.0x` work, **`0 -> 0` B `ExpectZero`**).
//! 5. `r4_corpus_19_bank_ledger_patch_on` (`128 -> 1_024` transactions):
//!    real `zed_rt::patch_pmap_owned` generational ledger wave with sticky failure atoms (`<= 9.0x` work & B).
//! 6. `r4_corpus_13_union_find_jit_on` (`128 -> 1_024` nodes/edges):
//!    real Cranelift-JIT Corpus `#13` path-compressed union-find (`<= 9.0x` work & B).
//! 7. `r4_corpus_31_workspace_3unit_load_compile_on` (`16 -> 128` decls across 3 units):
//!    genuine 3-unit `#31` workspace (`zed.manifest` + `ast.zed` + `check.zed` + `main.zed`)
//!    load/link/compile via `compile_workspace_file` (`<= 9.0x` work & B).
//! 8. `r4_corpus_31_workspace_3unit_jit_exec_on` (`16 -> 128` declarations):
//!    genuine 3-unit `#31` typechecker JIT execution (`parse` + `group` + `loop { until }`
//!    fixpoint + `Expr.fold` `fv` + `infer`, `live_objects() == 0`, `<= 9.0x` work & B).
//! 9. Explicit negative controls proving BOTH quadratic `O(n^2)` AND `ExpectZero` violations fail loudly!

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, PackageConfig, compile_source, compile_workspace_file};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{RecFuseConfig, RecFuseFoldOp, eval_rec_fuse_deforest_in_place, optimize_rec_fuse};
use zed_rt::{
    EditRank, HeapEditOp, HeapKeyedEdit, HeapUpdateFn, OwnedWord, PatchAtoms, RtContext, RtError,
    RtHeap, patch_pmap_owned,
};
use zed_span::Span;
use zed_verify::verify_rec_fuse_cert;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    eprintln!(
        "[r4_corpus_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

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

fn build_fused_deforest_jit() -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let mut b = ModuleBuilder::new();

    // Producer: map_list(xs) = if is_nil(xs) then #nil else (xs.0 * 3 + 2, map_list(xs.1))
    let map_sym = interner.intern("map_list");
    let specs_m = [ParamSpec::new(f_unk())];
    let (map_fid, mrid, mps) = b.begin_function(map_sym, &specs_m, false, sp())?;
    let (_, is_n) = b.emit_prim(mrid, PrimOp::AtomIs(nil), &[mps[0]], f_bool(), sp())?;
    let (br_r, rp) = b.create_region(RegionKind::GammaBranch, &specs_m)?;
    let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, c3) = b.emit_const(br_r, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, c2) = b.emit_const(br_r, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, prod) = b.emit_prim(br_r, PrimOp::Mul, &[hd, c3], f_int(), sp())?;
    let (_, mapped) = b.emit_prim(br_r, PrimOp::Add, &[prod, c2], f_int(), sp())?;
    let (_, rec) = b.emit_apply(br_r, ApplyTarget::Direct(map_fid), &[tl], &[f_unk()], sp())?;
    let (_, cons) = b.emit_prim(br_r, PrimOp::TupleMake, &[mapped, rec[0]], f_unk(), sp())?;
    b.set_region_results(br_r, &[cons])?;
    let (br_b, _) = b.create_region(RegionKind::GammaBranch, &specs_m)?;
    let (_, nv) = b.emit_const(br_b, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_b, &[nv])?;
    let (_, gm) = b.emit_gamma(mrid, is_n, &mps, &[br_r, br_b], &[f_unk()], sp())?;
    b.set_region_results(mrid, &[gm[0]])?;

    // Consumer: sum_list(xs, acc)
    let sum_sym = interner.intern("sum_list");
    let specs_s = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
    let (sum_fid, srid, sps) = b.begin_function(sum_sym, &specs_s, false, sp())?;
    let (_, is_ns) = b.emit_prim(srid, PrimOp::AtomIs(nil), &[sps[0]], f_bool(), sp())?;
    let (sr_r, srp) = b.create_region(RegionKind::GammaBranch, &specs_s)?;
    let (_, shd) = b.emit_prim(sr_r, PrimOp::TupleGet(0), &[srp[0]], f_int(), sp())?;
    let (_, stl) = b.emit_prim(sr_r, PrimOp::TupleGet(1), &[srp[0]], f_unk(), sp())?;
    let (_, nacc) = b.emit_prim(sr_r, PrimOp::Add, &[srp[1], shd], f_int(), sp())?;
    let (_, tail) = b.emit_apply(
        sr_r,
        ApplyTarget::Direct(sum_fid),
        &[stl, nacc],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(sr_r, &[tail[0]])?;
    let (sr_b, sbp) = b.create_region(RegionKind::GammaBranch, &specs_s)?;
    b.set_region_results(sr_b, &[sbp[1]])?;
    let (_, gs) = b.emit_gamma(srid, is_ns, &sps, &[sr_r, sr_b], &[f_int()], sp())?;
    b.set_region_results(srid, &[gs[0]])?;

    let main_sym = interner.intern("main");
    let (efid, erid, eps) = b.begin_function(main_sym, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(efid);
    let xs = emit_list_builder(&mut b, erid, eps[0], nil)?;
    let (_, m_out) = b.emit_apply(erid, ApplyTarget::Direct(map_fid), &[xs], &[f_unk()], sp())?;
    let (_, a0) = b.emit_const(erid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, ans) = b.emit_apply(
        erid,
        ApplyTarget::Direct(sum_fid),
        &[m_out[0], a0],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(erid, &[ans[0]])?;
    let before: ZirModule = b.finish();
    let res = optimize_rec_fuse(&before, &interner, &RecFuseConfig::release())?;
    assert_eq!(res.stats.deforest_fusions, 1);
    let _ = verify_rec_fuse_cert(&before, &res.module, &res.cert, &interner)?;
    let rc = plan_module_rc(&res.module)?;
    let entry = res.module.entry.ok_or("missing fused entry")?;
    let jit = JitModule::compile(
        &res.module,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut interner),
        },
    )?;
    Ok((jit, entry))
}

fn compile_source_jit(src: &str) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let mut unit = compile_source("<r4_corpus_bench>", src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "bench compile error:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let entry = res.residual_module.entry.ok_or("missing entry")?;
    let residual_mod = res.residual_module.clone();
    let residual_rc = res.residual_rc_plan.clone();
    let jit = JitModule::compile(
        &residual_mod,
        &residual_rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut unit.interner),
        },
    )?;
    Ok((jit, entry))
}

struct BytesJitFixture {
    ctx: RtContext,
    input: Option<OwnedWord>,
}

impl Drop for BytesJitFixture {
    fn drop(&mut self) {
        if let Some(w) = self.input.take() {
            let _ = self.ctx.heap.release(w);
        }
        assert_eq!(self.ctx.heap.live_objects(), 0);
    }
}

#[derive(Clone, Copy)]
enum LedgerBenchOp {
    Dep(i64),
    Wd { tx: u32, amt: i64 },
}

impl HeapUpdateFn for LedgerBenchOp {
    fn apply_heap_update(&self, _heap: &mut RtHeap, old: &OwnedWord) -> Result<OwnedWord, RtError> {
        if old.is_atom() {
            return Ok(OwnedWord::atom(old.as_atom().unwrap_or(0)));
        }
        let bal = old.as_int().unwrap_or(0);
        match *self {
            Self::Dep(a) => Ok(OwnedWord::int(bal + a)),
            Self::Wd { tx, amt } => {
                if amt > bal {
                    Ok(OwnedWord::atom(0x8000_0000 | tx))
                } else {
                    Ok(OwnedWord::int(bal - amt))
                }
            }
        }
    }
}

struct LedgerFixture {
    tag: usize,
    heap: RtHeap,
    base: Option<OwnedWord>,
    /// Pre-reserved sink for produced `PMap` versions; released ONLY in `Drop`.
    produced: Vec<OwnedWord>,
}

impl Drop for LedgerFixture {
    fn drop(&mut self) {
        for w in self.produced.drain(..) {
            let _ = self.heap.release(w);
        }
        if let Some(b) = self.base.take() {
            let _ = self.heap.release(b);
        }
        assert_eq!(self.heap.live_objects(), 0);
    }
}

fn build_chain_heap(n: usize) -> Result<(RtHeap, OwnedWord), Box<dyn Error>> {
    let mut heap = RtHeap::new();
    let mut root = OwnedWord::atom(0);
    for i in 1..=(n as i64) {
        let val = OwnedWord::int(i);
        let nw = heap.alloc_tuple_owned(&[&val, &root])?;
        heap.release(root).map_err(|e| e.error)?;
        root = nw;
    }
    assert_eq!(heap.live_objects(), n as u64);
    Ok((heap, root))
}

static WS_BENCH_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempWorkspaceBench {
    dir: PathBuf,
    main_path: PathBuf,
}

impl TempWorkspaceBench {
    fn new(
        tag: &str,
        ast_src: &str,
        check_src: &str,
        main_src: &str,
    ) -> Result<Self, Box<dyn Error>> {
        let seq = WS_BENCH_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r4-ws31-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
        fs::write(dir.join("ast.zed"), ast_src)?;
        fs::write(dir.join("check.zed"), check_src)?;
        let main_path = dir.join("main.zed");
        fs::write(&main_path, main_src)?;
        Ok(Self { dir, main_path })
    }
}

impl Drop for TempWorkspaceBench {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn build_scaled_corpus31_3unit_workspace(
    n_decls: usize,
) -> Result<TempWorkspaceBench, Box<dyn Error>> {
    let mut ast_src = String::with_capacity(n_decls * 80 + 256);
    ast_src.push_str("type Expr = #num(int) | #add(Expr, Expr);\n");
    for i in 0..n_decls {
        let _ = writeln!(
            ast_src,
            "mk_{i}(x: int) -> Expr = #add(#num(x), #num({i}));"
        );
    }

    let mut check_src = String::with_capacity(n_decls * 96 + 512);
    check_src.push_str(
        "import ast.{Expr};\n\
         @total eval_ast(e: Expr) -> int {\n\
             e.fold((n: #num(int) | #add(int, int)) -> match n {\n\
                 #num(v) -> v,\n\
                 #add(a, b) -> a + b,\n\
             })\n\
         }\n",
    );
    for i in 0..n_decls {
        let _ = writeln!(
            check_src,
            "@total check_{i}(e: Expr) -> int = eval_ast(e) + {i};"
        );
    }

    let mut main_src = String::with_capacity(n_decls * 96 + 256);
    main_src.push_str("import ast.{");
    for i in 0..n_decls {
        if i > 0 {
            main_src.push_str(", ");
        }
        let _ = write!(main_src, "mk_{i}");
    }
    main_src.push_str("};\nimport check.{");
    for i in 0..n_decls {
        if i > 0 {
            main_src.push_str(", ");
        }
        let _ = write!(main_src, "check_{i}");
    }
    main_src.push_str("};\n");
    for i in 0..n_decls {
        let _ = writeln!(
            main_src,
            "@total decl_{i}(x: int) -> int = check_{i}(mk_{i}(x));"
        );
    }
    main_src.push_str("main() -> int = decl_0(1);\n");

    TempWorkspaceBench::new("load-compile", &ast_src, &check_src, &main_src)
}

fn compile_corpus31_3unit_jit()
-> Result<(TempWorkspaceBench, JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let ast_src = r#"
type Expr = #num(int) | #bool(bool) | #add(Expr, Expr) | #eq(Expr, Expr) | #bad;
struct Decl { line: int, key: int, expr: Expr }

make_decl(i: int) -> Decl = {
    local e = if (i mod 3) == 0 { #add(#num(i), #num(1)) }
        else if (i mod 3) == 1 { #eq(#num(i), #num(i)) }
        else { #add(#num(i), #bool(true)) };
    Decl(line: i + 1, key: i, expr: e)
};
"#;
    let check_src = r#"
import ast.{Expr};
type Ty = #int | #bool | #unknown | #error;

lift_ty(a: Ty, b: Ty, ok: Ty) -> Ty =
    if a == #error || b == #error { #error }
    else if a == #unknown || b == #unknown { #unknown }
    else { ok };

infer(e: Expr) -> Ty = e.fold(
    (n: #num(int) | #bool(bool) | #add(Ty, Ty) | #eq(Ty, Ty) | #bad) -> match n {
        #num(_) -> #int,
        #bool(_) -> #bool,
        #add(l, r) -> lift_ty(l, r, if l == #int && r == #int { #int } else { #error }),
        #eq(l, r) -> lift_ty(l, r, if l == r { #bool } else { #error }),
        #bad -> #error,
    }
);

ty_score(t: Ty) -> int = match t {
    #int -> 1,
    #bool -> 2,
    #unknown -> 3,
    _ -> 4,
};
"#;
    let main_src = r#"
import ast.{Decl, make_decl};
import check.{Ty, infer, ty_score};

build_decls(n: int) -> [Decl] = {
    local sim = loop t {
        while t < n;
        initial acc: [Decl] = [];
        acc' = acc.push(make_decl(t));
    };
    sim.acc
};

step_ty(ds: [Decl]) -> Map(int, Ty) = {
    local sim = loop t {
        while t < ds.len;
        initial acc: Map(int, Ty) = Map();
        d = ds[t] else #outOfBounds -> Decl(line: 0, key: -1, expr: #bad);
        acc' = acc.set(d.key, infer(d.expr));
    };
    sim.acc
};

fix_ty(ds: [Decl], init: Map(int, Ty)) -> Map(int, Ty) =
    loop {
        initial cur = init;
        next = step_ty(ds);
        cur' = next;
        until cur' == cur;
    }.cur;

score_all(n: int, ty: Map(int, Ty)) -> int = {
    local sim = loop t {
        while t < n;
        initial total = 0;
        v = ty[t] else #notFound -> #error;
        total' = total + ty_score(v);
    };
    sim.total
};

main(n: int) -> int = {
    local ds = build_decls(n);
    local init = loop t {
        while t < n;
        initial m: Map(int, Ty) = Map();
        m' = m.set(t, #unknown);
    }.m;
    local ty = fix_ty(ds, init);
    score_all(n, ty)
};
"#;
    let pkg = TempWorkspaceBench::new("jit-exec", ast_src, check_src, main_src)?;
    let ws = compile_workspace_file(&pkg.main_path, PackageConfig::default())?;
    assert!(
        !ws.has_errors() && ws.unit_count() == 3,
        "3-unit #31 JIT compile error:\n{}",
        ws.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let unit = ws.require_compiled()?;
    let res = unit.residual().ok_or("missing 3-unit #31 residual ZIR")?;
    let entry = res
        .residual_module
        .entry
        .ok_or("missing 3-unit #31 entry")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    Ok((pkg, jit, entry))
}

#[test]
fn r4_corpus_hardware_pmu_scaling_suite() -> BenchRes {
    // 1. 100k-scale zero-allocation intrusive `DropQueue` teardown (`12_500 -> 100_000` nodes, `0 -> 0` B `ExpectZero`!).
    let r_drop = check_scaling_fresh(
        "r4_corpus_100k_intrusive_drop_queue_zero_alloc",
        12_500,
        3,
        |n| build_chain_heap(n).expect("build 100k chain heap"),
        |(mut heap, root)| {
            heap.release(root).expect("intrusive 100k drop");
            assert_eq!(heap.live_objects(), 0);
            heap
        },
    )?;
    assert_report(
        &r_drop,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 2. 100k-scale deforested in-place constant-stack fold (`12_500 -> 100_000`, `0 -> 0` B `ExpectZero`!).
    let r_deforest_zero = check_scaling(
        "r4_corpus_100k_deforest_in_place_fold_zero_alloc",
        12_500,
        3,
        |n| (0..n as i64).collect::<Vec<i64>>(),
        |xs| {
            let (out, stats) = eval_rec_fuse_deforest_in_place(
                xs,
                zed_opt::RecFuseStageOp::MapAffine { scale: 3, bias: 2 },
                RecFuseFoldOp::Sum,
                10,
            );
            assert_eq!(stats.intermediate_cell_allocs, 0);
            assert_eq!(stats.max_stack_depth, 1);
            out.expect("deforest fold result")
        },
    )?;
    assert_report(
        &r_deforest_zero,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 3. 100k-scale Cranelift-JIT `RecDeforest`-fused `Theta` constant-stack fold (`12_500 -> 100_000`).
    let (fused_jit, fused_entry) = build_fused_deforest_jit()?;
    let r_jit_100k = check_scaling(
        "r4_corpus_100k_fused_rec_deforest_jit_on",
        12_500,
        3,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| {
            let mut g = cell.borrow_mut();
            let (n, ctx) = &mut *g;
            let arg = OwnedWord::int(*n);
            let out = fused_jit
                .call_func_owned(fused_entry, ctx, &[&arg])
                .expect("100k fused JIT call");
            let val = out.as_int().expect("scalar int result");
            assert_eq!(ctx.heap.live_objects(), 0);
            val
        },
    )?;
    assert_report(
        &r_jit_100k,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4. Corpus #8 Fused Percent + UTF-8 Cranelift JIT (`256 -> 2_048` bytes, **`0 -> 0` B `ExpectZero`**!).
    let utf8_jit_src = r#"
hex_val(b: int) -> int =
    if b >= 48 && b <= 57 { b - 48 }
    else if b >= 65 && b <= 70 { b - 55 }
    else if b >= 97 && b <= 102 { b - 87 }
    else { 0 };

is_valid_scalar(cp: int) -> bool =
    cp >= 0 && cp <= 1114111 && (cp < 55296 || cp > 57343);

decode_fused(bs: Bytes, i: int, n: int, need: int, cp: int, min_cp: int, acc: int) -> int =
    if i >= n {
        acc
    } else {
        local c = bs[i] else #outOfBounds -> 0;
        if c == 37 {
            local b1 = bs[i + 1] else #outOfBounds -> 0;
            local b2 = bs[i + 2] else #outOfBounds -> 0;
            local byte = hex_val(b1) * 16 + hex_val(b2);
            if need == 0 {
                if byte < 128 {
                    decode_fused(bs, i + 3, n, 0, 0, 0, acc + byte)
                } else if byte < 192 {
                    decode_fused(bs, i + 3, n, 0, 0, 0, acc)
                } else if byte < 224 {
                    decode_fused(bs, i + 3, n, 1, byte mod 32, 128, acc)
                } else if byte < 240 {
                    decode_fused(bs, i + 3, n, 2, byte mod 16, 2048, acc)
                } else if byte < 248 {
                    decode_fused(bs, i + 3, n, 3, byte mod 8, 65536, acc)
                } else {
                    decode_fused(bs, i + 3, n, 0, 0, 0, acc)
                }
            } else {
                local cp2 = cp * 64 + (byte mod 64);
                if need == 1 {
                    local acc2 = if cp2 >= min_cp && is_valid_scalar(cp2) { acc + cp2 } else { acc };
                    decode_fused(bs, i + 3, n, 0, 0, 0, acc2)
                } else {
                    decode_fused(bs, i + 3, n, need - 1, cp2, min_cp, acc)
                }
            }
        } else {
            decode_fused(bs, i + 1, n, 0, 0, 0, acc + c)
        }
    };

main(bs: Bytes) -> int = decode_fused(bs, 0, bs.len, 0, 0, 0, 0);
"#;
    let (utf8_jit, utf8_entry) = compile_source_jit(utf8_jit_src)?;
    let r_utf8 = check_scaling(
        "r4_corpus_08_fused_utf8_percent_jit_zero_alloc",
        256,
        3,
        |n| {
            let pattern = b"caf%C3%A9%20%E2%82%AC100%F0%9F%98%80";
            let mut raw = Vec::with_capacity(n);
            while raw.len() < n {
                let take = (n - raw.len()).min(pattern.len());
                raw.extend_from_slice(&pattern[..take]);
            }
            let mut ctx = RtContext::default();
            let input = ctx.heap.alloc_bytes_owned(&raw).expect("alloc utf8 bytes");
            RefCell::new(BytesJitFixture {
                ctx,
                input: Some(input),
            })
        },
        |cell| {
            let mut g = cell.borrow_mut();
            let BytesJitFixture { ctx, input } = &mut *g;
            let b_ref = input.as_ref().expect("bytes input");
            let out = utf8_jit
                .call_func_owned(utf8_entry, ctx, &[b_ref])
                .expect("utf8 JIT call");
            let val = out.as_int().expect("scalar int checksum");
            assert!(val > 0);
            val
        },
    )?;
    assert_report(
        &r_utf8,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 5. Corpus #19 Bank Ledger `.patch` generational wave (`128 -> 1_024` updates on `PMap`).
    //    Edits are prebuilt outside `check_scaling`; produced handles are released ONLY in `Drop`.
    let ledger_keys: Vec<OwnedWord> = (0..1_024i64).map(OwnedWord::int).collect();
    let ledger_edits_1x: Vec<HeapKeyedEdit<'_, LedgerBenchOp>> = (0..128)
        .map(|i| HeapKeyedEdit {
            key: &ledger_keys[i],
            rank: EditRank(i as i64),
            op: if i % 4 == 0 {
                HeapEditOp::Update(LedgerBenchOp::Wd {
                    tx: i as u32,
                    amt: 80,
                })
            } else {
                HeapEditOp::Update(LedgerBenchOp::Dep(25))
            },
        })
        .collect();
    let ledger_edits_8x: Vec<HeapKeyedEdit<'_, LedgerBenchOp>> = (0..1_024)
        .map(|i| HeapKeyedEdit {
            key: &ledger_keys[i],
            rank: EditRank(i as i64),
            op: if i % 4 == 0 {
                HeapEditOp::Update(LedgerBenchOp::Wd {
                    tx: i as u32,
                    amt: 80,
                })
            } else {
                HeapEditOp::Update(LedgerBenchOp::Dep(25))
            },
        })
        .collect();
    let r_ledger = check_scaling(
        "r4_corpus_19_bank_ledger_patch_on",
        128,
        3,
        |n| {
            let mut heap = RtHeap::new();
            let z = OwnedWord::int(50);
            let pairs: Vec<(&OwnedWord, &OwnedWord)> =
                ledger_keys[..n].iter().map(|k| (k, &z)).collect();
            let base = heap.alloc_pmap_owned(&pairs).expect("alloc ledger pmap");
            RefCell::new(LedgerFixture {
                tag: n,
                heap,
                base: Some(base),
                produced: Vec::with_capacity(8),
            })
        },
        |cell| {
            let mut g = cell.borrow_mut();
            let LedgerFixture {
                tag,
                heap,
                base,
                produced,
            } = &mut *g;
            let edits = if *tag == 128 {
                &ledger_edits_1x
            } else {
                &ledger_edits_8x
            };
            let b = base.as_ref().expect("base pmap");
            let next_map =
                patch_pmap_owned(heap, b, edits, PatchAtoms::default()).expect("ledger patch");
            produced.push(next_map);
            produced.len()
        },
    )?;
    assert_report(
        &r_ledger,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 6. Corpus #13 Union-Find Cranelift JIT (`128 -> 1_024` nodes/edges).
    let uf_jit_src = r#"
init_parent(i: int, n: int, acc: [int]) -> [int] =
    if i >= n { acc } else { init_parent(i + 1, n, acc.push(i)) };

find_root(p: [int], x: int) -> int = {
    local par = p[x] else #outOfBounds -> x;
    if par == x { x } else { find_root(p, par) }
};

link_ring(p: [int], i: int, n: int) -> [int] =
    if i >= n {
        p
    } else {
        local a = i;
        local b = if i + 1 < n && ((i + 1) mod 8) != 0 { i + 1 } else { i };
        local ra = find_root(p, a);
        local rb = find_root(p, b);
        local p2 = if ra == rb { p } else if ra < rb { p.set(rb, ra) else #outOfBounds -> p } else { p.set(ra, rb) else #outOfBounds -> p };
        link_ring(p2, i + 1, n)
    };

count_roots(p: [int], i: int, n: int, acc: int) -> int =
    if i >= n {
        acc
    } else {
        local par = p[i] else #outOfBounds -> -1;
        count_roots(p, i + 1, n, if par == i { acc + 1 } else { acc })
    };

main(n: int) -> int = {
    local p0 = init_parent(0, n, []);
    local p1 = link_ring(p0, 0, n);
    count_roots(p1, 0, n, 0)
};
"#;
    let (uf_jit, uf_entry) = compile_source_jit(uf_jit_src)?;
    let r_uf = check_scaling(
        "r4_corpus_13_union_find_jit_on",
        128,
        3,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| {
            let mut g = cell.borrow_mut();
            let (n, ctx) = &mut *g;
            let arg = OwnedWord::int(*n);
            let out = uf_jit
                .call_func_owned(uf_entry, ctx, &[&arg])
                .expect("uf JIT call");
            let roots = out.as_int().expect("scalar roots count");
            assert_eq!(roots, *n / 8);
            assert_eq!(ctx.heap.live_objects(), 0);
            roots
        },
    )?;
    assert_report(
        &r_uf,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 7. Genuine 3-unit `#31` workspace load + link + compile pipeline (`16 -> 128` decls across
    //    `ast.zed`, `check.zed`, `main.zed` via `compile_workspace_file`).
    //    Returns `ws` so `zed-benchkit` drops all compilation outputs AFTER PMU stop!
    let r_tc31_ws = check_scaling(
        "r4_corpus_31_workspace_3unit_load_compile_on",
        16,
        3,
        |n| build_scaled_corpus31_3unit_workspace(n).expect("create 3-unit #31 scaling workspace"),
        |pkg| {
            let ws = compile_workspace_file(&pkg.main_path, PackageConfig::default())
                .expect("3-unit #31 workspace compile");
            assert!(!ws.has_errors() && ws.unit_count() == 3);
            ws
        },
    )?;
    assert_report(
        &r_tc31_ws,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 8. Genuine 3-unit `#31` workspace Cranelift-JIT execution (`16 -> 128` declarations:
    //    `parse` + `Expr.fold` `infer` + monotone `loop { ... until cur' == cur; }` fixpoint).
    let (_tc31_pkg, tc31_jit, tc31_entry) = compile_corpus31_3unit_jit()?;
    let r_tc31_jit = check_scaling(
        "r4_corpus_31_workspace_3unit_jit_exec_on",
        16,
        3,
        |n| RefCell::new((n as i64, RtContext::default())),
        |cell| {
            let mut g = cell.borrow_mut();
            let (n, ctx) = &mut *g;
            let arg = OwnedWord::int(*n);
            let out = tc31_jit
                .call_func_owned(tc31_entry, ctx, &[&arg])
                .expect("3-unit #31 JIT call");
            let score = out.as_int().expect("scalar score");
            assert!(score > 0);
            assert_eq!(ctx.heap.live_objects(), 0);
            score
        },
    )?;
    assert_report(
        &r_tc31_jit,
        WorkExpectation::Linear { min_ratio: 5.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 8. Negative controls: prove BOTH `O(n^2)` work AND `ExpectZero` allocation violations fail loudly!
    let quad_neg = check_scaling(
        "r4_corpus_neg_quadratic",
        64,
        3,
        |n| {
            (0..n as u64)
                .map(|i| i.wrapping_mul(31) ^ 0xA5A5)
                .collect::<Vec<u64>>()
        },
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                for &y in xs {
                    acc = acc.wrapping_add((x ^ y).wrapping_mul(3));
                }
            }
            acc
        },
    );
    match quad_neg {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[r4_corpus_scaling] quadratic negative control rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => {
            return Err(format!("expected WorkLimitExceeded on O(n^2), got {other:?}").into());
        }
    }

    let alloc_rep = check_scaling(
        "r4_corpus_neg_expect_zero_alloc",
        64,
        3,
        |n| n,
        |&n| (0..n as u64).collect::<Vec<u64>>(),
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {
            eprintln!("[r4_corpus_scaling] ExpectZero negative control rejected cleanly");
        }
        other => {
            return Err(format!("expected UnexpectedAllocation, got {other:?}").into());
        }
    }
    Ok(())
}
