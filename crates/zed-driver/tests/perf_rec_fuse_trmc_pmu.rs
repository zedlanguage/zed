//! Recursive & stream deforestation + TRMC fusion (`rec_fuse*` + `rec_fuse_check*`)

#![forbid(unsafe_code)]

use std::{error::Error, fs, hint::black_box, process::Command};
use zed_benchkit::*;
use zed_codegen::{ffi_call::extract_elf_rpaths, *};
use zed_driver::{SyntaxMode::DotAssign, *};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::rec_fuse::{RecFuseConfig, optimize_rec_fuse};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_verify::{Grade, RecFuseKind, verify_rec_fuse_cert};
use zed_zir::*;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;
type BRes<T> = Result<T, Box<dyn Error>>;
const SP: Span = Span::synthetic();

const REC_FUSE_ZED_SRC: &str = r#"type IntList = #nil | (int, IntList);
build_list(n: int) -> IntList = if n <= 0 then #nil else (n, build_list(n - 1));
sum_weighted(xs: IntList, acc: int, s: int, b: int) -> int =
  match xs { #nil -> acc, (hd, tl) -> sum_weighted(tl, acc + hd * s + b, s, b) };
len_list(xs: IntList, acc: int) -> int = match xs { #nil -> acc, (_, tl) -> len_list(tl, acc + 1) };
fill_const(xs: IntList, c: int) -> IntList = match xs { #nil -> #nil, (_, tl) -> (c, fill_const(tl, c)) };
sum_plain(xs: IntList, acc: int) -> int = match xs { #nil -> acc, (hd, tl) -> sum_plain(tl, acc + hd) };
run_param_fold(n: int, s: int, b: int) -> int { xs = build_list(n); sum_weighted(xs, 0, s, b) }
run_len_list(n: int) -> int { xs = build_list(n); len_list(xs, 0) }
run_fill_sum(n: int, c: int) -> int { xs = build_list(n); ys = fill_const(xs, c); sum_plain(ys, 0) }
main() -> int { run_param_fold(16, 3, 7) + run_len_list(25) + run_fill_sum(12, 5) }"#;

const CRYPTOSAFE_GUARD_SRC: &str = r#"type IntList = #nil | (int, IntList);
@cryptosafe cs_id(x: int) -> int = x + 1;
build_list(n: int) -> IntList = if n <= 0 then #nil else (n, build_list(n - 1));
len_list(xs: IntList, acc: int) -> int = match xs { #nil -> acc, (_, tl) -> len_list(tl, acc + 1) };
main() -> int { xs = build_list(8); len_list(xs, 0) + cs_id(1) }"#;

const MAY_FAIL_WILD_SRC: &str = r#"type DivList = #nil | (int | #divByZero, DivList);
prod_div(n: int, d: int) -> DivList = if n <= 0 then #nil else (n / d, prod_div(n - 1, d));
len_div(xs: DivList, acc: int) -> int = match xs { #nil -> acc, (_, tl) -> len_div(tl, acc + 1) };
main() -> int { xs = prod_div(4, 2); len_div(xs, 0) }"#;

const NEG_QUADRATIC_SRC: &str = r#"run_quadratic(n: int) -> int {
  sim = loop i { initial .t = 0; while i < n;
    in2 = loop j { initial .s = 0; while j < n; s' = s + ((i + j) mod 7); }; t' = t + in2.s; };
  sim.t }
main() -> int { run_quadratic(10) }"#;

fn ef(k: u8) -> EdgeFact {
    let a = ZirType::Array(Box::new(ZirType::Int));
    EdgeFact::typed(
        [ZirType::Int, ZirType::Bool, a, ZirType::Unknown][usize::from(k.min(3))].clone(),
    )
}
fn ps(ks: &[u8]) -> Vec<ParamSpec> {
    ks.iter().map(|&k| ParamSpec::new(ef(k))).collect()
}

struct Mb(ModuleBuilder);
impl Mb {
    fn op(&mut self, r: RegionId, p: PrimOp, i: &[ValueId], k: u8) -> ValueId {
        self.0
            .emit_prim(r, p, i, ef(k), SP)
            .map_or(ValueId(0), |x| x.1)
    }
    fn ci(&mut self, r: RegionId, v: i64) -> ValueId {
        let c = ConstVal::Int(Int::from(v));
        self.0
            .emit_const(r, c, ef(0), SP)
            .map_or(ValueId(0), |x| x.1)
    }
    fn c1(&mut self, r: RegionId, f: FuncId, i: &[ValueId], k: u8) -> ValueId {
        let tgt = ApplyTarget::Direct(f);
        self.0
            .emit_apply(r, tgt, i, &[ef(k)], SP)
            .map_or(ValueId(0), |x| x.1[0])
    }
    fn g1(
        &mut self,
        r: RegionId,
        p: ValueId,
        i: &[ValueId],
        b: [RegionId; 2],
        k: u8,
    ) -> BRes<ValueId> {
        Ok(self.0.emit_gamma(r, p, i, &b, &[ef(k)], SP)?.1[0])
    }
    fn br(&mut self, s: &[ParamSpec]) -> BRes<(RegionId, Vec<ValueId>)> {
        Ok(self.0.create_region(RegionKind::GammaBranch, s)?)
    }
    fn res(&mut self, r: RegionId, vs: &[ValueId]) -> BRes<()> {
        Ok(self.0.set_region_results(r, vs)?)
    }
}
fn compile_u(name: &str, src: &str, lv: MiddleEndLevel) -> BRes<CompiledUnit> {
    let cu = compile_source_with_mode(name, src, CompileConfig::at(lv), DotAssign)?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}
fn find_fn(cu: &CompiledUnit, name: &str) -> BRes<FuncId> {
    let m = &cu.residual().ok_or("no residual")?.residual_module;
    m.funcs
        .iter_enumerated()
        .find_map(|(id, d)| (cu.interner.resolve(d.name) == Some(name)).then_some(id))
        .ok_or_else(|| format!("missing `{name}`").into())
}
fn jit_of(cu: &CompiledUnit) -> BRes<JitModule> {
    let r = cu.residual().ok_or("no residual")?;
    let c = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: cu.atoms,
    };
    Ok(JitModule::compile(
        &r.residual_module,
        &r.residual_rc_plan,
        c,
    )?)
}

fn fold_g(b: &mut Mb, r: RegionId, arr: ValueId, ops: (PrimOp, PrimOp, i64, u8)) -> BRes<ValueId> {
    let (gop, rop, init_v, mode) = ops;
    let len = b.op(r, PrimOp::ArrayLen, &[arr], 0);
    let gc = b.ci(r, i64::from(matches!(gop, PrimOp::Ge | PrimOp::Le)));
    let ga = if gop == PrimOp::Le || mode == 2 {
        [gc, len]
    } else {
        [len, gc]
    };
    let pred = b.op(r, gop, &ga, 1);
    let gs = ps(&[2, 0, 0]);
    let (ebr, ep) = b.br(&gs)?;
    b.res(ebr, &[ep[if mode == 6 { 1 } else { 2 }]])?;
    let (rbr, rp) = b.br(&gs)?;
    let (ftb, ftp) = b.0.create_region(RegionKind::ThetaBody, &ps(&[0, 0]))?;
    let el = b.op(ftb, PrimOp::ArrayGet, &[rp[0], ftp[0]], 0);
    let st = b.ci(ftb, if mode == 4 { 2 } else { 1 });
    let op2 = if mode == 8 { PrimOp::Div } else { rop };
    let na = b.op(ftb, op2, &[ftp[1], el], 0);
    let aa = match mode {
        1 | 2 => [st, ftp[0]],
        3 => [st, st],
        _ => [ftp[0], st],
    };
    let ni = b.op(ftb, PrimOp::Add, &aa, 0);
    let (cop, ca) = match mode {
        1 | 2 => (PrimOp::Gt, [rp[1], ni]),
        5 => (PrimOp::Eq, [ni, rp[1]]),
        _ => (PrimOp::Lt, [ni, rp[1]]),
    };
    let fc = b.op(ftb, cop, &ca, 1);
    b.res(ftb, &[fc, ni, na])?;
    let z0 = b.ci(rbr, i64::from(mode == 7));
    let fo =
        b.0.emit_theta(rbr, ftb, &[z0, rp[2]], &[ef(0), ef(0)], SP)?;
    b.res(rbr, &[fo.1[1]])?;
    let iv = b.ci(r, init_v);
    b.g1(r, pred, &[arr, len, iv], [ebr, rbr], 0)
}

fn build_stream_mod(int: &mut Interner, case: u8) -> BRes<ZirModule> {
    let (gop, mode) = match case {
        1 => (PrimOp::Ne, 1),
        2 => (PrimOp::Ne, 2),
        3 => (PrimOp::Ge, 1),
        4 => (PrimOp::Le, 1),
        5 => (PrimOp::Eq, 0),
        _ => (PrimOp::Ne, case - 3),
    };
    let mut b = Mb(ModuleBuilder::new());
    let (_, body, p) =
        b.0.begin_function(int.intern("stream_c"), &ps(&[0, 2]), true, SP)?;
    let (em, z0) = (b.op(body, PrimOp::ArrayMake, &[], 2), b.ci(body, 0));
    let (ptb, ptp) = b.0.create_region(RegionKind::ThetaBody, &ps(&[0, 2]))?;
    let v = if mode >= 8 {
        b.op(ptb, PrimOp::Div, &[ptp[0], p[0]], 0)
    } else {
        ptp[0]
    };
    let pu = b.op(ptb, PrimOp::ArrayPush, &[ptp[1], v], 2);
    let one = b.ci(ptb, 1);
    let nx = b.op(ptb, PrimOp::Add, &[ptp[0], one], 0);
    let ct = b.op(ptb, PrimOp::Lt, &[nx, p[0]], 1);
    b.res(ptb, &[ct, nx, pu])?;
    let po = b.0.emit_theta(body, ptb, &[z0, em], &[ef(0), ef(2)], SP)?;
    let out = fold_g(&mut b, body, po.1[1], (gop, PrimOp::Add, 0, mode))?;
    b.res(body, &[out])?;
    Ok(b.0.finish())
}

fn build_reindex_mod(int: &mut Interner, rop: PrimOp) -> BRes<ZirModule> {
    let fm = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let mut b = Mb(ModuleBuilder::new());
    let ms = [ParamSpec::new(fm.clone())];
    let (_, body, p) = b.0.begin_function(int.intern("reidx_b"), &ms, true, SP)?;
    let (lb, lp) = b.0.create_region(RegionKind::Lambda, &ps(&[0]))?;
    let one = b.ci(lb, 1);
    let lr = b.op(lb, PrimOp::Add, &[lp[0], one], 0);
    b.res(lb, &[lr])?;
    let ft = ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    };
    let kfn =
        b.0.emit_lambda(body, lb, 1, 1, &[], EdgeFact::typed(ft), SP)?
            .1;
    let d1 = Int::from(1);
    let detail = ZirWitnessDetail::MonotoneIntAffine {
        slope: d1.clone(),
        offset: d1,
    };
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::from_bytes([0u8; 32]),
        detail,
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, int);
    let spec = ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    };
    let rx = b.0.emit_reindex(body, p[0], kfn, None, spec, fm, SP)?.1;
    let vs = b.op(body, PrimOp::MapValues, &[rx], 2);
    let out = fold_g(&mut b, body, vs, (PrimOp::Ne, rop, 15, 0))?;
    b.res(body, &[out])?;
    Ok(b.0.finish())
}

fn build_s2_mod(int: &mut Interner, n: usize) -> BRes<ZirModule> {
    let (nil, specs) = (int.intern("nil"), ps(&[3, 0]));
    let mut b = Mb(ModuleBuilder::new());
    for i in 0..n {
        let name = int.intern(&format!("s2_{i}"));
        let (fid, body, p) = b.0.begin_function(name, &specs, false, SP)?;
        let pred = b.op(body, PrimOp::AtomIs(nil), &[p[0]], 1);
        let (rbr, rp) = b.br(&specs)?;
        let hd = b.op(rbr, PrimOp::TupleGet(0), &[rp[0]], 0);
        let tl = b.op(rbr, PrimOp::TupleGet(1), &[rp[0]], 3);
        let q = b.op(rbr, PrimOp::Div, &[hd, rp[1]], 0);
        let rc = b.c1(rbr, fid, &[tl, rp[1]], 3);
        let c = b.op(rbr, PrimOp::TupleMake, &[q, rc], 3);
        b.res(rbr, &[c])?;
        let (bbr, _) = b.br(&specs)?;
        let bn = b.0.emit_const(bbr, ConstVal::Atom(nil), ef(3), SP)?.1;
        b.res(bbr, &[bn])?;
        let g = b.g1(body, pred, &p, [rbr, bbr], 3)?;
        b.res(body, &[g])?;
    }
    Ok(b.0.finish())
}

fn build_param_fold_fwd_mod(int: &mut Interner) -> BRes<ZirModule> {
    let (nil, p1, cs) = (int.intern("nil"), ps(&[0]), ps(&[3, 0, 0]));
    let mut b = Mb(ModuleBuilder::new());
    let (pf, pb, pp) = b.0.begin_function(int.intern("p_fwd"), &p1, false, SP)?;
    let z0 = b.ci(pb, 0);
    let pr = b.op(pb, PrimOp::Le, &[pp[0], z0], 1);
    let (prb, prp) = b.br(&p1)?;
    let o1 = b.ci(prb, 1);
    let nx = b.op(prb, PrimOp::Sub, &[prp[0], o1], 0);
    let rc = b.c1(prb, pf, &[nx], 3);
    let cn = b.op(prb, PrimOp::TupleMake, &[prp[0], rc], 3);
    b.res(prb, &[cn])?;
    let (pbb, _) = b.br(&p1)?;
    let nl = b.0.emit_const(pbb, ConstVal::Atom(nil), ef(3), SP)?.1;
    b.res(pbb, &[nl])?;
    let pg = b.g1(pb, pr, &[pp[0]], [prb, pbb], 3)?;
    b.res(pb, &[pg])?;
    let (cf, cb, cp) = b.0.begin_function(int.intern("c_fwd"), &cs, false, SP)?;
    let cp0 = b.op(cb, PrimOp::AtomIs(nil), &[cp[0]], 1);
    let (crb, crp) = b.br(&cs)?;
    let hd = b.op(crb, PrimOp::TupleGet(0), &[crp[0]], 0);
    let tl = b.op(crb, PrimOp::TupleGet(1), &[crp[0]], 3);
    let mul = b.op(crb, PrimOp::Mul, &[hd, crp[2]], 0);
    let na = b.op(crb, PrimOp::Add, &[crp[1], mul], 0);
    let tc = b.c1(crb, cf, &[tl, na, crp[2]], 0);
    b.res(crb, &[tc])?;
    let (cbb, cbp) = b.br(&cs)?;
    let bres = b.op(cbb, PrimOp::Add, &[cbp[1], cbp[2]], 0);
    b.res(cbb, &[bres])?;
    let cg = b.g1(cb, cp0, &cp, [crb, cbb], 0)?;
    b.res(cb, &[cg])?;
    let (mf, mb, mp) =
        b.0.begin_function(int.intern("main"), &ps(&[0, 0]), true, SP)?;
    b.0.set_entry(mf);
    let l0 = b.c1(mb, pf, &[mp[0]], 3);
    let mz = b.ci(mb, 0);
    let o0 = b.c1(mb, cf, &[l0, mz, mp[1]], 0);
    b.res(mb, &[o0])?;
    Ok(b.0.finish())
}

fn bench_jit(
    j: &JitModule,
    cu: &CompiledUnit,
    f: &str,
    c: (usize, usize, &[i64]),
) -> BRes<ScalingReport> {
    let fid = find_fn(cu, f)?;
    let (n0, tr, ex) = c;
    let setup = |n: usize| {
        let g = |i| OwnedWord::int(ex.get(i).copied().unwrap_or(0));
        let a = [OwnedWord::int(n as i64), g(0), g(1)];
        (
            RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 << 20),
            a,
            1 + ex.len(),
        )
    };
    let run = |(mut ctx, a, argc): (RtContext, [OwnedWord; 3], usize)| {
        let r = [&a[0], &a[1], &a[2]];
        let w = j
            .call_func_owned(fid, &mut ctx, &r[..argc])
            .unwrap_or_else(|_| OwnedWord::int(0));
        let v = w.as_int().unwrap_or(0);
        let _ = ctx.heap.release(w);
        black_box(v)
    };
    Ok(check_scaling_fresh(f, n0, tr, setup, run)?)
}

#[test]
fn rec_fuse_end_to_end_deforest_trmc_stream_reindex_and_guards() -> BRes<()> {
    let rf = |n, s| -> BRes<usize> {
        Ok(compile_u(n, s, MiddleEndLevel::Release)?
            .middle_end
            .ok_or("no rep")?
            .rec_fusions_verified)
    };
    assert!(rf("rec_fuse_zed", REC_FUSE_ZED_SRC)? >= 3);
    assert_eq!(
        (
            rf("cs_guard", CRYPTOSAFE_GUARD_SRC)?,
            rf("mf_wild", MAY_FAIL_WILD_SRC)?
        ),
        (0, 0)
    );
    let check_opt = |before: ZirModule, int: &Interner, want: usize, stream: bool| -> BRes<()> {
        let res = optimize_rec_fuse(&before, int, &RecFuseConfig::release())?;
        assert_eq!(res.stats.steps_applied, want);
        if want == 1 {
            let v = verify_rec_fuse_cert(&before, &res.module, &res.cert, int)?;
            assert_eq!(v.grade, Grade::Proved);
            if stream {
                assert_eq!(res.cert.steps[0].kind, RecFuseKind::RecContainerFuse);
                let ns = res.module.nodes.as_slice();
                assert!(
                    !ns.iter()
                        .any(|n| n.kind == NodeKind::Prim(PrimOp::ArrayPush))
                );
            }
        }
        Ok(())
    };
    for c in 1u8..=8 {
        let mut int = Interner::new();
        check_opt(
            build_stream_mod(&mut int, c)?,
            &int,
            usize::from(c <= 4),
            true,
        )?;
    }
    let mut int = Interner::new();
    check_opt(build_param_fold_fwd_mod(&mut int)?, &int, 1, false)?;
    for rop in [PrimOp::BitAnd, PrimOp::BitOr] {
        let mut rint = Interner::new();
        check_opt(build_reindex_mod(&mut rint, rop)?, &rint, 1, false)?;
    }
    Ok(())
}

#[test]
fn rec_fuse_four_way_differential_parity_and_stripped_aot_elf_under_1mb() -> BRes<()> {
    let dir = std::env::temp_dir().join(format!("zed_rec_fuse_aot_{}", std::process::id()));
    fs::create_dir_all(&dir)?;
    let o = OracleConfig::default();
    let rep = verify_differential_with_mode("rec_fuse_zed", REC_FUSE_ZED_SRC, &o, DotAssign)?;
    assert_eq!(
        [
            &rep.kernel_canonical,
            &rep.jit_pre_pe_canonical,
            &rep.jit_post_pe_canonical,
            &rep.aot_canonical
        ],
        ["int:605"; 4]
    );
    let cu = compile_u("rec_fuse_zed", REC_FUSE_ZED_SRC, MiddleEndLevel::Release)?;
    let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
    let out = jit_of(&cu)?.call_func_owned(find_fn(&cu, "main")?, &mut ctx, &[])?;
    let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
    ctx.heap.release(out)?;
    assert_eq!(
        (ctx.heap.live_objects(), format!("int:{val}")),
        (0, rep.kernel_canonical.clone())
    );
    let res = cu.residual().ok_or("no residual")?;
    let exe = dir.join("rec_fuse_zed_bin");
    let mut cfg = AotConfig::default();
    (cfg.opt_level, cfg.atoms, cfg.output_mode) =
        (OptLevel::Speed, cu.atoms, AotOutputMode::PrintResult);
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &cfg,
    )?;
    let mut lc = LinkConfig::new(&exe);
    lc.strip = true;
    link_executable(&obj, &lc)?;
    let bytes = fs::read(&exe)?;
    let elf = inspect_elf64(&bytes)?;
    assert!((bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES && elf.debug_bytes == 0);
    assert!(extract_elf_rpaths(&bytes)?.is_empty());
    assert!(
        elf.defined
            .iter()
            .all(|s| COMPILER_SYMBOL_DENYLIST.iter().all(|d| !s.name.contains(d)))
    );
    let run = Command::new(&exe)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(run.status.success() && String::from_utf8(run.stdout)?.trim() == rep.kernel_canonical);
    eprintln!(
        "AOT_ELF_BYTES={} debug_bytes={}",
        bytes.len(),
        elf.debug_bytes
    );
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn rec_fuse_core0_pmu_scaling_zero_alloc_compile_linear_and_negatives() -> BRes<()> {
    let f_cu = compile_u("rec_fuse_pmu", REC_FUSE_ZED_SRC, MiddleEndLevel::Release)?;
    let u_cu = compile_u("rec_unfused_pmu", REC_FUSE_ZED_SRC, MiddleEndLevel::Off)?;
    let (f_jit, u_jit) = (jit_of(&f_cu)?, jit_of(&u_cu)?);
    let req_pmu = std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some();
    let rp = bench_jit(&f_jit, &f_cu, "run_param_fold", (256, 5, &[3, 7]))?;
    let rl = bench_jit(&f_jit, &f_cu, "run_len_list", (256, 5, &[]))?;
    let ru = bench_jit(&u_jit, &u_cu, "run_param_fold", (256, 3, &[3, 7]))?;
    for r in [&rp, &rl] {
        assert!(!req_pmu || r.metric == WorkMetric::RetiredInstructions);
        r.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
        assert!(r.work_ratio <= 9.0, "ratio {}", r.work_ratio);
        r.assert_bytes(BytesExpectation::ExpectZero)?;
    }
    ru.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        ru.assert_bytes(BytesExpectation::ExpectZero).is_err() && rp.work_large < ru.work_large
    );
    let sp = ru.work_large as f64 / rp.work_large.max(1) as f64;
    eprintln!(
        "PMU_PARAM_FOLD f8x={} u8x={} sp={sp:.2}x r={:.2}x fb={} ub={} | WILDCARD r={:.2}x b={}",
        rp.work_large,
        ru.work_large,
        rp.work_ratio,
        rp.bytes_large,
        ru.bytes_large,
        rl.work_ratio,
        rl.bytes_large
    );
    let s2_setup = |n| {
        let mut i = Interner::new();
        (build_s2_mod(&mut i, n).unwrap_or_default(), i)
    };
    let s2_run = |(m, i): &(ZirModule, Interner)| {
        black_box(
            optimize_rec_fuse(m, i, &RecFuseConfig::release()).map_or(0, |o| o.stats.steps_applied),
        )
    };
    let rc = check_scaling("rec_fuse_compile_s2", 64, 3, s2_setup, s2_run)?;
    assert!(!req_pmu || rc.metric == WorkMetric::RetiredInstructions);
    rc.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rc.work_ratio <= 9.0);
    let n_cu = compile_u("neg_quad", NEG_QUADRATIC_SRC, MiddleEndLevel::Release)?;
    let n_err = bench_jit(&jit_of(&n_cu)?, &n_cu, "run_quadratic", (64, 3, &[])).err();
    assert!(n_err.is_some());
    eprintln!(
        "PMU_COMPILE_S2 r={:.2}x | PMU_NEG_QUAD ok: {}",
        rc.work_ratio,
        n_err.unwrap_or_else(|| "".into())
    );
    Ok(())
}
