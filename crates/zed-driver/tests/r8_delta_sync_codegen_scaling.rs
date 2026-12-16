#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for synced `zed/selfhost/codegen/`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//! Covers linear (`<= 9.0x`/`< 10.5x`), `O(log K)` bsearch (`<= 2.0x`, `0 -> 0 B`),
//! `O(1)` fast paths (`<= 1.5x`, `0 -> 0 B`), and all 3 fail-closed negative controls.

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
    check_scaling_fresh,
};
use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    DiagFormat, PackageConfig, kernel_to_word, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap, Span};
use zed_zir::{ApplyTarget, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType, encode_binary};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const SELFHOST_PKGS: [&str; 12] = [
    "codegen", "opt", "verify", "zir", "rt", "span", "hash", "ds", "intern", "num", "types",
    "domains",
];

struct StagedWs(PathBuf);

impl StagedWs {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let r = std::env::temp_dir().join(format!("zed-dcg-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&r)?;
        fs::write(
            r.join("zed.manifest"),
            "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
        )?;
        let sh = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
        for pkg in SELFHOST_PKGS {
            if sh.join(pkg).exists() {
                copy_zed(&sh.join(pkg), &sh, &r)?;
            }
        }
        Ok(Self(r))
    }
}
impl Drop for StagedWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn copy_zed(dir: &Path, base: &Path, dst_root: &Path) -> BenchRes {
    for ent in fs::read_dir(dir)? {
        let p = ent?.path();
        if p.is_dir() {
            copy_zed(&p, base, dst_root)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            let d = dst_root.join(p.strip_prefix(base)?);
            if let Some(par) = d.parent() {
                fs::create_dir_all(par)?;
            }
            fs::copy(&p, &d)?;
        }
    }
    Ok(())
}

const SCALE_GLUE: &str = r#"//! Hardware-PMU scaling probes for synced `zed/selfhost/codegen/` modules.
import codegen.ffi_call.lower_ssa.{encode_ffi_desc};
import codegen.gpu.dlpack_codec.{lookup_dlpack_descriptor_o1};
import codegen.gpu.quant.{lookup_quant_carrier_o1};
import codegen.intrinsics.{build_x86_isa_flags};
import codegen.intrinsics_emit.dispatch.{tier_variant_index_build};
import codegen.match_gen.interval_set.{eval_interval_lowering_plan};
import codegen.quant_simd.types.{QuantKernelOp};
import codegen.rt_linalg.{eval_dyn_dot_f64};
import codegen.rt_owned.{compute_func_closure_flags};
import codegen.rt_par_fold.{reduce_bigints_canonical_tree};
import codegen.ssa_vec_backends.isa_gate.{active_x86_isa_tier, isa_tier_supported, quant_isa_gate_ok};
import intern.interner.{interner_new};
import zir.builder.{builder_finish, builder_new};
import zir.codec_bin.{decode_binary};
import zir.ffi_meta.{ZirFfiPrim, ZirForeignImport};
import zir.interval_set.{IntervalLoweringPlan, TestIntervalSetSpec, test_interval_set_classify_strategy};
import zir.interval_set_ops.{ZirInterval};
import zir.intrinsics.{cpu_feat_x86_v3_plus, cpu_feat_x86_v4_plus};
import zir.ir.{ZirModule};

bench_mk_ints(n: int) -> [int] = for i in 0..<n { i * 3 + 1 };
bench_mk_f64s(n: int) -> [f64] = for i in 0..<n { f64(i + 1) * 0.25 };
bench_mk_ffi(n: int) -> ZirForeignImport {
  ps: [ZirFfiPrim] = for i in 0..<n { if i mod 2 == 0 then #i64 else #f64 };
  sym = loop i { initial .s = ""; while i < n; s' = s ++ "scale_fn"; }.s;
  ZirForeignImport(
    func: 0, library: "m", symbol: sym, isolated: false, commutes_all: true,
    params: ps, param_consumes: for _i in 0..<n { false }, ret: #i64, ret_must_consume: false,
    release_symbol: #none, lost_atom: 1, signal_atom: 2, exit_atom: 3, none_atom: 4,
  )
}
bench_decode_mod(bs: [int]) -> ZirModule = match decode_binary(bs, interner_new()) { #err(_) -> builder_finish(builder_new()), fx -> fx[1] };
bench_mk_bsearch_spec(k: int) -> IntervalLoweringPlan = test_interval_set_classify_strategy(
  TestIntervalSetSpec(
    intervals: for i in 0..<k { ZirInterval(lo: i * 1000, hi: i * 1000 + 2) },
    negated: false, constant_time: false,
  ),
);
probe_par_fold(xs: [int]) -> int = match reduce_bigints_canonical_tree(xs, 1) { #some(v) -> v, #none -> -1 };
probe_linalg_dot(a: [f64], b: [f64]) -> int = if eval_dyn_dot_f64(a, b) > 0.0 then 1 else 0;
probe_encode_ffi(imp: ZirForeignImport) -> int = match encode_ffi_desc(imp) { #ok(bs) -> bs.len, #err(_) -> -1 };
probe_closure_and_tier_idx(m: ZirModule) -> int {
  cf = compute_func_closure_flags(m);
  tidx = tier_variant_index_build(m, build_x86_isa_flags(#speed, true, cpu_feat_x86_v3_plus()));
  cf.len + tidx.tier_of_func.len
}
probe_interval_bsearch_o_log_k(plan: IntervalLoweringPlan, target: int) -> int {
  h0 = if eval_interval_lowering_plan(plan, target) then 1 else 0;
  h1 = if eval_interval_lowering_plan(plan, target + 1) then 1 else 0;
  h2 = if eval_interval_lowering_plan(plan, target + 4) then 1 else 0;
  1 + h0 + h1 + h2
}
bench_mk_qop(_x: int) -> QuantKernelOp = #int8WideDot(#signedSigned, true);
probe_o1_codegen_fast_paths(qop: QuantKernelOp, seed: int) -> int {
  d = lookup_dlpack_descriptor_o1(seed);
  q = lookup_quant_carrier_o1(seed);
  t = match active_x86_isa_tier(cpu_feat_x86_v4_plus()) { #v4Plus -> 4, _ -> 0 };
  sup = if isa_tier_supported(#v3Plus, cpu_feat_x86_v4_plus()) then 1 else 0;
  ok = if quant_isa_gate_ok(qop, cpu_feat_x86_v4_plus()) then 1 else 0;
  1 + ((d + q) mod 17) + t + sup + ok
}
main() -> int = 1;
"#;

struct BenchRun {
    interner: Interner,
    jit: JitModule,
    rt: RtContext,
    bag: Vec<OwnedWord>,
    _ws: StagedWs,
}

impl BenchRun {
    fn new(tag: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWs::new(tag)?;
        let entry = ws.0.join("cg_scale_glue.zed");
        fs::write(&entry, SCALE_GLUE)?;
        let pcfg = PackageConfig {
            syntax_mode: DotAssign,
            ..Default::default()
        };
        let ld = load_workspace_from_file(&entry, &pcfg)?;
        if ld.has_errors() {
            let m = render_diagnostics(ld.diagnostics.as_slice(), &ld.sources, DiagFormat::Plain);
            return Err(format!("{tag}: {m}").into());
        }
        let linked = link_workspace_to_source(&ld);
        let mut int = Interner::new();
        let atoms = AtomTable::from_interner(&mut int);
        let (p, r, t) =
            check_module_source_with_config(FileId(0), &linked, &mut int, CheckConfig::DOT_ASSIGN);
        assert!(p.errors.is_empty() && r.errors.is_empty());
        if t.diags.error_count() > 0 || t.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(tag, &linked);
            return Err(render_diagnostics(t.diags.as_slice(), &sm, DiagFormat::Plain).into());
        }
        let roots: Vec<_> = r
            .defs
            .iter_enumerated()
            .filter_map(|(i, d)| {
                (d.is_top && entries.contains(&int.resolve_or_empty(d.name))).then_some(i)
            })
            .collect();
        assert_eq!(roots.len(), entries.len(), "{tag}: missing entry roots");
        let elab = elaborate_unit_checked_with_roots(
            &p.arena,
            &p.top_decls,
            &r,
            &t,
            &[],
            &ElabReachRoots::Explicit(roots),
            &int,
        )?;
        let res = zed_stage::build_residual_zir(&elab.module, &Default::default(), &int)?;
        let jcfg = JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
        Ok(Self {
            interner: int,
            jit,
            rt: RtContext::default(),
            bag: Vec::new(),
            _ws: ws,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }

    fn alloc_ints(&mut self, xs: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
        let v = Value::Tuple(xs.iter().map(|&x| Value::Int(Int::from(x))).collect());
        Ok(kernel_to_word(&mut self.rt, &v)?)
    }

    fn call1(&mut self, name: &str, a: &OwnedWord) -> Result<OwnedWord, Box<dyn Error>> {
        let s = self.sym(name)?;
        Ok(self.jit.call_by_name_owned(s, &mut self.rt, &[a])?)
    }

    fn measure(
        &mut self,
        lbl: &str,
        f: &str,
        n: usize,
        args: [&[&OwnedWord]; 2],
    ) -> Result<ScalingReport, Box<dyn Error>> {
        let sym = self.sym(f)?;
        let reps = if cfg!(debug_assertions) { 3 } else { 5 };
        let pick = |k| if k == n { args[0] } else { args[1] };
        let rep = check_scaling(lbl, n, reps, pick, |a| {
            let v = self
                .jit
                .call_by_name_owned(sym, &mut self.rt, a)
                .ok()
                .and_then(|out| {
                    let iv = out.as_ref(&self.rt.heap).ok().and_then(|r| r.as_int());
                    let _ = self.rt.heap.release(out);
                    iv
                })
                .unwrap_or(-1);
            assert!(v > 0, "{f} returned {v}");
            black_box(v)
        })?;
        eprintln!(
            "[cg_scale] {}: work={:.2}x bytes={:?} ({}->{})",
            rep.name, rep.work_ratio, rep.bytes_ratio, rep.bytes_small, rep.bytes_large
        );
        assert!(rep.work_ratio < HARD_CAP, "{lbl} >= {HARD_CAP}x");
        Ok(rep)
    }

    fn lin(
        &mut self,
        lbl: &str,
        f: &str,
        n: usize,
        a: [&[&OwnedWord]; 2],
        alloc: bool,
        cap: f64,
    ) -> BenchRes {
        let rep = self.measure(lbl, f, n, a)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        let be = if alloc {
            BytesExpectation::MustAllocate
        } else {
            BytesExpectation::ExpectZero
        };
        rep.assert_bytes(be)?;
        assert!(
            rep.work_ratio <= cap,
            "{lbl}: {:.2}x > {cap}x",
            rep.work_ratio
        );
        if let Some(b) = rep.bytes_ratio {
            assert!(b <= HARD_CAP, "{lbl}: bytes {b:.2}x > {HARD_CAP}x");
        }
        Ok(())
    }

    fn finish(mut self, extra: Vec<OwnedWord>) -> BenchRes {
        for w in self.bag.drain(..).chain(extra) {
            self.rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(self.rt.heap.live_objects(), 0, "Perceus RC leak");
        Ok(())
    }
}

fn multi_fn_zir_bin(n: usize) -> Result<Vec<u8>, Box<dyn Error>> {
    let (sp, fi) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    let (mut int, mut mb) = (Interner::new(), ModuleBuilder::new());
    let mut fns = Vec::with_capacity(n);
    for i in 0..n {
        let (f, b, ps) = mb.begin_function(
            int.intern(&format!("f{i}")),
            &[ParamSpec::new(fi.clone())],
            i == 0,
            sp,
        )?;
        fns.push((f, b, ps[0]));
    }
    for i in 0..n {
        let (_, b, p) = fns[i];
        let res = if i + 1 < n {
            mb.emit_apply(
                b,
                ApplyTarget::Direct(fns[i + 1].0),
                &[p],
                std::slice::from_ref(&fi),
                sp,
            )?
            .1[0]
        } else {
            mb.emit_prim(b, PrimOp::Add, &[p, p], fi.clone(), sp)?.1
        };
        mb.set_region_results(b, &[res])?;
    }
    mb.set_entry(fns[0].0);
    Ok(encode_binary(&mb.finish(), &int)?)
}

#[test]
fn linear_par_fold_linalg_ffi_and_closure_flags_1x_to_8x() -> BenchRes {
    let mut br = BenchRun::new(
        "linear",
        &[
            "bench_mk_ints",
            "bench_mk_f64s",
            "bench_mk_ffi",
            "bench_decode_mod",
            "probe_par_fold",
            "probe_linalg_dot",
            "probe_encode_ffi",
            "probe_closure_and_tier_idx",
        ],
    )?;
    let (n_s, n_l) = (OwnedWord::int(2_048), OwnedWord::int(16_384));
    let (xs_s, xs_l) = (
        br.call1("bench_mk_ints", &n_s)?,
        br.call1("bench_mk_ints", &n_l)?,
    );
    let (fa_s, fa_l) = (
        br.call1("bench_mk_f64s", &n_s)?,
        br.call1("bench_mk_f64s", &n_l)?,
    );
    let (fn_s, fn_l) = (OwnedWord::int(24), OwnedWord::int(192));
    let (imp_s, imp_l) = (
        br.call1("bench_mk_ffi", &fn_s)?,
        br.call1("bench_mk_ffi", &fn_l)?,
    );
    let bs_s: Vec<i64> = multi_fn_zir_bin(32)?.into_iter().map(i64::from).collect();
    let bs_l: Vec<i64> = multi_fn_zir_bin(256)?.into_iter().map(i64::from).collect();
    let (ws_s, ws_l) = (br.alloc_ints(&bs_s)?, br.alloc_ints(&bs_l)?);
    let (m_s, m_l) = (
        br.call1("bench_decode_mod", &ws_s)?,
        br.call1("bench_decode_mod", &ws_l)?,
    );
    br.bag.extend([n_s, n_l, fn_s, fn_l, ws_s, ws_l]);

    br.lin(
        "rt_par_fold_1x_8x",
        "probe_par_fold",
        2_048,
        [&[&xs_s][..], &[&xs_l][..]],
        true,
        PREFERRED,
    )?;
    br.lin(
        "rt_linalg_dot_1x_8x",
        "probe_linalg_dot",
        2_048,
        [&[&fa_s, &fa_s][..], &[&fa_l, &fa_l][..]],
        true,
        PREFERRED,
    )?;
    br.lin(
        "encode_ffi_desc_1x_8x",
        "probe_encode_ffi",
        24,
        [&[&imp_s][..], &[&imp_l][..]],
        true,
        PREFERRED,
    )?;
    br.lin(
        "closure_tier_idx_1x_8x",
        "probe_closure_and_tier_idx",
        32,
        [&[&m_s][..], &[&m_l][..]],
        true,
        HARD_CAP,
    )?;

    br.finish(vec![xs_s, xs_l, fa_s, fa_l, imp_s, imp_l, m_s, m_l])
}

#[test]
fn sublinear_interval_set_bsearch_and_o1_codegen_fast_paths() -> BenchRes {
    let mut br = BenchRun::new(
        "sublinear_and_o1",
        &[
            "bench_mk_bsearch_spec",
            "bench_mk_qop",
            "probe_interval_bsearch_o_log_k",
            "probe_o1_codegen_fast_paths",
        ],
    )?;
    let (k_s, k_l) = (OwnedWord::int(64), OwnedWord::int(512));
    let (sp_s, sp_l) = (
        br.call1("bench_mk_bsearch_spec", &k_s)?,
        br.call1("bench_mk_bsearch_spec", &k_l)?,
    );
    let qop = br.call1("bench_mk_qop", &k_s)?;
    let (t_s, t_l) = (OwnedWord::int(37_001), OwnedWord::int(317_001));
    let (seed_s, seed_l) = (OwnedWord::int(17), OwnedWord::int(17_000));

    let r_bs = br.measure(
        "interval_set_bsearch_o_log_k_64_512",
        "probe_interval_bsearch_o_log_k",
        64,
        [&[&sp_s, &t_s][..], &[&sp_l, &t_l][..]],
    )?;
    r_bs.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    r_bs.assert_bytes(BytesExpectation::ExpectZero)?;

    let r_o1 = br.measure(
        "o1_dlpack_quant_isa_gate",
        "probe_o1_codegen_fast_paths",
        64,
        [&[&qop, &seed_s][..], &[&qop, &seed_l][..]],
    )?;
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    br.finish(vec![k_s, k_l, sp_s, sp_l, qop, t_s, t_l, seed_s, seed_l])
}

#[test]
fn benchkit_fail_closed_negative_controls() -> BenchRes {
    let e_quad = check_scaling(
        "r8_delta_cg_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(e_quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "r8_delta_cg_neg_alloc",
        32,
        3,
        |n| n,
        |n| black_box((0..n).map(|i| i as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling_fresh(
        "r8_delta_cg_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| black_box(v.iter().fold(0_i64, |acc, &x| acc.wrapping_add(x))),
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
