#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for `zed/selfhost/zir/` delta sync & hardening audit
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! All fixtures are built strictly outside measured closures (`live_objects() == 0` verified):
//! 1. `TypeTestSpec` binary encode + decode (`<= 9.0x`, `MustAllocate`).
//! 2. `ad_splice::extract_func_subgraph` + `rc_restitute_gamma_idx::region_use_index` (`< 10.5x`).
//! 3. Audit fixes (`tree_shake_module` `RC=1`, `analyze_share` `RC=1`, `extract_func_subgraph` `extra_roots`).
//! 4. Constant `O(1)` (`<= 1.5x`, `ExpectZero`, `0 -> 0 B`) `par_fold_flags` + `prim_from_ext_tag`.
//! 5. All 3 negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`).

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zir/helpers.rs"]
mod helpers;

use std::error::Error;
use std::hint::black_box;

use helpers::{StagedWorkspace, dot_pkg_config};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
    check_scaling_fresh,
};
use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, kernel_to_word, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{FileId, SourceMap, Span};
use zed_zir::{
    ApplyTarget, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, TypeTestCarrier, TypeTestNode,
    TypeTestSpec, ZirType, encode_binary, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

const LINEAR_GLUE: &str = r#"//! Linear / O(n log n) scaling probes for synced & hardened `zir` modules.
import intern.interner.{interner_new};
import zir.ad_splice.{extract_func_subgraph};
import zir.builder.{builder_finish, builder_new};
import zir.codec_bin.{decode_binary};
import zir.ir.{ZirModule};
import zir.rc_liveness.{ModuleLiveness, analyze_liveness, liveness_region};
import zir.rc_restitute_gamma_idx.{region_use_index_build, region_use_index_used_strictly_between};
import zir.share.{share_roots_new};
import zir.share_analyze.{analyze_share};
import zir.tree_shake.{tree_shake_module};
import zir.tree_shake.types.{tree_shake_roots_entry_and_exported};
import zir.type_test.{type_test_spec_decode, type_test_spec_encode};
import zir.type_test_types.{TypeTestSpec, type_test_spec_carrier};
bench_decode_mod(bs: [int]) -> ZirModule = match decode_binary(bs, interner_new()) { #err(_) -> builder_finish(builder_new()), fx -> fx[1] };
bench_liveness(m: ZirModule) -> (ZirModule, ModuleLiveness) | #none = match analyze_liveness(m) { #err(_) -> #none, lv -> (m, lv) };
bench_decode_tt(bs: [int]) -> TypeTestSpec = match type_test_spec_decode(bs) { #none -> type_test_spec_carrier(#unit, false), #some(s) -> s };
probe_type_test_roundtrip(spec: TypeTestSpec) -> int = match type_test_spec_decode(type_test_spec_encode(spec)) { #none -> -1, #some(d) -> d.nodes.len };
probe_ad_splice_extract(m: ZirModule) -> int = match extract_func_subgraph(m, 0, []) { #err(_) -> -1, (em, _) -> em.nodes.len };
probe_ad_splice_extra_roots(m: ZirModule, extra: [int]) -> int = match extract_func_subgraph(m, 0, extra) { #err(_) -> -1, (em, _) -> em.funcs.len };
probe_tree_shake(m: ZirModule) -> int = match tree_shake_module(m, tree_shake_roots_entry_and_exported()) { #err(_) -> -1, #ok((sm, _)) -> sm.funcs.len };
probe_share_analyze(m: ZirModule) -> int = match analyze_share(m, share_roots_new()) { #err(_) -> -1, #ok(sp) -> sp.region_parallel.len };
probe_region_use_index(fx: (ZirModule, ModuleLiveness) | #none) -> int = match fx {
  #none -> -1,
  (m, lv) -> match liveness_region(lv, 0) {
    #none -> -1,
    #some(rl) -> {
      idx0 = region_use_index_build(m, rl.node_order);
      n = rl.node_order.len;
      loop i {
        initial cur = idx0;
        initial .hits = 1;
        while i < n;
        (cur', used) = region_use_index_used_strictly_between(cur, 0, lv, 0, 0, i);
        hits' = if used then hits + 1 else hits;
      }.hits
    },
  },
};
main() -> int { 1 }
"#;

const O1_GLUE: &str = r#"//! Zero-allocation `O(1)` probe for `par_fold_flags`, `port_ops`, and `prim_from_ext_tag`.
import zir.par_fold_flags.{ParFoldFlags, par_fold_flags_encode};
import zir.port_ops.{is_store_txn_borrower, is_store_txn_consumer};
import zir.prim_meta_ext.{prim_from_ext_tag};
bench_mk_flags(n: int) -> ParFoldFlags = ParFoldFlags(op: 1 + (n mod 9), policy: n mod 3, carrier: n mod 4, empty_returns_atom: true);
probe_o1_fast_path(pf: ParFoldFlags, n: int) -> int {
  raw = par_fold_flags_encode(pf);
  ok_tag = match prim_from_ext_tag(109 + (n mod 14)) { #none -> 0, _ -> 1 };
  op_code = 62 + (n mod 5);
  ok_txn = if is_store_txn_consumer(op_code) || is_store_txn_borrower(op_code) then 1 else 0;
  raw + ok_tag + ok_txn
}
main() -> int { 1 }
"#;

fn chain_module_bin(n: usize) -> Result<Vec<u8>, Box<dyn Error>> {
    let (sp, fi) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    let (mut int, mut mb) = (Interner::new(), ModuleBuilder::new());
    let (fid, body, ps) =
        mb.begin_function(int.intern("chain"), &[ParamSpec::new(fi.clone())], true, sp)?;
    let mut acc = ps[0];
    for _ in 0..n {
        acc = mb
            .emit_prim(body, PrimOp::Add, &[acc, ps[0]], fi.clone(), sp)?
            .1;
    }
    mb.set_region_results(body, &[acc])?;
    mb.set_entry(fid);
    let m = mb.finish();
    validate_module(&m)?;
    Ok(encode_binary(&m, &int)?)
}

fn multi_fn_module_bin(n: usize) -> Result<Vec<u8>, Box<dyn Error>> {
    let (sp, fi) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    let (mut int, mut mb) = (Interner::new(), ModuleBuilder::new());
    let mut fns = Vec::with_capacity(2 * n);
    for i in 0..(2 * n) {
        let (f, b, ps) = mb.begin_function(
            int.intern(&format!("f{i}")),
            &[ParamSpec::new(fi.clone())],
            i == 0,
            sp,
        )?;
        fns.push((f, b, ps[0]));
    }
    for i in 0..(2 * n) {
        let (_, b, p) = fns[i];
        let res = if i + 1 < n {
            let tgt = ApplyTarget::Direct(fns[i + 1].0);
            mb.emit_apply(b, tgt, &[p], std::slice::from_ref(&fi), sp)?
                .1[0]
        } else {
            mb.emit_prim(b, PrimOp::Add, &[p, p], fi.clone(), sp)?.1
        };
        mb.set_region_results(b, &[res])?;
    }
    mb.set_entry(fns[0].0);
    let m = mb.finish();
    validate_module(&m)?;
    Ok(encode_binary(&m, &int)?)
}

fn type_test_bytes(n: usize) -> Vec<u8> {
    let mut nodes: Vec<_> = (0..n.saturating_sub(1))
        .map(|i| match i % 3 {
            0 => TypeTestNode::Carrier(TypeTestCarrier::Int),
            1 => TypeTestNode::IntBound {
                lo: Some(0),
                hi: Some(i as i64),
            },
            _ => TypeTestNode::AtomTag(i as u32),
        })
        .collect();
    let root = nodes.len() as u32;
    nodes.push(TypeTestNode::Union((0..root).collect()));
    TypeTestSpec {
        negated: false,
        root,
        nodes,
    }
    .encode()
}

struct BenchRun {
    interner: Interner,
    jit: JitModule,
    rt: RtContext,
    bag: Vec<OwnedWord>,
    _ws: StagedWorkspace,
}

impl BenchRun {
    fn new(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWorkspace::new(tag)?;
        let entry = ws.write_entry("delta_scaling_glue.zed", glue)?;
        let ld = load_workspace_from_file(&entry, &dot_pkg_config())?;
        if ld.has_errors() {
            let msg = render_diagnostics(ld.diagnostics.as_slice(), &ld.sources, DiagFormat::Plain);
            return Err(format!("{tag}: {msg}").into());
        }
        let linked = link_workspace_to_source(&ld);
        let mut int = Interner::new();
        let atoms = AtomTable::from_interner(&mut int);
        let cfg = CheckConfig::DOT_ASSIGN;
        let (p, r, t) = check_module_source_with_config(FileId(0), &linked, &mut int, cfg);
        assert!(
            p.errors.is_empty() && r.errors.is_empty(),
            "{tag}: {:?}",
            (&p.errors, &r.errors)
        );
        if t.diags.error_count() > 0 || t.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(tag, &linked);
            let msg = render_diagnostics(t.diags.as_slice(), &sm, DiagFormat::Plain);
            return Err(format!("{tag}: {msg}").into());
        }
        let is_root =
            |d: &zed_resolve::DefInfo| d.is_top && entries.contains(&int.resolve_or_empty(d.name));
        let roots: Vec<_> = r
            .defs
            .iter_enumerated()
            .filter_map(|(i, d)| is_root(d).then_some(i))
            .collect();
        assert_eq!(roots.len(), entries.len(), "{tag}: missing entry roots");
        let roots = ElabReachRoots::Explicit(roots);
        let elab =
            elaborate_unit_checked_with_roots(&p.arena, &p.top_decls, &r, &t, &[], &roots, &int)?;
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

    fn call1(&mut self, name: &str, arg: &OwnedWord) -> Result<OwnedWord, Box<dyn Error>> {
        let s = self.sym(name)?;
        Ok(self.jit.call_by_name_owned(s, &mut self.rt, &[arg])?)
    }

    fn dec_pair(
        &mut self,
        dec: &str,
        s: &[u8],
        l: &[u8],
    ) -> Result<(OwnedWord, OwnedWord), Box<dyn Error>> {
        let to_i64 = |bs: &[u8]| bs.iter().map(|&b| i64::from(b)).collect::<Vec<_>>();
        let (ws, wl) = (self.alloc_ints(&to_i64(s))?, self.alloc_ints(&to_i64(l))?);
        let (ms, ml) = (self.call1(dec, &ws)?, self.call1(dec, &wl)?);
        self.bag.extend([ws, wl]);
        Ok((ms, ml))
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
            "[zir_scaling] {}: {:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
            rep.name,
            rep.metric,
            rep.work_ratio,
            rep.work_small,
            rep.work_large,
            rep.bytes_ratio,
            rep.bytes_small,
            rep.bytes_large,
        );
        assert!(
            rep.work_ratio < HARD_CAP,
            "{lbl} work {:.2}x >= {HARD_CAP}x",
            rep.work_ratio
        );
        Ok(rep)
    }

    fn linear(
        &mut self,
        lbl: &str,
        f: &str,
        n: usize,
        args: [&[&OwnedWord]; 2],
        cap: f64,
    ) -> BenchRes {
        let rep = self.measure(lbl, f, n, args)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
        assert!(
            rep.work_ratio <= cap,
            "{lbl} work {:.2}x > {cap}x",
            rep.work_ratio
        );
        if let Some(b) = rep.bytes_ratio {
            assert!(b <= cap, "{lbl} bytes {b:.2}x > {cap}x");
        }
        Ok(())
    }

    fn linear1(
        &mut self,
        lbl: &str,
        f: &str,
        n: usize,
        p: (&OwnedWord, &OwnedWord),
        cap: f64,
    ) -> BenchRes {
        self.linear(lbl, f, n, [&[p.0], &[p.1]], cap)
    }

    fn finish(mut self, extra: Vec<OwnedWord>) -> BenchRes {
        for w in self.bag.drain(..).chain(extra) {
            self.rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(self.rt.heap.live_objects(), 0, "Perceus RC leak");
        Ok(())
    }
}

#[test]
fn scaling_type_test_codec_linear_must_allocate() -> BenchRes {
    let n = if cfg!(debug_assertions) { 32 } else { 64 };
    let mut r = BenchRun::new(
        "delta_scale_tt",
        LINEAR_GLUE,
        &["bench_decode_tt", "probe_type_test_roundtrip"],
    )?;
    let (s, l) = r.dec_pair(
        "bench_decode_tt",
        &type_test_bytes(n),
        &type_test_bytes(n * 8),
    )?;
    let lbl = format!("zir_delta_type_test_{n}_to_{}", n * 8);
    r.linear1(&lbl, "probe_type_test_roundtrip", n, (&s, &l), PREFERRED)?;
    r.finish(vec![s, l])
}

#[test]
fn scaling_linear_and_audit_passes_must_allocate() -> BenchRes {
    let n = if cfg!(debug_assertions) { 24 } else { 32 };
    let es = [
        "bench_decode_mod",
        "bench_liveness",
        "probe_ad_splice_extract",
        "probe_region_use_index",
        "probe_tree_shake",
        "probe_share_analyze",
        "probe_ad_splice_extra_roots",
    ];
    let mut r = BenchRun::new("delta_scale_passes", LINEAR_GLUE, &es)?;
    let (ms, ml) = r.dec_pair(
        "bench_decode_mod",
        &chain_module_bin(n)?,
        &chain_module_bin(n * 8)?,
    )?;
    let lbl = format!("zir_delta_ad_splice_{n}_to_{}", n * 8);
    r.linear1(&lbl, "probe_ad_splice_extract", n, (&ms, &ml), PREFERRED)?;
    let (mis, mil) = r.dec_pair(
        "bench_decode_mod",
        &chain_module_bin(64)?,
        &chain_module_bin(512)?,
    )?;
    let (lvs, lvl) = (
        r.call1("bench_liveness", &mis)?,
        r.call1("bench_liveness", &mil)?,
    );
    r.linear1(
        "zir_delta_region_use_idx_64_to_512",
        "probe_region_use_index",
        64,
        (&lvs, &lvl),
        HARD_CAP,
    )?;
    let m = 36;
    let (fs, fl) = r.dec_pair(
        "bench_decode_mod",
        &multi_fn_module_bin(m)?,
        &multi_fn_module_bin(m * 8)?,
    )?;
    let ex_s = r.alloc_ints(&(m..(2 * m)).map(|x| x as i64).collect::<Vec<_>>())?;
    let ex_l = r.alloc_ints(&((m * 8)..(m * 16)).map(|x| x as i64).collect::<Vec<_>>())?;
    r.linear1(
        "zir_audit_tree_shake_rc1_36_to_288",
        "probe_tree_shake",
        m,
        (&fs, &fl),
        PREFERRED,
    )?;
    r.linear1(
        "zir_audit_share_walk_rc1_36_to_288",
        "probe_share_analyze",
        m,
        (&fs, &fl),
        PREFERRED,
    )?;
    r.linear(
        "zir_audit_splice_extra_roots_36_to_288",
        "probe_ad_splice_extra_roots",
        m,
        [&[&fs, &ex_s], &[&fl, &ex_l]],
        PREFERRED,
    )?;
    r.finish(vec![ms, ml, mis, mil, lvs, lvl, fs, fl, ex_s, ex_l])
}

#[test]
fn scaling_par_fold_flags_and_prim_tag_constant_expect_zero() -> BenchRes {
    let mut r = BenchRun::new(
        "delta_scale_o1",
        O1_GLUE,
        &["bench_mk_flags", "probe_o1_fast_path"],
    )?;
    let (n_s, n_l) = (OwnedWord::int(64), OwnedWord::int(512));
    let (pf_s, pf_l) = (
        r.call1("bench_mk_flags", &n_s)?,
        r.call1("bench_mk_flags", &n_l)?,
    );
    let rep = r.measure(
        "zir_delta_o1_flags_and_ext_tag",
        "probe_o1_fast_path",
        64,
        [&[&pf_s, &n_s][..], &[&pf_l, &n_l][..]],
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    r.finish(vec![n_s, n_l, pf_s, pf_l])
}

#[test]
fn scaling_delta_sync_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_delta_zir_neg_quad",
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
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let rep_alloc = check_scaling_fresh(
        "r8_delta_zir_neg_alloc",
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
        "r8_delta_zir_neg_sublin",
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
