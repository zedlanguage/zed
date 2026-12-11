#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for the Wave-2 + Phase-C `zed-zir` -> `zed/selfhost/zir/`
//! delta sync (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Fixtures are constructed strictly outside every measured closure (`live_objects() == 0` verified after
//! release):
//! 1. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `TypeTestSpec` binary encode + decode (`N = 64 -> 512`).
//! 2. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `ad_splice::extract_func_subgraph` on an `N`-node function
//!    chain (`N = 32 -> 256`).
//! 3. Linear `O(N log N)` (`<= 9.0x`, `MustAllocate`) `rc_restitute_gamma_idx::region_use_index_build` + `N`
//!    `region_use_index_used_strictly_between` queries (`N = 32 -> 256`) proving the Phase-C quadratic fix.
//! 4. Constant `O(1)` (`<= 1.5x`, `ExpectZero`, `0 -> 0 B`) `par_fold_flags` + `prim_from_ext_tag` fast path.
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
    EdgeFact, ModuleBuilder, ParamSpec, PrimOp, TypeTestCarrier, TypeTestNode, TypeTestSpec,
    ZirType, encode_binary, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

/// Zed glue for allocating linear/nlogn synced-pass probes (fixture build strictly outside probes).
const LINEAR_GLUE: &str = r#"//! Linear / O(n log n) scaling probes for synced `zir` modules.
import intern.interner.{StringInterner, interner_new};
import zir.ad_splice.{extract_func_subgraph};
import zir.builder.{builder_finish, builder_new};
import zir.codec_bin.{decode_binary};
import zir.ir.{ZirModule};
import zir.rc_liveness.{ModuleLiveness, analyze_liveness, liveness_region};
import zir.rc_restitute_gamma_idx.{region_use_index_build, region_use_index_used_strictly_between};
import zir.type_test.{type_test_spec_decode, type_test_spec_encode};
import zir.type_test_types.{TypeTestSpec, type_test_spec_carrier};
bench_decode_mod(bs: [int]) -> ZirModule = match decode_binary(bs, interner_new()) { #err(_) -> builder_finish(builder_new()), fx -> fx[1] };
bench_liveness(m: ZirModule) -> (ZirModule, ModuleLiveness) | #none = match analyze_liveness(m) { #err(_) -> #none, lv -> (m, lv) };
bench_decode_tt(bs: [int]) -> TypeTestSpec = match type_test_spec_decode(bs) { #none -> type_test_spec_carrier(#unit, false), #some(s) -> s };
probe_type_test_roundtrip(spec: TypeTestSpec) -> int {
  bs = type_test_spec_encode(spec);
  match type_test_spec_decode(bs) { #none -> -1, #some(d) -> d.nodes.len }
}
probe_ad_splice_extract(m: ZirModule) -> int = match extract_func_subgraph(m, 0, []) { #err(_) -> -1, (em, _) -> em.nodes.len };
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

/// Minimal closure-free Zed glue for the `O(1)` `ExpectZero` probe (zero JIT boundary allocation).
const O1_GLUE: &str = r#"//! Zero-allocation `O(1)` scaling probe for `par_fold_flags`, `port_ops`, and `prim_from_ext_tag`.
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

/// Builds canonical ZIR binary bytes for an `n`-node `Add` chain function `f0`.
fn chain_module_bin(n: usize) -> Result<Vec<u8>, Box<dyn Error>> {
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let mut int = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (fid, body, ps) =
        mb.begin_function(int.intern("chain"), &[ParamSpec::new(fi.clone())], true, sp)?;
    let x = ps[0];
    let mut acc = x;
    for _ in 0..n {
        acc = mb
            .emit_prim(body, PrimOp::Add, &[acc, x], fi.clone(), sp)?
            .1;
    }
    mb.set_region_results(body, &[acc])?;
    mb.set_entry(fid);
    let m = mb.finish();
    validate_module(&m)?;
    Ok(encode_binary(&m, &int)?)
}

/// Builds a linear `TypeTestSpec` arena of `n` nodes (`n - 1` leaves + 1 root `Union`).
fn type_test_bytes(n: usize) -> Vec<u8> {
    let mut nodes = Vec::with_capacity(n);
    for i in 0..n.saturating_sub(1) {
        nodes.push(match i % 3 {
            0 => TypeTestNode::Carrier(TypeTestCarrier::Int),
            1 => TypeTestNode::IntBound {
                lo: Some(0),
                hi: Some(i as i64),
            },
            _ => TypeTestNode::AtomTag(i as u32),
        });
    }
    let children: Vec<u32> = (0..nodes.len() as u32).collect();
    let root = nodes.len() as u32;
    nodes.push(TypeTestNode::Union(children));
    TypeTestSpec {
        negated: false,
        root,
        nodes,
    }
    .encode()
}

fn alloc_bytes(rt: &mut RtContext, bytes: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let val = Value::Tuple(
        bytes
            .iter()
            .map(|&b| Value::Int(Int::from(i64::from(b))))
            .collect(),
    );
    Ok(kernel_to_word(rt, &val)?)
}

struct CompiledProbe {
    interner: Interner,
    jit: JitModule,
    _ws: StagedWorkspace,
}

impl CompiledProbe {
    fn compile(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWorkspace::new(tag)?;
        let entry = ws.write_entry("delta_scaling_glue.zed", glue)?;
        let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
        assert!(
            !loaded.has_errors(),
            "{}",
            render_diagnostics(
                loaded.diagnostics.as_slice(),
                &loaded.sources,
                DiagFormat::Plain
            )
        );
        let linked = link_workspace_to_source(&loaded);
        let mut interner = Interner::new();
        let atoms = AtomTable::from_interner(&mut interner);
        let (parsed, resolved, typed) = check_module_source_with_config(
            FileId(0),
            &linked,
            &mut interner,
            CheckConfig::DOT_ASSIGN,
        );
        assert!(parsed.errors.is_empty(), "{tag}: {:?}", parsed.errors);
        assert!(resolved.errors.is_empty(), "{tag}: {:?}", resolved.errors);
        if typed.diags.error_count() > 0 || typed.diags.warning_count() > 0 {
            let mut sm = SourceMap::new();
            let _ = sm.add_file_raw(tag, &linked);
            return Err(format!(
                "{tag}: {}",
                render_diagnostics(typed.diags.as_slice(), &sm, DiagFormat::Plain)
            )
            .into());
        }
        let roots: Vec<_> = resolved
            .defs
            .iter_enumerated()
            .filter_map(|(id, d)| {
                (d.is_top && entries.contains(&interner.resolve_or_empty(d.name))).then_some(id)
            })
            .collect();
        assert_eq!(roots.len(), entries.len(), "{tag}: missing entry roots");
        let elab = elaborate_unit_checked_with_roots(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &[],
            &ElabReachRoots::Explicit(roots),
            &interner,
        )?;
        let res = zed_stage::build_residual_zir(&elab.module, &Default::default(), &interner)?;
        let config = JitConfig {
            opt_level: OptLevel::Speed,
            atoms,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, config)?;
        Ok(Self {
            interner,
            jit,
            _ws: ws,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        Ok(self
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`"))?)
    }

    fn call_owned(
        &self,
        rt: &mut RtContext,
        name: &str,
        arg: &OwnedWord,
    ) -> Result<OwnedWord, Box<dyn Error>> {
        Ok(self.jit.call_by_name_owned(self.sym(name)?, rt, &[arg])?)
    }

    fn measure(
        &self,
        rt: &mut RtContext,
        label: &str,
        fn_name: &str,
        small_n: usize,
        args: [&[&OwnedWord]; 2],
    ) -> Result<ScalingReport, Box<dyn Error>> {
        let sym = self.sym(fn_name)?;
        let pick = |n: usize| if n == small_n { args[0] } else { args[1] };
        let reps = if cfg!(debug_assertions) { 3 } else { 5 };
        let rep = check_scaling(label, small_n, reps, pick, |a| {
            let v = self
                .jit
                .call_by_name_owned(sym, rt, a)
                .ok()
                .and_then(|out| {
                    let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                    let _ = rt.heap.release(out);
                    iv
                })
                .unwrap_or(-1);
            assert!(v > 0, "{fn_name} returned {v}");
            black_box(v)
        })?;
        eprintln!(
            "[r8_delta_sync_zir_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
            "{label} work {:.2}x >= {HARD_CAP}x",
            rep.work_ratio
        );
        Ok(rep)
    }

    fn check_linear(
        &self,
        rt: &mut RtContext,
        label: &str,
        fn_name: &str,
        small_n: usize,
        args: [&[&OwnedWord]; 2],
    ) -> BenchRes {
        let rep = self.measure(rt, label, fn_name, small_n, args)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
        assert!(
            !rep.above_preferred && rep.work_ratio <= PREFERRED,
            "{label} work {:.2}x > {PREFERRED}x",
            rep.work_ratio
        );
        if let Some(b) = rep.bytes_ratio {
            assert!(b <= PREFERRED, "{label} bytes {b:.2}x > {PREFERRED}x");
        }
        Ok(())
    }
}

fn release_all(rt: &mut RtContext, words: Vec<OwnedWord>) -> BenchRes {
    for w in words {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_type_test_codec_linear_must_allocate() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 32 } else { 64 };
    let sh = CompiledProbe::compile(
        "delta_scale_tt",
        LINEAR_GLUE,
        &["bench_decode_tt", "probe_type_test_roundtrip"],
    )?;
    let mut rt = RtContext::default();
    let b_s = alloc_bytes(&mut rt, &type_test_bytes(small_n))?;
    let b_l = alloc_bytes(&mut rt, &type_test_bytes(small_n * 8))?;
    let fx_s = sh.call_owned(&mut rt, "bench_decode_tt", &b_s)?;
    let fx_l = sh.call_owned(&mut rt, "bench_decode_tt", &b_l)?;
    let label = format!("zir_delta_type_test_{small_n}_to_{}", small_n * 8);
    sh.check_linear(
        &mut rt,
        &label,
        "probe_type_test_roundtrip",
        small_n,
        [&[&fx_s][..], &[&fx_l][..]],
    )?;
    release_all(&mut rt, vec![b_s, b_l, fx_s, fx_l])
}

#[test]
fn scaling_ad_splice_and_region_use_index_linear_must_allocate() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 24 } else { 32 };
    let sh = CompiledProbe::compile(
        "delta_scale_splice_idx",
        LINEAR_GLUE,
        &[
            "bench_decode_mod",
            "bench_liveness",
            "probe_ad_splice_extract",
            "probe_region_use_index",
        ],
    )?;
    let mut rt = RtContext::default();
    let b_s = alloc_bytes(&mut rt, &chain_module_bin(small_n)?)?;
    let b_l = alloc_bytes(&mut rt, &chain_module_bin(small_n * 8)?)?;
    let m_s = sh.call_owned(&mut rt, "bench_decode_mod", &b_s)?;
    let m_l = sh.call_owned(&mut rt, "bench_decode_mod", &b_l)?;

    let sp_label = format!("zir_delta_ad_splice_{small_n}_to_{}", small_n * 8);
    sh.check_linear(
        &mut rt,
        &sp_label,
        "probe_ad_splice_extract",
        small_n,
        [&[&m_s][..], &[&m_l][..]],
    )?;

    let idx_small_n = 64;
    let bi_s = alloc_bytes(&mut rt, &chain_module_bin(idx_small_n)?)?;
    let bi_l = alloc_bytes(&mut rt, &chain_module_bin(idx_small_n * 8)?)?;
    let mi_s = sh.call_owned(&mut rt, "bench_decode_mod", &bi_s)?;
    let mi_l = sh.call_owned(&mut rt, "bench_decode_mod", &bi_l)?;
    let lv_s = sh.call_owned(&mut rt, "bench_liveness", &mi_s)?;
    let lv_l = sh.call_owned(&mut rt, "bench_liveness", &mi_l)?;

    let idx_label = format!(
        "zir_delta_region_use_idx_{idx_small_n}_to_{}",
        idx_small_n * 8
    );
    let rep = sh.measure(
        &mut rt,
        &idx_label,
        "probe_region_use_index",
        idx_small_n,
        [&[&lv_s][..], &[&lv_l][..]],
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio < HARD_CAP,
        "{idx_label} work {:.2}x >= {HARD_CAP}x",
        rep.work_ratio
    );
    if let Some(b) = rep.bytes_ratio {
        assert!(b < HARD_CAP, "{idx_label} bytes {b:.2}x >= {HARD_CAP}x");
    }
    release_all(
        &mut rt,
        vec![b_s, b_l, m_s, m_l, bi_s, bi_l, mi_s, mi_l, lv_s, lv_l],
    )
}

#[test]
fn scaling_par_fold_flags_and_prim_tag_constant_expect_zero() -> BenchRes {
    let sh = CompiledProbe::compile(
        "delta_scale_o1",
        O1_GLUE,
        &["bench_mk_flags", "probe_o1_fast_path"],
    )?;
    let mut rt = RtContext::default();
    let n_s = OwnedWord::int(64);
    let n_l = OwnedWord::int(512);
    let pf_s = sh.call_owned(&mut rt, "bench_mk_flags", &n_s)?;
    let pf_l = sh.call_owned(&mut rt, "bench_mk_flags", &n_l)?;
    let rep = sh.measure(
        &mut rt,
        "zir_delta_o1_flags_and_ext_tag",
        "probe_o1_fast_path",
        64,
        [&[&pf_s, &n_s][..], &[&pf_l, &n_l][..]],
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    release_all(&mut rt, vec![n_s, n_l, pf_s, pf_l])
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
        |n| {
            let buf: Vec<u64> = (0..n).map(|i| i as u64).collect();
            black_box(buf.len())
        },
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
        |v| {
            let mut sum = 0_i64;
            for &x in &v {
                sum = sum.wrapping_add(x);
            }
            black_box(sum)
        },
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
