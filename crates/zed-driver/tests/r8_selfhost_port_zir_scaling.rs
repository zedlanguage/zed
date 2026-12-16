#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for the `zed/selfhost/zir/` port
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! The Zed harness is compiled once per test. Fixture modules are built in Rust, encoded as ZIR
//! text, and decoded by the Zed port strictly outside the measured closures, so
//! `live_objects() == 0` holds after every release:
//! 1. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) alpha hashing and text decoding (`N = 32 -> 256`),
//!    binary encoding and full validation (`N = 64 -> 512`) of an `N`-node `Add` chain; text
//!    encoding at `N = 64 -> 512` is held to the `10.5x` hard cap only (see its test).
//! 2. Linear `O(D)` (`<= 9.0x`, `MustAllocate`) validation of a `D`-deep nested `Gamma` chain
//!    (`D = 32 -> 256`), which exercises the region dominator tree.
//! 3. `O(1)` (`<= 1.5x`, `ExpectZero`) region dominance queries on the dominator tree of the
//!    nested chain (`D = 32 -> 256`).
//! 4. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and
//!    `SublinearLimitExceeded` all fail loudly.

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zir/helpers.rs"]
mod helpers;

use std::error::Error;

use helpers::{StagedWorkspace, dot_pkg_config};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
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
    EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType, encode_binary, encode_text,
    validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

/// Hard cap on the `1x -> 8x` work and byte ratios.
const HARD_CAP: f64 = 10.5;
/// Preferred bound on the `1x -> 8x` work and byte ratios.
const PREFERRED: f64 = 9.0;

/// Zed glue: binary fixture decoding (unmeasured) and one probe per measured pass.
const GLUE: &str = r#"//! Scaling probes for the `zir` port.
import ds.dom.{Dominators};
import ds.id.{NodeId, node_id};
import intern.interner.{StringInterner, interner_new};
import zir.builder.{builder_finish, builder_new};
import zir.codec_bin.{decode_binary, encode_binary};
import zir.codec_text.{decode_text, encode_text};
import zir.hash.{alpha_hash_module};
import zir.ir.{ZirModule};
import zir.validate.{validate_module};
import zir.validate_scope.{build_region_dominators};

/// Decodes binary fixture bytes outside the measured closure, or returns an empty module on error.
bench_decode(bs: [int]) -> (StringInterner, ZirModule) = match decode_binary(bs, interner_new()) {
  #err(_) -> (interner_new(), builder_finish(builder_new())),
  fx -> fx,
};

/// Builds the region dominator tree of an already-decoded fixture, or returns [#none] on error.
bench_doms(fx: (StringInterner, ZirModule)) -> Dominators | #none = match build_region_dominators(fx[1]) {
  #err(_) -> #none,
  #ok(p) -> p[0],
};

/// Wraps [i] as a dominator-tree [NodeId] outside the measured probe.
bench_node(i: int) -> NodeId = node_id(i);

/// Returns `1 + ` the first alpha-hash byte, or `-1` on error.
probe_hash(fx: (StringInterner, ZirModule)) -> int = match alpha_hash_module(fx[1], fx[0]) {
  #err(_) -> -1,
  d -> 1 + (d.bytes[0] else #outOfBounds -> 0),
};

/// Returns the canonical text length, or `-1` on error.
probe_encode_text(fx: (StringInterner, ZirModule)) -> int = match encode_text(fx[1], fx[0]) {
  #err(_) -> -1,
  s -> s.byte_len,
};

/// Returns the binary encoding length, or `-1` on error.
probe_encode_binary(fx: (StringInterner, ZirModule)) -> int = match encode_binary(fx[1], fx[0]) {
  #err(_) -> -1,
  bs -> bs.len,
};

/// Returns the decoded node count, or `-1` on error.
probe_decode_text(text: Utf8String) -> int = match decode_text(text, interner_new()) {
  #err(_) -> -1,
  fx -> fx[1].nodes.len,
};

/// Returns the node count when the module validates, or `-1` on error.
probe_validate(fx: (StringInterner, ZirModule)) -> int = match validate_module(fx[1]) {
  #err(_) -> -1,
  #ok -> fx[1].nodes.len,
};

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

/// Zed glue for the dominance probe, compiled as its own module. It imports only `ds.dom` and
/// `ds.id`, so it has no indirect calls, and the JIT boundary does not walk the argument graph
/// looking for closures (`contains_closure`), a walk that is `O(argument size)` per call.
const DOM_GLUE: &str = r#"//! Region dominance probe for the `zir` scaling suite.
import ds.dom.{Dominators, dom_dominates};
import ds.id.{NodeId};

/// Returns `1` when region [a] dominates region [b], `2` when it does not, or `-1` without a tree.
probe_dom(doms: Dominators | #none, a: NodeId, b: NodeId) -> int = match doms {
  #none -> -1,
  d -> if dom_dominates(d, a, b) then 1 else 2,
};

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

/// Builds canonical ZIR module + interner for `chain(x) = x + x + ... + x` with `n` `Add` nodes.
fn build_chain(n: usize) -> Result<(zed_zir::ZirModule, Interner), Box<dyn Error>> {
    let (sp, fact) = (Span::synthetic(), || EdgeFact::typed(ZirType::Int));
    let mut int = Interner::new();
    let mut mb = ModuleBuilder::new();
    let ps = [ParamSpec::new(fact())];
    let (_, body, p) = mb.begin_function(int.intern("chain"), &ps, true, sp)?;
    let x = *p.first().ok_or("no parameter")?;
    let mut acc = x;
    for _ in 0..n {
        acc = mb.emit_prim(body, PrimOp::Add, &[acc, x], fact(), sp)?.1;
    }
    mb.set_region_results(body, &[acc])?;
    Ok((mb.finish(), int))
}

/// Builds ZIR text for `chain(x) = x + x + ... + x` with `n` `Add` nodes.
fn chain_text(n: usize) -> Result<String, Box<dyn Error>> {
    let (m, int) = build_chain(n)?;
    Ok(encode_text(&m, &int)?)
}

/// Builds canonical ZIR binary bytes for `chain(x)` with `n` `Add` nodes.
fn chain_bin(n: usize) -> Result<Vec<u8>, Box<dyn Error>> {
    let (m, int) = build_chain(n)?;
    Ok(encode_binary(&m, &int)?)
}

/// Builds canonical ZIR binary bytes for a `depth`-deep chain of two-way `Gamma` nodes; each level
/// nests in the second branch of the previous one, so the deepest region is region `2 * depth`.
fn nested_bin(depth: usize) -> Result<Vec<u8>, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut int = Interner::new();
    let mut mb = ModuleBuilder::new();
    let specs = [
        ParamSpec::typed(None, ZirType::Int),
        ParamSpec::typed(None, ZirType::Bool),
    ];
    let (_, body, p) = mb.begin_function(int.intern("nested"), &specs, true, sp)?;
    let (mut reg, mut x, mut c) = (body, p[0], p[1]);
    let mut chain = Vec::with_capacity(depth);
    for _ in 0..depth {
        let (b0, p0) = mb.create_region(RegionKind::GammaBranch, &specs)?;
        let (b1, p1) = mb.create_region(RegionKind::GammaBranch, &specs)?;
        mb.set_region_results(b0, &[p0[0]])?;
        let fact = [EdgeFact::typed(ZirType::Int)];
        let (_, out) = mb.emit_gamma(reg, c, &[x, c], &[b0, b1], &fact, sp)?;
        chain.push((reg, out[0]));
        (reg, x, c) = (b1, p1[0], p1[1]);
    }
    mb.set_region_results(reg, &[x])?;
    for (rid, v) in chain {
        mb.set_region_results(rid, &[v])?;
    }
    let m = mb.finish();
    validate_module(&m)?;
    Ok(encode_binary(&m, &int)?)
}

/// Allocates a Zed `[int]` byte array word outside measured closures.
fn alloc_bytes(rt: &mut RtContext, bytes: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    let val = Value::Tuple(
        bytes
            .iter()
            .map(|&b| Value::Int(Int::from(i64::from(b))))
            .collect(),
    );
    Ok(kernel_to_word(rt, &val)?)
}

struct CompiledSelfhost {
    interner: Interner,
    jit: JitModule,
    _ws: StagedWorkspace,
}

impl CompiledSelfhost {
    /// Stages `GLUE` and elaborates/JIT-compiles only the listed `entries`.
    fn compile_for(tag: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        Self::compile_glue(tag, GLUE, entries)
    }

    /// Stages `glue` as the entry of a fresh workspace tagged `tag` and JIT-compiles `entries`.
    fn compile_glue(tag: &str, glue: &str, entries: &[&str]) -> Result<Self, Box<dyn Error>> {
        let ws = StagedWorkspace::new(tag)?;
        let entry = ws.write_entry("scaling_glue.zed", glue)?;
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

    /// Measures `fn_name` on the small and large argument lists and returns the report.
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
        log_rep(&rep);
        let work = rep.work_ratio;
        assert!(work < HARD_CAP, "{label} work {work:.2}x >= {HARD_CAP}x");
        Ok(rep)
    }

    /// Asserts linear work and allocation under the preferred `9.0x` bound.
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
        let work = rep.work_ratio;
        assert!(
            !rep.above_preferred && work <= PREFERRED,
            "{label} work {work:.2}x > {PREFERRED}x"
        );
        if let Some(b) = rep.bytes_ratio {
            assert!(b <= PREFERRED, "{label} bytes {b:.2}x > {PREFERRED}x");
        }
        Ok(())
    }
}

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[r8_selfhost_port_zir_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

/// Releases every fixture word and asserts the heap is empty.
fn release_all(rt: &mut RtContext, words: Vec<OwnedWord>) -> BenchRes {
    for w in words {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_zir_alpha_hash_linear_must_allocate() -> BenchRes {
    // Full `32 -> 256` under `--profile bench-test`; `16 -> 128` in debug so every dev test stays < 60 s.
    let small_n = if cfg!(debug_assertions) { 10 } else { 32 };
    let sh = CompiledSelfhost::compile_for("scaling_hash", &["bench_decode", "probe_hash"])?;
    let mut rt = RtContext::default();
    let b_s = alloc_bytes(&mut rt, &chain_bin(small_n)?)?;
    let b_l = alloc_bytes(&mut rt, &chain_bin(small_n * 8)?)?;
    let fx_s = sh.call_owned(&mut rt, "bench_decode", &b_s)?;
    let fx_l = sh.call_owned(&mut rt, "bench_decode", &b_l)?;
    let fx = [&[&fx_s][..], &[&fx_l][..]];
    let label = format!("zir_alpha_hash_{small_n}_to_{}", small_n * 8);
    sh.check_linear(&mut rt, &label, "probe_hash", small_n, fx)?;
    release_all(&mut rt, vec![b_s, b_l, fx_s, fx_l])
}

#[test]
fn scaling_zir_decode_text_linear_must_allocate() -> BenchRes {
    // Full `32 -> 256` under `--profile bench-test`; `8 -> 64` in debug so every dev test stays < 60 s.
    let small_n = if cfg!(debug_assertions) { 6 } else { 32 };
    let sh = CompiledSelfhost::compile_for("scaling_decode", &["probe_decode_text"])?;
    let mut rt = RtContext::default();
    let t_s = rt.heap.alloc_rope_str_owned(&chain_text(small_n)?)?;
    let t_l = rt.heap.alloc_rope_str_owned(&chain_text(small_n * 8)?)?;
    let t = [&[&t_s][..], &[&t_l][..]];
    let label = format!("zir_decode_text_{small_n}_to_{}", small_n * 8);
    sh.check_linear(&mut rt, &label, "probe_decode_text", small_n, t)?;
    release_all(&mut rt, vec![t_s, t_l])
}

#[test]
fn scaling_zir_codecs_and_validate_linear_must_allocate() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 32 } else { 64 };
    let sh = CompiledSelfhost::compile_for(
        "scaling_codecs",
        &[
            "bench_decode",
            "probe_encode_binary",
            "probe_validate",
            "probe_encode_text",
        ],
    )?;
    let mut rt = RtContext::default();
    let b_s = alloc_bytes(&mut rt, &chain_bin(small_n)?)?;
    let b_l = alloc_bytes(&mut rt, &chain_bin(small_n * 8)?)?;
    let fx_s = sh.call_owned(&mut rt, "bench_decode", &b_s)?;
    let fx_l = sh.call_owned(&mut rt, "bench_decode", &b_l)?;
    let fx = [&[&fx_s][..], &[&fx_l][..]];
    let large_n = small_n * 8;
    let probes = [
        (
            format!("zir_encode_binary_{small_n}_to_{large_n}"),
            "probe_encode_binary",
        ),
        (
            format!("zir_validate_chain_{small_n}_to_{large_n}"),
            "probe_validate",
        ),
    ];
    for (label, probe) in probes {
        sh.check_linear(&mut rt, &label, probe, small_n, fx)?;
    }

    // Each id costs `O(digits)` in the live `num.error.int_dec_str`, about half of all encoding
    // work at `N = 64`, and ids gain a digit from `64` to `512`. With `int_dec_str` stubbed to a
    // constant, per-node encoding time is flat (`0.98x`), so this probe is held to the hard cap.
    let enc_label = format!("zir_encode_text_{small_n}_to_{large_n}");
    let rep = sh.measure(&mut rt, &enc_label, "probe_encode_text", small_n, fx)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if let Some(b) = rep.bytes_ratio {
        assert!(b < HARD_CAP, "{enc_label} bytes {b:.2}x >= {HARD_CAP}x");
    }
    release_all(&mut rt, vec![b_s, b_l, fx_s, fx_l])
}

#[test]
fn scaling_zir_nested_validate_linear_and_dominance_constant_expect_zero() -> BenchRes {
    let small_d = if cfg!(debug_assertions) { 16 } else { 32 };
    let large_d = small_d * 8;
    let sh = CompiledSelfhost::compile_for(
        "scaling_nested",
        &["bench_decode", "bench_doms", "bench_node", "probe_validate"],
    )?;
    let mut rt = RtContext::default();
    let b_s = alloc_bytes(&mut rt, &nested_bin(small_d)?)?;
    let b_l = alloc_bytes(&mut rt, &nested_bin(large_d)?)?;
    let fx_s = sh.call_owned(&mut rt, "bench_decode", &b_s)?;
    let fx_l = sh.call_owned(&mut rt, "bench_decode", &b_l)?;
    let fx = [&[&fx_s][..], &[&fx_l][..]];
    let val_label = format!("zir_validate_nested_{small_d}_to_{large_d}");
    sh.check_linear(&mut rt, &val_label, "probe_validate", small_d, fx)?;

    let d_s = sh.call_owned(&mut rt, "bench_doms", &fx_s)?;
    let d_l = sh.call_owned(&mut rt, "bench_doms", &fx_l)?;
    let q = CompiledSelfhost::compile_glue("scaling_dom", DOM_GLUE, &["probe_dom"])?;
    let root = sh.call_owned(&mut rt, "bench_node", &OwnedWord::int(0))?;
    let deep_s = sh.call_owned(&mut rt, "bench_node", &OwnedWord::int(2 * small_d as i64))?;
    let deep_l = sh.call_owned(&mut rt, "bench_node", &OwnedWord::int(2 * large_d as i64))?;
    let args = [&[&d_s, &root, &deep_s][..], &[&d_l, &root, &deep_l][..]];
    for a in args {
        let out = q.jit.call_by_name_owned(q.sym("probe_dom")?, &mut rt, a)?;
        let v = out.as_ref(&rt.heap)?.as_int();
        rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
        assert_eq!(
            v,
            Some(1),
            "the root region must dominate the deepest region"
        );
    }
    let dom_label = format!("zir_region_dominates_{small_d}_to_{large_d}");
    let rep = q.measure(&mut rt, &dom_label, "probe_dom", small_d, args)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    release_all(
        &mut rt,
        vec![b_s, b_l, fx_s, fx_l, d_s, d_l, root, deep_s, deep_l],
    )
}

#[test]
fn scaling_zir_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_zir_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(std::hint::black_box((i * 31 + j) as u64));
                }
            }
            std::hint::black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "r8_zir_neg_alloc",
        32,
        3,
        |n| n,
        |n| {
            let buf: Vec<u64> = (0..n).map(|i| std::hint::black_box(i as u64)).collect();
            std::hint::black_box(buf.as_ptr());
            std::hint::black_box(buf.len())
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling_fresh(
        "r8_zir_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| {
            let mut sum = 0_i64;
            for &x in &v {
                sum = sum.wrapping_add(std::hint::black_box(x));
            }
            std::hint::black_box(sum)
        },
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
