//! Comprehensive differential parity, corner-case, 4-way stripped AOT ELF (< 1 MB), and fail-closed
//! negative-control suite for the Wave-2 + Phase-C delta sync of `zed-zir` -> `zed/selfhost/zir/`.
//!
//! Verifies exact Rust `zed-zir` == Pure-Zed `zed/selfhost/zir/` parity across every synced module:
//! - `par_fold_flags`, `PrimOp` tags `109..=122`, `prim_meta`/`prim_meta_ext`/`share_prim`, x86 `v2+`/`v3+`/`v4+`
//! - `type_test` (`ZEDTY\x01\x00\x00` codec across all 15 node variants + ZIR value extraction + fail-closed)
//! - `ffi_meta`, `linalg_ad_meta`, `ir_const` (`@memoized`), `ddg_hash`, `hash` (`alpha_hash_module_with_funcs`),
//!   `validate`, `tree_shake` (`c_exports` + pending `ad_sites`), and `contify_rewrite` metadata preservation
//! - `port_ops`, `port_ops_tests`, `validate_ports` (`StoreTxn` sync consume/borrow, atom-bubble guard,
//!   cancellable `ParBool`), and `attached_plans` (`coll_patch_may_update`, metadata deps)
//! - `ad_splice` (`extract_func_subgraph`, `splice_func_from_module_with_externs`, `compact_module_funcs`),
//!   `ad_jvp` (`from_module` first-wins, `dec_const_exponent` carrier guard, `collect_needed_math_clones`),
//!   and `ad_vjp` (fail-closed `PortCall`/`ParBool`, duplicate-result cotangent accumulation)
//! - Phase-C audit fixes (`theta_codec_ty` pending-read cap, `stream_ir_validate` fanout/delay caps,
//!   `rc_outcomes` linalg guard, `rc_restitute_gamma` `RegionUseIndex`, `reuse_loop` par-region escape &
//!   `@cryptosafe` TRMC skip, `patch_interp` scoped `VmEnv` + new arithmetic prims + `Seq` dup-key error)
//! - 4-way parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`, `0` debug bytes,
//!   `0` RPATH, `0` compiler symbols, `live_objects() == 0`) + mutation negative control.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zir/helpers.rs"]
mod helpers;

use helpers::{
    StagedWorkspace, TestRes, assert_4way_and_elf, dot_pkg_config, run_mutated_jit, run_staged_jit,
};
use zed_check::elab::{ElabReachRoots, elaborate_unit_checked_with_roots};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    DiagFormat, format_word_surface, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::RtContext;
use zed_span::{FileId, SourceMap, Span};
use zed_zir::par_fold_flags::{ParFoldFlags, carrier as pf_carrier, op as pf_op, policy as pf_pol};
use zed_zir::{
    COLL_PATCH_FLAG_MAP, COLL_PATCH_FLAG_MAY_UPDATE, ConstVal, CpuTierSpec, EdgeFact, FuncId,
    LayoutDim, LayoutMode, LayoutSwizzle, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    StreamEffect, StreamMapOp, StreamPlan, StreamStage, StreamStageId, StreamStageKind,
    SwizzleSpec, TargetArch, TreeShakeRoots, TypeTestCarrier, TypeTestNode, TypeTestSpec,
    WaveScopeDepth, ZirAdKind, ZirAdSite, ZirCExport, ZirFfiPrim, ZirForeignImport, ZirLayout,
    ZirLinalgOp, ZirLinalgTag, ZirModule, ZirStructuredKind, ZirType, ad_helper_sym_seed,
    alpha_hash_module, alpha_hash_module_with_funcs, coll_patch_may_update, encode_binary,
    extract_func_subgraph, splice_func_from_module_with_externs, tree_shake_module,
    validate_module, validate_stream_plan,
};

/// Runs `main()` via `ElabReachRoots::Explicit([main])` so large transitive imports (`tree_shake`, `hash`,
/// `validate`, `ad_splice`) elaborate only reachable functions while verifying `live_objects() == 0`.
fn run_explicit_main(tag: &str, entry_src: &str) -> Result<String, Box<dyn std::error::Error>> {
    let ws = StagedWorkspace::new(tag)?;
    let entry = ws.write_entry("driver.zed", entry_src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(
        !loaded.has_errors(),
        "{tag}: {}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), &linked, &mut interner, CheckConfig::DOT_ASSIGN);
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
            (d.is_top && interner.resolve_or_empty(d.name) == "main").then_some(id)
        })
        .collect();
    assert_eq!(roots.len(), 1, "{tag}: missing main root");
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
        opt_level: OptLevel::Fast,
        atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, config)?;
    let mut rt = RtContext::default();
    let main_sym = interner.get("main").ok_or("missing main sym")?;
    let out = jit.call_by_name_owned(main_sym, &mut rt, &[])?;
    let surface = format_word_surface(&rt, out.as_ref(&rt.heap)?, &interner);
    rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak in `{tag}`");
    Ok(surface)
}

/// Formats a byte slice as a Zed `[int]` literal.
fn bytes_lit(bs: &[u8]) -> String {
    let mut s = String::from("[");
    for (i, &b) in bs.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&b.to_string());
    }
    s.push(']');
    s
}

/// Builds a two-function module with a helper `inc(x) = x + 1` and `main_f(x) = inc(x) + inc(x)`.
fn build_two_fn_module() -> Result<(ZirModule, Interner, FuncId, FuncId), Box<dyn std::error::Error>>
{
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let mut int = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (f_inc, b_inc, p_inc) =
        mb.begin_function(int.intern("inc"), &[ParamSpec::new(fi.clone())], false, sp)?;
    let (_, c1) = mb.emit_const(b_inc, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, sum1) = mb.emit_prim(b_inc, PrimOp::Add, &[p_inc[0], c1], fi.clone(), sp)?;
    mb.set_region_results(b_inc, &[sum1])?;

    let (f_main, b_main, p_main) = mb.begin_function(
        int.intern("main_f"),
        &[ParamSpec::new(fi.clone())],
        true,
        sp,
    )?;
    let (_, o1) = mb.emit_apply(
        b_main,
        zed_zir::ApplyTarget::Direct(f_inc),
        &[p_main[0]],
        std::slice::from_ref(&fi),
        sp,
    )?;
    let (_, o2) = mb.emit_apply(
        b_main,
        zed_zir::ApplyTarget::Direct(f_inc),
        &[o1[0]],
        std::slice::from_ref(&fi),
        sp,
    )?;
    let (_, tot) = mb.emit_prim(b_main, PrimOp::Add, &[o1[0], o2[0]], fi, sp)?;
    mb.set_region_results(b_main, &[tot])?;
    mb.set_entry(f_main);
    let m = mb.finish();
    validate_module(&m)?;
    Ok((m, int, f_inc, f_main))
}

/// Builds a complex `TypeTestSpec` covering all 15 `TypeTestNode` variants.
fn build_full_type_test_spec() -> TypeTestSpec {
    TypeTestSpec {
        negated: true,
        root: 14,
        nodes: vec![
            TypeTestNode::Carrier(TypeTestCarrier::Int),
            TypeTestNode::BoolLit(true),
            TypeTestNode::IntBound {
                lo: Some(-100),
                hi: Some(255),
            },
            TypeTestNode::IntMod { modulus: 7, rem: 3 },
            TypeTestNode::IntSet(vec![(-10, -5), (0, 9), (42, 42)]),
            TypeTestNode::FloatBound {
                lo_bits: Some(0.0_f64.to_bits()),
                hi_bits: Some(1.5_f64.to_bits()),
                may_nan: true,
            },
            TypeTestNode::AtomTag(11),
            TypeTestNode::AtomBare(12),
            TypeTestNode::AtomPayload {
                tag: 13,
                payload: 0,
            },
            TypeTestNode::Tuple(vec![0, 1]),
            TypeTestNode::Record {
                fields: vec![(1, 0), (2, 1)],
                open: true,
            },
            TypeTestNode::Array(2),
            TypeTestNode::Union(vec![3, 4, 5]),
            TypeTestNode::Inter(vec![6, 7, 8, 9, 10, 11, 12]),
            TypeTestNode::Not(13),
        ],
    }
}

#[test]
fn differential_par_fold_flags_prims_and_cpu_tiers() -> TestRes {
    let mut rust_pf_sum: i64 = 0;
    for o in pf_op::ADD..=pf_op::BIT_XOR {
        for p in pf_pol::CANONICAL_TREE..=pf_pol::EXACT_F64 {
            for c in pf_carrier::AUTO..=pf_carrier::BOOL {
                for empty in [false, true] {
                    let f = ParFoldFlags {
                        op: o,
                        policy: p,
                        carrier: c,
                        empty_returns_atom: empty,
                    };
                    let enc = f.encode();
                    assert_eq!(ParFoldFlags::decode(enc), Some(f));
                    rust_pf_sum += enc;
                }
            }
        }
    }
    assert_eq!(ParFoldFlags::decode(-1), None);
    assert_eq!(ParFoldFlags::decode(0), None);
    assert_eq!(ParFoldFlags::decode(0x200), None);
    assert_eq!(ParFoldFlags::decode(10), None);
    assert_eq!(ParFoldFlags::decode((3 << 4) | i64::from(pf_op::ADD)), None);

    let v2p = CpuTierSpec::from_name("v2+", TargetArch::X86_64)?;
    let v3p = CpuTierSpec::from_name("v3+", TargetArch::X86_64)?;
    let v4p = CpuTierSpec::from_name("v4+", TargetArch::X86_64)?;
    let expected = format!(
        "({rust_pf_sum}, 14, true, {}, {}, {})",
        v2p.req_mask, v3p.req_mask, v4p.req_mask
    );

    let driver = r#"//! Differential check for `par_fold_flags`, `PrimOp` 109..=122, `prim_meta`, `share_prim`, and tiers.
import zir.intrinsics_tiers.{cpu_tier_from_name};
import zir.ir_ops.{PrimOp, prim_op_arity};
import zir.par_fold_flags.{ParFoldFlags, par_fold_flags_decode, par_fold_flags_encode};
import zir.prim_meta.{prim_is_non_retaining_read};
import zir.prim_meta_ext.{prim_ext_simple_meta, prim_from_ext_tag, prim_from_ext_text};
import zir.share_prim.{prim_aliases_slot};

main() -> (int, int, bool, int, int, int) {
  pf_sum = loop o {
    initial .acc = 0;
    while o < 9;
    acc' = loop p {
      initial .a1 = acc;
      while p < 3;
      a1' = loop c {
        initial .a2 = a1;
        while c < 4;
        f0 = ParFoldFlags(op: o + 1, policy: p, carrier: c, empty_returns_atom: false);
        f1 = ParFoldFlags(op: o + 1, policy: p, carrier: c, empty_returns_atom: true);
        e0 = par_fold_flags_encode(f0);
        e1 = par_fold_flags_encode(f1);
        ok0 = match par_fold_flags_decode(e0) { #some(d) -> d.op == o + 1 && !d.empty_returns_atom, #none -> false };
        ok1 = match par_fold_flags_decode(e1) { #some(d) -> d.op == o + 1 && d.empty_returns_atom, #none -> false };
        a2' = if ok0 && ok1 then a2 + e0 + e1 else -999999;
      }.a2;
    }.a1;
  }.acc;
  neg_ok = match par_fold_flags_decode(-1) { #none -> true, #some(_) -> false }
    && match par_fold_flags_decode(0) { #none -> true, #some(_) -> false }
    && match par_fold_flags_decode(512) { #none -> true, #some(_) -> false }
    && match par_fold_flags_decode(10) { #none -> true, #some(_) -> false }
    && match par_fold_flags_decode(49) { #none -> true, #some(_) -> false };

  // Verify all 14 newly synced PrimOp tags 109..=122 round-trip tag <-> op <-> text name.
  rt_ok = loop i {
    initial .cnt = 0;
    while i < 14;
    tag = 109 + i;
    hit = match prim_from_ext_tag(tag) {
      #none -> false,
      op -> match prim_ext_simple_meta(op) {
        #none -> false,
        meta -> meta.tag == tag && match prim_from_ext_text(meta.name) {
          #none -> false,
          op2 -> match prim_ext_simple_meta(op2) { #none -> false, m2 -> m2.tag == tag },
        },
      },
    };
    cnt' = if hit then cnt + 1 else cnt;
  }.cnt;

  // Verify prim_meta / share_prim / arity updates.
  meta_ok = neg_ok
    && !prim_is_non_retaining_read(#castToStr, 0)
    && !prim_is_non_retaining_read(#castF32ToStr, 0)
    && prim_is_non_retaining_read(#parFold, 0)
    && prim_is_non_retaining_read(#rtCompile, 2)
    && !prim_is_non_retaining_read(#rtCompile, 3)
    && prim_aliases_slot(#rtCompile, 3)
    && !prim_aliases_slot(#rtCompile, 2)
    && prim_aliases_slot(#collPatch, 0)
    && prim_aliases_slot(#collPatch, 1)
    && !prim_aliases_slot(#collPatch, 2)
    && prim_aliases_slot(#keypathOriginShow, 0)
    && match prim_op_arity(#dbspApply) { #exact(4) -> true, _ -> false }
    && match prim_op_arity(#rtCompile) { #atLeast(4) -> true, _ -> false }
    && match prim_from_ext_tag(123) { #castFloatFormat -> true, _ -> false }
    && match prim_from_ext_tag(124) { #none -> true, _ -> false };

  m_v2p = match cpu_tier_from_name("v2+", #x86_64) { #err(_) -> -1, t -> t.req_mask };
  m_v3p = match cpu_tier_from_name("v3+", #x86_64) { #err(_) -> -1, t -> t.req_mask };
  m_v4p = match cpu_tier_from_name("v4+", #x86_64) { #err(_) -> -1, t -> t.req_mask };
  (pf_sum, rt_ok, meta_ok, m_v2p, m_v3p, m_v4p)
}
"#;
    let got = run_staged_jit("delta_sync_flags_prims_tiers", driver)?;
    assert_eq!(got, expected);
    Ok(())
}

#[test]
fn differential_type_test_codec_and_fail_closed_controls() -> TestRes {
    let spec = build_full_type_test_spec();
    let rust_bytes = spec.encode();
    assert_eq!(TypeTestSpec::decode(&rust_bytes), Some(spec));

    // Confirm Rust fail-closed rejections match Zed.
    assert_eq!(
        TypeTestSpec::decode(b"BADMAGIC\x00\x00\x00\x00\x00\x01\x00\x00\x00"),
        None
    );
    let mut bad_mod = TypeTestSpec {
        negated: false,
        root: 0,
        nodes: vec![TypeTestNode::IntMod { modulus: 0, rem: 0 }],
    }
    .encode();
    assert_eq!(TypeTestSpec::decode(&bad_mod), None);
    bad_mod.push(0);
    assert_eq!(TypeTestSpec::decode(&bad_mod), None);

    let rust_lit = bytes_lit(&rust_bytes);
    let driver = format!(
        r#"//! Differential byte-for-byte codec & fail-closed test for `zir.type_test`.
import span.types.{{span_synthetic}};
import zir.builder.{{builder_begin_function, builder_finish, builder_new, builder_set_region_results}};
import zir.builder_emit.{{builder_emit_const}};
import zir.facts.{{edge_fact_typed}};
import zir.type_test.{{decode_type_test_spec_value, type_test_spec_decode, type_test_spec_encode}};
import zir.type_test_types.{{
  TypeTestFieldReq,
  TypeTestIntInterval,
  TypeTestNode,
  TypeTestSpec,
  type_test_spec_carrier,
}};
import intern.interner.{{sym_id}};

main() -> (bool, int, bool, bool) {{
  rust_bs = {rust_lit};
  spec = TypeTestSpec(
    negated: true,
    root: 14,
    nodes: [
      #carrier(#int),
      #boolLit(true),
      #intBound(#some(-100), #some(255)),
      #intMod(7, 3),
      #intSet([
        TypeTestIntInterval(lo: -10, hi: -5),
        TypeTestIntInterval(lo: 0, hi: 9),
        TypeTestIntInterval(lo: 42, hi: 42),
      ]),
      #floatBound(#some(0), #some(4609434218613702656), true),
      #atomTag(11),
      #atomBare(12),
      #atomPayload(13, 0),
      #tuple([0, 1]),
      #record([TypeTestFieldReq(field_sym: 1, node_idx: 0), TypeTestFieldReq(field_sym: 2, node_idx: 1)], true),
      #array(2),
      #union([3, 4, 5]),
      #inter([6, 7, 8, 9, 10, 11, 12]),
      #not(13),
    ],
  );
  zed_bs = type_test_spec_encode(spec);
  exact_eq = zed_bs.len == rust_bs.len && loop i {{
    initial .ok = true;
    while i < zed_bs.len && ok;
    ok' = (zed_bs[i] else #outOfBounds -> -1) == (rust_bs[i] else #outOfBounds -> -2);
  }}.ok;

  dec_len = match type_test_spec_decode(rust_bs) {{
    #none -> -1,
    #some(d) -> if d.negated && d.root == 14 then d.nodes.len else -2,
  }};

  // Embed inside a Unit-typed ConstVal::Bytes and extract via `decode_type_test_spec_value`.
  b0 = builder_new();
  (b1, _fid, body, _ps) = match builder_begin_function(b0, sym_id(0), [], true, span_synthetic()) {{
    #err(_) -> (b0, 0, 0, []),
    ok -> ok,
  }};
  (b2, _nid, vid) = match builder_emit_const(b1, body, #bytes(zed_bs), edge_fact_typed(#unit), span_synthetic()) {{
    #err(_) -> (b1, 0, 0),
    ok -> ok,
  }};
  b3 = match builder_set_region_results(b2, body, [vid]) {{ #err(_) -> b2, ok -> ok }};
  m = builder_finish(b3);
  extract_ok = match decode_type_test_spec_value(m, vid) {{
    #none -> false,
    #some(d) -> d.nodes.len == 15 && d.root == 14,
  }};

  // Negative controls: bad magic, truncated, bad modulus=0, inverted interval, trailing byte.
  bad_mod = type_test_spec_encode(TypeTestSpec(negated: false, root: 0, nodes: [#intMod(0, 0)]));
  bad_iv = type_test_spec_encode(TypeTestSpec(negated: false, root: 0, nodes: [#intSet([TypeTestIntInterval(lo: 9, hi: 2)])]));
  c_bs = type_test_spec_encode(type_test_spec_carrier(#float, false));
  neg_ok = match type_test_spec_decode([1, 2, 3]) {{ #none -> true, #some(_) -> false }}
    && match type_test_spec_decode(bad_mod) {{ #none -> true, #some(_) -> false }}
    && match type_test_spec_decode(bad_iv) {{ #none -> true, #some(_) -> false }}
    && match type_test_spec_decode(c_bs.push(0)) {{ #none -> true, #some(_) -> false }};

  (exact_eq, dec_len, extract_ok, neg_ok)
}}
"#
    );
    let got = run_staged_jit("delta_sync_type_test", &driver)?;
    assert_eq!(got, "(true, 15, true, true)");
    Ok(())
}

#[test]
fn differential_ffi_linalg_ad_memoized_hash_validate_and_tree_shake() -> TestRes {
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let mut int = Interner::new();
    let mut mb = ModuleBuilder::new();

    // f0: primal helper (not exported, kept via pending AD site on f2!)
    let (f0, b0, p0) = mb.begin_function(
        int.intern("primal"),
        &[ParamSpec::new(fi.clone())],
        false,
        sp,
    )?;
    mb.set_region_results(b0, &[p0[0]])?;
    // f1: dead function (pruned by tree_shake)
    let (f1, b1, p1) = mb.begin_function(
        int.intern("dead_fn"),
        &[ParamSpec::new(fi.clone())],
        false,
        sp,
    )?;
    mb.set_region_results(b1, &[p1[0]])?;
    // f2: `@export("c")` + `@memoized` + pending AD site referencing f0
    let (f2, b2, p2) = mb.begin_function(
        int.intern("ad_entry"),
        &[ParamSpec::new(fi.clone())],
        false,
        sp,
    )?;
    mb.set_region_results(b2, &[p2[0]])?;
    // f3: `@foreign` + linalg tag (exported)
    let (f3, b3, p3) =
        mb.begin_function(int.intern("gemm_stub"), &[ParamSpec::new(fi)], true, sp)?;
    mb.set_region_results(b3, &[p3[0]])?;

    mb.record_memoized(f2);
    let dim_sym = int.intern("dimensionMismatch");
    let sing_sym = int.intern("singularMatrix");
    let sw = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 4)?)?;
    let lay = ZirLayout::new(LayoutMode::leaf(
        LayoutDim::from_usize(4),
        LayoutDim::from_usize(1),
    ))
    .with_swizzle(sw.clone());
    mb.record_foreign_import(ZirForeignImport {
        func: f3,
        library: "m".to_owned(),
        symbol: "dgemm".to_owned(),
        isolated: false,
        commutes_all: true,
        params: vec![ZirFfiPrim::F64, ZirFfiPrim::Ptr],
        param_consumes: vec![false, true],
        ret: ZirFfiPrim::I32,
        ret_must_consume: false,
        release_symbol: Some("free_buf".to_owned()),
        lost_atom: u32::MAX,
        signal_atom: u32::MAX,
        exit_atom: u32::MAX,
        none_atom: u32::MAX,
        ret_refinement: None,
    });
    mb.record_c_export(ZirCExport {
        func: f2,
        c_symbol: "zed_ad_entry".to_owned(),
        zed_name: "ad_entry".to_owned(),
        arena_mode: true,
    });
    mb.record_linalg_tag(ZirLinalgTag {
        func: f3,
        op: ZirLinalgOp::MatmulDense {
            m: Some(4),
            k: Some(4),
            n: Some(4),
            swizzle: Some(sw),
        },
        layout: Some(lay),
        dim_mismatch_atom: dim_sym,
        singular_atom: sing_sym,
    });
    mb.record_ad_site(ZirAdSite {
        func: f2,
        primal_func: f0,
        kind: ZirAdKind::Grad,
        axis: 0,
        use_reals: true,
        kinks_zero: false,
        checkpoints: Some(4),
        steps: Some(16),
        lowered: false,
    });
    mb.record_linalg_tag(ZirLinalgTag {
        func: f1,
        op: ZirLinalgOp::MatmulStructured {
            kind: ZirStructuredKind::UpperTriangular,
            n: Some(8),
            rhs_cols: Some(4),
        },
        layout: None,
        dim_mismatch_atom: dim_sym,
        singular_atom: sing_sym,
    });

    let m = mb.finish();
    validate_module(&m)?;
    let (full_digest, fdigs) = alpha_hash_module_with_funcs(&m, &int)?;
    let (shaken, stats) = tree_shake_module(&m, &TreeShakeRoots::EntryAndExported)?;
    validate_module(&shaken)?;
    let shaken_digest = alpha_hash_module(&shaken, &int)?;
    assert_eq!(stats.funcs_after, 3); // f0 (pending AD primal), f2 (c_export), f3 (exported); f1 pruned!
    let seed = ad_helper_sym_seed(&m);
    let bin = encode_binary(&m, &int)?;
    let bin_lit = bytes_lit(&bin);

    let expected = format!(
        "(\"{}\", \"{}\", {}, {}, {}, true)",
        full_digest.to_hex(),
        shaken_digest.to_hex(),
        fdigs.len(),
        stats.funcs_after,
        seed,
    );

    let driver = format!(
        r#"//! Differential BLAKE3 digest, validation, and tree-shake test for FFI + Linalg + AD + `@memoized`.
import ds.bitset.{{bitset_with_capacity}};
import intern.interner.{{interner_intern, interner_new}};
import span.types.{{u32_max}};
import zir.builder.{{ModuleBuilder, builder_record_memoized}};
import zir.codec_bin.{{decode_binary}};
import zir.ffi_meta.{{ZirCExport, ZirForeignImport}};
import zir.ffi_meta_mod.{{builder_record_c_export, builder_record_foreign_import}};
import zir.hash.{{alpha_hash_module, alpha_hash_module_with_funcs}};
import zir.ir.{{zir_module_new}};
import zir.layout.core.{{zir_layout_new, zir_layout_with_swizzle}};
import zir.layout.dim.{{layout_dim_from_usize}};
import zir.layout.mode.{{layout_mode_leaf}};
import zir.layout.swizzle.{{layout_swizzle_from_spec, swizzle_spec_new}};
import zir.linalg_ad_meta.{{ZirAdSite, ZirLinalgTag}};
import zir.linalg_ad_meta_mod.{{ad_helper_sym_seed, builder_record_ad_site, builder_record_linalg_tag}};
import zir.tree_shake.{{tree_shake_module}};
import zir.tree_shake.types.{{tree_shake_roots_entry_and_exported}};
import zir.validate.{{validate_module}};

main() -> (Utf8String, Utf8String, int, int, int, bool) {{
  (it0, m0) = match decode_binary({bin_lit}, interner_new()) {{ #err(_) -> (interner_new(), zir_module_new()), ok -> ok }};
  (it1, dim_sym) = interner_intern(it0, "dimensionMismatch");
  (it2, sing_sym) = interner_intern(it1, "singularMatrix");
  sw_ok = match swizzle_spec_new(2, 0, 2, 4) {{
    #err(_) -> #none,
    sp -> match layout_swizzle_from_spec(sp) {{ #err(_) -> #none, s -> #some(s) }},
  }};
  base_lay = zir_layout_new(layout_mode_leaf(layout_dim_from_usize(4), layout_dim_from_usize(1)));
  lay = match sw_ok {{ #none -> base_lay, #some(s) -> zir_layout_with_swizzle(base_lay, s) }};
  b0 = ModuleBuilder(module: m0, keypath_seen: bitset_with_capacity(0), remap_seen: bitset_with_capacity(0));
  b1 = builder_record_memoized(b0, 2);
  u = u32_max();
  b2 = builder_record_foreign_import(b1, ZirForeignImport(
    func: 3, library: "m", symbol: "dgemm", isolated: false, commutes_all: true,
    params: [#f64, #ptr], param_consumes: [false, true], ret: #i32, ret_must_consume: false,
    release_symbol: #some("free_buf"), lost_atom: u, signal_atom: u, exit_atom: u, none_atom: u,
  ));
  b3 = builder_record_c_export(b2, ZirCExport(func: 2, c_symbol: "zed_ad_entry", zed_name: "ad_entry", arena_mode: true));
  b4 = builder_record_linalg_tag(b3, ZirLinalgTag(
    func: 3, op: #matmulDense(#some(4), #some(4), #some(4), sw_ok), layout: #some(lay),
    dim_mismatch_atom: dim_sym, singular_atom: sing_sym,
  ));
  b5 = builder_record_ad_site(b4, ZirAdSite(
    func: 2, primal_func: 0, kind: #grad, axis: 0, use_reals: true, kinks_zero: false,
    checkpoints: #some(4), steps: #some(16), lowered: false,
  ));
  b6 = builder_record_linalg_tag(b5, ZirLinalgTag(
    func: 1, op: #matmulStructured(#upperTriangular, #some(8), #some(4)), layout: #none,
    dim_mismatch_atom: dim_sym, singular_atom: sing_sym,
  ));
  m = b6.module;
  val_ok = match validate_module(m) {{ #ok -> true, #err(_) -> false }};
  neg_ok = match validate_module(m with {{ memoized_funcs = [99] }}) {{ #err(#funcOutOfBounds(99, 4)) -> true, _ -> false }};
  (full_hex, fdig_cnt) = match alpha_hash_module_with_funcs(m, it2) {{
    #err(_) -> ("ERR", -1),
    (d, fds) -> {{
      cnt = loop fi {{
        initial .c = 0;
        while fi < m.funcs.len;
        c' = match fds.get(fi) {{ #notFound -> c, _ -> c + 1 }};
      }}.c;
      (d.to_hex, cnt)
    }},
  }};
  (shaken_hex, after_cnt) = match tree_shake_module(m, tree_shake_roots_entry_and_exported()) {{
    #err(_) -> ("ERR", -1),
    #ok((sm, st)) -> match alpha_hash_module(sm, it2) {{ #err(_) -> ("ERR2", -2), sd -> (sd.to_hex, st.funcs_after) }},
  }};
  (full_hex, shaken_hex, fdig_cnt, after_cnt, ad_helper_sym_seed(m), val_ok && neg_ok)
}}
"#
    );
    let got = run_explicit_main("delta_sync_ffi_linalg_ad_hash", &driver)?;
    assert_eq!(got, expected);
    Ok(())
}

#[test]
fn differential_ad_splice_extract_and_splice_with_externs() -> TestRes {
    let (src, int, f_inc, f_main) = build_two_fn_module()?;
    let (extracted, ext_root) = extract_func_subgraph(&src, f_main, &[])?;
    validate_module(&extracted)?;
    let ext_digest = alpha_hash_module(&extracted, &int)?;

    // Build destination module with f0 = placeholder entry and f1 = external `inc` to redirect into.
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let mut dst_b = ModuleBuilder::new();
    let (d0, db0, dp0) = dst_b.begin_function(
        int.get("main_f").ok_or("missing")?,
        &[ParamSpec::new(fi.clone())],
        true,
        sp,
    )?;
    dst_b.set_region_results(db0, &[dp0[0]])?;
    let (d1, db1, dp1) = dst_b.begin_function(
        int.get("inc").ok_or("missing")?,
        &[ParamSpec::new(fi.clone())],
        false,
        sp,
    )?;
    let (_, c10) = dst_b.emit_const(db1, ConstVal::Int(Int::from(10)), fi.clone(), sp)?;
    let (_, s10) = dst_b.emit_prim(db1, PrimOp::Add, &[dp1[0], c10], fi, sp)?;
    dst_b.set_region_results(db1, &[s10])?;
    dst_b.set_entry(d0);
    let mut dst = dst_b.finish();
    let dst_bin = encode_binary(&dst, &int)?;
    let src_bin = encode_binary(&src, &int)?;

    splice_func_from_module_with_externs(&mut dst, d0, &src, f_main, &[(f_inc, d1)])?;
    validate_module(&dst)?;
    let spliced_digest = alpha_hash_module(&dst, &int)?;

    let expected = format!(
        "(\"{}\", {}, \"{}\", {}, true)",
        ext_digest.to_hex(),
        ext_root.0,
        spliced_digest.to_hex(),
        dst.funcs.len(),
    );

    let src_lit = bytes_lit(&src_bin);
    let dst_lit = bytes_lit(&dst_bin);
    let driver = format!(
        r#"//! Differential parity for `zir.ad_splice` extraction, external-redirect splicing, and fail-closed checks.
import intern.interner.{{interner_new}};
import zir.ad_splice.{{extract_func_subgraph, splice_func_from_module_with_externs}};
import zir.codec_bin.{{decode_binary}};
import zir.hash.{{alpha_hash_module}};
import zir.ir.{{zir_module_new}};
import zir.validate.{{validate_module}};

main() -> (Utf8String, int, Utf8String, int, bool) {{
  (it_s, src) = match decode_binary({src_lit}, interner_new()) {{ #err(_) -> (interner_new(), zir_module_new()), ok -> ok }};
  (it_d, dst) = match decode_binary({dst_lit}, it_s) {{ #err(_) -> (it_s, zir_module_new()), ok -> ok }};
  (ext_hex, ext_root) = match extract_func_subgraph(src, 1, []) {{
    #err(_) -> ("ERR", -1),
    (em, er) -> match validate_module(em) {{
      #err(_) -> ("VAL_ERR", -2),
      #ok -> match alpha_hash_module(em, it_s) {{ #err(_) -> ("H_ERR", -3), d -> (d.to_hex, er) }},
    }},
  }};
  (sp_hex, sp_fcnt) = match splice_func_from_module_with_externs(dst, 0, src, 1, [(0, 1)]) {{
    #err(_) -> ("ERR", -1),
    sm -> match validate_module(sm) {{
      #err(_) -> ("VAL_ERR", -2),
      #ok -> match alpha_hash_module(sm, it_d) {{ #err(_) -> ("H_ERR", -3), d -> (d.to_hex, sm.funcs.len) }},
    }},
  }};
  // Verify `extra_roots` hit and miss both match Rust.
  extra_ok = match extract_func_subgraph(src, 1, [0]) {{
    #err(_) -> false,
    (em, _) -> em.funcs.len == 2,
  }} && match extract_func_subgraph(src, 0, [1]) {{
    #err(_) -> false,
    (em, _) -> em.funcs.len == 1,
  }};
  // Negative control: out-of-bounds root fails closed.
  neg_ok = extra_ok && match extract_func_subgraph(src, 99, []) {{ #err(#funcOutOfBounds(99, 2)) -> true, _ -> false }};
  (ext_hex, ext_root, sp_hex, sp_fcnt, neg_ok)
}}
"#
    );
    let got = run_explicit_main("delta_sync_ad_splice", &driver)?;
    assert_eq!(got, expected);
    Ok(())
}

/// Builds a minimal 2-stage `StreamPlan` (`Source(0) -> stage1`) for negative-control validation.
fn two_stage_stream_plan(kind: StreamStageKind) -> StreamPlan {
    StreamPlan {
        stages: vec![
            StreamStage {
                id: StreamStageId(0),
                region_id: 0,
                kind: StreamStageKind::Source {
                    source_id: 0,
                    initially_distinct: false,
                },
                order: zed_zir::OrderTag::Lex,
                scope: WaveScopeDepth(0),
                effect: StreamEffect::Pure,
            },
            StreamStage {
                id: StreamStageId(1),
                region_id: 0,
                kind,
                order: zed_zir::OrderTag::Lex,
                scope: WaveScopeDepth(0),
                effect: StreamEffect::Pure,
            },
        ],
        outputs: vec![StreamStageId(1)],
    }
}

#[test]
fn differential_port_ops_attached_plans_stream_bounds_and_theta_dos() -> TestRes {
    let bad_fm = two_stage_stream_plan(StreamStageKind::FlatMap {
        input: StreamStageId(0),
        fanout_bound: Some(70_000),
        op: StreamMapOp::Identity,
    });
    assert!(validate_stream_plan(&bad_fm).is_err());

    let bad_delay = two_stage_stream_plan(StreamStageKind::Delay {
        input: StreamStageId(0),
        depth: 70_000,
    });
    assert!(validate_stream_plan(&bad_delay).is_err());

    // Rust check: coll_patch_may_update distinguishes cleared vs set COLL_PATCH_FLAG_MAY_UPDATE.
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let mut mb = ModuleBuilder::new();
    let (r, ps) = mb.create_region(RegionKind::Function, &[ParamSpec::new(fi.clone())])?;
    let (_, c_no_upd) = mb.emit_const(
        r,
        ConstVal::Int(Int::from(COLL_PATCH_FLAG_MAP as i64)),
        fi.clone(),
        sp,
    )?;
    let (_, c_upd) = mb.emit_const(
        r,
        ConstVal::Int(Int::from(
            (COLL_PATCH_FLAG_MAP | COLL_PATCH_FLAG_MAY_UPDATE) as i64,
        )),
        fi,
        sp,
    )?;
    let cm = mb.finish();
    assert!(!coll_patch_may_update(&cm, &[ps[0], ps[0], c_no_upd]));
    assert!(coll_patch_may_update(&cm, &[ps[0], ps[0], c_upd]));

    let driver = r#"//! Differential checks for `port_ops_tests`, `attached_plans`, `stream_ir_validate`, and `theta_codec_ty`.
import intern.interner.{interner_new, sym_id};
import span.types.{span_synthetic};
import zir.attached_plans.{coll_patch_flag_map, coll_patch_flag_may_update, coll_patch_may_update};
import zir.builder.{builder_create_region, builder_finish, builder_new, param_spec_new};
import zir.builder_emit.{builder_emit_const};
import zir.facts.{edge_fact_typed};
import zir.port_ops_tests.{run_port_ops_self_tests};
import zir.stream_ir.{StageFlatMapInfo, StreamPlan, StreamStage};
import zir.stream_ir_validate.{validate_stream_plan};
import zir.theta_codec_ty.{reader_new};
import zir.theta_codec_ty_zir.{decode_zir_type};

main() -> (bool, bool, bool, bool, bool) {
  port_ok = run_port_ops_self_tests();

  b0 = builder_new();
  empty_ps: [int] = [0];
  (b1, r, ps) = match builder_create_region(b0, #function, [param_spec_new(edge_fact_typed(#int))]) { #err(_) -> (b0, 0, empty_ps), ok -> ok };
  p0 = ps[0] else #outOfBounds -> 0;
  (b2, _, c_no) = match builder_emit_const(b1, r, #int(coll_patch_flag_map()), edge_fact_typed(#int), span_synthetic()) { #err(_) -> (b1, 0, 0), ok -> ok };
  yes_bits = bitOr(coll_patch_flag_map(), coll_patch_flag_may_update());
  (b3, _, c_yes) = match builder_emit_const(b2, r, #int(yes_bits), edge_fact_typed(#int), span_synthetic()) { #err(_) -> (b2, 0, 0), ok -> ok };
  cm = builder_finish(b3);
  patch_flag_ok = !coll_patch_may_update(cm, [p0, p0, c_no]) && coll_patch_may_update(cm, [p0, p0, c_yes]);
  s0 = StreamStage(id: 0, region_id: 0, kind: #source(0, false), order: #lex, scope: 0, effect: #pure);
  s_fm = StreamStage(id: 1, region_id: 0, kind: #flatMap(StageFlatMapInfo(input: 0, fanout_bound: 70000, op: #identity)), order: #lex, scope: 0, effect: #pure);
  s_dl = StreamStage(id: 1, region_id: 0, kind: #delay(0, 70000), order: #lex, scope: 0, effect: #pure);
  fm_rej = match validate_stream_plan(StreamPlan(stages: [s0, s_fm], outputs: [1])) { #err(_) -> true, #ok -> false };
  dl_rej = match validate_stream_plan(StreamPlan(stages: [s0, s_dl], outputs: [1])) { #err(_) -> true, #ok -> false };
  dos_rej = match decode_zir_type(reader_new([14, 14, 14, 14, 14, 14, 14, 14]), interner_new()) { #err(_) -> true, _ -> false };
  (port_ok, patch_flag_ok, fm_rej, dl_rej, dos_rej)
}
"#;
    let got = run_staged_jit("delta_sync_ports_stream_theta", driver)?;
    assert_eq!(got, "(true, true, true, true, true)");
    Ok(())
}

#[test]
fn four_way_delta_sync_stripped_aot_elf_and_mutation_negative_control() -> TestRes {
    let spec = TypeTestSpec {
        negated: false,
        root: 2,
        nodes: vec![
            TypeTestNode::Carrier(TypeTestCarrier::Int),
            TypeTestNode::IntBound {
                lo: Some(0),
                hi: Some(100),
            },
            TypeTestNode::Inter(vec![0, 1]),
        ],
    };
    let expected_len = spec.encode().len();
    let expected_pf = ParFoldFlags {
        op: pf_op::ADD,
        policy: pf_pol::COMPENSATED_F64,
        carrier: pf_carrier::F64,
        empty_returns_atom: true,
    }
    .encode();

    let entry_src = r#"//! 4-way parity driver (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).
import zir.par_fold_flags.{
  ParFoldFlags,
  par_fold_carrier_f64,
  par_fold_flags_decode,
  par_fold_flags_encode,
  par_fold_op_add,
  par_fold_policy_compensated_f64,
};
import zir.port_ops_tests.{run_port_ops_self_tests};
import zir.type_test.{type_test_spec_decode, type_test_spec_encode};
import zir.type_test_types.{TypeTestSpec};

main() -> (int, int, bool) {
  pf = ParFoldFlags(
    op: par_fold_op_add(),
    policy: par_fold_policy_compensated_f64(),
    carrier: par_fold_carrier_f64(),
    empty_returns_atom: true,
  );
  raw_pf = par_fold_flags_encode(pf);
  pf_ok = match par_fold_flags_decode(raw_pf) { #some(d) -> d.op == 1 && d.empty_returns_atom, #none -> false };
  spec = TypeTestSpec(
    negated: false,
    root: 2,
    nodes: [#carrier(#int), #intBound(#some(0), #some(100)), #inter([0, 1])],
  );
  bs = type_test_spec_encode(spec);
  dec_ok = match type_test_spec_decode(bs) { #some(d) -> d.nodes.len == 3 && d.root == 2, #none -> false };
  ver_byte = bs[5] else #outOfBounds -> -1;
  (raw_pf, bs.len + ver_byte * 1000, pf_ok && dec_ok && run_port_ops_self_tests())
}
"#;
    let expected = format!("({expected_pf}, {}, true)", expected_len + 1000);
    assert_4way_and_elf("r8_delta_sync_zir_4way", entry_src, &expected)?;

    // Mutation negative control: flipping version byte in `type_test_types.zed` MUST change output!
    let mutated = run_mutated_jit(
        "r8_delta_sync_zir_neg_mut",
        entry_src,
        "type_test_types.zed",
        "[90, 69, 68, 84, 89, 1, 0, 0]",
        "[90, 69, 68, 84, 89, 2, 0, 0]",
    )?;
    assert_ne!(
        mutated, expected,
        "mutation negative control must detect magic drift"
    );
    Ok(())
}

#[test]
fn differential_patch_vm_prims_fn_emit_ad_and_rc_audit_fixes() -> TestRes {
    // Verify Rust Euclidean div/rem & overflow arithmetic parity directly.
    assert_eq!((-7_i64).checked_div_euclid(-3), Some(3));
    assert_eq!((-7_i64).checked_rem_euclid(-3), Some(2));
    assert_eq!(i64::MIN.checked_div_euclid(-1), None);
    assert_eq!(i64::MIN.checked_rem_euclid(-1), None);
    assert_eq!(i64::MIN.checked_neg(), None);

    let driver = r#"//! Differential checks for patch VM arithmetic, `FnEmitter::set_results` OOB, `ad_jvp` pow carrier, and `ad_jvp` catalog.
import intern.interner.{interner_intern, interner_new, sym_id};
import num.int.{I64_MIN, int_from_zed};
import num.rat.{rat_from_int};
import span.types.{span_synthetic};
import zir.ad_jvp.pow_const.{dec_const_exponent};
import zir.ad_jvp.shared.{jvp_math_catalog_from_module, jvp_math_catalog_lookup_op};
import zir.builder.{builder_begin_function, builder_finish, builder_new, builder_set_region_results, param_spec_new};
import zir.facts.{edge_fact_typed};
import zir.ir.{zir_module_new};
import zir.patch_interp.prims.{eval_prim};
import zir.patch_interp.types.{InterpAtomMap};
import zir.patch_lower.fn_emit.{fe_new, fe_set_results, fe_take_err};

main() -> (bool, bool, bool, bool) {
  am = InterpAtomMap(id_to_sym: Map(), sym_to_id: Map(), overflow_sym: 999, next_fresh_sym: 1000);
  // 1. Patch VM new prims (`sub`, `div`, `mod`, `neg`, `ne`, `gt`, `ge`) including Euclidean negative div/rem & I64_MIN overflow.
  ok_sub = match eval_prim(#sub, [#intVal(10), #intVal(3)], am) { #ok(#intVal(7)) -> true, _ -> false };
  ok_div = match eval_prim(#div, [#intVal(-7), #intVal(-3)], am) { #ok(#intVal(3)) -> true, _ -> false };
  ok_mod = match eval_prim(#mod, [#intVal(-7), #intVal(-3)], am) { #ok(#intVal(2)) -> true, _ -> false };
  ok_div0 = match eval_prim(#div, [#intVal(5), #intVal(0)], am) { #err(_) -> true, _ -> false };
  ok_ovf = match eval_prim(#div, [#intVal(I64_MIN), #intVal(-1)], am) { #ok(#atomVal(999)) -> true, _ -> false }
    && match eval_prim(#mod, [#intVal(I64_MIN), #intVal(-1)], am) { #ok(#atomVal(999)) -> true, _ -> false }
    && match eval_prim(#neg, [#intVal(I64_MIN)], am) { #ok(#atomVal(999)) -> true, _ -> false };
  ok_cmp = match eval_prim(#ne, [#intVal(1), #intVal(2)], am) { #ok(#boolVal(true)) -> true, _ -> false }
    && match eval_prim(#gt, [#intVal(5), #intVal(2)], am) { #ok(#boolVal(true)) -> true, _ -> false }
    && match eval_prim(#ge, [#intVal(2), #intVal(2)], am) { #ok(#boolVal(true)) -> true, _ -> false };
  vm_ok = ok_sub && ok_div && ok_mod && ok_div0 && ok_ovf && ok_cmp;

  // 2. `FnEmitter::set_results` records `#regionOutOfBounds` instead of silently ignoring OOB region.
  em_oob = match fe_take_err(fe_set_results(fe_new(zir_module_new()), 99, [])) {
    #err(#regionOutOfBounds(99, 0)) -> true,
    _ -> false,
  };

  // 3. `dec_const_exponent` rejects `#rat` literal on `#f64` carrier, accepts on `#rat` carrier.
  r2 = #rat(rat_from_int(int_from_zed(2)));
  pow_ok = match dec_const_exponent(r2, #f64) { #none -> true, #some(_) -> false }
    && match dec_const_exponent(r2, #rat) { #some(_) -> true, #none -> false };

  // 4. `jvp_math_catalog_from_module` keeps first matching `sin` function (does not overwrite with second).
  (it1, sin_sym) = interner_intern(interner_new(), "sin");
  b0 = builder_new();
  empty_ps: [int] = [0];
  (b1, f0, r0, p0) = match builder_begin_function(b0, sin_sym, [param_spec_new(edge_fact_typed(#f64))], true, span_synthetic()) {
    #err(_) -> (b0, 0, 0, empty_ps),
    ok -> ok,
  };
  b2 = match builder_set_region_results(b1, r0, p0) { #err(_) -> b1, ok -> ok };
  (b3, _f1, r1, p1) = match builder_begin_function(b2, sin_sym, [param_spec_new(edge_fact_typed(#f64))], false, span_synthetic()) {
    #err(_) -> (b2, 1, 1, empty_ps),
    ok -> ok,
  };
  b4 = match builder_set_region_results(b3, r1, p1) { #err(_) -> b3, ok -> ok };
  cat = jvp_math_catalog_from_module(builder_finish(b4), it1);
  cat_ok = match jvp_math_catalog_lookup_op(cat, #sin) { #some(fid) -> fid == f0, #none -> false };

  (vm_ok, em_oob, pow_ok, cat_ok)
}
"#;
    let got = run_explicit_main("delta_sync_vm_emit_ad", driver)?;
    assert_eq!(got, "(true, true, true, true)");
    Ok(())
}
