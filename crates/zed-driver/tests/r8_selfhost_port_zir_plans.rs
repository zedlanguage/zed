//! Rust-to-Zed differential parity for `zed/selfhost/zir/` algebraic and lowering plan subsystems:
//! hierarchical layouts & GF(2) swizzles, static & dynamic patch/splice evaluation/lowering/VM,
//! prefix scans, and constant-stack Euler-tour recursion plans.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zir/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zir/glues.rs"]
mod glues;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_zir/helpers.rs"]
mod helpers;

use std::collections::{BTreeMap, BTreeSet};

use corpus::{Oracle, bytes_val, hex};
use glues::{
    PATCH_DYN_REF_DEFS, PATCH_DYN_REF_IMPORTS, PATCH_INTERP_DEFS, PATCH_INTERP_IMPORTS,
    PATCH_LOWER_DEFS, PATCH_LOWER_IMPORTS, PATCH_PRES_DEFS, PATCH_REF_DEFS, PATCH_REF_IMPORTS,
    SPLICE_LOWER_DEFS, SPLICE_LOWER_IMPORTS,
};
use helpers::TestRes;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::Span;
use zed_zir::layout::{
    LayoutDim, LayoutDimVar, LayoutMode, LayoutSwizzle, LayoutTransformKind, SwizzleSpec,
    ZirLayout, blocked_product, certify_layout, coalesce, complement, compose, distribute,
    eval_layout_linear_index, eval_layout_offset, logical_divide, remap_transpose, tile,
    verify_grid_bijection_equiv, verify_grid_injective, zipped_divide,
};
use zed_zir::{
    AssociativeCombiner, AtomicCombiner, DynamicDeltaEntry, DynamicPatchSpec, EulerFieldVal,
    EulerMemberSpec, EulerScalar, EulerSlotKind, EulerTreeArena, EulerVariantSpec, ExtInt,
    PatchDomainPrune, PatchEditKind, PatchEditSpec, PatchEvalAtoms, PatchEvalInput,
    PatchEvalResult, PatchEvalVal, PatchKeyPresence, PatchOpKind, PatchPlan, PatchTargetKind,
    PatchUpdateOp, ScanAlgebraicProof, ScanDirection, ScanExecutionStrategy, ScanIdentity,
    ScanMonoidOp, ScanPlan, ScanScalarCarrier, ScanSemiring, SemiringMatrix, SplicePlan, ZirModule,
    ZirRecFoldOp, ZirRecMapOp, ZirType, blelloch_scan_monoid, compose_matrix, decode_patch_plan,
    encode_binary, encode_patch_plan, encode_splice_plan, eval_dynamic_patch_plan,
    eval_euler_fold_with_stats, eval_euler_map, eval_fused_map_fold,
    eval_lowered_dynamic_patch_zir, eval_lowered_patch_zir, eval_patch_plan,
    lower_patch_plan_to_zir, lower_rec_fold_to_zir, lower_rec_map_to_zir, lower_scan_plan_to_zir,
    lower_splice_plan_to_zir, matrix_identity, sequential_scan_monoid, validate_patch_plan,
};

fn glue(imports: &str, defs: &str) -> String {
    format!(
        "//! Plan differential probes for the `zir` port.\n{imports}\n{defs}\n\
         /// Entry point required by the workspace loader.\nmain() -> int {{\n  1\n}}\n"
    )
}

const LAYOUT_IMPORTS: &str = r#"
import num.error.{int_dec_str};
import num.int.convert.{U64_MAX};
import zir.layout.combinators.{complement, logical_divide, zipped_divide};
import zir.layout.combinators_compose.{coalesce, compose};
import zir.layout.core.{ZirLayout, zir_layout_eq, zir_layout_new, zir_layout_with_swizzle};
import zir.layout.core_ops.{zir_layout_cosize, zir_layout_digest};
import zir.layout.dim.{LayoutDim, layout_dim_from_usize, layout_dim_show, layout_dim_var};
import zir.layout.eval.{
  eval_layout_linear_index,
  eval_layout_offset,
  verify_grid_bijection_equiv,
  verify_grid_injective,
};
import zir.layout.mode.{layout_mode_leaf, layout_mode_tuple};
import zir.layout.product.{blocked_product, distribute, remap_transpose, tile};
import zir.layout.swizzle.{
  layout_swizzle_apply,
  layout_swizzle_apply_int,
  layout_swizzle_apply_inverse,
  layout_swizzle_from_spec,
  swizzle_spec_new,
};
import zir.layout.witness.{certify_layout};
"#;

const LAYOUT_DEFS: &str = r#"
/// Comma-separated decimal rendering of [xs].
ints_s(xs: [int]) -> Utf8String = loop i {
  initial .out = "";
  while i < xs.len;
  out' = out ++ int_dec_str(xs[i] else #outOfBounds -> 0) ++ ",";
}.out;

/// Exercises layout combinators, cosize, GF(2) swizzles (incl. u64::MAX), and Wave-2A witness rules.
probe_layout() -> Utf8String = {
  d = (n: int) -> layout_dim_from_usize(n);
  lf = (s: int, st: int) -> layout_mode_leaf(d(s), d(st));
  m = zir_layout_new(layout_mode_tuple([lf(4, 1), lf(4, 4)]));
  t = zir_layout_new(lf(2, 1));
  env: int ->? int = Map();
  co = match coalesce(m) { #err(_) -> "err", l -> layout_dim_show(match zir_layout_cosize(l) { #err(_) -> d(0), x -> x }) ++ ":" ++ zir_layout_digest(l).to_hex };
  div_s = match logical_divide(m, t) { #err(_) -> "err", l -> match verify_grid_injective(l, env, 64) { #err(_) -> "ni", xs -> ints_s(xs) } };
  zd = match zipped_divide(m, [t, t]) { #err(_) -> "err", l -> match verify_grid_bijection_equiv(m, l, env, 64, false) { #err(_) -> "ne", #ok -> "eq" } };
  comp = match complement(t, d(16)) { #err(_) -> "err", c -> match compose(m, c) { #err(_) -> "ce", l -> int_dec_str(match eval_layout_linear_index(l, 3, env) { #err(_) -> -1, x -> x }) } };
  bp = match blocked_product(t, zir_layout_new(lf(4, 1))) { #err(_) -> "err", l -> int_dec_str(match eval_layout_offset(l, [1, 2], env) { #err(_) -> -1, x -> x }) };
  ti = match tile(m, [d(2), d(2)]) { #err(_) -> "err", l -> if zir_layout_eq(l, l) then "ok" else "ne" };
  di = match distribute(m, [d(2), d(2)]) { #err(_) -> "err", l -> match verify_grid_injective(l, env, 64) { #err(_) -> "ni", xs -> int_dec_str(xs.len) } };
  tr = match remap_transpose(m, [1, 0]) { #err(_) -> "err", l -> match certify_layout(l, #axisPermutation([1, 0])) { #err(_) -> "ce", c -> c.digest.to_hex } };
  sw_str = match swizzle_spec_new(2, 0, 2, 4) {
    #err(_) -> "se",
    sp -> match layout_swizzle_from_spec(sp) {
      #err(_) -> "fe",
      sw -> {
        sm = zir_layout_with_swizzle(m, sw);
        c_hex = match certify_layout(sm, #storageLayout) { #err(_) -> "ce", c -> c.digest.to_hex };
        rt = layout_swizzle_apply_inverse(sw, layout_swizzle_apply(sw, 13));
        hi_ok = match layout_swizzle_apply_int(sw, U64_MAX) { #err(_) -> "err", v -> int_dec_str(v) };
        c_hex ++ ":" ++ int_dec_str(rt) ++ ":" ++ hi_ok
      },
    },
  };
  // Wave-2A: symbolic stride with unbound variable fails closed; single symbolic stride yields AffineRank(1, 1).
  v0 = layout_dim_var(0);
  v1 = layout_dim_var(1);
  vanish = match certify_layout(zir_layout_new(layout_mode_leaf(d(4), v1)), #storageLayout) { #err(#nonInjectiveStride(_)) -> "rej", _ -> "acc" };
  sym1 = match certify_layout(zir_layout_new(layout_mode_leaf(v0, v0)), #storageLayout) { #err(_) -> "err", c -> c.digest.to_hex };
  co ++ "|" ++ div_s ++ "|" ++ zd ++ "|" ++ comp ++ "|" ++ bp ++ "|" ++ ti ++ "|" ++ di ++ "|" ++ tr ++ "|" ++ sw_str ++ "|" ++ vanish ++ "|" ++ sym1
};
"#;

#[test]
fn differential_layout_swizzle_and_certify() -> TestRes {
    let o = Oracle::compile("layout", &glue(LAYOUT_IMPORTS, LAYOUT_DEFS))?;
    let d = LayoutDim::from_usize;
    let lf = |s, st| LayoutMode::leaf(d(s), d(st));
    let m = ZirLayout::new(LayoutMode::tuple(vec![lf(4, 1), lf(4, 4)]));
    let t = ZirLayout::new(lf(2, 1));
    let env: FastHashMap<LayoutDimVar, Int> = FastHashMap::default();
    let coal = coalesce(&m)?;
    let co = format!("{}:{}", coal.cosize()?, coal.digest().to_hex());
    let div_xs = verify_grid_injective(&logical_divide(&m, &t)?, &env, 64)?;
    let div: String = div_xs.iter().map(|x| format!("{x},")).collect();
    verify_grid_bijection_equiv(
        &m,
        &zipped_divide(&m, &[t.clone(), t.clone()])?,
        &env,
        64,
        false,
    )?;
    let comp =
        eval_layout_linear_index(&compose(&m, &complement(&t, &d(16))?)?, &Int::from(3), &env)?;
    let bp = eval_layout_offset(
        &blocked_product(&t, &ZirLayout::new(lf(4, 1)))?,
        &[Int::from(1), Int::from(2)],
        &env,
    )?;
    let _ti = tile(&m, &[d(2), d(2)])?;
    let di = verify_grid_injective(&distribute(&m, &[d(2), d(2)])?, &env, 64)?.len();
    let tr = certify_layout(
        &remap_transpose(&m, &[1, 0])?,
        LayoutTransformKind::AxisPermutation(vec![1, 0]),
    )?
    .digest
    .to_hex();
    let sw = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 4)?)?;
    let sw_hex = certify_layout(
        &m.clone().with_swizzle(sw.clone()),
        LayoutTransformKind::StorageLayout,
    )?
    .digest
    .to_hex();
    let rt = sw.apply_inverse(sw.apply(13));
    let hi = sw.apply_int(&Int::from(u64::MAX))?;
    let v0 = LayoutDim::var(LayoutDimVar(0));
    let v1 = LayoutDim::var(LayoutDimVar(1));
    let vanish = if certify_layout(
        &ZirLayout::new(LayoutMode::leaf(d(4), v1)),
        LayoutTransformKind::StorageLayout,
    )
    .is_err()
    {
        "rej"
    } else {
        "acc"
    };
    let sym1 = certify_layout(
        &ZirLayout::new(LayoutMode::leaf(v0.clone(), v0)),
        LayoutTransformKind::StorageLayout,
    )?
    .digest
    .to_hex();
    let want = format!("{co}|{div}|eq|{comp}|{bp}|ok|{di}|{tr}|{sw_hex}:{rt}:{hi}|{vanish}|{sym1}");
    assert_eq!(o.call_str("probe_layout", &[])?, want);
    Ok(())
}

fn rust_pres_s(r: &PatchEvalResult) -> String {
    let pval = |v: &PatchEvalVal| match v {
        PatchEvalVal::Int(x) => format!("i{x}"),
        PatchEvalVal::Atom(a) => format!("a{a}"),
    };
    match r {
        PatchEvalResult::Map(m) => {
            let s: String = m.iter().map(|(k, v)| format!("{k}={};", pval(v))).collect();
            format!("M:{s}")
        }
        PatchEvalResult::RankArray(xs) => {
            let s: String = xs.iter().map(|v| format!("{},", pval(v))).collect();
            format!("R:{s}")
        }
        PatchEvalResult::Seq(xs) => {
            let s: String = xs
                .iter()
                .map(|(k, v)| format!("{k}:{};", pval(v)))
                .collect();
            format!("S:{s}")
        }
        PatchEvalResult::FunctionOverlay(fo) => {
            let s: String = [1i64, 50, 99]
                .into_iter()
                .map(|k| match fo.eval_at(k) {
                    Err(_) => format!("{k}=err;"),
                    Ok(None) => format!("{k}=none;"),
                    Ok(Some(pv)) => format!("{k}={};", pval(&pv)),
                })
                .collect();
            format!("F:{s}")
        }
        PatchEvalResult::OutOfBounds(a) => format!("OOB:{a}"),
        PatchEvalResult::MissingOrigin(a) => format!("MISS:{a}"),
    }
}

fn rust_patch_input(kind: i64) -> PatchEvalInput {
    match kind {
        0 => PatchEvalInput::Map(BTreeMap::from([
            (1, PatchEvalVal::Int(10)),
            (2, PatchEvalVal::Int(20)),
        ])),
        1 => PatchEvalInput::RankArray(vec![
            PatchEvalVal::Int(10),
            PatchEvalVal::Int(20),
            PatchEvalVal::Int(30),
        ]),
        2 => PatchEvalInput::Seq(vec![(10, PatchEvalVal::Int(1)), (20, PatchEvalVal::Int(2))]),
        _ => PatchEvalInput::FunctionOverride {
            base: BTreeMap::from([(1, PatchEvalVal::Int(5))]),
            divergent_keys: BTreeSet::from([99]),
        },
    }
}

fn make_static_patch_cases(int: &Interner) -> [(&'static str, Vec<u8>, bool, i64, PatchPlan); 4] {
    let dp_map = PatchDomainPrune {
        may_emit_exists: true,
        may_emit_missing: true,
        may_emit_oob: false,
    };
    let dp_rank = PatchDomainPrune {
        may_emit_exists: false,
        may_emit_missing: false,
        may_emit_oob: true,
    };
    let dp_seq = PatchDomainPrune {
        may_emit_exists: false,
        may_emit_missing: true,
        may_emit_oob: false,
    };
    let map_plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        dp_map,
        vec![
            PatchEditSpec::insert(0, 1, 0, 99, PatchKeyPresence::Dynamic),
            PatchEditSpec::update(
                1,
                2,
                0,
                PatchUpdateOp::AddConst(5),
                PatchKeyPresence::Dynamic,
            ),
            PatchEditSpec::set(2, 3, 0, 30, PatchKeyPresence::Dynamic),
        ],
        None,
        Span::synthetic(),
        int,
    );
    let rank_splice = SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        None,
        dp_rank,
        vec![
            PatchEditSpec::set(0, 0, 0, 11, PatchKeyPresence::Dynamic),
            PatchEditSpec::insert(1, 1, 1, 15, PatchKeyPresence::Dynamic),
            PatchEditSpec::delete(2, 2, 2, PatchKeyPresence::Dynamic),
        ],
        None,
        Span::synthetic(),
        int,
    );
    let seq_splice = SplicePlan::new(
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        dp_seq,
        vec![
            PatchEditSpec::seq_insert(0, 10, 0, 9, 15, PatchKeyPresence::Dynamic),
            PatchEditSpec::update(
                1,
                20,
                0,
                PatchUpdateOp::AddConst(3),
                PatchKeyPresence::Dynamic,
            ),
        ],
        None,
        Span::synthetic(),
        int,
    );
    let fn_plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::FunctionOverride,
        ZirType::Int,
        ZirType::Int,
        None,
        dp_map,
        vec![
            PatchEditSpec::update(
                0,
                1,
                0,
                PatchUpdateOp::AddConst(4),
                PatchKeyPresence::Dynamic,
            ),
            PatchEditSpec::set(1, 99, 0, 77, PatchKeyPresence::Dynamic),
        ],
        None,
        Span::synthetic(),
        int,
    );
    [
        ("map", encode_patch_plan(&map_plan, int), false, 0, map_plan),
        (
            "rank_splice",
            encode_splice_plan(&rank_splice, int),
            true,
            1,
            rank_splice.inner,
        ),
        (
            "seq_splice",
            encode_splice_plan(&seq_splice, int),
            true,
            2,
            seq_splice.inner,
        ),
        ("fn_ov", encode_patch_plan(&fn_plan, int), false, 3, fn_plan),
    ]
}

fn make_dyn_patch_plan(int: &Interner) -> (PatchPlan, Vec<u8>, [DynamicDeltaEntry; 3]) {
    let dp_map = PatchDomainPrune {
        may_emit_exists: true,
        may_emit_missing: true,
        may_emit_oob: false,
    };
    let mut spec = DynamicPatchSpec::new(zed_zir::ValueId(0));
    spec.max_dynamic_edits = Some(2);
    spec.may_contain_insert = true;
    let mut dyn_plan = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        dp_map,
        Vec::new(),
        None,
        Span::synthetic(),
        int,
    );
    dyn_plan.dynamic_delta = Some(spec);
    dyn_plan.digest = dyn_plan.compute_digest(int);
    let wire = encode_patch_plan(&dyn_plan, int);
    let deltas = [
        DynamicDeltaEntry {
            key: 1,
            kind: PatchEditKind::Insert,
            value: 99,
        },
        DynamicDeltaEntry {
            key: 0,
            kind: PatchEditKind::Set,
            value: 42,
        },
        DynamicDeltaEntry {
            key: 10,
            kind: PatchEditKind::Set,
            value: 7,
        },
    ];
    (dyn_plan, wire, deltas)
}

#[test]
fn differential_patch_codec_and_ref_eval() -> TestRes {
    let o = Oracle::compile(
        "patch_ref",
        &glue(
            PATCH_REF_IMPORTS,
            &format!("{PATCH_PRES_DEFS}{PATCH_REF_DEFS}"),
        ),
    )?;
    let int = Interner::new();
    let atoms = PatchEvalAtoms::canonical();
    for (name, wire, is_splice, kind, plan) in make_static_patch_cases(&int) {
        let ev = rust_pres_s(&eval_patch_plan(&plan, &rust_patch_input(kind), atoms)?);
        let want = format!("{}|{ev}", hex(&wire));
        let args = [
            bytes_val(&wire),
            Value::Bool(is_splice),
            Value::Int(Int::from(kind)),
        ];
        assert_eq!(
            o.call("probe_patch_ref", &args)?,
            Value::Str(want),
            "[{name}]"
        );
    }
    Ok(())
}

fn check_patch_lower_case(tag: &str, kind: i64, plan: &PatchPlan, int: &Interner) -> TestRes {
    let o = Oracle::compile_fast(tag, &glue(PATCH_LOWER_IMPORTS, PATCH_LOWER_DEFS))?;
    let mut m = ZirModule::new();
    let mut i2 = int.clone();
    let b = lower_patch_plan_to_zir(&mut m, plan, &mut i2)?;
    let want = format!("{}|{}|{}", b.digest.to_hex(), m.funcs.len(), m.nodes.len());
    assert_eq!(
        o.call("probe_patch_lower", &[Value::Int(Int::from(kind))])?,
        Value::Str(want),
        "[{tag}]"
    );
    Ok(())
}

fn check_splice_lower_case(tag: &str, kind: i64, plan: PatchPlan, int: &Interner) -> TestRes {
    let o = Oracle::compile_fast(tag, &glue(SPLICE_LOWER_IMPORTS, SPLICE_LOWER_DEFS))?;
    let mut m = ZirModule::new();
    let mut i2 = int.clone();
    let b = lower_splice_plan_to_zir(&mut m, &SplicePlan { inner: plan }, &mut i2)?;
    let want = format!("{}|{}|{}", b.digest.to_hex(), m.funcs.len(), m.nodes.len());
    assert_eq!(
        o.call("probe_splice_lower", &[Value::Int(Int::from(kind))])?,
        Value::Str(want),
        "[{tag}]"
    );
    Ok(())
}

#[test]
fn differential_patch_lower_map() -> TestRes {
    let int = Interner::new();
    let (_, _, _, _, plan) = make_static_patch_cases(&int)
        .into_iter()
        .find(|(n, ..)| *n == "map")
        .ok_or("missing map")?;
    check_patch_lower_case("patch_lo_map", 0, &plan, &int)
}

#[test]
fn differential_patch_lower_fn_overlay() -> TestRes {
    let int = Interner::new();
    let (_, _, _, _, plan) = make_static_patch_cases(&int)
        .into_iter()
        .find(|(n, ..)| *n == "fn_ov")
        .ok_or("missing fn_ov")?;
    check_patch_lower_case("patch_lo_fn", 1, &plan, &int)
}

#[test]
fn differential_patch_lower_dynamic() -> TestRes {
    let int = Interner::new();
    let (dyn_plan, _, _) = make_dyn_patch_plan(&int);
    check_patch_lower_case("patch_lo_dyn", 2, &dyn_plan, &int)
}

#[test]
fn differential_splice_lower_rank() -> TestRes {
    let int = Interner::new();
    let (_, _, _, _, plan) = make_static_patch_cases(&int)
        .into_iter()
        .find(|(n, ..)| *n == "rank_splice")
        .ok_or("missing rank_splice")?;
    check_splice_lower_case("splice_lo_rank", 0, plan, &int)
}

#[test]
fn differential_splice_lower_seq() -> TestRes {
    let int = Interner::new();
    let (_, _, _, _, plan) = make_static_patch_cases(&int)
        .into_iter()
        .find(|(n, ..)| *n == "seq_splice")
        .ok_or("missing seq_splice")?;
    check_splice_lower_case("splice_lo_seq", 1, plan, &int)
}

#[test]
fn differential_patch_dynamic_ref_and_wave2a_bounds() -> TestRes {
    let o = Oracle::compile(
        "patch_dyn_ref",
        &glue(
            PATCH_DYN_REF_IMPORTS,
            &format!("{PATCH_PRES_DEFS}{PATCH_DYN_REF_DEFS}"),
        ),
    )?;
    let int = Interner::new();
    let atoms = PatchEvalAtoms::canonical();
    let (dyn_plan, dyn_wire, all_deltas) = make_dyn_patch_plan(&int);
    let dyn_inp = PatchEvalInput::Map(BTreeMap::from([(1, PatchEvalVal::Int(5))]));
    for n_edits in [2usize, 3] {
        let delta = &all_deltas[..n_edits];
        let want = eval_dynamic_patch_plan(
            &dyn_plan,
            &dyn_inp,
            delta,
            |a, b| PatchEvalVal::Int(a + b),
            atoms,
        )
        .map_or_else(|_| "ev_err".to_owned(), |r| rust_pres_s(&r));
        let args = [bytes_val(&dyn_wire), Value::Int(Int::from(n_edits as i64))];
        assert_eq!(
            o.call("probe_dyn_ref", &args)?,
            Value::Str(want),
            "[dyn_ref n={n_edits}]"
        );
    }
    // Wave-2A: keys_statically_in_domain = true STILL cannot prune #exists when may_contain_insert = true.
    let mut bad_spec = dyn_plan.dynamic_delta.ok_or("no spec")?;
    bad_spec.keys_statically_in_domain = true;
    let mut bad_dyn = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune::pruned_all(),
        Vec::new(),
        None,
        Span::synthetic(),
        &int,
    );
    bad_dyn.dynamic_delta = Some(bad_spec);
    bad_dyn.digest = bad_dyn.compute_digest(&int);
    assert!(validate_patch_plan(&bad_dyn).is_err());
    let bad_wire = encode_patch_plan(&bad_dyn, &int);
    assert!(decode_patch_plan(&bad_wire, &mut Interner::new()).is_err());
    let args = [bytes_val(&bad_wire), Value::Int(Int::from(1i64))];
    assert_eq!(
        o.call("probe_dyn_ref", &args)?,
        Value::Str("dec_err".to_owned())
    );
    Ok(())
}

#[test]
fn differential_patch_interp_static_and_dynamic() -> TestRes {
    let o = Oracle::compile(
        "patch_interp",
        &glue(
            PATCH_INTERP_IMPORTS,
            &format!("{PATCH_PRES_DEFS}{PATCH_INTERP_DEFS}"),
        ),
    )?;
    let int = Interner::new();
    let atoms = PatchEvalAtoms::canonical();
    for (name, wire, is_splice, kind, plan) in make_static_patch_cases(&int) {
        let mut m = ZirModule::new();
        let mut i2 = int.clone();
        let b = if is_splice {
            lower_splice_plan_to_zir(&mut m, &SplicePlan { inner: plan }, &mut i2)?
        } else {
            lower_patch_plan_to_zir(&mut m, &plan, &mut i2)?
        };
        let want = rust_pres_s(&eval_lowered_patch_zir(
            &m,
            &b,
            &rust_patch_input(kind),
            atoms,
        )?);
        let m_wire = encode_binary(&m, &i2)?;
        let args = [
            bytes_val(&wire),
            bytes_val(&m_wire),
            Value::Bool(is_splice),
            Value::Int(Int::from(i64::from(b.driver_fn.0))),
            Value::Int(Int::from(kind)),
            Value::Int(Int::from(0i64)),
        ];
        assert_eq!(
            o.call("probe_patch_interp", &args)?,
            Value::Str(want),
            "[interp {name}]"
        );
    }
    let (dyn_plan, dyn_wire, all_deltas) = make_dyn_patch_plan(&int);
    let dyn_inp = PatchEvalInput::Map(BTreeMap::from([(1, PatchEvalVal::Int(5))]));
    let mut m = ZirModule::new();
    let mut i2 = int.clone();
    let b = lower_patch_plan_to_zir(&mut m, &dyn_plan, &mut i2)?;
    let m_wire = encode_binary(&m, &i2)?;
    for n_edits in [2usize, 3] {
        let delta = &all_deltas[..n_edits];
        let want = eval_lowered_dynamic_patch_zir(&m, &b, &dyn_inp, delta, atoms)
            .map_or_else(|_| "vm_err".to_owned(), |r| rust_pres_s(&r));
        let args = [
            bytes_val(&dyn_wire),
            bytes_val(&m_wire),
            Value::Bool(false),
            Value::Int(Int::from(i64::from(b.driver_fn.0))),
            Value::Int(Int::from(0i64)),
            Value::Int(Int::from(n_edits as i64)),
        ];
        assert_eq!(
            o.call("probe_patch_interp", &args)?,
            Value::Str(want),
            "[interp dyn n={n_edits}]"
        );
    }
    Ok(())
}

const SCAN_IMPORTS: &str = r#"
import intern.interner.{interner_new};
import num.error.{int_dec_str};
import zir.scan.{scan_plan_new, scan_plan_verify_digest};
import zir.scan_eval.{ext_int_as_finite, ext_int_finite};
import zir.scan_eval_matrix.{compose_matrix, matrix_identity, semiring_matrix_get, semiring_matrix_new};
import zir.scan_eval_monoid.{ScanEvalValue, blelloch_scan_monoid, sequential_scan_monoid};
import zir.scan_lower.{lower_scan_plan_to_zir, scan_lowered_ir_verify_digest};
import zir.scan_plan.{ScanAlgebraicProof};
import zir.scan_validate.{validate_scan_plan};
"#;

const SCAN_DEFS: &str = r#"
/// Exercises ScanPlan validation, Blelloch vs sequential monoid & matrix scan, and RVSDG lowering.
probe_scan() -> Utf8String = {
  laws = ScanAlgebraicProof(
    associative: true,
    commutative: true,
    idempotent: false,
    has_identity: true,
    monotone_non_decreasing: false,
    strictly_increasing: false,
  );
  plan = scan_plan_new(#inclusive, #single(#directMonoid(#add, #int)), #blellochParallel, #intZero, laws);
  v_ok = match validate_scan_plan(plan) { #ok -> "ok", #err(_) -> "err" };
  d_ok = if scan_plan_verify_digest(plan) then "1" else "0";
  (l_res, it2) = lower_scan_plan_to_zir(plan, interner_new());
  l_str = match l_res {
    #err(_) -> "lo_err",
    #ok(ir) -> if scan_lowered_ir_verify_digest(ir, it2) then ir.digest.to_hex else "bad_d",
  };
  xs: [ScanEvalValue] = [#int(3), #int(1), #int(4), #int(1), #int(5)];
  add_op = (a: ScanEvalValue, b: ScanEvalValue) -> match (a, b) { (#int(x), #int(y)) -> #int(x + y), _ -> a };
  (bp, bt) = blelloch_scan_monoid(#inclusive, xs, #int(0), add_op);
  (sp, st) = sequential_scan_monoid(#inclusive, xs, #int(0), add_op);
  b_s = loop i {
    initial .out = "";
    while i < bp.len;
    out' = out ++ match bp[i] { #int(v) -> int_dec_str(v), _ -> "?" } ++ ",";
  }.out;
  eq_tot = match (bt, st) { (#int(a), #int(b)) -> if a == b && bp.len == sp.len then int_dec_str(a) else "ne", _ -> "ne" };
  id2 = matrix_identity(2, #addMul);
  m_c = match semiring_matrix_new(2, [ext_int_finite(2), ext_int_finite(1), ext_int_finite(0), ext_int_finite(1)]) {
    #none -> "err",
    #some(m) -> match semiring_matrix_get(compose_matrix(#addMul, id2, m), 0, 0) {
      #some(v) -> match ext_int_as_finite(v) { #some(n) -> int_dec_str(match n.repr { #small(x) -> x, #big(_, _) -> -1 }), #none -> "inf" },
      #none -> "oob",
    },
  };
  v_ok ++ "|" ++ d_ok ++ "|" ++ plan.digest.to_hex ++ "|" ++ l_str ++ "|" ++ b_s ++ "|" ++ eq_tot ++ "|" ++ m_c
};
"#;

#[test]
fn differential_scan_eval_and_lower() -> TestRes {
    let o = Oracle::compile("scan", &glue(SCAN_IMPORTS, SCAN_DEFS))?;
    let laws = ScanAlgebraicProof {
        associative: true,
        commutative: true,
        idempotent: false,
        has_identity: true,
        monotone_non_decreasing: false,
        strictly_increasing: false,
    };
    let plan = ScanPlan::new(
        ScanDirection::Inclusive,
        AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
            op: ScanMonoidOp::Add,
            carrier: ScanScalarCarrier::Int,
        }),
        ScanExecutionStrategy::BlellochParallel,
        ScanIdentity::IntZero,
        laws,
    );
    let mut int = Interner::new();
    let ir = lower_scan_plan_to_zir(&plan, &mut int)?;
    assert!(ir.verify_digest(&int));
    let xs = [3i64, 1, 4, 1, 5];
    let (bp, bt) = blelloch_scan_monoid(ScanDirection::Inclusive, &xs, 0i64, |a, b| a + b);
    let (sp, st) = sequential_scan_monoid(ScanDirection::Inclusive, &xs, 0i64, |a, b| a + b);
    assert_eq!((&bp, bt), (&sp, st));
    let b_s: String = bp.iter().map(|v| format!("{v},")).collect();
    let id2 = matrix_identity(2, ScanSemiring::AddMul);
    let m = SemiringMatrix::new(
        2,
        vec![
            ExtInt::Finite(Int::from(2)),
            ExtInt::Finite(Int::from(1)),
            ExtInt::Finite(Int::from(0)),
            ExtInt::Finite(Int::from(1)),
        ],
    )
    .ok_or("mat")?;
    let prod = compose_matrix(ScanSemiring::AddMul, &id2, &m);
    let cell = prod.get(0, 0).and_then(|v| v.as_finite()).ok_or("cell")?;
    let want = format!(
        "ok|1|{}|{}|{b_s}|{bt}|{cell}",
        plan.digest.to_hex(),
        ir.digest.to_hex()
    );
    assert_eq!(o.call_str("probe_scan", &[])?, want);
    Ok(())
}

const REC_IMPORTS: &str = r#"
import intern.interner.{SymId, interner_intern, interner_new};
import num.error.{int_dec_str};
import zir.rec.{
  euler_lowered_has_zero_recursive_calls,
  euler_lowered_verify_digest,
  euler_tour_plan_new_fold,
  euler_tour_plan_new_map,
  lower_rec_fold_to_zir,
  lower_rec_map_to_zir,
};
import zir.rec.eval.{eval_euler_fold_with_stats, eval_euler_map, eval_fused_map_fold};
import zir.rec.eval_arena.{
  EulerScalar,
  euler_arena_new,
  euler_arena_try_alloc,
};
import zir.rec.types.{EulerMemberSpec, EulerVariantSpec, ZirRecFoldOp, ZirRecMapOp};
"#;

const REC_DEFS: &str = r#"
/// Exercises Euler-tour fold/map lowering, fused map-fold evaluation, and Wave-2A child checks.
probe_rec() -> Utf8String = {
  (it1, tree_s) = interner_intern(interner_new(), "Tree");
  (it2, leaf_s) = interner_intern(it1, "leaf");
  (it3, br_s) = interner_intern(it2, "branch");
  (it4, pa_s) = interner_intern(it3, "A");
  f_mem = EulerMemberSpec(
    name: tree_s,
    variants: [
      EulerVariantSpec(tag: leaf_s, slots: [#scalarPayload(#int)]),
      EulerVariantSpec(tag: br_s, slots: [#recursiveChild(0), #recursiveChild(0)]),
    ],
    result_ty: #int,
  );
  f_op = ZirRecFoldOp(root_member: 0, members: [f_mem], parallel_independent_children: true, fused_map_params: []);
  m_mem = EulerMemberSpec(
    name: tree_s,
    variants: [
      EulerVariantSpec(tag: leaf_s, slots: [#mappedParam(MappedParamSlot(param: pa_s, src_ty: #int, dst_ty: #int))]),
      EulerVariantSpec(tag: br_s, slots: [#recursiveChild(0), #recursiveChild(0)]),
    ],
    result_ty: #unknown,
  );
  m_op = ZirRecMapOp(root_member: 0, members: [m_mem], mapped_params: [pa_s], parallel_independent_children: true);
  (fr, it5) = lower_rec_fold_to_zir(f_op, it4);
  f_hex = match fr {
    #err(_) -> "ferr",
    #ok(ir) -> if euler_lowered_verify_digest(ir, it5) && euler_lowered_has_zero_recursive_calls(ir) then ir.digest.to_hex else "fbad",
  };
  (mr, it6) = lower_rec_map_to_zir(m_op, it5);
  m_hex = match mr {
    #err(_) -> "merr",
    #ok(ir) -> if euler_lowered_verify_digest(ir, it6) && euler_lowered_has_zero_recursive_calls(ir) then ir.digest.to_hex else "mbad",
  };
  ev_str = match euler_tour_plan_new_fold(f_op, it4) {
    #err(_) -> "fp_err",
    #ok(fplan) -> match euler_tour_plan_new_map(m_op, it4) {
      #err(_) -> "mp_err",
      #ok(mplan) -> match euler_arena_try_alloc(euler_arena_new(), 0, leaf_s, [#scalar(#int(3))]) {
        #err(_) -> "a0",
        (a1, l0) -> match euler_arena_try_alloc(a1, 0, leaf_s, [#scalar(#int(7))]) {
          #err(_) -> "a1",
          (a2, l1) -> match euler_arena_try_alloc(a2, 0, br_s, [#child(l0), #child(l1)]) {
            #err(_) -> "a2",
            (a3, root) -> {
              alg = (_mi: int, tag: SymId, scs: [EulerScalar], kids: [int]) -> if tag.raw == leaf_s.raw {
                match scs[0] { #int(v) -> v, _ -> 0 }
              } else { (kids[0] else #outOfBounds -> 0) + (kids[1] else #outOfBounds -> 0) };
              dbl = (_p: SymId, s: EulerScalar) -> match s { #int(v) -> #int(v * 2), _ -> s };
              fs = match eval_euler_fold_with_stats(fplan, a3, root, alg) {
                #err(_) -> "fe",
                (v, st) -> int_dec_str(v) ++ ":" ++ int_dec_str(st.nodes_visited),
              };
              ms = match eval_euler_map(mplan, a3, root, dbl) {
                #err(_) -> "me",
                (ma, mroot) -> match eval_euler_fold_with_stats(fplan, ma, mroot, alg) {
                  #err(_) -> "mfe",
                  (v, _) -> int_dec_str(v),
                },
              };
              fused = match eval_fused_map_fold(mplan, a3, root, dbl, alg) { #err(_) -> "fuse", v -> int_dec_str(v) };
              // Wave-2A: reject forward child on try_alloc and shared child on run_euler_tour.
              fwd = match euler_arena_try_alloc(a3, 0, br_s, [#child(99), #child(l0)]) { #err(_) -> "rej", _ -> "acc" };
              shared = match euler_arena_try_alloc(a3, 0, br_s, [#child(l0), #child(l0)]) {
                #err(_) -> "ae",
                (a4, sroot) -> match eval_euler_fold_with_stats(fplan, a4, sroot, alg) { #err(_) -> "rej", _ -> "acc" },
              };
              fs ++ "|" ++ ms ++ "|" ++ fused ++ "|" ++ fwd ++ "|" ++ shared
            },
          },
        },
      },
    },
  };
  f_hex ++ "|" ++ m_hex ++ "|" ++ ev_str
};
"#;

#[test]
fn differential_rec_euler_eval_and_lower() -> TestRes {
    let o = Oracle::compile(
        "rec",
        &glue(
            &format!("{REC_IMPORTS}import zir.rec.types.{{MappedParamSlot}};\n"),
            REC_DEFS,
        ),
    )?;
    let mut it = Interner::new();
    let tree_s = it.intern("Tree");
    let leaf_s = it.intern("leaf");
    let br_s = it.intern("branch");
    let pa_s = it.intern("A");
    let f_op = ZirRecFoldOp {
        root_member: 0,
        members: vec![EulerMemberSpec {
            name: tree_s,
            variants: vec![
                EulerVariantSpec {
                    tag: leaf_s,
                    slots: vec![EulerSlotKind::ScalarPayload(ZirType::Int)],
                },
                EulerVariantSpec {
                    tag: br_s,
                    slots: vec![
                        EulerSlotKind::RecursiveChild { member_idx: 0 },
                        EulerSlotKind::RecursiveChild { member_idx: 0 },
                    ],
                },
            ],
            result_ty: ZirType::Int,
        }],
        parallel_independent_children: true,
        fused_map_params: Vec::new(),
    };
    let m_op = ZirRecMapOp {
        root_member: 0,
        members: vec![EulerMemberSpec {
            name: tree_s,
            variants: vec![
                EulerVariantSpec {
                    tag: leaf_s,
                    slots: vec![EulerSlotKind::MappedParam {
                        param: pa_s,
                        src_ty: ZirType::Int,
                        dst_ty: ZirType::Int,
                    }],
                },
                EulerVariantSpec {
                    tag: br_s,
                    slots: vec![
                        EulerSlotKind::RecursiveChild { member_idx: 0 },
                        EulerSlotKind::RecursiveChild { member_idx: 0 },
                    ],
                },
            ],
            result_ty: ZirType::Unknown,
        }],
        mapped_params: vec![pa_s],
        parallel_independent_children: true,
    };
    let mut it_f = it.clone();
    let fir = lower_rec_fold_to_zir(&f_op, &mut it_f)?;
    let mut it_m = it_f.clone();
    let mir = lower_rec_map_to_zir(&m_op, &mut it_m)?;
    let mut arena = EulerTreeArena::new();
    let l0 = arena.try_alloc(0, leaf_s, vec![EulerFieldVal::Scalar(EulerScalar::Int(3))])?;
    let l1 = arena.try_alloc(0, leaf_s, vec![EulerFieldVal::Scalar(EulerScalar::Int(7))])?;
    let root = arena.try_alloc(
        0,
        br_s,
        vec![EulerFieldVal::Child(l0), EulerFieldVal::Child(l1)],
    )?;
    let alg = |_mi: u32, tag, scs: &[EulerScalar], kids: &[i64]| -> i64 {
        if tag == leaf_s {
            match scs.first() {
                Some(EulerScalar::Int(v)) => *v,
                _ => 0,
            }
        } else {
            kids.iter().sum()
        }
    };
    let dbl = |_p, s: &EulerScalar| match s {
        EulerScalar::Int(v) => EulerScalar::Int(v * 2),
        x => x.clone(),
    };
    let (fv, fst) = eval_euler_fold_with_stats(&fir.plan, &arena, root, alg)?;
    let (ma, mr) = eval_euler_map(&mir.plan, &arena, root, dbl)?;
    let (mv, _) = eval_euler_fold_with_stats(&fir.plan, &ma, mr, alg)?;
    let fused = eval_fused_map_fold(&mir.plan, &arena, root, dbl, alg)?;
    assert!(
        arena
            .try_alloc(
                0,
                br_s,
                vec![
                    EulerFieldVal::Child(zed_zir::EulerNodeId(99)),
                    EulerFieldVal::Child(l0)
                ]
            )
            .is_err()
    );
    let sroot = arena.try_alloc(
        0,
        br_s,
        vec![EulerFieldVal::Child(l0), EulerFieldVal::Child(l0)],
    )?;
    assert!(eval_euler_fold_with_stats(&fir.plan, &arena, sroot, alg).is_err());
    let want = format!(
        "{}|{}|{fv}:{}|{mv}|{fused}|rej|rej",
        fir.digest.to_hex(),
        mir.digest.to_hex(),
        fst.nodes_visited,
    );
    assert_eq!(o.call_str("probe_rec", &[])?, want);
    Ok(())
}
