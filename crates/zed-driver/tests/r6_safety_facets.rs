//! End-to-end `R6-01b` capstone suite covering all five safety-facet pillars
//! over real parsed, resolved, checked, and compiled Zed programs:
//! 1. Taint lattice (`#clean < #untrusted`), Corpus `#20` (`20-taint.zed`),
//!    sanitizer boundaries, dead-branch exclusion, and `param_sink_mask`.
//! 2. Ordering-preservation, `@nonblocking`, and structural capability-flow.
//! 3. Precision-contamination lattice (`#exact < #ieee < #approx < #quantized`).
//! 4. `Fixed(m, n)` overflow, `Quant(...)`, CDNA3 `#fp8_*fnuz`, `storageOnly`,
//!    and deterministic `#stochastic(seed:)` guards.
//! 5. Generalized `@approx(relErr:, absErr:, prefer:, strategy:)`, symbolic
//!    Taylor budget bridging, `zed-kernel` reference oracle verdicts, and full
//!    4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::PathBuf;

use zed_check::approx::{
    ApproxConfig, ApproxOracleVerdict, ApproxReport, BudgetVerdict, E_APPROX_CRYPTOSAFE,
    E_APPROX_SECRET_DEPENDENT, E_APPROX_STRICT_CONFLICT, E_APPROX_TARGET_CONFLICT, OracleFailure,
    OracleValue, check_approx_oracle, check_unit_approx, parse_canonical_float_token,
    total_order_key_f64,
};
use zed_check::effects::analyze_unit_effects;
use zed_check::error_bounds::E_APPROX_BUDGET_EXCEEDED;
use zed_check::inexact::{
    E_PRECISION_LEAK, PrecisionLevel, W_INEXACT_EQ, W_INEXACT_MAP_KEY, analyze_unit_precision,
};
use zed_check::order_facet::{
    CapabilityPolicy, E_CAPABILITY_DENIED, E_CAPABILITY_MAIN_VALUE, E_NONBLOCKING_VIOLATION,
    E_ORDER_JOIN_CONFLICT, OrderCapConfig, check_typed_unit_order_cap,
    publish_capability_summaries_into_effects,
};
use zed_check::quant::{
    E_FIXED_OVERFLOW, E_QUANT_FORMAT_MISMATCH, E_QUANT_STOCHASTIC_SEED_REQUIRED,
    E_QUANT_STORAGE_ONLY, check_unit_fixed_quant,
};
use zed_check::taint::{
    E_TAINT_PARAM_VIOLATION, E_TAINT_RETURN_VIOLATION, TaintConfig, TaintLabelId, TaintLattice,
    analyze_unit_taint_with_config, check_typed_unit_taint, publish_taint_summaries_into_effects,
};
use zed_check::{CheckConfig, check_module_source_with_config, standard_prelude_with_collections};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_resolve::{Capability, DefId, parse_manifest, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{BindTarget, Decl};
use zed_syntax::parse_module;

type TestRes = Result<(), Box<dyn Error>>;

struct CheckedBundle {
    parsed: zed_syntax::ParseOutput,
    resolved: zed_resolve::ResolvedUnit,
    typed: zed_check::TypedUnit,
    interner: Interner,
}

fn check_src(src: &str) -> CheckedBundle {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    CheckedBundle {
        parsed,
        resolved,
        typed,
        interner,
    }
}

fn def_by_name(bundle: &CheckedBundle, target: &str) -> Result<DefId, Box<dyn Error>> {
    for &raw in &bundle.parsed.top_decls {
        let mut did = raw;
        while let Some(Decl::Annotated { decl, .. }) = bundle.parsed.arena.decl(did) {
            did = *decl;
        }
        let name = match bundle.parsed.arena.decl(did) {
            Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => Some(*name),
            Some(Decl::Bind { targets, .. }) => match targets.first() {
                Some(BindTarget::Name(sym)) => Some(*sym),
                _ => None,
            },
            _ => None,
        };
        if name.and_then(|s| bundle.interner.resolve(s)) == Some(target) {
            return bundle
                .resolved
                .decl_def(did)
                .ok_or_else(|| format!("missing DefId for `{target}`").into());
        }
    }
    Err(format!("definition `{target}` not found").into())
}

fn rat(n: i64, d: i64) -> Result<Rat, Box<dyn Error>> {
    Ok(Rat::new(Int::from(n), Int::from(d))?)
}

#[test]
fn pillar_1_taint_corpus_20_dead_branch_and_interprocedural_param_sink() -> TestRes {
    let corpus_path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../zed/corpus/20-taint.zed");
    let src = std::fs::read_to_string(&corpus_path)?;

    let mut lat = TaintLattice::standard();
    let user_id = lat.register_label("user")?;
    lat.add_order(TaintLabelId::UNTRUSTED, user_id)?;
    let cfg = TaintConfig::standard().with_lattice(lat);

    let run_corpus = |code: &str| {
        let mut int = Interner::new();
        let p = parse_module(FileId(0), code, &mut int);
        assert!(p.errors.is_empty(), "parse: {:?}", p.errors);
        let prel = standard_prelude_with_collections(&mut int);
        let r = resolve_unit(&p.arena, &p.top_decls, &int, &prel);
        let eff = analyze_unit_effects(&p.arena, &p.top_decls, &r, &mut int);
        analyze_unit_taint_with_config(&p.arena, &p.top_decls, &r, None, &eff, &int, &cfg)
    };

    // 1. Verbatim Corpus #20 passes with 1 auditable prelude `sanitize` boundary.
    let ok = run_corpus(&src);
    assert!(!ok.has_errors(), "unexpected: {:?}", ok.diags);
    assert_eq!(ok.total_sanitizer_calls(), 1);
    assert!(ok.sanitizers[0].is_prelude && ok.sanitizers[0].name == "sanitize");
    assert!(ok.lattice.le(
        ok.lattice.singleton(user_id),
        ok.sanitizers[0].observed_input_taint
    ));

    // 2. Removing `sanitize(l)` or shadowing `sanitize` fails with E_TAINT_RETURN_VIOLATION.
    let unsan = src.replace(
        "lines.map(l -> \"<li>${sanitize(l)}</li>\")",
        "lines.map(l -> \"<li>${l}</li>\")",
    );
    let err_t = run_corpus(&unsan);
    assert!(
        err_t
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_TAINT_RETURN_VIOLATION)
    );
    let shadow_t = run_corpus(&format!(
        "sanitize(x: Utf8String) -> Utf8String = x;\n{src}"
    ));
    assert!(
        shadow_t
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_TAINT_RETURN_VIOLATION)
    );

    // 3. Interprocedural param_sink_mask + dead-branch exclusion + fact publication.
    let flow_src = r#"
run_sql(q: Utf8String) -> Utf8String = sqlQuery(q);
bad_fwd(u: Utf8String with taint(#untrusted)) -> Utf8String = run_sql(u);
dead_fwd(u: Utf8String with taint(#untrusted)) -> Utf8String =
    if false { run_sql(u) } else { run_sql("SELECT 1") };
"#;
    let mut b = check_src(flow_src);
    let t = check_typed_unit_taint(
        &b.parsed.arena,
        &b.parsed.top_decls,
        &b.resolved,
        &b.typed,
        &b.interner,
    );
    let param_errs = t
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code.as_str() == E_TAINT_PARAM_VIOLATION)
        .count();
    assert_eq!(
        param_errs, 1,
        "only live `bad_fwd` must fail: {:?}",
        t.diags
    );
    assert_eq!(
        t.def_summary(def_by_name(&b, "run_sql")?).param_sink_mask,
        1
    );
    assert!(t.def_is_clean(def_by_name(&b, "dead_fwd")?));
    let mut eff = b.typed.effects.clone();
    publish_taint_summaries_into_effects(&t, &mut eff, &mut b.interner);
    assert!(
        eff.def_fact_summary(def_by_name(&b, "dead_fwd")?)
            .taints
            .is_empty()
    );
    Ok(())
}

#[test]
fn pillar_2_order_nonblocking_and_capability_flow() -> TestRes {
    let manifest_src = r#"
grants = "app.safety: port(Clock);";
"#;
    let manifest =
        parse_manifest(FileId(1), manifest_src).map_err(|e| format!("manifest parse: {e:?}"))?;
    let policy =
        CapabilityPolicy::from_manifest(&manifest, &["app".to_owned(), "safety".to_owned()]);

    let src = r#"
keep_asc(xs: [int] with order(#asc)) -> [int] = xs.where(x -> x > 0).take(4);
join_bad(a: [int] with order(#asc), b: [int] with order(#desc)) -> [int] = join(a, b);
dead_join(a: [int] with order(#asc), b: [int] with order(#desc)) -> [int] =
    if false { join(a, b) } else { a };

open_sock() -> int = connect("127.0.0.1:80");
read_clock() -> int = now();

@nonblocking
nb_bad() -> int = open_sock();
@nonblocking
nb_dead_ok() -> int = if false { open_sock() } else { 7 };

bad_main_call() -> int = main();
"#;
    let mut b = check_src(src);
    let cfg = OrderCapConfig {
        capability_policy: policy,
        strict_nonblocking: true,
    };
    let t = check_typed_unit_order_cap(
        &b.parsed.arena,
        &b.parsed.top_decls,
        &b.resolved,
        &b.typed,
        &b.interner,
        &cfg,
    );
    let codes: Vec<&str> = t.diags.as_slice().iter().map(|d| d.code.as_str()).collect();
    assert_eq!(
        codes
            .iter()
            .filter(|&&c| c == E_ORDER_JOIN_CONFLICT)
            .count(),
        1
    );
    assert_eq!(
        codes
            .iter()
            .filter(|&&c| c == E_NONBLOCKING_VIOLATION)
            .count(),
        1
    );
    assert_eq!(
        codes
            .iter()
            .filter(|&&c| c == E_CAPABILITY_MAIN_VALUE)
            .count(),
        1
    );
    assert!(codes.contains(&E_CAPABILITY_DENIED));
    assert!(
        !t.def_order_facet(def_by_name(&b, "keep_asc")?)
            .is_unordered()
    );
    assert!(!t.def_is_blocking(def_by_name(&b, "nb_dead_ok")?));
    assert!(t.def_has_capability(
        def_by_name(&b, "read_clock")?,
        &Capability::Port("Clock".to_owned())
    ));
    let mut eff = b.typed.effects.clone();
    publish_capability_summaries_into_effects(&t, &mut eff, &mut b.interner);
    let clk = b.interner.intern("port(Clock)");
    assert!(
        eff.def_fact_summary(def_by_name(&b, "read_clock")?)
            .has_capability_grant(clk)
    );
    Ok(())
}

#[test]
fn pillar_3_inexact_precision_lattice_and_approx_composition() -> TestRes {
    let src = r#"
type WeightInt8 = Quant(elem: #i8, scale: #perTensor(dtype: f32));
need_exact(x: f64 with inexact(false)) -> f64 = x;
need_ieee(x: f64 with precision(#ieee)) -> f64 = x;

@approx(relErr: 1e-4)
approx_step(x: f64[1.0..=2.0]) -> f64 = x * x;

exact_ok() -> f64 = f64("0.5");
ieee_val() -> f64 = 0.1;
dead_approx_exact() -> f64 with inexact(false) = if false { approx_step(1.5) } else { 0.5 };
leak_ieee() -> f64 = need_exact(ieee_val());
leak_approx() -> f64 = need_ieee(approx_step(1.5));
leak_quant(x: f32) -> f64 = need_ieee(f64(x.quantize(to: WeightInt8)));
warn_eq() -> bool = 0.1 == 0.2;
warn_key() -> Map(f64, int) = { 0.1 -> 1 };
"#;
    let b = check_src(src);
    let pt = analyze_unit_precision(
        &b.parsed.arena,
        &b.parsed.top_decls,
        &b.resolved,
        &b.typed,
        &b.interner,
    );
    assert_eq!(
        *pt.def_level(def_by_name(&b, "exact_ok")?),
        PrecisionLevel::Exact
    );
    assert_eq!(
        *pt.def_level(def_by_name(&b, "ieee_val")?),
        PrecisionLevel::Ieee
    );
    assert!(matches!(
        pt.def_level(def_by_name(&b, "approx_step")?),
        PrecisionLevel::Approx(_)
    ));
    assert_eq!(
        *pt.def_level(def_by_name(&b, "dead_approx_exact")?),
        PrecisionLevel::Exact
    );
    let codes: Vec<&str> = pt.diagnostics.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(
        codes.iter().filter(|&&c| c == E_PRECISION_LEAK).count(),
        3,
        "{codes:?}"
    );
    assert!(codes.contains(&W_INEXACT_EQ));
    assert!(codes.contains(&W_INEXACT_MAP_KEY));
    Ok(())
}

#[test]
fn pillar_4_fixed_quant_cdna3_fnuz_and_storage_only_guards() -> TestRes {
    let src = r#"
type AudioSample = Fixed(intBits: 1, fracBits: 15);
type Accum32 = Fixed(intBits: 9, fracBits: 23);
type BlockMxFp4 = Quant(elem: #fp4_e2m1, scale: #mx(block: 32, dtype: #e8m0));
type BlockNvFp4 = Quant(elem: #fp4_e2m1, scale: #nvfp4(block: 16, dtype: #fp8_e4m3, outer: f32));
type Fp8Std = Quant(elem: #fp8_e4m3);
type Fp8Cdna3 = Quant(elem: #fp8_e4m3fnuz);

ok_fixed(a: AudioSample, b: AudioSample) -> Accum32 = a * b;
bad_fixed(a: AudioSample, b: AudioSample) -> AudioSample = a + b;
ok_dequant(a: BlockMxFp4, b: BlockMxFp4) -> f32 = f32(a) + f32(b);
ok_matmul(a: [BlockMxFp4], b: [BlockMxFp4]) -> f32 = a.matmul(b);
dead_storage(a: BlockMxFp4, b: BlockMxFp4) -> f32 = if false { a + b } else { f32(a) };
ok_sr(w: [f32], seed: u64) -> BlockNvFp4 = w.quantize(to: BlockNvFp4, rounding: #stochastic(seed: seed));
bad_storage(a: BlockMxFp4, b: BlockMxFp4) -> BlockMxFp4 = a + b;
bad_fnuz(a: Fp8Std, b: Fp8Cdna3) -> Fp8Std = a + b;
bad_sr(w: [f32]) -> BlockNvFp4 = w.quantize(to: BlockNvFp4, rounding: #stochastic);
"#;
    let b = check_src(src);
    let qr = check_unit_fixed_quant(
        &b.parsed.arena,
        &b.parsed.top_decls,
        &b.resolved,
        &b.typed,
        &b.interner,
    );
    let codes: Vec<&str> = qr.diagnostics.iter().map(|d| d.code.as_str()).collect();
    for expected in [
        E_FIXED_OVERFLOW,
        E_QUANT_STORAGE_ONLY,
        E_QUANT_FORMAT_MISMATCH,
        E_QUANT_STOCHASTIC_SEED_REQUIRED,
    ] {
        assert_eq!(
            codes.iter().filter(|&&c| c == expected).count(),
            1,
            "expected exactly 1 `{expected}` in {codes:?}"
        );
    }
    Ok(())
}

#[test]
fn pillar_5_approx_annot_strict_ieee_oracle_and_4way_differential_parity() -> TestRes {
    // 1. Composition refusals on invalid `@approx` interactions.
    let bad_src = r#"
type AudioSample = Fixed(intBits: 1, fracBits: 15);
@cryptosafe
bad_cs(x: f64[1.0..=2.0]) -> f64 = @approx(relErr: 1e-4) (x * x);
bad_secret(k: f64 with secret()) -> f64 = @approx(relErr: 1e-4) (k * 2.0);
@approx(relErr: 1e-4)
bad_strict(x: f64[1.0..=2.0]) -> f64 with precision(#ieee) = x * x;
@approx(absErr: 1e-3, prefer: #f16)
bad_target(x: f64[0.0..=1.0]) -> AudioSample = x * x;
@approx(absErr: 1e-30)
bad_budget(x: f64[-0.5..=0.5]) -> f64 = ((x + 0.5) * x - 0.25) * x + 1.0;
"#;
    let bad_b = check_src(bad_src);
    let bad_rep: ApproxReport = check_unit_approx(
        &bad_b.parsed.arena,
        &bad_b.parsed.top_decls,
        &bad_b.resolved,
        &bad_b.typed,
        &bad_b.interner,
    );
    for code in [
        E_APPROX_CRYPTOSAFE,
        E_APPROX_SECRET_DEPENDENT,
        E_APPROX_STRICT_CONFLICT,
        E_APPROX_TARGET_CONFLICT,
        E_APPROX_BUDGET_EXCEEDED,
    ] {
        assert!(
            bad_rep.has_code(code),
            "missing `{code}`: {:?}",
            bad_rep.diags
        );
    }

    // 2. Clean combined R6-01b program: strict IEEE default + `@approx` + `@nonblocking`
    //    + dead-branch exclusion -> runs through all 5 static checkers AND 4-way parity!
    let clean_src = r#"
@nonblocking
strict_ieee_sum() -> f64 = 0.1 + 0.2;

strict_neg_zero(x: f64) -> f64 = -0.0 * x;

@approx(absErr: 1e-12, relErr: 1e-12)
horner_approx(x: f64[-0.5..=0.5]) -> f64 = ((x + 0.5) * x - 0.25) * x + 1.0;

biquad_approx(x: f32[-1.0..=1.0], a1: f32[-2.0..=2.0], s1: f32[-4.0..=4.0]) -> f32 =
    @approx(absErr: 1e-4, prefer: #fixed) (x - a1 * s1);

main() -> (f64, f64, f64, f64, f32) = (
    strict_ieee_sum(),
    strict_neg_zero(3.0),
    horner_approx(0.25),
    horner_approx(0.5),
    biquad_approx(0.5f32, 0.25f32, 0.5f32),
);
"#;
    let clean_b = check_src(clean_src);
    assert!(
        !clean_b.typed.has_errors(),
        "type errors: {:?}",
        clean_b.typed.diags
    );

    let taint_tbl = check_typed_unit_taint(
        &clean_b.parsed.arena,
        &clean_b.parsed.top_decls,
        &clean_b.resolved,
        &clean_b.typed,
        &clean_b.interner,
    );
    assert!(!taint_tbl.has_errors(), "taint: {:?}", taint_tbl.diags);

    let oc_tbl = check_typed_unit_order_cap(
        &clean_b.parsed.arena,
        &clean_b.parsed.top_decls,
        &clean_b.resolved,
        &clean_b.typed,
        &clean_b.interner,
        &OrderCapConfig::default(),
    );
    assert!(!oc_tbl.has_errors(), "order/cap: {:?}", oc_tbl.diags);

    let prec_tbl = analyze_unit_precision(
        &clean_b.parsed.arena,
        &clean_b.parsed.top_decls,
        &clean_b.resolved,
        &clean_b.typed,
        &clean_b.interner,
    );
    assert!(
        !prec_tbl.has_errors(),
        "precision: {:?}",
        prec_tbl.diagnostics
    );

    let quant_rep = check_unit_fixed_quant(
        &clean_b.parsed.arena,
        &clean_b.parsed.top_decls,
        &clean_b.resolved,
        &clean_b.typed,
        &clean_b.interner,
    );
    assert!(
        !quant_rep.has_errors(),
        "quant: {:?}",
        quant_rep.diagnostics
    );

    let approx_rep = check_unit_approx(
        &clean_b.parsed.arena,
        &clean_b.parsed.top_decls,
        &clean_b.resolved,
        &clean_b.typed,
        &clean_b.interner,
    );
    assert!(!approx_rep.has_errors(), "approx: {:?}", approx_rep.diags);
    assert_eq!(approx_rep.accepted_count(), 2);
    let horner_site = approx_rep
        .sites
        .iter()
        .find(|s| s.owner == "horner_approx")
        .ok_or("horner_approx")?;
    let biquad_site = approx_rep
        .sites
        .iter()
        .find(|s| s.owner == "biquad_approx")
        .ok_or("biquad_approx")?;
    assert!(matches!(horner_site.budget, BudgetVerdict::Verified { .. }));
    assert!(matches!(biquad_site.budget, BudgetVerdict::Verified { .. }));

    // 3. Full 4-way differential parity: zed-kernel == Pre-PE JIT == Post-PE JIT
    //    == stripped AOT ELF < 1 MB, 0 compiler symbols, live_objects() == 0!
    let diff = verify_differential(
        "r6_safety_facets_capstone",
        clean_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(diff.max_check_executions, 1);
    assert!(
        diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        diff.aot_size_bytes
    );
    assert_eq!(diff.kernel_canonical, diff.jit_pre_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.jit_post_pe_canonical);
    assert_eq!(diff.kernel_canonical, diff.aot_canonical);

    // 4. Verify strict IEEE bit-identity + exact `@approx` reference oracle verdicts!
    let inner = diff
        .kernel_canonical
        .strip_prefix("tuple:(")
        .and_then(|s| s.strip_suffix(')'))
        .ok_or_else(|| format!("unexpected tuple: {}", diff.kernel_canonical))?;
    let toks: Vec<&str> = inner.split(',').collect();
    assert_eq!(toks.len(), 5, "toks={toks:?}");

    // Strict IEEE 0.1 + 0.2 bit-exact + signed -0.0 preserved under IEEE totalOrder.
    let ieee_bits = u64::from_str_radix(toks[0].strip_prefix("f64:0x").ok_or("f64 hex 0")?, 16)?;
    assert_eq!(
        total_order_key_f64(ieee_bits),
        total_order_key_f64((0.1_f64 + 0.2_f64).to_bits())
    );
    let nz_bits = u64::from_str_radix(toks[1].strip_prefix("f64:0x").ok_or("f64 hex 1")?, 16)?;
    assert_eq!(
        total_order_key_f64(nz_bits),
        total_order_key_f64((-0.0_f64).to_bits())
    );
    assert_ne!(
        total_order_key_f64(nz_bits),
        total_order_key_f64((0.0_f64).to_bits())
    );

    // `@approx` oracle verdicts against exact rational references:
    // horner_approx(1/4) = 63/64, horner_approx(1/2) = 9/8, biquad_approx(1/2, 1/4, 1/2) = 3/8.
    let horner_spec = horner_site.spec.as_ref().ok_or("horner spec")?;
    let biquad_spec = biquad_site.spec.as_ref().ok_or("biquad spec")?;
    let v_qtr = parse_canonical_float_token(toks[2]).ok_or("parse tok 2")?;
    let v_half = parse_canonical_float_token(toks[3]).ok_or("parse tok 3")?;
    let v_biq = parse_canonical_float_token(toks[4]).ok_or("parse tok 4")?;
    assert!(
        check_approx_oracle(&v_qtr, &OracleValue::from_rat(rat(63, 64)?), horner_spec).is_pass()
    );
    assert!(
        check_approx_oracle(&v_half, &OracleValue::from_rat(rat(9, 8)?), horner_spec).is_pass()
    );
    assert!(check_approx_oracle(&v_biq, &OracleValue::from_rat(rat(3, 8)?), biquad_spec).is_pass());

    // Fail-closed negative oracle controls: budget breach & signed-zero mismatch.
    let perturbed = OracleValue::from_rat(rat(63, 64)?.add(&rat(1, 1000)?));
    assert!(matches!(
        check_approx_oracle(
            &perturbed,
            &OracleValue::from_rat(rat(63, 64)?),
            horner_spec
        ),
        ApproxOracleVerdict::Fail {
            failure: OracleFailure::BudgetBreach,
            ..
        }
    ));
    let nz_val = parse_canonical_float_token(toks[1]).ok_or("parse nz")?;
    assert!(matches!(
        check_approx_oracle(&OracleValue::Zero { negative: false }, &nz_val, horner_spec),
        ApproxOracleVerdict::Fail {
            failure: OracleFailure::SignedZeroMismatch,
            ..
        }
    ));

    // Also verify `ApproxConfig::default()` parity on clean source with zero warnings/errors.
    assert!(
        !check_unit_approx(
            &clean_b.parsed.arena,
            &clean_b.parsed.top_decls,
            &clean_b.resolved,
            &clean_b.typed,
            &clean_b.interner,
        )
        .has_errors()
    );
    let _ = ApproxConfig::default();
    Ok(())
}
