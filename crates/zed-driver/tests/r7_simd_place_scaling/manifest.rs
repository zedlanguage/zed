//! Checked-in `zed.pins` / `@equivalent` autotuning manifest round-trip and
//! tamper-rejection checks for `r7_simd_place_scaling`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::check_module_source;
use zed_check::cost_check::{CostCheckConfig, check_unit_cost_plan};
use zed_codegen::quant_simd::{Int8DotMode, QuantKernelOp, QuantKernelPlan};
use zed_codegen::simd::{SimdElem, SimdKernelOp, SimdKernelPlan, SimdTailMode};
use zed_codegen::strategy::TargetKind;
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_opt::bilinear_lower::{
    AlgebraicCarrier, BilinearLoweringDecision, BilinearLoweringPolicy, BilinearSchemeKind,
    verify_and_lower_bilinear,
};
use zed_resolve::pins::{PinFile, PinKind};
use zed_span::FileId;

type TestRes = Result<(), Box<dyn Error>>;

fn verify_equiv_cost_and_differential() -> TestRes {
    let src_equiv = r#"
@cost(#required);

@cost(O(1))
@noalloc
O(x: int) -> int = x;

@cost(O(1))
@noalloc
gen_n(k: int) -> int = k;

@cost(O(1))
@noalloc
fast_sum(n: int) -> int = (n * (n + 1)) / 2;

@cost(O(n), depth: O(n))
@noalloc
slow_sum(n: int) -> int = if n <= 0 { 0 } else { n + slow_sum(n - 1) };

@cost(O(n))
@equivalent(inputs: gen_n, cases: [4, 16])
tuned_sum(n: int) -> int = if n < 12 { slow_sum(n) } else { fast_sum(n) };

@cost(O(1))
@noalloc
main() -> (int, int, int) = (tuned_sum(6), tuned_sum(20), fast_sum(20) - slow_sum(20));
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src_equiv, &mut interner);
    assert!(!typed.has_errors(), "type errors: {:?}", typed.diags);
    let cost_rep = check_unit_cost_plan(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &interner,
        CostCheckConfig { strict_mode: true },
    );
    assert!(cost_rep.ran_analysis && cost_rep.refusals.is_empty());
    assert_eq!(cost_rep.equivalents.len(), 1);

    let diff_src = r#"
fast_sum(n: int) -> int = (n * (n + 1)) / 2;
slow_sum(n: int) -> int = if n <= 0 { 0 } else { n + slow_sum(n - 1) };
tuned_sum(n: int) -> int = if n < 12 { slow_sum(n) } else { fast_sum(n) };
main() -> (int, int, int) = (tuned_sum(6), tuned_sum(20), fast_sum(20) - slow_sum(20));
"#;
    let rep = verify_differential("r7_equiv_tuned", diff_src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

fn build_autotune_digests() -> Result<(Digest, Digest, Digest), Box<dyn Error>> {
    let simd_plan = SimdKernelPlan::new(
        "tuned_axpy_f64",
        TargetKind::X86_64Avx2,
        SimdKernelOp::Axpy {
            elem: SimdElem::F64,
            tail: SimdTailMode::ScalarEpilogue,
        },
        false,
        true,
    )?;
    let quant_plan = QuantKernelPlan::new(
        "tuned_i8_dot",
        TargetKind::X86_64Avx2,
        QuantKernelOp::Int8WideDot {
            mode: Int8DotMode::SignedSigned,
            require_hw_vnni_sdot: false,
        },
        true,
        true,
    )?;
    let bil_dec = verify_and_lower_bilinear(
        BilinearSchemeKind::StrassenWinograd2x2,
        &AlgebraicCarrier::ExactInt,
        128,
        &BilinearLoweringPolicy::standard(64, false),
    )?;
    let bil_digest = match bil_dec {
        BilinearLoweringDecision::LowerToScheme {
            decision_digest, ..
        }
        | BilinearLoweringDecision::KeepSchoolbook {
            decision_digest, ..
        } => Digest::from_bytes(decision_digest),
    };
    Ok((
        Digest::from_bytes(simd_plan.plan_digest),
        Digest::from_bytes(quant_plan.plan_digest),
        bil_digest,
    ))
}

fn verify_pinfile_canonical_and_tamper(
    simd_d: Digest,
    quant_d: Digest,
    bil_digest: Digest,
) -> TestRes {
    let k_auto = || PinKind::Unknown("autotune".to_owned());
    let k_equiv = || PinKind::Unknown("equivalent".to_owned());
    let mut pins_a = PinFile::new();
    pins_a.upsert(k_auto(), "x86_64_avx2/tuned_axpy_f64".to_owned(), simd_d);
    pins_a.upsert(k_auto(), "x86_64_avx2/tuned_i8_dot".to_owned(), quant_d);
    pins_a.upsert(
        k_equiv(),
        "strassen_2x2/crossover=64".to_owned(),
        bil_digest,
    );

    let mut pins_b = PinFile::new();
    pins_b.upsert(
        k_equiv(),
        "strassen_2x2/crossover=64".to_owned(),
        bil_digest,
    );
    pins_b.upsert(k_auto(), "x86_64_avx2/tuned_i8_dot".to_owned(), quant_d);
    pins_b.upsert(k_auto(), "x86_64_avx2/tuned_axpy_f64".to_owned(), simd_d);
    let canon_a = pins_a.format_canonical();
    assert_eq!(canon_a, pins_b.format_canonical());

    let parsed_pins = PinFile::parse(FileId(1), &canon_a).map_err(|e| format!("{e:?}"))?;
    assert_eq!(parsed_pins.format_canonical(), canon_a);
    let idx = parsed_pins.index();
    assert_eq!(
        idx.get(&k_auto(), "x86_64_avx2/tuned_axpy_f64")
            .map(|e| e.digest),
        Some(simd_d)
    );
    assert_eq!(
        idx.get(&k_equiv(), "strassen_2x2/crossover=64")
            .map(|e| e.digest),
        Some(bil_digest)
    );

    let mut tampered_hex = simd_d.to_string();
    let flip = if tampered_hex.starts_with('0') {
        "1"
    } else {
        "0"
    };
    tampered_hex.replace_range(0..1, flip);
    let tampered_text = canon_a.replacen(&simd_d.to_string(), &tampered_hex, 1);
    let tampered_pins = PinFile::parse(FileId(2), &tampered_text).map_err(|e| format!("{e:?}"))?;
    assert_ne!(
        tampered_pins
            .get(&k_auto(), "x86_64_avx2/tuned_axpy_f64")
            .map(|e| e.digest),
        Some(simd_d)
    );
    assert!(PinFile::parse(FileId(3), &canon_a.to_uppercase()).is_err());
    assert!(PinFile::parse(FileId(4), &format!("{canon_a}{canon_a}")).is_err());
    assert!(PinFile::parse(FileId(5), &format!("{canon_a}\n\n")).is_err());
    Ok(())
}

pub(super) fn verify_zed_pins_and_equivalent_manifest() -> TestRes {
    verify_equiv_cost_and_differential()?;
    let (simd_d, quant_d, bil_digest) = build_autotune_digests()?;
    verify_pinfile_canonical_and_tamper(simd_d, quant_d, bil_digest)
}
