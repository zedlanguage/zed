//! Strict `O(n log n)` 1x-vs-8x scaling benchmarks for surface key-map witness
//! extraction, checking, and BLAKE3 `InjectivityCertificate` hashing
//! (`zed_check::witness`, `R3-02a`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_check::witness::{
    KeyMapCheckResult, LambdaCheckInputs, check_key_lambda, hash_witness_certificate,
};
use zed_domains::{
    CatalogEntry, EdgeInvertibility, INJECTIVITY_CATALOG_VERSION, InjectivityWitness, IntDomain,
    WitnessDetail,
};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::Decl;
use zed_syntax::parse_module;
use zed_types::{TypeArena, TypeNode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_scaling(report: &ScalingReport) {
    eprintln!(
        "[scale] {}: work={:.2}x ({} -> {}), bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric
    );
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work ratio {:.2}x failed Linear(min=4.0)",
        report.name,
        report.work_ratio
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} CountingAllocator must observe heap allocations",
        report.name
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(
        !report.above_preferred,
        "{} exceeded preferred {:.1}x ratio",
        report.name, PREFERRED_RATIO
    );
}

#[test]
fn witness_surface_o_n_log_n_scaling_suite() {
    // 1. Wide tuple affine lambda: k -> (k[0], k[0] + k[1], ..., k[d-2] + k[d-1]) (64 -> 512).
    let tuple_affine_rep = check_scaling(
        "witness_surface_tuple_affine_extract_and_cert",
        64,
        3,
        |d| {
            let mut src = String::from("f() = k -> (k[0]");
            for i in 1..d {
                let _ = write!(src, ", k[{}] + k[{i}]", i - 1);
            }
            src.push_str(");");
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty());
            let resolved = resolve_unit(
                &parsed.arena,
                &parsed.top_decls,
                &interner,
                &PreludeConfig::default(),
            );
            let body_id = match parsed.arena.decl(parsed.top_decls[0]) {
                Some(Decl::Function { body, .. }) => Some(*body),
                _ => None,
            };
            let body_id = body_id.unwrap();
            let mut arena = TypeArena::new();
            let int_ty = arena.intern(TypeNode::Int(IntDomain::top()));
            let key_ty = arena.intern(TypeNode::Tuple(vec![int_ty; d].into()));
            (src, interner, parsed, resolved, body_id, arena, key_ty)
        },
        |(src, interner, parsed, resolved, body, arena, key_ty)| {
            let res = check_key_lambda(
                LambdaCheckInputs {
                    ast: &parsed.arena,
                    resolved,
                    interner,
                    arena,
                    injective_fns: FastHashMap::default(),
                    unique_fields: FastHashMap::default(),
                    source: Some(src.as_str()),
                },
                *body,
                *key_ty,
            );
            assert!(matches!(
                res,
                KeyMapCheckResult::Certified(ref cert)
                    if cert.verify_digest()
                        && cert.witness.entry == CatalogEntry::FullColumnRankAffine
            ));
            black_box(res);
        },
    )
    .unwrap();
    assert_scaling(&tuple_affine_rep);

    // 2. Piecewise if / else if / else chain: m = 64 -> 512 disjoint monotone branches.
    let piecewise_rep = check_scaling(
        "witness_surface_piecewise_if_chain_extract_and_cert",
        64,
        3,
        |m| {
            let mut src = String::from("f() = k -> ");
            for i in 0..m {
                let bound = (i as i64 + 1) * 10;
                let shift = (i as i64) * 100;
                if i > 0 {
                    src.push_str(" else ");
                }
                let _ = write!(src, "if k < {bound} {{ k + {shift} }}");
            }
            let final_shift = (m as i64) * 100;
            let _ = write!(src, " else {{ k + {final_shift} }};");
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty());
            let resolved = resolve_unit(
                &parsed.arena,
                &parsed.top_decls,
                &interner,
                &PreludeConfig::default(),
            );
            let body_id = match parsed.arena.decl(parsed.top_decls[0]) {
                Some(Decl::Function { body, .. }) => Some(*body),
                _ => None,
            };
            let body_id = body_id.unwrap();
            let mut arena = TypeArena::new();
            let key_ty = arena.intern(TypeNode::Int(IntDomain::top()));
            (src, interner, parsed, resolved, body_id, arena, key_ty)
        },
        |(src, interner, parsed, resolved, body, arena, key_ty)| {
            let res = check_key_lambda(
                LambdaCheckInputs {
                    ast: &parsed.arena,
                    resolved,
                    interner,
                    arena,
                    injective_fns: FastHashMap::default(),
                    unique_fields: FastHashMap::default(),
                    source: Some(src.as_str()),
                },
                *body,
                *key_ty,
            );
            assert!(matches!(
                res,
                KeyMapCheckResult::Certified(ref cert)
                    if cert.verify_digest()
                        && cert.witness.entry == CatalogEntry::StrictMonotone
            ));
            black_box(res);
        },
    )
    .unwrap();
    assert_scaling(&piecewise_rep);

    // 3. `C4-23`: Big-Int bit-width `8,192 -> 65,536` bits through `witness/cert.rs::hash_int`.
    //    Verifies `O(B)` minimal little-endian magnitude hashing (no quadratic radix-10 formatting).
    let bigint_rep = check_scaling(
        "witness_cert_hash_int_bigint_8192_to_65536_bits",
        8_192,
        3,
        |bits| {
            let big = Int::from(2).pow(bits as u32).sub(&Int::one());
            InjectivityWitness {
                catalog_version: INJECTIVITY_CATALOG_VERSION,
                entry: CatalogEntry::StrictMonotone,
                invertibility: EdgeInvertibility::Bijective,
                requires_collision_atom: false,
                sub_witnesses: Vec::new(),
                detail: WitnessDetail::MonotoneIntAffine {
                    slope: Int::one(),
                    offset: big,
                },
            }
        },
        |witness| black_box(hash_witness_certificate(witness)),
    )
    .unwrap();
    assert_scaling(&bigint_rep);

    // Explicit quadratic negative control proving the harness rejects `O(B^2)` formatting.
    let neg = check_scaling(
        "neg_ctrl_quadratic_bigint_hash",
        128,
        2,
        |n| vec![0xABu8; n],
        |buf| {
            let mut acc = 0u64;
            for i in 0..buf.len() {
                for &b in buf {
                    acc = acc.wrapping_add(u64::from(b) ^ (i as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg:?}"
    );
}
