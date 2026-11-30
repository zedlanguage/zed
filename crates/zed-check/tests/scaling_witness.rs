//! Strict `O(n log n)` 1x-vs-8x scaling benchmarks for surface key-map witness
//! extraction, checking, and BLAKE3 `InjectivityCertificate` hashing
//! (`zed_check::witness`, `R3-02a`).

use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_check::witness::{KeyMapCheckResult, LambdaCheckInputs, check_key_lambda};
use zed_domains::{CatalogEntry, IntDomain};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::Decl;
use zed_syntax::parse_module;
use zed_types::{TypeArena, TypeNode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn assert_scaling(report: &ScalingReport) {
    eprintln!(
        "[scale] {}: work={:.2}x ({} -> {}), bytes={:?}",
        report.name, report.work_ratio, report.work_small, report.work_large, report.bytes_ratio
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        report.bytes_ratio.is_some(),
        "{} CountingAllocator must observe heap allocations",
        report.name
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
}
