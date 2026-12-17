//! Soundness regression tests, Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks,
//! and fail-closed negative controls for `crates/zed-driver/src/` Slice D
//! (top-level standalone `.rs` modules).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_driver::{
    ZediDepDigest, ZediExportItem, ZediUnitInput, ZediWorkspaceCutoff, alpha_normalize_signature,
    build_zedi_summary, compute_interface_hash, format_word_canonical, kernel_to_word,
    splice_inline_hash_pins, word_to_kernel,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[audit_driver_slice_d_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x > preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x > preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

fn assert_sublinear(rep: &ScalingReport, max_ratio: f64) -> TestRes {
    eprintln!(
        "[audit_driver_slice_d_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio })?;
    Ok(())
}

fn make_unit(unit: &str, sig: &str, body: &str, deps: Vec<ZediDepDigest>) -> ZediUnitInput {
    ZediUnitInput {
        unit_path: unit.to_owned(),
        abi_tag: "x86_64-linux-v1".to_owned(),
        exports: vec![ZediExportItem {
            name: "run".to_owned(),
            signature: sig.to_owned(),
            effects: vec![],
            caps: vec![],
        }],
        deps,
        private_body: body.to_owned(),
        s0_payload: vec![1, 2, 3],
    }
}

#[test]
fn soundness_zedi_cutoff_syncs_added_and_removed_reverse_deps() {
    let mut cutoff = ZediWorkspaceCutoff::new();
    let b_in = make_unit("pkg.b", "run(x: int) -> int", "x + 1", vec![]);
    let c_in = make_unit("pkg.c", "run(x: int) -> int", "x + 2", vec![]);
    let b_sum = build_zedi_summary(&b_in);
    let c_sum = build_zedi_summary(&c_in);
    let a_in = make_unit(
        "pkg.a",
        "run(x: int) -> int",
        "b(x)",
        vec![ZediDepDigest {
            unit: "pkg.b".to_owned(),
            interface_hash: b_sum.interface_hash,
        }],
    );
    cutoff.register_unit(b_sum);
    cutoff.register_unit(c_sum.clone());
    cutoff.register_unit(build_zedi_summary(&a_in));

    // Edit pkg.a to drop dep on pkg.b and add dep on pkg.c.
    let a_v2 = make_unit(
        "pkg.a",
        "run(x: int) -> int",
        "c(x)",
        vec![ZediDepDigest {
            unit: "pkg.c".to_owned(),
            interface_hash: c_sum.interface_hash,
        }],
    );
    let _ = cutoff.apply_edits(&[a_v2]);

    // Changing pkg.b's interface must NOT invalidate pkg.a anymore (stale edge removed).
    let b_v2 = make_unit("pkg.b", "run(x: f64) -> f64", "x", vec![]);
    let plan_b = cutoff.apply_edits(&[b_v2]);
    assert!(
        !plan_b.invalidated_dependents.contains(&"pkg.a".to_owned()),
        "stale reverse edge must be removed: {plan_b:?}"
    );

    // Changing pkg.c's interface MUST invalidate pkg.a (new edge synchronized).
    let c_v2 = make_unit("pkg.c", "run(x: f64) -> f64", "x", vec![]);
    let plan_c = cutoff.apply_edits(&[c_v2]);
    assert_eq!(plan_c.invalidated_dependents, vec!["pkg.a".to_owned()]);

    // Re-registering pkg.a with empty deps removes pkg.c -> pkg.a edge.
    let a_v3 = make_unit("pkg.a", "run(x: int) -> int", "0", vec![]);
    cutoff.register_unit(build_zedi_summary(&a_v3));
    let c_v3 = make_unit("pkg.c", "run(x: str) -> str", "x", vec![]);
    let plan_c2 = cutoff.apply_edits(&[c_v3]);
    assert!(plan_c2.invalidated_dependents.is_empty());
}

#[test]
fn soundness_alpha_normalize_handles_nested_tuples_generics_and_records() {
    let s1 =
        "f(a: (int, str), b: Map(int, (str, bool)), c: {x: int, y: str}, d: (int) -> int) -> int";
    let s2 =
        "f(p: (int, str), q: Map(int, (str, bool)), r: {x: int, y: str}, s: (int) -> int) -> int";
    let n1 = alpha_normalize_signature(s1);
    let n2 = alpha_normalize_signature(s2);
    assert_eq!(n1, n2);
    assert_eq!(
        n1,
        "f($0:(int,str),$1:Map(int,(str,bool)),$2:{x:int,y:str},$3:(int)->int)->int"
    );

    // Distinct parameter types must remain distinct.
    let s3 =
        "f(p: (int, bool), q: Map(int, (str, bool)), r: {x: int, y: str}, s: (int) -> int) -> int";
    assert_ne!(alpha_normalize_signature(s3), n1);

    // Unbalanced parens fall back fail-closed to compact form.
    assert_eq!(alpha_normalize_signature("f(x: (int"), "f(x:(int");
}

#[test]
fn soundness_pin_splice_ignores_trailing_at_comment_during_repin() {
    let old_hex = "0".repeat(64);
    let src = format!(
        "import util @hash(\"{old_hex}\") /* @note \"not-a-hash\" */;\nmain() -> int = 1;\n"
    );
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::DotAssign);
    let mut h = Hasher::new(Domain::Module);
    h.write_str("util-v2");
    let new_digest = h.finish();
    let mut targets = BTreeMap::new();
    targets.insert("util".to_owned(), new_digest);

    let (rewritten, count) = splice_inline_hash_pins(
        &src,
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &targets,
        true,
    );
    assert_eq!(count, 1);
    assert!(rewritten.contains(&format!("@hash(\"{}\")", new_digest.to_hex())));
    assert!(rewritten.contains("/* @note \"not-a-hash\" */"));
}

#[test]
fn pmu_zedi_cutoff_linear_invalidation_and_o1_private_body_cutoff() -> TestRes {
    let build_chain = |n: usize| -> (ZediWorkspaceCutoff, ZediUnitInput, ZediUnitInput) {
        let mut cutoff = ZediWorkspaceCutoff::new();
        let root_in = make_unit("u0", "run(x: int) -> int", "x + 1", vec![]);
        let mut prev_sum = build_zedi_summary(&root_in);
        cutoff.register_unit(prev_sum.clone());
        for i in 1..n {
            let name = format!("u{i}");
            let dep = ZediDepDigest {
                unit: format!("u{}", i - 1),
                interface_hash: prev_sum.interface_hash,
            };
            let u_in = make_unit(&name, "run(x: int) -> int", "x", vec![dep]);
            prev_sum = build_zedi_summary(&u_in);
            cutoff.register_unit(prev_sum.clone());
        }
        let iface_edit = make_unit("u0", "run(x: f64) -> f64", "x", vec![]);
        let body_edit = make_unit("u0", "run(x: int) -> int", "x + 42", vec![]);
        (cutoff, iface_edit, body_edit)
    };

    let lin = check_scaling(
        "zedi_cutoff_invalidation_128_to_1024",
        128,
        5,
        |n| {
            let (c, iface_edit, _) = build_chain(n);
            (c, iface_edit)
        },
        |(c, e)| {
            let mut copy = c.clone();
            let p = copy.apply_edits(std::slice::from_ref(e));
            black_box(p.invalidated_dependents.len())
        },
    )?;
    assert_linear(&lin, BytesExpectation::MustAllocate)?;

    let o1 = check_scaling(
        "zedi_cutoff_private_body_o1_128_to_1024",
        128,
        5,
        |n| {
            let (c, _, body_edit) = build_chain(n);
            (std::cell::RefCell::new(c), body_edit)
        },
        |(c, be)| {
            let p = c.borrow_mut().apply_edits(std::slice::from_ref(be));
            black_box(p.cutoff_units.len())
        },
    )?;
    assert_sublinear(&o1, 1.5)?;
    Ok(())
}

#[test]
fn pmu_alpha_normalize_and_interface_hash_scaling() -> TestRes {
    let build_exports = |n: usize| -> Vec<ZediExportItem> {
        (0..n)
            .map(|i| {
                let mut sig = String::with_capacity(64);
                let _ = write!(sig, "f{i}(a: (int, str), b: Map(int, f64)) -> int");
                ZediExportItem {
                    name: format!("f{i}"),
                    signature: sig,
                    effects: vec!["pure".to_owned()],
                    caps: vec![],
                }
            })
            .collect()
    };
    let deps = vec![ZediDepDigest {
        unit: "core".to_owned(),
        interface_hash: Digest::from_bytes([7u8; 32]),
    }];

    let rep = check_scaling(
        "zedi_alpha_interface_hash_64_to_512",
        64,
        5,
        build_exports,
        |exports| {
            let d = compute_interface_hash("pkg.mod", "x86_64", exports, &deps);
            black_box(d)
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn pmu_value_codec_roundtrip_scaling_and_zero_leak() -> TestRes {
    let make_val = |n: usize| -> Value {
        let items: Vec<Value> = (0..n)
            .map(|i| {
                let mut rec = BTreeMap::new();
                rec.insert(SymId(1), Value::Int((i as i64).into()));
                rec.insert(SymId(2), Value::Str(format!("item_{i}")));
                Value::Record(rec)
            })
            .collect();
        Value::Tuple(items)
    };

    let rep = check_scaling(
        "value_codec_roundtrip_128_to_1024",
        128,
        5,
        make_val,
        |val| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let w = kernel_to_word(&mut ctx, val).expect("to word");
            let wref = w.as_ref(&ctx.heap).expect("ref");
            let back = word_to_kernel(&ctx, wref).expect("to kernel");
            let s = format_word_canonical(&ctx, wref);
            ctx.heap.release(w).expect("release");
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box((back, s.len()))
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn negative_controls_reject_quadratic_work_and_unexpected_alloc() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        4096,
        3,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![1; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
