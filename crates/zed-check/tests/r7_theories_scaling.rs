//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `zed_check::theories` (`R7-03b/theories`):
//! 1. `O(V + E)` theory DAG registration, diamond expansion, and model
//!    conformance checking (`64 -> 512`, `MustAllocate`, `<= 9.0x`).
//! 2. `O(N)` `#chain` equational derivation verification (`256 -> 2,048` steps,
//!    `MustAllocate`, `<= 9.0x`).
//! 3. `O(1)` steady-state zero-allocation `interface_digest`, cached
//!    conformance, and `LawHeadIndex` lookup (`1,024 -> 8,192`, `ExpectZero`, `<= 1.5x`).
//! 4. Quadratic `O(n^2)`, allocating `ExpectZero`, and `Sublinear(1.5)` negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_check::theories::{
    ArrowRequirement, CarrierAxiomStatus, ChainDerivation, ChainLinkKind, ChainRelation, ChainStep,
    LawHeadIndex, ModelDecl, ModelLawProof, ModelOpImpl, TheoryDecl, TheoryEvidenceGrade,
    TheoryExpr, TheoryId, TheoryImport, TheoryLaw, TheoryLawKind, TheoryOpSpec, TheoryPath,
    TheoryRegistry, TheoryRewriteDir, normalize_comm_monoid_expr, semigroup_theory,
    verify_chain_derivation,
};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::TypeArena;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn mk_digest(tag: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(tag);
    h.finish()
}

fn assert_linear(rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[{}] work={:.2}x ({} -> {} {:?}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.metric,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x > {PREFERRED_RATIO:.1}x",
        rep.name,
        rep.work_ratio
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes_ratio {br:.2}x > {PREFERRED_RATIO:.1}x",
            rep.name
        );
    }
    Ok(())
}

struct TheoryBatchFixture {
    interner: Interner,
    arena: TypeArena,
    decls: Vec<TheoryDecl>,
    models: Vec<ModelDecl>,
}

fn build_theory_batch(n: usize) -> TheoryBatchFixture {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let sp = Span::synthetic();
    let int_ty = arena.int_ty;
    let carrier_sym = interner.intern("int");
    let t_sym = interner.intern("T");
    let base_op = interner.intern("op");
    let a = interner.intern("a");

    let mut decls = Vec::with_capacity(n);
    let mut models = Vec::with_capacity(n);
    let base_decl = semigroup_theory(int_ty, &mut interner, sp);
    decls.push(base_decl);

    for i in 1..n {
        let th_name = interner.intern(&format!("Th_{i}"));
        let op_name = interner.intern(&format!("op_{i}"));
        let law_name = interner.intern(&format!("law_{i}"));
        let arrow = ArrowRequirement {
            param_types: vec![int_ty],
            guard: None,
            ret_type: int_ty,
            is_failure_arrow: false,
        };
        let imp_base = TheoryId(0);
        decls.push(TheoryDecl {
            name: th_name,
            type_params: vec![t_sym],
            imports: vec![TheoryImport::plain(imp_base, sp)],
            ops: vec![TheoryOpSpec {
                name: op_name,
                arity: 1,
                arrows: vec![arrow.clone()],
                referenced_ops: Vec::new(),
                span: sp,
            }],
            erased_predicates: Vec::new(),
            laws: vec![TheoryLaw {
                name: law_name,
                kind: TheoryLawKind::Custom,
                binders: vec![a],
                premises: Vec::new(),
                conclusion: TheoryExpr::eq(
                    TheoryExpr::call(op_name, vec![TheoryExpr::var(a)]),
                    TheoryExpr::var(a),
                ),
                span: sp,
            }],
            span: sp,
        });
        let combine_sym = interner.intern("combine");
        let combine_assoc = interner.intern("combine_assoc");
        let m_name = interner.intern(&format!("Model_{i}"));
        models.push(ModelDecl {
            name: m_name,
            carrier_ty: int_ty,
            carrier_name: carrier_sym,
            carrier_axioms: vec![CarrierAxiomStatus::Valid],
            impl_digest: mk_digest(&format!("impl.{i}")),
            ops: vec![
                ModelOpImpl {
                    name: combine_sym,
                    arrows: vec![ArrowRequirement {
                        param_types: vec![int_ty, int_ty],
                        guard: None,
                        ret_type: int_ty,
                        is_failure_arrow: false,
                    }],
                    via_ufcs: false,
                    impl_digest: mk_digest(&format!("c.{i}")),
                    span: sp,
                },
                ModelOpImpl {
                    name: op_name,
                    arrows: vec![arrow],
                    via_ufcs: false,
                    impl_digest: mk_digest(&format!("o.{i}")),
                    span: sp,
                },
            ],
            erased_preds: Vec::new(),
            law_proofs: vec![
                ModelLawProof {
                    law_name: combine_assoc,
                    grade: TheoryEvidenceGrade::Proved,
                    waiver_reason: None,
                    is_refuted: false,
                    counterexample: None,
                    witness_digest: mk_digest(&format!("wc.{i}")),
                    span: sp,
                },
                ModelLawProof {
                    law_name,
                    grade: TheoryEvidenceGrade::Proved,
                    waiver_reason: None,
                    is_refuted: false,
                    counterexample: None,
                    witness_digest: mk_digest(&format!("wl.{i}")),
                    span: sp,
                },
            ],
            span: sp,
        });
    }
    let _ = base_op;
    TheoryBatchFixture {
        interner,
        arena,
        decls,
        models,
    }
}

struct ChainFixture {
    interner: Interner,
    reg: TheoryRegistry,
    ambient: FastHashMap<SymId, (TheoryLaw, TheoryEvidenceGrade)>,
    deriv: ChainDerivation,
}

fn build_chain_fixture(steps_n: usize) -> ChainFixture {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f = interner.intern("f");
    let x = interner.intern("x");
    let y = interner.intern("y");
    let flip = interner.intern("flip");
    let law = TheoryLaw {
        name: flip,
        kind: TheoryLawKind::Commutative(f),
        binders: vec![x, y],
        premises: Vec::new(),
        conclusion: TheoryExpr::eq(
            TheoryExpr::call(f, vec![TheoryExpr::var(x), TheoryExpr::var(y)]),
            TheoryExpr::call(f, vec![TheoryExpr::var(y), TheoryExpr::var(x)]),
        ),
        span: sp,
    };
    let mut ambient = FastHashMap::default();
    ambient.insert(flip, (law, TheoryEvidenceGrade::Proved));

    let a = TheoryExpr::var(interner.intern("a"));
    let b = TheoryExpr::var(interner.intern("b"));
    let ab = TheoryExpr::call(f, vec![a.clone(), b.clone()]);
    let ba = TheoryExpr::call(f, vec![b.clone(), a.clone()]);

    let mut claims = Vec::with_capacity(steps_n + 1);
    let mut steps = Vec::with_capacity(steps_n);
    claims.push(ab.clone());
    for i in 0..steps_n {
        let even = i % 2 == 0;
        claims.push(if even { ba.clone() } else { ab.clone() });
        let binds = if even {
            vec![(x, a.clone()), (y, b.clone())]
        } else {
            vec![(x, b.clone()), (y, a.clone())]
        };
        steps.push(ChainStep {
            relation: ChainRelation::Eq,
            justification: ChainLinkKind::LawRewrite {
                law_name: flip,
                direction: TheoryRewriteDir::LeftToRight,
                at: TheoryPath::default(),
                rewrite_rhs: false,
                bindings: binds,
            },
            span: sp,
        });
    }
    ChainFixture {
        interner,
        reg: TheoryRegistry::new(),
        ambient,
        deriv: ChainDerivation {
            theory: None,
            hypotheses: Vec::new(),
            claims,
            steps,
            span: sp,
        },
    }
}

struct LookupFixture {
    reg: TheoryRegistry,
    ids: Vec<TheoryId>,
    cache_keys: Vec<Digest>,
    head_idx: LawHeadIndex,
    probe: TheoryExpr,
}

fn build_lookup_fixture(n: usize) -> LookupFixture {
    let mut fx = build_theory_batch(n);
    let mut reg = TheoryRegistry::new();
    let mut ids = Vec::with_capacity(n);
    for d in fx.decls {
        if let Ok(tid) = reg.register_theory(d, &fx.arena, &fx.interner) {
            ids.push(tid);
        }
    }
    let mut cache_keys = Vec::with_capacity(fx.models.len());
    for (i, m) in fx.models.iter().enumerate() {
        if let Ok(rep) = reg.check_model_conformance(ids[i + 1], m, &fx.arena, &fx.interner) {
            cache_keys.push(rep.model_cache_key_digest);
        }
    }
    let laws = reg
        .expanded(ids[0])
        .map(|e| e.laws.as_slice())
        .unwrap_or(&[]);
    let head_idx = LawHeadIndex::build(laws);
    let combine = fx.interner.intern("combine");
    let a = fx.interner.intern("a");
    let probe = TheoryExpr::call(combine, vec![TheoryExpr::var(a), TheoryExpr::var(a)]);
    LookupFixture {
        reg,
        ids,
        cache_keys,
        head_idx,
        probe,
    }
}

#[test]
fn r7_theories_pmu_scaling_and_negative_controls() -> BenchRes {
    // 1. O(V + E) theory registration + diamond expansion + model conformance (64 -> 512).
    let r_reg = check_scaling(
        "theories_register_and_conform_64_to_512",
        64,
        3,
        build_theory_batch,
        |fx| {
            let mut reg = TheoryRegistry::new();
            let mut tids = Vec::with_capacity(fx.decls.len());
            for d in &fx.decls {
                if let Ok(tid) = reg.register_theory(d.clone(), &fx.arena, &fx.interner) {
                    tids.push(tid);
                }
            }
            let mut ok_count = 0usize;
            for (i, m) in fx.models.iter().enumerate() {
                if reg
                    .check_model_conformance(tids[i + 1], m, &fx.arena, &fx.interner)
                    .is_ok()
                {
                    ok_count += 1;
                }
            }
            assert_eq!(ok_count, fx.models.len());
            black_box((reg, tids, ok_count))
        },
    )?;
    assert_linear(&r_reg)?;

    // 2. O(N) `#chain` equational derivation verification (256 -> 2,048 steps).
    let r_chain = check_scaling(
        "theories_chain_verify_256_to_2048",
        256,
        3,
        build_chain_fixture,
        |fx| {
            let out = verify_chain_derivation(&fx.reg, &fx.ambient, &fx.deriv, false, &fx.interner);
            assert!(out.is_ok());
            black_box(out)
        },
    )?;
    assert_linear(&r_chain)?;

    // 3. O(1) ExpectZero interface digest + cached conformance + head index lookup (1024 -> 8192).
    let r_o1 = check_scaling(
        "theories_lookup_o1_zero_alloc_1024_to_8192",
        1_024,
        3,
        build_lookup_fixture,
        |fx| {
            let mut acc = 0usize;
            let m = fx.cache_keys.len();
            for q in 0..2_048usize {
                let idx = (q * 17) % m;
                let tid = fx.ids[idx + 1];
                if let Some(d) = fx.reg.interface_digest(black_box(tid)) {
                    acc = acc.wrapping_add(usize::from(d.as_bytes()[0]));
                }
                if fx
                    .reg
                    .lookup_cached_conformance(black_box(fx.cache_keys[idx]))
                    .is_some()
                {
                    acc += 1;
                }
                acc += fx.head_idx.candidates_for(black_box(&fx.probe)).len();
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[{}] work={:.2}x ({} -> {} {:?}), bytes=({} -> {} B)",
        r_o1.name,
        r_o1.work_ratio,
        r_o1.work_small,
        r_o1.work_large,
        r_o1.metric,
        r_o1.bytes_small,
        r_o1.bytes_large,
    );
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 4. O(N log N) bottom-up CommMonoidSort normalization over left-nested spines (512 -> 4_096).
    let r_ac = check_scaling(
        "theories_comm_monoid_sort_512_to_4096",
        512,
        3,
        |n| {
            let mut interner = Interner::new();
            let op = interner.intern("add");
            let id = interner.intern("zero");
            let vars: Vec<SymId> = (0..n)
                .map(|i| interner.intern(&format!("x_{i:04}")))
                .collect();
            let mut acc = TheoryExpr::var(vars[n - 1]);
            for &v in vars[..n - 1].iter().rev() {
                acc = TheoryExpr::call(op, vec![acc, TheoryExpr::var(v)]);
            }
            (op, id, acc)
        },
        |(op, id, expr)| black_box(normalize_comm_monoid_expr(black_box(expr), *op, Some(*id))),
    )?;
    assert_linear(&r_ac)?;

    // 5. Negative controls: quadratic, ExpectZero, and Sublinear checks must all be able to fail.
    let quad_err = check_scaling(
        "theories_neg_control_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        quad_err,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    assert!(r_chain.assert_bytes(BytesExpectation::ExpectZero).is_err());
    assert!(
        r_chain
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    Ok(())
}
