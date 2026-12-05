#![forbid(unsafe_code)]
//! Deep iterative proof verification (1,500 levels), canonical binary codec
//! round-trip & corruption fuzzing, reflection edge cases, and `ProofTerm`
//! structural equality tests (`R6-03`).

use std::error::Error;

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_num::Int;
use zed_verify::{
    BinOp, CERT_FORMAT_VERSION, CERT_MAGIC, CaseArm, CaseDomain, CertError, ChainKind, Combine,
    EvalBinding, EvalDomain, FarkasCert, FarkasStep, Grade, KIND_PROOF_TERM, LawContext, LawId,
    LinearIneq, LinearProblem, PathStep, ProofError, ProofExpr, ProofKernel, ProofPath, ProofTerm,
    ProofVal, ReflectProc, RewriteDir, UnOp, VarDomain, decode_proof_term, encode_proof_term,
    expr_digest, proof_term_digest,
};

type TestRes = Result<(), Box<dyn Error>>;

const fn sym(n: u32) -> SymId {
    SymId(n)
}
const fn v(s: SymId) -> ProofExpr {
    ProofExpr::var(s)
}
fn i(n: i64) -> ProofExpr {
    ProofExpr::int_lit(n)
}
const fn bt(val: bool) -> ProofExpr {
    ProofExpr::bool_lit(val)
}
fn add(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Add, a, b)
}
fn sub(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Sub, a, b)
}
fn mul(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::binary(BinOp::Mul, a, b)
}
fn eq(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::eq(a, b)
}
fn imp(a: ProofExpr, b: ProofExpr) -> ProofExpr {
    ProofExpr::implies(a, b)
}
fn not(a: ProofExpr) -> ProofExpr {
    ProofExpr::unary(UnOp::Not, a)
}
fn eval0() -> ProofTerm {
    ProofTerm::Eval {
        domains: vec![],
        max_points: 1,
    }
}

#[test]
fn deep_iterative_proof_1500_levels_and_full_codec_roundtrip() -> TestRes {
    let ctx = LawContext::new();
    let mut goal = bt(true);
    let mut proof = eval0();
    for k in (0..1_500usize).rev() {
        let hyp = eq(i(k as i64), i(k as i64));
        goal = imp(hyp.clone(), goal);
        proof = ProofTerm::Implies {
            assume: Box::new(hyp),
            then: Box::new(proof),
        };
    }
    assert_eq!(
        ProofKernel::verify(&ctx, &goal, &proof)?.grade(),
        Grade::Proved
    );

    let encoded = encode_proof_term(&proof);
    let decoded = decode_proof_term(&encoded)?;
    assert_eq!(decoded, proof);
    assert_eq!(proof_term_digest(&decoded), proof_term_digest(&proof));

    let all_terms = build_all_ten_constructors_sample();
    for term in &all_terms {
        let bytes = encode_proof_term(term);
        let back = decode_proof_term(&bytes)?;
        assert_eq!(&back, term);
        assert_eq!(encode_proof_term(&back), bytes);
    }

    let sample = encode_proof_term(&all_terms[9]);
    for len in 0..sample.len() {
        assert!(decode_proof_term(&sample[..len]).is_err());
    }
    let mut trailing = sample.clone();
    trailing.push(0);
    assert!(matches!(
        decode_proof_term(&trailing),
        Err(CertError::TrailingBytes { .. })
    ));

    let mut bad_magic = sample.clone();
    bad_magic[0] ^= 1;
    assert_eq!(decode_proof_term(&bad_magic), Err(CertError::BadMagic));

    let mut bad_ver = sample.clone();
    let ver = (CERT_FORMAT_VERSION + 2).to_le_bytes();
    bad_ver[8] = ver[0];
    bad_ver[9] = ver[1];
    assert_eq!(
        decode_proof_term(&bad_ver),
        Err(CertError::UnsupportedVersion {
            found: CERT_FORMAT_VERSION + 2
        })
    );

    let mut bad_kind = sample.clone();
    bad_kind[10] = KIND_PROOF_TERM + 5;
    assert_eq!(
        decode_proof_term(&bad_kind),
        Err(CertError::WrongKind {
            expected: KIND_PROOF_TERM,
            found: KIND_PROOF_TERM + 5
        })
    );

    let mut bad_utf8 = Vec::new();
    bad_utf8.extend_from_slice(&CERT_MAGIC);
    bad_utf8.extend_from_slice(&CERT_FORMAT_VERSION.to_le_bytes());
    bad_utf8.push(KIND_PROOF_TERM);
    bad_utf8.extend_from_slice(&[9, 2, 0xff, 0xfe]);
    assert!(matches!(
        decode_proof_term(&bad_utf8),
        Err(CertError::InvalidTag { .. })
    ));
    Ok(())
}

#[test]
fn coverage_edges_for_codec_fuzz_reflect_cases_and_term_equality() -> TestRes {
    let mut ctx = LawContext::new();
    let (x, y, z) = (sym(80), sym(81), sym(82));

    let mut samples = build_all_ten_constructors_sample();
    samples.push(ProofTerm::Cases {
        on: Box::new(v(x)),
        domain: CaseDomain::Bool,
        arms: vec![],
    });
    samples.push(ProofTerm::Cases {
        on: Box::new(v(x)),
        domain: CaseDomain::IntRange {
            lo: Int::zero(),
            hi: Int::one(),
        },
        arms: vec![],
    });
    samples.push(ProofTerm::Chain {
        kind: ChainKind::Equality,
        claims: vec![
            ProofExpr::binary(BinOp::Lt, v(x), v(y)),
            ProofExpr::binary(BinOp::Gt, v(x), v(y)),
            ProofExpr::binary(BinOp::Ge, v(x), v(y)),
            ProofExpr::binary(BinOp::Ne, v(x), v(y)),
            ProofExpr::and(bt(true), ProofExpr::or(bt(false), imp(bt(true), bt(true)))),
            sub(mul(add(v(x), v(y)), i(2)), i(1)),
        ],
        steps: vec![eval0()],
    });
    samples.push(ProofTerm::Rewrite {
        rule: LawId(0),
        direction: RewriteDir::LeftToRight,
        at: ProofPath(vec![]),
        bindings: vec![],
    });
    samples.push(ProofTerm::Domain {
        var_map: vec![x],
        problem: Box::new(LinearProblem {
            domains: vec![VarDomain::Rat],
            premises: vec![],
            goal: None,
        }),
        cert: FarkasCert {
            steps: vec![FarkasStep::Combine(Combine {
                w1: Int::one(),
                r1: 0,
                w2: Int::one(),
                r2: 0,
                divisor: None,
            })],
        },
    });
    for term in &samples {
        let bytes = encode_proof_term(term);
        assert_eq!(&decode_proof_term(&bytes)?, term);
        for len in 0..bytes.len() {
            assert!(decode_proof_term(&bytes[..len]).is_err());
        }
    }

    let mut hdr = Vec::new();
    hdr.extend_from_slice(&CERT_MAGIC);
    hdr.extend_from_slice(&CERT_FORMAT_VERSION.to_le_bytes());
    hdr.push(KIND_PROOF_TERM);
    for payload in [
        vec![99u8],
        vec![0, 1, 1, 0, 99],
        vec![1, 0, 1, 99],
        vec![1, 0, 0, 0, 0, 1, 99],
        vec![2, 0, 99],
        vec![2, 0, 0, 1, 99],
        vec![3, 99],
        vec![4, 1, 0, 99],
        vec![7, 99],
        vec![7, 0, 99],
        vec![7, 2, 99],
        vec![7, 3, 99],
    ] {
        let mut buf = hdr.clone();
        buf.extend_from_slice(&payload);
        assert!(matches!(
            decode_proof_term(&buf),
            Err(CertError::InvalidTag { .. })
        ));
    }

    assert_ne!(samples[0], samples[1]);
    assert_ne!(
        ProofTerm::Chain {
            kind: ChainKind::Equality,
            claims: vec![bt(true)],
            steps: vec![eval0()],
        },
        ProofTerm::Chain {
            kind: ChainKind::Implication,
            claims: vec![bt(true)],
            steps: vec![eval0()],
        }
    );
    assert_ne!(
        ProofTerm::Cases {
            on: Box::new(v(x)),
            domain: CaseDomain::Bool,
            arms: vec![CaseArm {
                value: ProofVal::Bool(true),
                proof: eval0(),
            }],
        },
        ProofTerm::Cases {
            on: Box::new(v(x)),
            domain: CaseDomain::Bool,
            arms: vec![CaseArm {
                value: ProofVal::Bool(false),
                proof: eval0(),
            }],
        }
    );
    assert_ne!(
        ProofTerm::Cases {
            on: Box::new(v(x)),
            domain: CaseDomain::Bool,
            arms: vec![],
        },
        ProofTerm::Cases {
            on: Box::new(v(y)),
            domain: CaseDomain::Bool,
            arms: vec![],
        }
    );
    assert_ne!(
        ProofTerm::Induction {
            on: x,
            base: Box::new(eval0()),
            step: Box::new(eval0()),
        },
        ProofTerm::Induction {
            on: y,
            base: Box::new(eval0()),
            step: Box::new(eval0()),
        }
    );
    assert_ne!(
        ProofTerm::Implies {
            assume: Box::new(bt(true)),
            then: Box::new(eval0()),
        },
        ProofTerm::Implies {
            assume: Box::new(bt(false)),
            then: Box::new(eval0()),
        }
    );

    let sound_taut = ctx.register_axiom(vec![], bt(true))?;
    ctx.bind_reflect_proc(sound_taut, ReflectProc::Tautology)?;
    let sound_poly = ctx.register_axiom(vec![], bt(true))?;
    ctx.bind_reflect_proc(sound_poly, ReflectProc::NormalizedPolyEq)?;

    for taut in [
        not(ProofExpr::and(not(v(x)), v(x))),
        imp(v(x), v(x)),
        imp(ProofExpr::and(v(x), v(y)), v(y)),
        imp(v(x), ProofExpr::or(v(x), v(y))),
    ] {
        assert_eq!(
            ProofKernel::verify(
                &ctx,
                &taut,
                &ProofTerm::Reflect {
                    sound: sound_taut,
                    formula: Box::new(taut.clone()),
                    formula_digest: expr_digest(&taut),
                }
            )?
            .grade(),
            Grade::Proved
        );
    }
    for non_taut in [not(v(x)), v(x), ProofExpr::or(v(x), v(y))] {
        assert_eq!(
            ProofKernel::verify(
                &ctx,
                &non_taut,
                &ProofTerm::Reflect {
                    sound: sound_taut,
                    formula: Box::new(non_taut.clone()),
                    formula_digest: expr_digest(&non_taut),
                }
            ),
            Err(ProofError::ReflectDecisionFalse)
        );
    }
    let poly3 = eq(
        mul(add(v(z), v(x)), add(v(y), v(x))),
        add(
            add(mul(v(z), v(y)), mul(v(z), v(x))),
            add(mul(v(x), v(y)), mul(v(x), v(x))),
        ),
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &poly3,
            &ProofTerm::Reflect {
                sound: sound_poly,
                formula: Box::new(poly3.clone()),
                formula_digest: expr_digest(&poly3),
            }
        )?
        .grade(),
        Grade::Proved
    );
    let non_poly = eq(
        ProofExpr::binary(BinOp::DivEuclid, v(x), i(2)),
        ProofExpr::binary(BinOp::DivEuclid, v(x), i(2)),
    );
    for bad_poly in [bt(true), non_poly, eq(bt(true), bt(true))] {
        assert_eq!(
            ProofKernel::verify(
                &ctx,
                &bad_poly,
                &ProofTerm::Reflect {
                    sound: sound_poly,
                    formula: Box::new(bad_poly.clone()),
                    formula_digest: expr_digest(&bad_poly),
                }
            ),
            Err(ProofError::ReflectDecisionFalse)
        );
    }
    // Anti-blowup cap in poly_mul (> 4,096 monomials) AND poly_add (> 4,096 monomials).
    let mut sum_a = v(sym(200));
    let mut sum_b = v(sym(300));
    for k in 1..65u32 {
        sum_a = add(sum_a, v(sym(200 + k)));
        sum_b = add(sum_b, v(sym(300 + k)));
    }
    let huge_poly = eq(mul(sum_a, sum_b), i(0));
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &huge_poly,
            &ProofTerm::Reflect {
                sound: sound_poly,
                formula: Box::new(huge_poly.clone()),
                formula_digest: expr_digest(&huge_poly),
            }
        ),
        Err(ProofError::ReflectDecisionFalse)
    );
    let mut big_sum = v(sym(400));
    for k in 1..4_105u32 {
        big_sum = add(big_sum, v(sym(400 + k)));
    }
    let huge_add = eq(big_sum, i(0));
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &huge_add,
            &ProofTerm::Reflect {
                sound: sound_poly,
                formula: Box::new(huge_add.clone()),
                formula_digest: expr_digest(&huge_add),
            }
        ),
        Err(ProofError::ReflectDecisionFalse)
    );

    let ge_range = ProofExpr::and(
        ProofExpr::binary(BinOp::Ge, v(x), i(0)),
        ProofExpr::binary(BinOp::Ge, i(0), v(x)),
    );
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &imp(ge_range.clone(), eq(v(x), i(0))),
            &ProofTerm::Implies {
                assume: Box::new(ge_range),
                then: Box::new(ProofTerm::Cases {
                    on: Box::new(v(x)),
                    domain: CaseDomain::IntRange {
                        lo: Int::zero(),
                        hi: Int::zero(),
                    },
                    arms: vec![CaseArm {
                        value: ProofVal::Int(Int::zero()),
                        proof: ProofTerm::Eval {
                            domains: vec![EvalBinding {
                                var: x,
                                domain: EvalDomain::IntRange {
                                    lo: Int::zero(),
                                    hi: Int::zero(),
                                },
                            }],
                            max_points: 4,
                        },
                    }],
                }),
            }
        )?
        .grade(),
        Grade::Proved
    );
    let rev_atom = ProofExpr::and(bt(true), eq(ProofExpr::atom_lit(y), v(x)));
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &imp(rev_atom.clone(), eq(v(x), ProofExpr::atom_lit(y))),
            &ProofTerm::Implies {
                assume: Box::new(rev_atom),
                then: Box::new(ProofTerm::Cases {
                    on: Box::new(v(x)),
                    domain: CaseDomain::FiniteAtoms(vec![y]),
                    arms: vec![CaseArm {
                        value: ProofVal::Atom(y),
                        proof: ProofTerm::Eval {
                            domains: vec![EvalBinding {
                                var: x,
                                domain: EvalDomain::FiniteVals(vec![ProofVal::Atom(y)]),
                            }],
                            max_points: 4,
                        },
                    }],
                }),
            }
        )?
        .grade(),
        Grade::Proved
    );
    for bad_dom in [
        CaseDomain::FiniteAtoms(vec![]),
        CaseDomain::FiniteAtoms(vec![y, y]),
        CaseDomain::IntRange {
            lo: Int::from(3),
            hi: Int::from(1),
        },
        CaseDomain::IntRange {
            lo: Int::zero(),
            hi: Int::from(i64::MAX).add(&Int::from(10)),
        },
    ] {
        assert_eq!(
            ProofKernel::verify(
                &ctx,
                &bt(true),
                &ProofTerm::Cases {
                    on: Box::new(v(x)),
                    domain: bad_dom,
                    arms: vec![],
                }
            ),
            Err(ProofError::UnjustifiedCaseDomain)
        );
    }
    assert_eq!(
        ProofKernel::verify(
            &ctx,
            &bt(true),
            &ProofTerm::Cases {
                on: Box::new(bt(true)),
                domain: CaseDomain::Bool,
                arms: vec![CaseArm {
                    value: ProofVal::Bool(true),
                    proof: eval0(),
                }],
            }
        ),
        Err(ProofError::NonExhaustiveCases)
    );
    Ok(())
}

#[test]
fn deep_untrusted_ast_20k_levels_zero_stack_overflow_and_iterative_traits() -> TestRes {
    let ctx = LawContext::new();

    // 1. 25,000-deep ProofVal::Tuple: encode, decode, Clone, PartialEq, Hash, Drop.
    let mut deep_val = ProofVal::Bool(true);
    for _ in 0..25_000usize {
        deep_val = ProofVal::Tuple(vec![deep_val]);
    }
    let deep_val_term = ProofTerm::Reflect {
        sound: LawId(0),
        formula: Box::new(ProofExpr::Val(deep_val.clone())),
        formula_digest: expr_digest(&ProofExpr::Val(deep_val.clone())),
    };
    let val_bytes = encode_proof_term(&deep_val_term);
    let val_back = decode_proof_term(&val_bytes)?;
    assert_eq!(val_back, deep_val_term);
    assert_eq!(val_back.clone(), deep_val_term);
    let mut val_set: FastHashSet<ProofVal> = FastHashSet::default();
    val_set.insert(deep_val.clone());
    assert!(val_set.contains(&deep_val));
    assert_ne!(deep_val, ProofVal::Int(Int::one()));

    // 2. 20,000-deep ProofExpr::Unary(Not, ...): encode, decode, Clone, PartialEq, Hash, verify, Drop.
    let mut deep_not = bt(true);
    for _ in 0..20_000usize {
        deep_not = not(deep_not);
    }
    assert_eq!(
        ProofKernel::verify(&ctx, &deep_not, &eval0())?.grade(),
        Grade::Proved
    );
    let mut expr_set: FastHashSet<ProofExpr> = FastHashSet::default();
    expr_set.insert(deep_not.clone());
    assert!(expr_set.contains(&deep_not));
    assert_ne!(deep_not, bt(true));

    // 3. 20,000-deep ProofTerm::Implies: encode, decode, Clone, PartialEq, verify, Drop.
    let mut deep_goal = bt(true);
    let mut deep_proof = eval0();
    for _ in 0..20_000usize {
        deep_goal = imp(bt(true), deep_goal);
        deep_proof = ProofTerm::Implies {
            assume: Box::new(bt(true)),
            then: Box::new(deep_proof),
        };
    }
    let term_bytes = encode_proof_term(&deep_proof);
    let term_back = decode_proof_term(&term_bytes)?;
    assert_eq!(term_back, deep_proof);
    assert_eq!(term_back.clone(), deep_proof);
    assert_eq!(
        ProofKernel::verify(&ctx, &deep_goal, &term_back)?.grade(),
        Grade::Proved
    );

    // 4. Exercise iterative Clone, PartialEq (equal & unequal), and Hash on all AST variants.
    let all_terms = build_all_ten_constructors_sample();
    for term in &all_terms {
        assert_eq!(term.clone(), *term);
    }
    let (x, y, f) = (sym(1), sym(2), sym(3));
    let variants = [
        ProofExpr::Val(ProofVal::Bool(true)),
        ProofExpr::Val(ProofVal::Int(Int::from(7))),
        ProofExpr::Val(ProofVal::Atom(x)),
        ProofExpr::Val(ProofVal::Tuple(vec![ProofVal::Int(Int::one())])),
        v(x),
        ProofExpr::unary(UnOp::Neg, v(x)),
        ProofExpr::unary(UnOp::Abs, v(x)),
        add(v(x), v(y)),
        sub(v(x), v(y)),
        ProofExpr::If {
            cond: Box::new(bt(true)),
            then_branch: Box::new(i(1)),
            else_branch: Box::new(i(2)),
        },
        ProofExpr::Tuple(vec![v(x)]),
        ProofExpr::Tuple(vec![v(x), v(y)]),
        ProofExpr::call(f, vec![v(x)]),
        ProofExpr::call(y, vec![v(x)]),
        ProofExpr::Let {
            name: x,
            value: Box::new(i(1)),
            body: Box::new(v(x)),
        },
        ProofExpr::Let {
            name: y,
            value: Box::new(i(1)),
            body: Box::new(v(y)),
        },
    ];
    let mut set: FastHashSet<ProofExpr> = FastHashSet::default();
    for (idx, a) in variants.iter().enumerate() {
        let cloned = a.clone();
        assert_eq!(&cloned, a);
        set.insert(cloned);
        for (jdx, b) in variants.iter().enumerate() {
            assert_eq!(a == b, idx == jdx);
        }
    }
    assert_eq!(set.len(), variants.len());
    Ok(())
}

fn build_all_ten_constructors_sample() -> Vec<ProofTerm> {
    let (x, y, f) = (sym(1), sym(2), sym(3));
    let rich = ProofExpr::Let {
        name: x,
        value: Box::new(ProofExpr::Tuple(vec![
            i(7),
            ProofExpr::atom_lit(y),
            bt(true),
        ])),
        body: Box::new(ProofExpr::If {
            cond: Box::new(not(bt(false))),
            then_branch: Box::new(ProofExpr::call(
                f,
                vec![
                    ProofExpr::unary(UnOp::Neg, v(x)),
                    ProofExpr::unary(UnOp::Abs, i(-3)),
                ],
            )),
            else_branch: Box::new(ProofExpr::binary(
                BinOp::ModEuclid,
                ProofExpr::binary(BinOp::DivEuclid, i(9), i(2)),
                i(2),
            )),
        }),
    };
    vec![
        ProofTerm::Eval {
            domains: vec![
                EvalBinding {
                    var: x,
                    domain: EvalDomain::Bool,
                },
                EvalBinding {
                    var: y,
                    domain: EvalDomain::IntRange {
                        lo: Int::zero(),
                        hi: Int::from(2),
                    },
                },
                EvalBinding {
                    var: f,
                    domain: EvalDomain::FiniteVals(vec![ProofVal::Tuple(vec![
                        ProofVal::Bool(true),
                        ProofVal::Atom(x),
                    ])]),
                },
            ],
            max_points: 64,
        },
        ProofTerm::Domain {
            var_map: vec![x],
            problem: Box::new(LinearProblem {
                domains: vec![VarDomain::Int],
                premises: vec![LinearIneq::from_pairs(&[(0, 2)], 5)],
                goal: Some(LinearIneq::from_pairs(&[(0, 1)], 2)),
            }),
            cert: FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::NegatedGoal,
                    FarkasStep::Combine(Combine {
                        w1: Int::one(),
                        r1: 0,
                        w2: Int::one(),
                        r2: 1,
                        divisor: Some(Int::from(2)),
                    }),
                ],
            },
        },
        ProofTerm::Rewrite {
            rule: LawId(0),
            direction: RewriteDir::RightToLeft,
            at: ProofPath(vec![
                PathStep::UnaryArg,
                PathStep::BinaryLhs,
                PathStep::BinaryRhs,
                PathStep::IfCond,
                PathStep::IfThen,
                PathStep::IfElse,
                PathStep::TupleElem(0),
                PathStep::CallArg(1),
                PathStep::LetValue,
                PathStep::LetBody,
            ]),
            bindings: vec![(x, rich.clone())],
        },
        ProofTerm::Chain {
            kind: ChainKind::Implication,
            claims: vec![bt(true), bt(true)],
            steps: vec![eval0()],
        },
        ProofTerm::Cases {
            on: Box::new(v(x)),
            domain: CaseDomain::FiniteAtoms(vec![x, y]),
            arms: vec![
                CaseArm {
                    value: ProofVal::Atom(x),
                    proof: ProofTerm::Assume {
                        why: "a1".to_owned(),
                    },
                },
                CaseArm {
                    value: ProofVal::Atom(y),
                    proof: ProofTerm::Assume {
                        why: "a2".to_owned(),
                    },
                },
            ],
        },
        ProofTerm::Induction {
            on: x,
            base: Box::new(ProofTerm::Assume {
                why: "base".to_owned(),
            }),
            step: Box::new(ProofTerm::Assume {
                why: "step".to_owned(),
            }),
        },
        ProofTerm::Use {
            rule: LawId(1),
            args: vec![rich.clone()],
        },
        ProofTerm::Implies {
            assume: Box::new(bt(true)),
            then: Box::new(ProofTerm::Assume {
                why: "body".to_owned(),
            }),
        },
        ProofTerm::Reflect {
            sound: LawId(2),
            formula: Box::new(rich.clone()),
            formula_digest: expr_digest(&rich),
        },
        ProofTerm::Assume {
            why: "waiver".to_owned(),
        },
    ]
}
