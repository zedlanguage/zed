#![forbid(unsafe_code)]
//! Dedicated regressions for loop-carrier fixpoint widening soundness and
//! `O(N log N)` piecewise disjointness Pigeonhole witness tries & CRT sweeps.

use std::error::Error;

use zed_check::gen_check::disjoint::{
    DisjointnessProof, ExclusiveArm, PiecewiseDomain, PiecewiseWriter,
    check_piecewise_disjointness, check_piecewise_disjointness_paths,
};
use zed_check::{TypedUnit, check_module_source};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::{BytePos, FileId, Span};
use zed_types::{TypeNode, is_subtype};

type TestRes = Result<(), Box<dyn Error>>;

fn sp(i: u32) -> Span {
    Span::new(FileId(0), BytePos(i), BytePos(i + 1))
}

fn check(src: &str) -> (Interner, ResolvedUnit, TypedUnit) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    (interner, resolved, typed)
}

fn find_def(resolved: &ResolvedUnit, interner: &Interner, name: &str) -> Result<DefId, String> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("symbol `{name}` not interned"))?;
    for (def_id, info) in resolved.defs.iter_enumerated() {
        if info.name == sym {
            return Ok(def_id);
        }
    }
    Err(format!("def `{name}` not found"))
}

#[test]
fn loop_carrier_fixpoint_propagates_across_six_and_ten_register_chains() -> TestRes {
    let src = r#"
chain6() = {
    local sim = loop t {
        while t < 10;
        initial r1 = 0;
        initial r2 = 0;
        initial r3 = 0;
        initial r4 = 0;
        initial r5 = 0;
        initial r6 = 0;
        r1' = true;
        r2' = r1;
        r3' = r2;
        r4' = r3;
        r5' = r4;
        r6' = r5;
    };
    sim.r6
};

chain10() = {
    local sim = loop t {
        while t < 20;
        initial r1 = 0;
        initial r2 = 0;
        initial r3 = 0;
        initial r4 = 0;
        initial r5 = 0;
        initial r6 = 0;
        initial r7 = 0;
        initial r8 = 0;
        initial r9 = 0;
        initial r10 = 0;
        r1' = true;
        r2' = r1;
        r3' = r2;
        r4' = r3;
        r5' = r4;
        r6' = r5;
        r7' = r6;
        r8' = r7;
        r9' = r8;
        r10' = r9;
    };
    sim.r10
};
"#;
    let (interner, resolved, mut typed) = check(src);
    assert!(!typed.has_errors(), "unexpected diags: {:?}", typed.diags);
    let int_bool = typed.arena.union([typed.arena.int_ty, typed.arena.bool_ty]);
    for name in ["chain6", "chain10"] {
        let def_id = find_def(&resolved, &interner, name)?;
        let Some(TypeNode::Fn { ret, .. }) =
            typed.def_type(def_id).and_then(|t| typed.arena.get(t))
        else {
            return Err(format!("missing {name} fn type").into());
        };
        let ret = *ret;
        assert!(
            is_subtype(&typed.arena, typed.arena.int_ty, ret)?,
            "{name} return type must include int"
        );
        assert!(
            is_subtype(&typed.arena, typed.arena.bool_ty, ret)?,
            "{name} return type must include bool"
        );
        assert!(
            is_subtype(&typed.arena, ret, int_bool)?,
            "{name} return type must remain tight `int | bool`"
        );
    }

    // Negative control: using `sim.r6` where `int` is required MUST fail typechecking!
    let bad_consumer = r#"
need_int(x: int) -> int = x;
bad_chain6() -> int = {
    local sim = loop t {
        while t < 10;
        initial r1 = 0;
        initial r2 = 0;
        initial r3 = 0;
        initial r4 = 0;
        initial r5 = 0;
        initial r6 = 0;
        r1' = true;
        r2' = r1;
        r3' = r2;
        r4' = r3;
        r5' = r4;
        r6' = r5;
    };
    need_int(sim.r6)
};
"#;
    let (_, _, bad_typed) = check(bad_consumer);
    assert!(
        bad_typed.has_errors(),
        "passing 6-hop `int | bool` register `sim.r6` to `need_int(x: int)` must be rejected"
    );

    // Negative control: declared `initial r6: int = 0;` must fail when `bool` arrives at hop 6!
    let bad_declared = r#"
bad_decl6() = {
    local sim = loop t {
        while t < 10;
        initial r1 = 0;
        initial r2 = 0;
        initial r3 = 0;
        initial r4 = 0;
        initial r5 = 0;
        initial r6: int = 0;
        r1' = true;
        r2' = r1;
        r3' = r2;
        r4' = r3;
        r5' = r4;
        r6' = r5;
    };
    sim.r6
};
"#;
    let (_, _, bad_decl_typed) = check(bad_declared);
    assert!(
        bad_decl_typed.has_errors(),
        "declared `initial r6: int = 0;` must reject propagated `bool` update"
    );

    // Soundness fallback control: growing nested array + 3-carrier wave terminates cleanly.
    let multi_wave = r#"
wave() = {
    local sim = loop t {
        while t < 10;
        initial a = 0;
        initial b = 0;
        a' = if t == 0 { true } else if t == 1 { "s" } else if t == 2 { [a] } else { (a, b) };
        b' = a;
    };
    sim.b
};
"#;
    let (_, _, wave_typed) = check(multi_wave);
    assert!(
        !wave_typed.has_errors(),
        "multi-wave carrier escalation must terminate soundly: {:?}",
        wave_typed.diags
    );
    Ok(())
}

#[test]
fn disjoint_cross_modulus_crt_fallback_and_reverse_sweep() {
    // 1. Snapped sub-lcm overlap: `r=0 mod 2` on `[0, 2]` (hi=2, misses `x0=4`) has larger `hi`
    //    than `r=1 mod 2` on `[1, 1]`, so `horizon` picks `[0, 2]` first for `r=1 mod 3` on `[1, 1]`,
    //    entering `find_crt_match` fallback to locate `r=1 mod 2` at witness `x=1`.
    let p_hit = check_piecewise_disjointness(
        &[
            PiecewiseDomain::Residue {
                modulus: 2,
                rem: 0,
                lo: Some(0),
                hi: Some(2),
                span: sp(0),
                arm: None,
            },
            PiecewiseDomain::Residue {
                modulus: 2,
                rem: 1,
                lo: Some(1),
                hi: Some(1),
                span: sp(1),
                arm: None,
            },
            PiecewiseDomain::Residue {
                modulus: 3,
                rem: 1,
                lo: Some(1),
                hi: Some(1),
                span: sp(2),
                arm: None,
            },
        ],
        false,
    );
    assert!(matches!(
        p_hit,
        DisjointnessProof::Collision(ref cols) if cols.iter().any(|c| c.witness == Some(1))
    ));

    // 2. Snapped sub-lcm non-colliding overlap: `[0, 2] r=0 mod 2` vs `[1, 1] r=1 mod 3` (`x0=4`) -> Disjoint!
    let p_miss = check_piecewise_disjointness(
        &[
            PiecewiseDomain::Residue {
                modulus: 2,
                rem: 0,
                lo: Some(0),
                hi: Some(2),
                span: sp(0),
                arm: None,
            },
            PiecewiseDomain::Residue {
                modulus: 3,
                rem: 1,
                lo: Some(1),
                hi: Some(1),
                span: sp(1),
                arm: None,
            },
        ],
        false,
    );
    assert_eq!(p_miss, DisjointnessProof::Disjoint);

    // 3. Reversed interval start (`e2.lo < e1.lo <= e2.hi`): exercises `swapped = true` sweep!
    let p_rev = check_piecewise_disjointness(
        &[
            PiecewiseDomain::Residue {
                modulus: 2,
                rem: 0,
                lo: Some(4),
                hi: Some(8),
                span: sp(0),
                arm: None,
            },
            PiecewiseDomain::Residue {
                modulus: 3,
                rem: 0,
                lo: Some(0),
                hi: Some(10),
                span: sp(1),
                arm: None,
            },
        ],
        false,
    );
    assert!(matches!(
        p_rev,
        DisjointnessProof::Collision(ref cols) if cols.iter().any(|c| c.witness == Some(6))
    ));
}

#[test]
fn disjoint_pigeonhole_tries_saturated_branch_and_leaf_covers() {
    // Saturate DiagWitnessTrie (> 8 distinct `(branch_id, sym)` pairs + duplicates) and
    // verify an armed bridge still finds a non-exclusive witness across distinct branches.
    let mut pieces = Vec::new();
    for i in 0u32..12 {
        let s = Some(SymId(100 + i));
        let arm = Some(ExclusiveArm {
            branch_id: 200 + (i % 5),
            arm_idx: 0,
        });
        pieces.push(PiecewiseDomain::SymbolicSplit {
            lo_sym: s,
            lo_off: 0,
            hi_sym: s,
            hi_off: 1,
            span: sp(i),
            arm,
        });
        // Duplicate `(branch_id, sym)` in a second arm to hit dedup path cleanly.
        pieces.push(PiecewiseDomain::SymbolicSplit {
            lo_sym: s,
            lo_off: 2,
            hi_sym: s,
            hi_off: 3,
            span: sp(100 + i),
            arm: Some(ExclusiveArm {
                branch_id: 200 + (i % 5),
                arm_idx: 1,
            }),
        });
    }
    pieces.push(PiecewiseDomain::SymbolicSplit {
        lo_sym: Some(SymId(100)),
        lo_off: 0,
        hi_sym: Some(SymId(101)),
        hi_off: 0,
        span: sp(500),
        arm: Some(ExclusiveArm {
            branch_id: 200,
            arm_idx: 2,
        }),
    });
    assert!(matches!(
        check_piecewise_disjointness(&pieces, false),
        DisjointnessProof::Collision(_)
    ));

    // Saturate BridgeWitnessTrie (> 5 unarmed pairs AND > 16 armed `(branch, lo, hi)` triples).
    let mut b_pieces = Vec::new();
    for i in 0u32..24 {
        let lo = Some(SymId(300 + (i % 7)));
        let hi = Some(SymId(400 + ((i + 1) % 7)));
        b_pieces.push(PiecewiseDomain::SymbolicSplit {
            lo_sym: lo,
            lo_off: 0,
            hi_sym: hi,
            hi_off: 0,
            span: sp(i),
            arm: Some(ExclusiveArm {
                branch_id: 500 + (i % 6),
                arm_idx: i / 6,
            }),
        });
        // Also insert unarmed bridges to saturate PairWitness5 (`len >= 5`).
        if i < 8 {
            b_pieces.push(PiecewiseDomain::SymbolicSplit {
                lo_sym: lo,
                lo_off: 0,
                hi_sym: hi,
                hi_off: 0,
                span: sp(1000 + i),
                arm: None,
            });
        }
    }
    assert!(matches!(
        check_piecewise_disjointness(&b_pieces, false),
        DisjointnessProof::Collision(_)
    ));

    // Exclusive-arm symbolic vs residue and arbitrary vs all categories must stay Disjoint!
    let arm0 = [ExclusiveArm {
        branch_id: 99,
        arm_idx: 0,
    }];
    let arm1 = [ExclusiveArm {
        branch_id: 99,
        arm_idx: 1,
    }];
    let arm2 = [ExclusiveArm {
        branch_id: 99,
        arm_idx: 2,
    }];
    let arm3 = [ExclusiveArm {
        branch_id: 99,
        arm_idx: 3,
    }];
    let writers = [
        PiecewiseWriter {
            domain: PiecewiseDomain::SymbolicSplit {
                lo_sym: Some(SymId(1)),
                lo_off: 0,
                hi_sym: Some(SymId(2)),
                hi_off: -1,
                span: sp(0),
                arm: None,
            },
            branch_path: &arm0,
        },
        PiecewiseWriter {
            domain: PiecewiseDomain::Residue {
                modulus: 2,
                rem: 0,
                lo: Some(0),
                hi: Some(10),
                span: sp(1),
                arm: None,
            },
            branch_path: &arm1,
        },
        PiecewiseWriter {
            domain: PiecewiseDomain::Arbitrary {
                span: sp(2),
                arm: None,
            },
            branch_path: &arm2,
        },
        PiecewiseWriter {
            domain: PiecewiseDomain::Interval {
                lo: 0,
                hi: 10,
                span: sp(3),
                arm: None,
            },
            branch_path: &arm3,
        },
    ];
    assert_eq!(
        check_piecewise_disjointness_paths(&writers, false),
        DisjointnessProof::Disjoint
    );
}

#[test]
fn disjoint_sweep_residues_congruent_endpoint_snapping_prevents_horizon_shadowing() {
    let arm1 = Some(ExclusiveArm {
        branch_id: 1,
        arm_idx: 0,
    });
    let arm2 = Some(ExclusiveArm {
        branch_id: 2,
        arm_idx: 0,
    });

    // 1. Unarmed `p0(0..=5)` (writes {0}) MUST NOT shadow armed `(1,0)` collision `p1(1..=20)` vs `p2(2..=20)` at 10.
    let unarmed_shadow = check_piecewise_disjointness(
        &[
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: Some(0),
                hi: Some(5),
                span: sp(0),
                arm: None,
            },
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: Some(1),
                hi: Some(20),
                span: sp(1),
                arm: arm1,
            },
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: Some(2),
                hi: Some(20),
                span: sp(2),
                arm: arm1,
            },
        ],
        false,
    );
    assert!(matches!(
        unarmed_shadow,
        DisjointnessProof::Collision(ref cols) if cols.iter().any(|c| c.witness == Some(10))
    ));

    // Omitting `p2` leaves `{0}` and `{10, 20}` -> Disjoint!
    let unarmed_disjoint = check_piecewise_disjointness(
        &[
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: Some(0),
                hi: Some(5),
                span: sp(0),
                arm: None,
            },
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: Some(1),
                hi: Some(20),
                span: sp(1),
                arm: arm1,
            },
        ],
        false,
    );
    assert_eq!(unarmed_disjoint, DisjointnessProof::Disjoint);

    // 2. Distinct branches `(1,0)` `p0(0..=5)` vs `(2,0)` `p1(1..=20)` & `p2(2..=20)` -> Collision at 10; omitting `p2` -> Disjoint.
    let branch_shadow = check_piecewise_disjointness(
        &[
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: Some(0),
                hi: Some(5),
                span: sp(0),
                arm: arm1,
            },
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: Some(1),
                hi: Some(20),
                span: sp(1),
                arm: arm2,
            },
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: Some(2),
                hi: Some(20),
                span: sp(2),
                arm: arm2,
            },
        ],
        false,
    );
    assert!(matches!(
        branch_shadow,
        DisjointnessProof::Collision(ref cols) if cols.iter().any(|c| c.witness == Some(10))
    ));
    let branch_disjoint = check_piecewise_disjointness(
        &[
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: Some(0),
                hi: Some(5),
                span: sp(0),
                arm: arm1,
            },
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: Some(1),
                hi: Some(20),
                span: sp(1),
                arm: arm2,
            },
        ],
        false,
    );
    assert_eq!(branch_disjoint, DisjointnessProof::Disjoint);

    // 3. Negative-range congruent snapping (`[-15, -1]` snaps to `[-10, -10]`; `[-15, -11]` is empty).
    let neg_hit = check_piecewise_disjointness(
        &[
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: Some(-15),
                hi: Some(-1),
                span: sp(0),
                arm: None,
            },
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: Some(-10),
                hi: Some(-10),
                span: sp(1),
                arm: None,
            },
        ],
        false,
    );
    assert!(matches!(
        neg_hit,
        DisjointnessProof::Collision(ref cols) if cols.iter().any(|c| c.witness == Some(-10))
    ));
    let neg_empty = check_piecewise_disjointness(
        &[
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: Some(-15),
                hi: Some(-11),
                span: sp(0),
                arm: None,
            },
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: Some(-15),
                hi: Some(-11),
                span: sp(1),
                arm: None,
            },
        ],
        false,
    );
    assert_eq!(neg_empty, DisjointnessProof::Disjoint);

    // 4. Full `i64::MIN..=i64::MAX` (`lo: None, hi: None`) snapping: same rem collides at 10, distinct rem disjoint.
    let full_hit = check_piecewise_disjointness(
        &[
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: None,
                hi: None,
                span: sp(0),
                arm: None,
            },
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: Some(10),
                hi: Some(10),
                span: sp(1),
                arm: None,
            },
        ],
        false,
    );
    assert!(matches!(
        full_hit,
        DisjointnessProof::Collision(ref cols) if cols.iter().any(|c| c.witness == Some(10))
    ));
    let full_disjoint = check_piecewise_disjointness(
        &[
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 0,
                lo: None,
                hi: None,
                span: sp(0),
                arm: None,
            },
            PiecewiseDomain::Residue {
                modulus: 10,
                rem: 1,
                lo: None,
                hi: None,
                span: sp(1),
                arm: None,
            },
        ],
        false,
    );
    assert_eq!(full_disjoint, DisjointnessProof::Disjoint);
}
