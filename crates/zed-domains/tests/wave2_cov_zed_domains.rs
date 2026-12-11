//! Wave 2 coverage tests for `zed-domains` (`wto_lattice.rs`,
//! `diff_scc_bfct.rs`, `preimage_rel.rs`).

use zed_domains::{
    Bound, CmpOp, Congruence, DiffConstraint, DiffGraph, DiffSolution, FloatInterval64, Guard,
    IntDomain, Interval, LinearConstraint, LinearTerm, PreimageOutcome, ScalarDomain, VarId,
    WtoCtxLattice, WtoLattice, guard_to_linear, narrow_guards,
};
use zed_ds::NodeId;
use zed_num::{CanonF64, Int, Rat};

type TestRes = Result<(), Box<dyn std::error::Error>>;

#[derive(Clone, Debug, PartialEq, Eq)]
struct DummyCtxLat(u8);

impl WtoCtxLattice<()> for DummyCtxLat {
    fn bottom(_ctx: &mut ()) -> Self {
        Self(0)
    }

    fn is_leq(&self, other: &Self, _ctx: &mut ()) -> bool {
        self.0 <= other.0
    }

    fn join(&self, other: &Self, _ctx: &mut ()) -> Self {
        Self(self.0.max(other.0))
    }

    fn widen_with(
        &self,
        next: &Self,
        _landmarks: &[Int],
        _widen_round: usize,
        _ctx: &mut (),
    ) -> Self {
        Self(self.0.max(next.0))
    }
}

#[test]
fn wto_lattice_default_methods_and_impls() {
    // Hits WtoCtxLattice default `narrow` (L51-53) and `on_update` (L55)
    let mut ctx = ();
    let a = DummyCtxLat(3);
    let b = DummyCtxLat(1);
    assert_eq!(a.narrow(&b, &mut ctx), DummyCtxLat(3));
    DummyCtxLat::on_update(NodeId(0), &a, &mut ctx);
    assert_eq!(DummyCtxLat::bottom(&mut ctx), DummyCtxLat(0));
    assert!(b.is_leq(&a, &mut ctx));
    assert_eq!(b.join(&a, &mut ctx), a);
    assert_eq!(b.widen_with(&a, &[], 0, &mut ctx), a);

    // Hits <Interval as WtoLattice>::widen (L71-73) + other WtoLattice trait impl methods
    let iv1 = Interval::closed(Bound::Finite(Int::from(0)), Bound::Finite(Int::from(1)));
    let iv2 = Interval::closed(Bound::Finite(Int::from(0)), Bound::Finite(Int::from(5)));
    let w_iv = <Interval as WtoLattice>::widen(&iv1, &iv2);
    assert!(<Interval as WtoLattice>::is_leq(&iv2, &w_iv));
    let n_iv = <Interval as WtoLattice>::narrow(&w_iv, &iv2);
    assert!(<Interval as WtoLattice>::is_leq(&iv2, &n_iv));

    let f1 = FloatInterval64::singleton(CanonF64::new(1.0));
    let f2 = FloatInterval64::singleton(CanonF64::new(2.0));
    let fj = <FloatInterval64 as WtoLattice>::join(&f1, &f2);
    let fw = <FloatInterval64 as WtoLattice>::widen(&f1, &fj);
    let _fn = <FloatInterval64 as WtoLattice>::narrow(&fw, &fj);

    let s1 = ScalarDomain::int_interval(iv1);
    let s2 = ScalarDomain::int_interval(iv2);
    let sw = <ScalarDomain as WtoLattice>::widen(&s1, &s2);
    assert!(<ScalarDomain as WtoLattice>::is_leq(&s2, &sw));
}

fn add_diff(g: &mut DiffGraph, from: u32, to: u32, w: i64) -> TestRes {
    // DiffConstraint::Diff { to, from, bound } adds edge `from -> to` with weight `bound`.
    g.add(DiffConstraint::Diff {
        to: VarId(to),
        from: VarId(from),
        bound: Int::from(w),
    })?;
    Ok(())
}

#[test]
fn diff_scc_bfct_eq_cycles_contract_tighten_bidir_unsat_and_tree_paths() -> TestRes {
    // 1. bfs_eq_components diff.is_positive() (L181-190):
    // 0 <-> 1 (w=0), 0 <-> 2 (0->2: -1, 2->0: +1), 1 <-> 2 (w=0)
    // offset[0]=0, offset[1]=0, offset[2]=-1; checking 1->2 (w=0): diff = 0 + 0 - (-1) = +1 > 0!
    {
        let mut g = DiffGraph::new(3);
        add_diff(&mut g, 0, 1, 0)?;
        add_diff(&mut g, 1, 0, 0)?;
        add_diff(&mut g, 0, 2, -1)?;
        add_diff(&mut g, 2, 0, 1)?;
        add_diff(&mut g, 1, 2, 0)?;
        add_diff(&mut g, 2, 1, 0)?;
        assert!(matches!(g.solve()?, DiffSolution::Unsat(_)));
    }

    // 2. contract_edges intra-component negative chord (L217-221 + L62) & tree_path depth[b] > depth[a] (L414-416):
    // 0 <-> 1 (0->1: +1, 1->0: -1), 1 <-> 2 (w=0), 0 <-> 3 (w=0); directed chord 2 -> 3 (w = -5)!
    {
        let mut g = DiffGraph::new(4);
        add_diff(&mut g, 0, 1, 1)?;
        add_diff(&mut g, 1, 0, -1)?;
        add_diff(&mut g, 1, 2, 0)?;
        add_diff(&mut g, 2, 1, 0)?;
        add_diff(&mut g, 0, 3, 0)?;
        add_diff(&mut g, 3, 0, 0)?;
        add_diff(&mut g, 2, 3, -5)?;
        assert!(matches!(g.solve()?, DiffSolution::Unsat(_)));
    }

    // 3. Reversed chord 3 -> 2 (w = -5) hits tree_path depth[a] > depth[b] (L410-412)!
    {
        let mut g = DiffGraph::new(4);
        add_diff(&mut g, 0, 1, 1)?;
        add_diff(&mut g, 1, 0, -1)?;
        add_diff(&mut g, 1, 2, 0)?;
        add_diff(&mut g, 2, 1, 0)?;
        add_diff(&mut g, 0, 3, 0)?;
        add_diff(&mut g, 3, 0, 0)?;
        add_diff(&mut g, 3, 2, -5)?;
        assert!(matches!(g.solve()?, DiffSolution::Unsat(_)));
    }

    // 4. contract_edges parallel super-edge tightening (w_red < out[idx].w, L226-233):
    // Comp A = {0, 1} (0<->1: 0), Comp B = {2, 3} (2<->3: 0)
    // 0 -> 2 (w=5), 1 -> 3 (w=2 -> tightens A->B!), 2 -> 0 (w=-1 -> mixed-sign SCC, SAT: 2 + (-1) = +1 >= 0)
    {
        let mut g = DiffGraph::new(4);
        add_diff(&mut g, 0, 1, 0)?;
        add_diff(&mut g, 1, 0, 0)?;
        add_diff(&mut g, 2, 3, 0)?;
        add_diff(&mut g, 3, 2, 0)?;
        add_diff(&mut g, 0, 2, 5)?;
        add_diff(&mut g, 1, 3, 2)?;
        add_diff(&mut g, 2, 0, -1)?;
        assert!(matches!(g.solve()?, DiffSolution::Sat { .. }));
    }

    // 5. try_solve_bidir_tree negative contracted 2-cycle (L271 + L73):
    // Comp A = {0, 1} (0<->1: 0), Comp B = {2}
    // 0 -> 2 (w=1), 2 -> 1 (w=-3) -> contracted A->B (1) & B->A (-3), sum = -2 < 0!
    {
        let mut g = DiffGraph::new(3);
        add_diff(&mut g, 0, 1, 0)?;
        add_diff(&mut g, 1, 0, 0)?;
        add_diff(&mut g, 0, 2, 1)?;
        add_diff(&mut g, 2, 1, -3)?;
        assert!(matches!(g.solve()?, DiffSolution::Unsat(_)));
    }

    Ok(())
}

#[test]
fn preimage_rel_guard_to_linear_utvpi_and_merge_branches() -> TestRes {
    let v0 = VarId(0);
    let v1 = VarId(1);

    // 1. guard_to_linear on ALL 7 Guard variants (L80-145)
    assert!(
        guard_to_linear(&Guard::VarCmpConst {
            var: v0,
            op: CmpOp::Le,
            rhs: Int::from(5),
        })
        .is_some()
    );
    assert!(
        guard_to_linear(&Guard::AddCmpConst {
            x: v0,
            y: v1,
            op: CmpOp::Le,
            rhs: Int::from(10),
        })
        .is_some()
    );
    assert!(
        guard_to_linear(&Guard::SubCmpConst {
            x: v0,
            y: v1,
            op: CmpOp::Ge,
            rhs: Int::from(-3),
        })
        .is_some()
    );
    assert!(
        guard_to_linear(&Guard::ScaleCmpConst {
            coeff: Int::from(2),
            x: v0,
            op: CmpOp::Eq,
            rhs: Int::from(6),
        })
        .is_some()
    );
    assert!(
        guard_to_linear(&Guard::VarCmpVar {
            x: v0,
            op: CmpOp::Lt,
            y: v1,
        })
        .is_some()
    );
    let lc_sample = LinearConstraint::new(
        vec![LinearTerm {
            var: v0,
            coeff: Rat::from_int(Int::from(2)),
        }],
        CmpOp::Le,
        Rat::from_int(Int::from(8)),
    );
    assert_eq!(
        guard_to_linear(&Guard::Linear(lc_sample.clone())),
        Some(lc_sample)
    );
    assert!(
        guard_to_linear(&Guard::ModEq {
            x: v0,
            modulus: Int::from(2),
            rem: Int::from(0),
        })
        .is_none()
    );

    // 2. linear_to_utvpi edge branches (Ne, non-integer rhs, non-unit 1-term coeff) + combined UTVPI + AcyclicLinear
    let env_top = vec![ScalarDomain::Top, ScalarDomain::Top];
    let guards_combo = vec![
        Guard::AddCmpConst {
            x: v0,
            y: v1,
            op: CmpOp::Le,
            rhs: Int::from(10),
        },
        Guard::AddCmpConst {
            x: v0,
            y: v1,
            op: CmpOp::Ge,
            rhs: Int::from(0),
        },
        Guard::SubCmpConst {
            x: v0,
            y: v1,
            op: CmpOp::Le,
            rhs: Int::from(4),
        },
        Guard::SubCmpConst {
            x: v0,
            y: v1,
            op: CmpOp::Ge,
            rhs: Int::from(-4),
        },
        // Non-unit 1-term Linear -> hits linear_to_utvpi `[t] => _ => Vec::new()` (L177)
        Guard::Linear(LinearConstraint::new(
            vec![LinearTerm {
                var: v0,
                coeff: Rat::from_int(Int::from(2)),
            }],
            CmpOp::Le,
            Rat::from_int(Int::from(12)),
        )),
        // Non-integer rhs Linear -> hits linear_to_utvpi L153
        Guard::Linear(LinearConstraint::new(
            vec![LinearTerm {
                var: v1,
                coeff: Rat::one(),
            }],
            CmpOp::Le,
            Rat::new(Int::from(9), Int::from(2))?,
        )),
        // CmpOp::Ne Linear -> hits linear_to_utvpi L153
        Guard::Linear(LinearConstraint::new(
            vec![LinearTerm {
                var: v0,
                coeff: Rat::one(),
            }],
            CmpOp::Ne,
            Rat::from_int(Int::from(99)),
        )),
    ];
    let out = narrow_guards(&env_top, &guards_combo)?;
    assert!(matches!(out, PreimageOutcome::Narrowed(_)));

    // 3. Congruence conflict during merge_bounds_into_env -> IntDomain::reduce == None (L454-455):
    // v0 is even (`2k`), relational guards force v0 + v1 == 3 and v0 - v1 == -1 => v0 == 1 (odd -> UNSAT!)
    let even_dom = IntDomain::reduce(
        Interval::closed(Bound::Finite(Int::from(0)), Bound::Finite(Int::from(10))),
        Congruence::new(Int::from(2), Int::from(0)),
        None,
    )
    .ok_or("even_dom")?;
    let env_even = vec![
        ScalarDomain::Int(even_dom),
        ScalarDomain::int_interval(Interval::closed(
            Bound::Finite(Int::from(0)),
            Bound::Finite(Int::from(10)),
        )),
    ];
    let guards_odd = vec![
        Guard::AddCmpConst {
            x: v0,
            y: v1,
            op: CmpOp::Eq,
            rhs: Int::from(3),
        },
        Guard::SubCmpConst {
            x: v0,
            y: v1,
            op: CmpOp::Eq,
            rhs: Int::from(-1),
        },
    ];
    assert_eq!(
        narrow_guards(&env_even, &guards_odd)?,
        PreimageOutcome::Empty
    );

    // 4. UtvpiSolution::Unsat in solve_relational_guards (L260, L413)
    let guards_unsat = vec![
        Guard::AddCmpConst {
            x: v0,
            y: v1,
            op: CmpOp::Le,
            rhs: Int::from(0),
        },
        Guard::AddCmpConst {
            x: v0,
            y: v1,
            op: CmpOp::Ge,
            rhs: Int::from(5),
        },
    ];
    assert_eq!(
        narrow_guards(&env_top, &guards_unsat)?,
        PreimageOutcome::Empty
    );

    Ok(())
}
