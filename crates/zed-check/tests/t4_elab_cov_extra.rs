//! Targeted 2-way differential parity (`lower_gen_unit_to_zir` ==
//! `lower_unit_to_kernel`) and coverage tests for remaining loop facet,
//! inline-call bubble, dynamic self-lookback, conditional tree pattern/decl,
//! multi-guard `for`, mutual/abort/pure-Euler `.fold`/`.map`, and bipartite
//! boundary-box paths.

#![forbid(unsafe_code)]

mod t4_zir_vm;

use std::error::Error;

use t4_zir_vm::{V, assert_zir_kernel_parity, eval_zir_entry};
use zed_check::check_module_source;
use zed_check::elab::lower_gen_unit_to_zir;
use zed_check::gen_check::{MultiDimBoundary, check_multi_dim_boundary_collisions};
use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};

type TestResult = Result<(), Box<dyn Error>>;

#[test]
fn faceted_direct_loop_method_inline_bubbles_and_unbounded_self_frames_parity() -> TestResult {
    let src = r#"
top_sim = loop t {
  while t < 3;
  initial a = 1;
  a' = a + 2;
};

top_blk = {
  local step = 2;
  loop t {
    while t < 2;
    initial a = 1;
    a' = a + step;
  }
};

struct Stepper { lim: int }

Stepper.make_m(step: int) = loop t {
  while t < this.lim;
  initial x = 0;
  x' = x + step;
};

choose_loop(flag: bool) = if flag {
  loop t {
    while t < 2;
    initial x = 1;
    x' = x + 1;
  }
} else {
  loop t {
    while t < 3;
    initial x = 10;
    x' = x + 2;
  }
};

run_all(d_ok: int, d_zero: int) {
  // Top-level `::frames` demand (direct, block-wrapped, pattern-bound, and conditional receivers).
  local top_f0 = top_sim::frames[0] else #outOfBounds -> ({ a: -1 });
  local top_blk_f0 = top_blk::frames[0] is #notFound;
  local pat_fr = match choose_loop(true) {
    s -> s::frames[0] is #notFound,
  };
  local if_fr = (if true { top_sim } else { top_sim })::frames[0] is #notFound;

  // Block-tail faceted binding + typed initial + `::len` and `::frames`.
  local blk = {
    local step = 3;
    loop t {
      while t < 3;
      initial x: int = 1;
      x' = x + step;
    }
  };
  local blk_f1_miss = blk::frames[99] is #notFound;

  // Direct loop expressions as `ReadFacet` receivers.
  local dir_len = (loop t {
    while t < 2;
    initial x = 0;
    x' = x + 1;
  })::len;
  local dir_fr = (loop t {
    while t < 2;
    initial x = 5;
    x' = x + 1;
  })::frames[0] else #outOfBounds -> ({ x: -1 });

  // Standalone non-faceted loop.
  local plain = loop t {
    while t < 2;
    initial x = 4;
    x' = x + 3;
  };

  // Non-inlined opaque loop result fallback for `::len` and `::frames`.
  local chosen = choose_loop(true);
  local chosen_len = chosen::len;
  local chosen_fr = chosen::frames[0] is #notFound;

  // Method-call loop inlining with argument atom-bubble guards (`ok`, `#divByZero`, and `::frames`).
  local st = Stepper(lim: 3);
  local m_ok = st.make_m(4 div d_ok);
  local m_ok_len = m_ok::len;
  local m_ok_x = (m_ok else #divByZero -> ({ x: -1 })).x;
  local m_fr = st.make_m(4 div d_ok);
  local m_fr0_miss = m_fr::frames[0] is #notFound;
  local m_fr_err = st.make_m(4 div d_zero);
  local m_fr_err_miss = m_fr_err::frames[0] is #notFound;
  local m_err = st.make_m(4 div d_zero);
  local m_err_is = m_err is #divByZero;

  // Constant negative lookback with external `::frames` tracking + ranged neg boundary + annotated step decl.
  local dyn_walk = loop t {
    while t < 4;
    initial p = 1;
    initial dyn_walk::frames[i in -3..<-1].p = -i * 10;
    type LoopT = int;
    @doc("s") step_v: LoopT = t + 1;
    local prev_neg = dyn_walk::frames[-2].p;
    p' = p + prev_neg + step_v - step_v;
  };
  local dyn_f0 = dyn_walk::frames[0] else #outOfBounds -> ({ p: -1, step_v: 0 });

  // Whole-frame lookback with local gen var `h` excluded from whole-frame records.
  local uf_walk = loop t {
    while t < 3;
    initial p = 1;
    initial h = 10;
    local u = t + 1;
    local prev_f = uf_walk::frames[t - 1];
    p' = prev_f.p + u;
    local h' = h + 1;
    until h' < 0;
  };

  // Whole-frame lookback with external `::frames` tracking (`track_frames == true`) and unbounded self-frames.
  local uf_tracked = loop t {
    while t < 3;
    initial p = 1;
    local prev_f = uf_tracked::frames[t - 1];
    p' = prev_f.p + t + 1;
  };
  local uf_tr0 = uf_tracked::frames[0] else #outOfBounds -> ({ p: -1 });
  local uf_unb = loop t {
    while t < 3;
    initial p = 1;
    local k: int[1..=1] = 1;
    local prev_f = uf_unb::frames[t - k];
    p' = prev_f.p + t + 1;
  };

  // Indexed initial syntax (`initial x[-1] = ...`) + wildcard bind inside loop body.
  local idx_loop = loop t {
    while t < 3;
    initial x[-1] = 2;
    _ = (1, 2);
    x' = x + 3;
  };

  // `with bound(0)` on `::frames`.
  local zb = loop t {
    while t < 3;
    initial k = 0;
    k' = k + 1;
  };
  local zb_zero = (zb::frames with bound(0))[0] is #notFound;

  (
    top_f0.a,
    top_blk_f0,
    pat_fr,
    if_fr,
    blk.x,
    blk::len,
    blk_f1_miss,
    dir_len,
    dir_fr.x,
    plain.x,
    chosen_len,
    chosen_fr,
    m_ok_x,
    m_ok_len,
    m_fr0_miss,
    m_fr_err_miss,
    m_err_is,
    dyn_walk.p,
    dyn_f0.p,
    uf_walk.p,
    uf_tr0.p,
    uf_unb.p,
    idx_loop.x,
    zb_zero,
  )
}

main() = run_all(2, 0);
"#;
    let (val, _) = assert_zir_kernel_parity(src)?;
    assert_eq!(
        val,
        V::Tuple(vec![
            V::Int(3),
            V::Bool(false),
            V::Bool(true),
            V::Bool(true),
            V::Int(10),
            V::Int(3),
            V::Bool(true),
            V::Int(2),
            V::Int(6),
            V::Int(10),
            V::Int(0),
            V::Bool(true),
            V::Int(6),
            V::Int(3),
            V::Bool(false),
            V::Bool(true),
            V::Bool(true),
            V::Int(81),
            V::Int(21),
            V::Int(7),
            V::Int(2),
            V::Int(7),
            V::Int(11),
            V::Bool(true),
        ])
    );
    Ok(())
}

#[test]
fn kernel_and_zir_tree_patterns_guards_decls_and_shortcircuit_breaks_parity() -> TestResult {
    let src = r#"
type Msg = #one(int) | #pair(int, int);

make_msg(t: int) -> Msg = if t == 0 {
  #one(5)
} else {
  #pair(t, t + 1)
};

run_trees(lim: int) {
  local sim = loop t {
    while t < lim;
    initial x = 0 with carryForward;
    initial flag = false with carryForward;
    if t >= 1 {
      local p, _ = (t, t + 10);
      type LocalT = int;
      @total unused_fn(z: LocalT) -> int = z;
      @doc("u") local unused_b = 1;
      _ = unused_b;
      @total helper(v: int = 1) -> int = v + 1;
      @doc("k") local adj = helper(p);
      if adj == 3 {
        break;
      };
      if p == 4 {
        break;
      };
    };
    if t == 1 {
      local bonus = 7;
      if bonus > 0 {
        x' = x + bonus;
      }
    };
    m = make_msg(t);
    match m {
      #one(a) -> {
        x' = x + a;
      },
      #pair(a, b) -> {
        local pair_t = (a, b);
        match pair_t {
          (u, v) where u + v > 2 -> {
            x' = x + u + v;
          },
          _ -> { if false { break; }; },
        };
      },
    };
    match flag {
      true -> {
        x' = x + 100;
      },
      false -> {
        flag' = t >= 1;
      },
    };
    match t {
      n where n == 0 -> {
        x' = x + 1;
      },
      (99 | _) -> { if false { break; }; },
    };
  };
  (sim.x, sim::len)
}

main() = (run_trees(5), run_trees(2));
"#;
    let (val, _) = assert_zir_kernel_parity(src)?;
    assert_eq!(
        val,
        V::Tuple(vec![
            V::Tuple(vec![V::Int(4), V::Int(3)]),
            V::Tuple(vec![V::Int(4), V::Int(2)]),
        ])
    );
    Ok(())
}

#[test]
fn for_multi_while_multi_until_break_tail_and_tailless_zir_coverage() -> TestResult {
    let src = r#"
run_extra_for() {
  local a = for i in 0..<6 {
    while i < 5;
    while i != 4;
    until i == 3;
    until i == 2;
    i * 10
  };
  local b = for i in 0..<3 {
    _ = i;
    ()
  };
  local c = for i in 0..<5 {
    if i == 2 {
      break;
    };
    local k = i + 10;
    k
  };
  (a, b, c)
}

main() = run_extra_for();
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags);
    let z_unit = lower_gen_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let ans = eval_zir_entry(&z_unit.module, &interner)?;
    assert_eq!(
        ans,
        V::Tuple(vec![
            V::Array(vec![V::Int(0), V::Int(10), V::Int(20)]),
            V::Array(vec![V::Unit, V::Unit, V::Unit]),
            V::Array(vec![V::Int(10), V::Int(11)]),
        ])
    );
    Ok(())
}

#[test]
fn rec_fold_map_pure_euler_map_abort_atoms_mutual_and_ast_shapes_parity() -> TestResult {
    let src = r#"
type PureTree(A) = #leaf(A) | #node(PureTree(A), PureTree(A));
type Expr = #lit(int) | #neg(Term);
type Term = #wrap(Expr);
type MExpr(A) = #mLit(A) | #mNeg(MTerm(A));
type MTerm(A) = #mWrap(MExpr(A));
type Tag = #ok | #err;
type Wrap(A) = #box(A);
type RichTree(A) = #rLeaf(A, Tag) | #rRec({ l: RichTree(A), r: RichTree(A) }) | #rVec(Vec(RichTree(A))) | #rPass(Set(int), [int]);
type PartTree = #pLeaf(int) | #pArrow(bool ->? PartTree);
type MixTree = #mLeaf(int) | [MixTree];

@total rebuild_or_abort(l: #leaf(int) | #node(PureTree(int), PureTree(int))) -> PureTree(int) | #bad | #err = match l {
  #leaf(v) -> if v < 0 { #bad } else if v > 99 { #err } else { #leaf(v + 1) },
  #node(a, b) -> #node(a, b),
};

main() {
  // 1. Pure Euler-tour `.map` over multi-arg `#node` + punned `.map` + `.fold` sum.
  local pt0: PureTree(int) = #node(#leaf(2), #node(#leaf(3), #leaf(4)));
  local pt1 = pt0.map(A: (x: int) -> x * 3);
  local A = (x: int) -> x + 1;
  local pt1_pun = pt0.map(A:);
  local pt_sum = pt1.fold((l: #leaf(int) | #node(int, int)) -> match l {
    #leaf(v) -> v,
    #node(a, b) -> a + b,
  }) + pt1_pun.fold((l: #leaf(int) | #node(int, int)) -> match l {
    #leaf(v) -> v,
    #node(a, b) -> a + b,
  });

  // 2. Fallible `.fold` returning specific abort atom `#bad` (both ok and abort paths).
  local pt_ok = pt0.fold((l: #leaf(int) | #node(int, int)) -> match l {
    #leaf(v) -> if v < 0 { #bad } else { v },
    #node(a, b) -> a + b,
  });
  local pt_neg: PureTree(int) = #node(#leaf(2), #leaf(-1));
  local pt_abort = pt_neg.fold((l: #leaf(int) | #node(int, int)) -> match l {
    #leaf(v) -> if v < 0 { #bad } else { v },
    #node(a, b) -> a + b,
  });

  // 2b. Specific-atom abort check (`AbortAtomCheck::SpecificAtoms([#bad, #err])`) where non-abort type is a `Mu` carrying atoms (`PureTree(int)`).
  local spec_ok = pt0.fold(rebuild_or_abort);
  local spec_abort = pt_neg.fold(rebuild_or_abort);
  local spec_ok_v = match spec_ok {
    #node(#leaf(v), _) -> v,
    _ -> -1,
  };

  // 3. Mutual recursive `.fold` and `.map` with labeled member algebras.
  local mex0: MExpr(int) = #mNeg(#mWrap(#mLit(5)));
  local mex1 = mex0.map(A: (x: int) -> x * 4);
  local mex_val = mex1.fold(
    MExpr: (e: #mLit(int) | #mNeg(int)) -> match e {
      #mLit(v) -> v,
      #mNeg(t) -> -t,
    },
    MTerm: (t: #mWrap(int)) -> match t {
      #mWrap(v) -> v + 2,
    },
  );
  local ex: Expr = #neg(#wrap(#lit(7)));
  local ex_val = ex.fold(
    Expr: (e: #lit(int) | #neg(int)) -> match e {
      #lit(v) -> v,
      #neg(t) -> -t,
    },
    Term: (t: #wrap(int)) -> match t {
      #wrap(v) -> v + 1,
    },
  );

  // 4. Non-recursive single-atom `Wrap(A)` `.map` + RichTree(A) with Record, Vec, partial Arrow, and Tag alias.
  local w0: Wrap(int) = #box(10);
  local w1 = w0.map(A: (x: int) -> x + 5);
  local w_out = match w1 { #box(v) -> v };

  local rt0: RichTree(int) = #rRec({
    l: #rVec([#rLeaf(1, #ok), #rLeaf(2, #err)]),
    r: #rRec({ l: #rLeaf(3, #ok), r: #rPass(Set(1), [2]) }),
  });
  local rt1 = rt0.map(A: (x: int) -> x * 10);
  local rt_sum = rt1.fold((l: #rLeaf(int, Tag) | #rRec({ l: int, r: int }) | #rVec([int]) | #rPass(Set(int), [int])) -> match l {
    #rLeaf(v, _t) -> v,
    #rRec(rec) -> rec.l + rec.r,
    #rVec(xs) -> (xs[0] else #outOfBounds -> 0) + (xs[1] else #outOfBounds -> 0),
    #rPass(_s, _a) -> 0,
  });

  local mt: MixTree = [#mLeaf(2), [#mLeaf(3)]];
  local mt_sum = mt.fold((l: #mLeaf(int) | [int]) -> match l {
    #mLeaf(v) -> v,
    xs -> (xs[0] else #outOfBounds -> 0) + (xs[1] else #outOfBounds -> 0),
  });

  local pt_arr: PartTree = #pArrow({ true -> #pLeaf(4) });
  local pt_arr_sum = pt_arr.fold((l: #pLeaf(int) | #pArrow(bool ->? int)) -> match l {
    #pLeaf(v) -> v,
    #pArrow(mp) -> mp[true] else #notFound -> 0,
  });

  (pt_sum, pt_ok, pt_abort is #bad, spec_ok_v, spec_abort is #bad, ex_val, mex_val, w_out, rt_sum + pt_arr_sum + mt_sum)
}
"#;
    let (val, _) = assert_zir_kernel_parity(src)?;
    assert_eq!(
        val,
        V::Tuple(vec![
            V::Int(39),
            V::Int(9),
            V::Bool(true),
            V::Int(3),
            V::Bool(true),
            V::Int(-8),
            V::Int(-22),
            V::Int(15),
            V::Int(69),
        ])
    );
    Ok(())
}

#[test]
fn boundary_boxes_bipartite_radix_256_and_small_self_sweep_coverage() {
    let sp = |s: u32, e: u32| Span::new(FileId(0), BytePos(s), BytePos(e));

    // Small 2D overlap set (< 256) hitting `sweep_1d_self` sort_by_key branch and `axis + 2 >= dims`.
    let mut small = Vec::new();
    for i in 0..20i64 {
        small.push(MultiDimBoundary {
            box_bounds: vec![(0, 10), (i, i + 2)],
            span: sp(i as u32, i as u32 + 1),
        });
    }
    let small_cols = check_multi_dim_boundary_collisions(&small);
    assert!(
        small_cols.len() >= 19,
        "expected >= 19 small 2D collisions, got {}",
        small_cols.len()
    );

    // Large 2D bipartite sweep (`events.len() >= 256`) hitting `sweep_1d_bipartite` radix branch & `active_l.pop()`.
    let mut bip = Vec::with_capacity(300);
    // 140 full-span cover boxes on axis 0, staggered disjoint on axis 1 (so `active_l` expires!).
    for i in 0..140i64 {
        bip.push(MultiDimBoundary {
            box_bounds: vec![(0, 100), (i * 4, i * 4 + 1)],
            span: sp(i as u32, i as u32 + 1),
        });
    }
    // 140 narrow boxes inside `[10, 20]` on axis 0 (forcing segment-tree split & bipartite sweep with >= 280 events!).
    for i in 0..140i64 {
        bip.push(MultiDimBoundary {
            box_bounds: vec![(10, 20), (i * 4, i * 4 + 1)],
            span: sp(300 + i as u32, 301 + i as u32),
        });
    }
    // Add 2 disjoint boxes at `[50, 60]` and `[80, 90]` so axis 0 does not all-overlap.
    bip.push(MultiDimBoundary {
        box_bounds: vec![(50, 60), (0, 1)],
        span: sp(700, 701),
    });
    bip.push(MultiDimBoundary {
        box_bounds: vec![(80, 90), (4, 5)],
        span: sp(701, 702),
    });
    let bip_cols = check_multi_dim_boundary_collisions(&bip);
    assert!(
        bip_cols.len() >= 140,
        "expected >= 140 bipartite collisions, got {}",
        bip_cols.len()
    );
}
