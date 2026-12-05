//! Comprehensive 2-way differential parity (`lower_gen_unit_to_zir` ==
//! `lower_unit_to_kernel`) and coverage suite for generation loops, facets,
//! cross-function loop inlining, self-lookback frames, conditional break/primed
//! trees, fallible `for` loops, compound/anonymous recursive `.fold`/`.map`
//! shapes, and 3D boundary-box collision sweeps.

#![forbid(unsafe_code)]

mod t4_zir_vm;

use std::error::Error;

use t4_zir_vm::{V, assert_zir_kernel_parity, eval_zir_entry};
use zed_check::check_module_source;
use zed_check::elab::{lower_gen_unit_to_zir, lower_unit_to_kernel};
use zed_check::gen_check::{MultiDimBoundary, check_multi_dim_boundary_collisions};
use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};

type TestResult = Result<(), Box<dyn Error>>;

#[test]
fn top_level_cross_fn_faceted_loops_and_whole_frame_self_lookback_parity() -> TestResult {
    let src = r#"
top_sim = loop t {
  while t < 3;
  initial a, b = (1, 10);
  a' = a + 1;
  b' = b + 2;
};

make_walk(n: int) = {
  local lim = n + 1;
  loop t {
    while t < lim;
    initial x = 0;
    x' = x + 2;
  }
};

probe_all(k0: int, k2: int, d_ok: int, d_zero: int) {
  local r = make_walk(2);
  local r_direct_len = make_walk(2)::len;
  local r_direct_f = make_walk(2)::frames[k0] is #notFound;
  local n = 2;
  local r_pun = make_walk(n:);
  local r_ok = make_walk(4 div d_ok);
  local r_err = make_walk(4 div d_zero) is #divByZero;

  // Multi-variable ring buffers (`base_off > 0`) + whole-frame lookback (`walk::frames[t - 2]`).
  local walk = loop t {
    while t < 5;
    initial a = 1;
    initial b = 10;
    initial walk::frames[-2].a = 0;
    initial walk::frames[-2].b = 5;
    local prev = walk::frames[t - 2];
    local c0 = walk::frames[-2].a;
    a' = prev.a + 1;
    b' = prev.b + 2 + c0;
  };

  // Whole-frame lookback with gv-only loop + explicit `::frames` read.
  local hist = loop t {
    while t < 4;
    initial p = 1;
    local prev = hist::frames[t - 1];
    p' = prev.p + 1;
  };
  local hist_f = hist::frames[k2] else #outOfBounds -> ({ p: -1 });

  // Explicit `with bound(0)` suppresses retained frame map (`::frames` returns empty map).
  local z = loop t {
    while t < 3;
    initial k = 0;
    k' = k + 1;
  };
  local z_empty = (z::frames with bound(0))[k0] else #notFound -> ({ k: -9 });
  local z_ok = (z::frames with bound(2))[k2] else #outOfBounds -> ({ k: -1 });

  (
    top_sim.a,
    top_sim.b,
    top_sim::len,
    r.x,
    r::len,
    r_direct_len,
    r_direct_f,
    r_pun::len,
    r_ok.x,
    r_err,
    walk.a,
    walk.b,
    hist.p,
    hist_f.p,
    z_empty.k,
    z_ok.k,
  )
}

main() = probe_all(1, 2, 2, 0);
"#;
    let (val, _) = assert_zir_kernel_parity(src)?;
    assert_eq!(
        val,
        V::Tuple(vec![
            V::Int(4),
            V::Int(16),
            V::Int(3),
            V::Int(6),
            V::Int(3),
            V::Int(3),
            V::Bool(false),
            V::Int(3),
            V::Int(6),
            V::Bool(true),
            V::Int(3),
            V::Int(11),
            V::Int(5),
            V::Int(4),
            V::Int(-9),
            V::Int(3),
        ])
    );
    Ok(())
}

#[test]
fn kernel_and_zir_conditional_match_breaks_primed_trees_and_carry_forward_parity() -> TestResult {
    let src = r#"
run_tree(n: int) {
  local sim = loop t {
    while t < n;
    initial x = 0;
    initial y = 10 with carryForward;
    initial tag = #ok;
    u1 = t * 2;
    if t >= 1 {
      local unused_pre = 100 div 0;
      local used_pre = u1 + 1;
      if used_pre == 7 {
        break;
      };
      match t {
        4 -> { break; },
        _ -> { _ = unused_pre; if false { break; }; },
      };
    };
    u2 = u1 + 5;
    if u2 == 15 {
      break;
    };
    post = u2 * 3;
    match t {
      0 -> {
        local step_inc = 2;
        x' = x + step_inc;
        y' = y + 1;
      },
      1 -> {
        x' = x + post;
      },
      _ -> {
        x' = x + 1;
        y' = y + 2;
      },
    };
    tag' = if x > 20 { #big } else { #ok };
    until t >= 10;
  };
  local f0 = sim::frames[0] else #notFound -> ({ x: -1, y: 0, tag: #ok, u1: 0, u2: 0, post: 0 });
  (sim.x, sim.y, sim::len, f0.x)
}

run_bare_and_else_break(lim: int) {
  local b1 = loop t {
    while t < 5;
    initial x = 7;
    break;
    x' = x + 1;
  };
  local b2 = loop t {
    while t < 6;
    initial x = 0;
    if t < lim {
      x' = x + 10;
    } else {
      break;
    };
  };
  local b3 = loop t {
    while t < 4;
    initial x = 0;
    x' = x + 1;
    until x' >= 3;
  };
  (b1.x, b1::len, b2.x, b2::len, b3.x, b3::len)
}

main() = (run_tree(6), run_tree(2), run_bare_and_else_break(2));
"#;
    let (val, _) = assert_zir_kernel_parity(src)?;
    assert_eq!(
        val,
        V::Tuple(vec![
            V::Tuple(vec![V::Int(24), V::Int(13), V::Int(4), V::Int(2)]),
            V::Tuple(vec![V::Int(23), V::Int(11), V::Int(2), V::Int(2)]),
            V::Tuple(vec![
                V::Int(7),
                V::Int(1),
                V::Int(20),
                V::Int(3),
                V::Int(3),
                V::Int(3),
            ]),
        ])
    );
    Ok(())
}

#[test]
fn for_fallible_iterators_guards_and_nested_multigen_zir_coverage() -> TestResult {
    let src = r#"
maybe_arr(ok: bool) -> [int] | #empty = if ok { [10, 20] } else { #empty };

run_for(ok: bool, d: int) {
  local a = for x in maybe_arr(ok) { x + 1 };
  local b = for i in 0..<2, x in maybe_arr(ok) { i * 100 + x };
  local c = for i in 1..=3 where i != 2 {
    while (10 div (i + d)) > 0;
    until (10 div (i + d)) == 1;
    i * 10
  };
  local e = for i in 0..<4 {
    match i {
      2 -> { break; },
      _ -> { if false { break; }; },
    };
    i + 1
  };
  local m = { 2 -> 20, 1 -> 10 };
  local s = Set(3, 1);
  local mk = for k -> v in m { k * 100 + v };
  local sk = for k -> v in s { k + v };
  (a, b, c, e, mk, sk)
}

main() = (run_for(true, 1), run_for(false, 0));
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
    let empty_sym = interner.get("empty").ok_or("empty")?;
    assert_eq!(
        ans,
        V::Tuple(vec![
            V::Tuple(vec![
                V::Array(vec![V::Int(11), V::Int(21)]),
                V::Array(vec![V::Int(10), V::Int(20), V::Int(110), V::Int(120)]),
                V::Array(vec![V::Int(10), V::Int(30)]),
                V::Array(vec![V::Int(1), V::Int(2)]),
                V::Array(vec![V::Int(110), V::Int(220)]),
                V::Array(vec![V::Int(2), V::Int(6)]),
            ]),
            V::Tuple(vec![
                V::Atom(empty_sym, None),
                V::Atom(empty_sym, None),
                V::Array(vec![V::Int(10), V::Int(30)]),
                V::Array(vec![V::Int(1), V::Int(2)]),
                V::Array(vec![V::Int(110), V::Int(220)]),
                V::Array(vec![V::Int(2), V::Int(6)]),
            ]),
        ])
    );

    let src_fail = r#"
fail_for(d: int) = for i in 0..<3 {
  while (10 div d) > 0;
  i
};
main() = fail_for(0);
"#;
    let mut i2 = Interner::new();
    let (p2, r2, t2) = check_module_source(FileId(0), src_fail, &mut i2);
    assert!(!t2.has_errors(), "{:?}", t2.diags);
    let u2 = lower_gen_unit_to_zir(&p2.arena, &p2.top_decls, &r2, &t2, &i2)?;
    assert_eq!(
        eval_zir_entry(&u2.module, &i2)?,
        V::Atom(i2.get("divByZero").ok_or("divByZero")?, None)
    );
    Ok(())
}

#[test]
fn rec_fold_and_map_tuple_mapval_pure_euler_and_punned_parity() -> TestResult {
    let src = r#"
type PairTree(A) = #ptLeaf(A) | #ptNode((PairTree(A), PairTree(A)));
type Trie(A) = #tip(A) | #branch(Map(int, Trie(A)));
type PureTree = #leaf(int) | #node(PureTree, PureTree);

main() {
  // 1. Tuple-payload recursive type `.map` + `.fold`.
  local pt0: PairTree(int) = #ptNode((#ptLeaf(2), #ptNode((#ptLeaf(3), #ptLeaf(5)))));
  local pt1 = pt0.map(A: (x: int) -> x * 2);
  local pt_sum = pt1.fold((l: #ptLeaf(int) | #ptNode((int, int))) -> match l {
    #ptLeaf(v) -> v,
    #ptNode((a, b)) -> a + b,
  });

  // 2. Map-value-payload recursive type `.map` + `.fold`.
  local tr0: Trie(int) = #branch({ 1 -> #tip(4), 2 -> #branch({ 3 -> #tip(6) }) });
  local tr1 = tr0.map(A: (x: int) -> x + 1);
  local tr_sum = tr1.fold((l: #tip(int) | #branch(Map(int, int))) -> match l {
    #tip(v) -> v,
    #branch(mp) -> (mp[1] else #notFound -> 0) + (mp[2] else #notFound -> 0) + (mp[3] else #notFound -> 0),
  });

  // 3. Pure Euler-tour `.fold` with punned algebra argument.
  local e0: PureTree = #node(#leaf(10), #node(#leaf(20), #leaf(30)));
  local PureTree = (l: #leaf(int) | #node(int, int)) -> match l {
    #leaf(v) -> v,
    #node(a, b) -> a + b,
  };
  local e_sum = e0.fold(PureTree:);

  (pt_sum, tr_sum, e_sum)
}
"#;
    let (val, _) = assert_zir_kernel_parity(src)?;
    assert_eq!(val, V::Tuple(vec![V::Int(20), V::Int(12), V::Int(60)]));
    Ok(())
}

#[test]
fn anonymous_mu_fold_shape_lowering_zir_and_kernel() -> TestResult {
    // Exercise `build_anonymous_mu_fold_graph` + `lower_type_node_shape` across
    // `Atom`, `AtomPayload(Tuple)`, `Record`, `Array`, `Union`, `MuVar(0)`, and `PassThrough`.
    let src = r#"
run(x: Any) -> int {
  x.fold((_l: Any) -> 1)
}
"#;
    let mut interner = Interner::new();
    let parsed = zed_syntax::parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = zed_check::standard_prelude_with_collections(&mut interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    let mut env = zed_check::TypeEnv::new(&resolved, &mut interner);
    let fold_sym = interner.intern("fold");
    let z_sym = interner.intern("z");
    let p_sym = interner.intern("p");
    let r_sym = interner.intern("r");
    let v_sym = interner.intern("v");
    let arr_sym = interner.intern("arr");
    let mv0 = env.arena.mu_var(0);
    let z_ty = env.arena.atom(z_sym);
    let pair_mv = env.arena.tuple([mv0, mv0]);
    let p_ty = env.arena.atom_payload(p_sym, pair_mv);
    let rec_ty = env.arena.record([(v_sym, mv0)]);
    let r_ty = env.arena.atom_payload(r_sym, rec_ty);
    let arr_mv = env.arena.array(mv0);
    let a_ty = env.arena.atom_payload(arr_sym, arr_mv);
    let body = env
        .arena
        .union([z_ty, p_ty, r_ty, a_ty, pair_mv, rec_ty, env.arena.int_ty]);
    let anon_mu = env.arena.mu(None, body).map_err(|e| format!("{e:?}"))?;

    // Locate the `x.fold(...)` method call and receiver expression IDs.
    let mut call_eid = None;
    let mut recv_eid = None;
    for raw in 0..parsed.arena.expr_count() {
        let eid = zed_syntax::ast::ExprId(u32::try_from(raw).unwrap_or(0));
        if let Some(zed_syntax::ast::Expr::MethodCall {
            receiver, method, ..
        }) = parsed.arena.expr(eid)
            && *method == fold_sym
        {
            call_eid = Some(eid);
            recv_eid = Some(*receiver);
            break;
        }
    }
    let call_id = call_eid.ok_or("fold call id")?;
    let recv_id = recv_eid.ok_or("fold recv id")?;
    let typed_base = zed_check::check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    let _ = typed_base;
    let pair_int = env.arena.tuple([env.arena.int_ty, env.arena.int_ty]);
    let rec_int = env.arena.record([(v_sym, env.arena.int_ty)]);
    let arr_int = env.arena.array(env.arena.int_ty);
    let p_int = env.arena.atom_payload(p_sym, pair_int);
    let r_int = env.arena.atom_payload(r_sym, rec_int);
    let a_int = env.arena.atom_payload(arr_sym, arr_int);
    let layer_ty = env.arena.union([
        z_ty,
        p_int,
        r_int,
        a_int,
        pair_int,
        rec_int,
        env.arena.int_ty,
    ]);
    let bad_sym = interner.intern("bad");
    let bad_atom = env.arena.atom(bad_sym);
    let ret_ty = env.arena.union([env.arena.int_ty, bad_atom]);
    let alg_ty = env.arena.func([layer_ty], ret_ty);
    env.expr_types.insert(recv_id.0, anon_mu);
    let _ = zed_check::calls::resolve_call(
        &mut env,
        &parsed.arena,
        &resolved,
        &interner,
        zed_check::calls::CallSite {
            call_id,
            callee_expr: None,
            callee_ty: None,
            callee_name: fold_sym,
            span: Span::synthetic(),
        },
        &[
            zed_check::calls::ResolvedCallArg {
                label: None,
                ty: anon_mu,
                span: Span::synthetic(),
            },
            zed_check::calls::ResolvedCallArg {
                label: None,
                ty: alg_ty,
                span: Span::synthetic(),
            },
        ],
    );
    let env_typed = env.into_typed_unit();
    assert!(env_typed.rec_fold_plan(call_id).is_some());
    let z_ok = lower_gen_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &env_typed,
        &interner,
    );
    let k_ok = lower_unit_to_kernel(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &env_typed,
        &interner,
    );
    assert!(z_ok.is_ok(), "anon mu zir failed: {:?}", z_ok.err());
    assert!(k_ok.is_ok(), "anon mu kernel failed: {:?}", k_ok.err());
    Ok(())
}

#[test]
fn boundary_boxes_radix_256_and_3d_segment_tree_coverage() {
    let sp = |s: u32, e: u32| Span::new(FileId(0), BytePos(s), BytePos(e));
    let mut boxes = Vec::with_capacity(262);
    for i in 0..260i64 {
        let base = i * 4;
        boxes.push(MultiDimBoundary {
            box_bounds: vec![(base, base + 1), (0, 20), (0, 10)],
            span: sp(i as u32, i as u32 + 1),
        });
    }
    assert!(check_multi_dim_boundary_collisions(&boxes).is_empty());
    boxes.push(MultiDimBoundary {
        box_bounds: vec![(0, 45), (5, 15), (2, 8)],
        span: sp(900, 901),
    });
    boxes.push(MultiDimBoundary {
        box_bounds: vec![(0, 45), (6, 12), (3, 7)],
        span: sp(901, 902),
    });
    let cols = check_multi_dim_boundary_collisions(&boxes);
    assert!(
        cols.len() >= 25,
        "expected >= 25 collisions, got {}",
        cols.len()
    );
}
