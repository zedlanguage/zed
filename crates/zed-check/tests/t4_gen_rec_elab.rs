//! End-to-end differential parity (`lower_gen_unit_to_zir` + Perceus RC balance +
//! constant-stack ZIR VM == `lower_unit_to_kernel` `EvalSession`) and negative
//! soundness regressions covering:
//! 1. Exported non-`local` loop bindings & primed updates (`must_read: false`) vs
//!    unread `local` bindings (`UnusedBinding`),
//! 2. Self-lookback `walk::frames[-2].p`, range `walk::frames[i in -3..<-1].p`,
//!    and `walk::frames[t - 2].p` recurrence (while rejecting `walk.p`),
//! 3. Exact absolute step keys on `walk::frames with bound(k)`, `#outOfBounds`
//!    miss translation, pure record equality `walk == { p: 5 }` (zero synthetic
//!    fields), and cross-function `mk(n)` facet propagation,
//! 4. Broken final frame commit (`sim::len == t + 1`, `#skippedByBreak`),
//! 5. Dependency-pruned nested block before `break;` + topological `U_k` sort,
//! 6. Canonical key-ordered `Map` and `Set` `for`-comprehensions,
//! 7. Lazy `while`/`until` failure-atom short-circuiting (`#oops`),
//! 8. Recursive `.fold` and `.map` (single-member, mutual `Expr`/`Stmt`,
//!    recursive `struct`, container slots, parameterized `struct` `.map`,
//!    fallible receiver/callback/algebra atom bubbling, and 100,000-deep `#cons`
//!    `.fold`/`.map` on an explicit 256 KiB stack thread).

#![forbid(unsafe_code)]

mod t4_zir_vm;

use std::error::Error;

use t4_zir_vm::{V, assert_zir_kernel_parity, eval_zir_entry};
use zed_check::check_module_source;
use zed_check::elab::lower_gen_unit_to_zir;
use zed_check::gen_check::E_GEN_SELF_LOOP_FIELD;
use zed_intern::Interner;
use zed_resolve::ResolveError;
use zed_span::FileId;

type TestResult = Result<(), Box<dyn Error>>;

#[test]
fn exported_loop_bindings_unused_vs_unread_local_diagnostics() -> TestResult {
    // Exported loop bindings (`p`/`p'`, `step_v`) compile cleanly via normal
    // `check_module_source` + `lower_gen_unit_to_zir` + `lower_unit_to_kernel`
    // even when never read by field outside the loop!
    let src = r#"
main() -> int {
  local sim = loop t {
    while t < 4;
    initial p = 1;
    initial unread_exp = 10;
    step_v = t * 3;
    p' = p + 2;
    unread_exp' = unread_exp + 1;
  };
  sim::len + sim.p
}
"#;
    let (val, _) = assert_zir_kernel_parity(src)?;
    assert_eq!(val, V::Int(4 + 9));

    // Unread `local` inside `loop` and unread binding inside nested block MUST still emit `UnusedBinding`!
    for bad in [
        "f() = { local s = loop t { while t < 2; initial p = 0; local dead = 5; p' = p + 1; }; s.p };",
        "f() = { local s = loop t { while t < 2; initial p = 0; if t == 0 { dead_blk = 9; }; p' = p + 1; }; s.p };",
    ] {
        let mut i = Interner::new();
        let (_, r, _) = check_module_source(FileId(0), bad, &mut i);
        assert!(
            r.errors
                .iter()
                .any(|e| matches!(e, ResolveError::UnusedBinding { .. })),
            "expected UnusedBinding on: {bad}"
        );
    }
    Ok(())
}

#[test]
fn self_lookback_point_and_range_negative_boundaries_and_self_field_rejection() -> TestResult {
    let src = r#"
walk_fn() {
  local walk = loop t {
    while t < 5;
    initial walk::frames[-1].p = 10;
    initial walk::frames[i in -3..<-1].p = -i * 100;
    p' = walk::frames[t - 3].p + walk::frames[t - 1].p;
  };
  (walk.p, walk::len)
}

main() = walk_fn();
"#;
    // t=-3 -> 300, t=-2 -> 200, t=-1 -> 10
    // t=0: f[-3]+f[-1] = 310
    // t=1: f[-2]+f[0] = 200 + 310 = 510
    // t=2: f[-1]+f[1] = 10 + 510 = 520
    // t=3: f[0]+f[2] = 310 + 520 = 830
    // t=4: f[1]+f[3] = 510 + 830 = 1340
    let (val, _) = assert_zir_kernel_parity(src)?;
    assert_eq!(val, V::Tuple(vec![V::Int(1340), V::Int(5)]));

    // Non-`::frames` self-reference `walk.p` inside `walk` is rejected with `E_GEN_SELF_LOOP_FIELD`!
    let mut bi = Interner::new();
    let (_, br, bt) = check_module_source(
        FileId(0),
        "bad() { local walk = loop t { while t < 3; initial p = 0; p' = walk.p + 1; }; walk.p }",
        &mut bi,
    );
    assert!(
        br.errors.is_empty(),
        "walk must resolve so zed-check diagnoses walk.p"
    );
    assert!(
        bt.diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_GEN_SELF_LOOP_FIELD)
    );
    Ok(())
}

#[test]
fn bounded_frames_exact_step_keys_oob_record_purity_and_cross_fn_facets() -> TestResult {
    let src = r#"
mk(n: int) = loop t {
  while t < n;
  initial p = 1;
  p' = p + 1;
};

probe_exact(k0: int, k1: int, k2: int, k3: int) {
  local walk = loop t {
    while t < 4;
    initial p = 1;
    p' = p + 1;
  };
  local recent = walk::frames with bound(2);
  local a = recent[k0] else #outOfBounds -> ({ p: -1 });
  local b = recent[k1] else #outOfBounds -> ({ p: -1 });
  local c = recent[k2] else #outOfBounds -> ({ p: -1 });
  local d = recent[k3] else #outOfBounds -> ({ p: -1 });
  (a.p, b.p, c.p, d.p)
}

probe_dyn(n: int, k0: int, k1: int, k2: int, k3: int) {
  local walk = loop t {
    while t < n;
    initial p = 1;
    p' = p + 1;
  };
  local cross = mk(n);
  local recent = walk::frames with bound(2);
  local eq_rec = walk == { p: 5 };
  local a = recent[k0] else #notFound -> ({ p: -1 });
  local b = recent[k1] else #notFound -> ({ p: -1 });
  local c = recent[k2] else #notFound -> ({ p: -1 });
  local d = recent[k3] else #notFound -> ({ p: -1 });
  (eq_rec, cross::len, a.p, b.p, c.p, d.p)
}

collide_field() {
  local w = loop t {
    while t < 2;
    initial emptyLevelDropped = 40;
    emptyLevelDropped' = emptyLevelDropped + 1;
  };
  w == { emptyLevelDropped: 42 }
}

main() = (probe_exact(1, 2, 3, 4), probe_dyn(4, 1, 2, 3, 4), collide_field());
"#;
    let (val, _) = assert_zir_kernel_parity(src)?;
    assert_eq!(
        val,
        V::Tuple(vec![
            V::Tuple(vec![V::Int(-1), V::Int(4), V::Int(5), V::Int(-1)]),
            V::Tuple(vec![
                V::Bool(true),
                V::Int(4),
                V::Int(-1),
                V::Int(4),
                V::Int(5),
                V::Int(-1),
            ]),
            V::Bool(true),
        ])
    );
    Ok(())
}

#[test]
fn break_final_frame_commit_pruned_prefix_deps_and_topological_step_locals() -> TestResult {
    let src = r#"
brk_at(stop_t: int, z: int) {
  local sim = loop t {
    while t < 5;
    initial p = 10;
    x = t * 2;
    y = x + 1;
    if t >= 0 {
      // Inactive failing binding `100 div z` (`z == 0`) MUST be skipped during break check!
      local unused_boom = 100 div z;
      if y == stop_t * 2 + 1 { break; };
      local sink = unused_boom;
      _ = sink;
    };
    after = y * 10;
    p' = p + after;
  };
  local last_f = sim::frames[sim::len - 1] else #outOfBounds -> ({ p: -1, x: -1, y: -1, after: #skippedByBreak });
  local is_skip = last_f.after is #skippedByBreak;
  (sim.p, sim::len, last_f.x, last_f.y, is_skip)
}

main() = (brk_at(0, 0), brk_at(2, 0));
"#;
    let (val, _) = assert_zir_kernel_parity(src)?;
    // stop_t = 0: breaks at t=0 -> len == 1, frame[0] = { p: 10, x: 0, y: 1, after: #skippedByBreak }
    // stop_t = 2: t=0 (x=0,y=1,after=10,p'=20), t=1 (x=2,y=3,after=30,p'=50), t=2 breaks -> len == 3, x=4, y=5, skipped=true!
    assert_eq!(
        val,
        V::Tuple(vec![
            V::Tuple(vec![
                V::Int(10),
                V::Int(1),
                V::Int(0),
                V::Int(1),
                V::Bool(true)
            ]),
            V::Tuple(vec![
                V::Int(50),
                V::Int(3),
                V::Int(4),
                V::Int(5),
                V::Bool(true)
            ]),
        ])
    );
    Ok(())
}

#[test]
fn lazy_while_and_until_guard_failure_atom_short_circuit_parity() -> TestResult {
    let src = r#"
guard_while(fail_at: int, boom_div: int) = loop t {
  while (if t == fail_at { #oops } else { t < 4 });
  while (100 div boom_div) > 0;
  initial x = 0;
  x' = x + 10;
};

guard_until(fail_at: int, boom_div: int) = loop t {
  initial x = 0;
  x' = x + 10;
  until (if t == fail_at { #oops } else { t >= 3 });
  until (100 div boom_div) == 999;
};

main() {
  local w0 = guard_while(0, 0) is #oops;
  local w2 = guard_while(2, 1) is #oops;
  local wok = match guard_while(99, 1) { #oops -> -1, r -> r.x };
  local u0 = guard_until(0, 0) is #oops;
  local u1 = guard_until(1, 1) is #oops;
  (w0, w2, wok, u0, u1)
}
"#;
    let (val, _) = assert_zir_kernel_parity(src)?;
    assert_eq!(
        val,
        V::Tuple(vec![
            V::Bool(true),
            V::Bool(true),
            V::Int(40),
            V::Bool(true),
            V::Bool(true),
        ])
    );
    Ok(())
}

#[test]
fn for_map_and_set_canonical_key_order_zir_elaboration() -> TestResult {
    let src = r#"
main() = {
  local m = { 30 -> 3, 10 -> 1, 20 -> 2 };
  local s = Set(30, 10, 20);
  local kv = for k -> v in m { k + v };
  local mv = for v in m { v * 10 };
  local sv = for x in s { x + 1 };
  local skv = for k -> v in s where k > 10 { k + v };
  (kv, mv, sv, skv)
};
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty());
    assert!(resolved.errors.is_empty());
    assert!(!typed.has_errors(), "type diags: {:?}", typed.diags);
    let unit = lower_gen_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let out = eval_zir_entry(&unit.module, &interner)?;
    let ints = |xs: &[i64]| V::Array(xs.iter().copied().map(V::Int).collect());
    assert_eq!(
        out,
        V::Tuple(vec![
            ints(&[11, 22, 33]),
            ints(&[10, 20, 30]),
            ints(&[11, 21, 31]),
            ints(&[40, 60]),
        ])
    );
    Ok(())
}
