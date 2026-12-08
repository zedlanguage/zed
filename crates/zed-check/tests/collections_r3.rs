//! End-to-end R3-01 collection tests across `zed-check`, ZIR elaboration,
//! Perceus RC verification, and `zed-kernel` oracle execution.

use std::error::Error;

use zed_check::diag::{
    E_ARITY_MISMATCH, E_INVALID_KEY_TYPE, E_INVALID_OPERATOR, E_NON_FINITE_OP, E_TYPE_MISMATCH,
};
use zed_check::{check_module_source, elaborate_module_source};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_span::FileId;
use zed_zir::{NodeKind, PrimOp};

type TestRes = Result<(), Box<dyn Error>>;

fn eval_src(src: &str) -> Result<Value, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (_, _, _, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    let val = elab
        .kernel
        .eval_entry(&mut interner)?
        .ok_or("missing main entry")?;
    Ok(val)
}

#[test]
fn end_to_end_collections_check_zir_rc_and_kernel_execution() -> TestRes {
    let src = r#"
test_vec(v: Vec(int)) -> int = {
    local v1 = v.push(40);
    local v2 = v1.set(0, 100) else #outOfBounds -> v1;
    local v3 = v2 ++ [50, 60];
    local s = v3.slice(0, 4);
    local last = match s.pop() { (_, x) -> x, #empty -> 0 };
    local a = [10, 20, 30];
    local total_elem = a[1];
    local miss_elem = v3[9] else #outOfBounds -> 7;
    total_elem + miss_elem + len(v3) + v3.len + s.count + last
};

test_map() -> int = {
    local empty_m = Map();
    local e_miss = empty_m[1] else #notFound -> 5;
    local p = (2, 200);
    local m0 = Map((1, 100), p);
    local m1 = m0.set(3, 300);
    local m2 = m1.remove(2);
    local hit = m2[3] else #notFound -> 0;
    local hit_g = m2.get(1) else #notFound -> 0;
    local miss = m2[2] else #notFound -> 11;
    local ks = m2.keys;
    local vs = m2.values;
    local has3 = if 3 in m2 { 1 } else { 0 };
    local no2 = if 2 not in m2 { 1 } else { 0 };
    local has1 = if m2.contains(1) { 1 } else { 0 };
    local eq_m = if m2 == Map((1, 100), (3, 300)) { 1 } else { 0 };
    e_miss + hit + hit_g + miss + len(m2) + m2.count + ks.len + vs.len + has3 + no2 + has1 + eq_m
};

test_set() -> int = {
    local s0 = Set(1, 2);
    local s1 = s0.insert(3);
    local s2 = s1.remove(1);
    local s3 = Set(2, 4);
    local su = s2.union(s3);
    local si = s2.inter(s3);
    local sd = s2.diff(s3);
    local in_ok = if 4 in su { 1 } else { 0 };
    local not_in = if 9 not in su { 1 } else { 0 };
    local has2 = if si.contains(2) { 1 } else { 0 };
    local hit = s2[3] else #notFound -> 0;
    local miss = s2[9] else #notFound -> 6;
    local eq_s = if Set(3, 2) == s2 { 1 } else { 0 };
    len(su) + su.count + si.len + sd.len + in_ok + not_in + has2 + hit + miss + eq_s
};

test_bytes() -> int = {
    local b0 = Bytes(10, 20, 30);
    local b1 = Bytes(40, 50);
    local b2 = b0 ++ b1;
    local b3 = b0.concat(b1);
    local sl = b2.slice(1, 4);
    local g0 = b2[0] else #outOfBounds -> 0;
    local g1 = sl.get(2) else #outOfBounds -> 0;
    local gm = b2[99] else #outOfBounds -> 9;
    local eq_b = if b2 == b3 { 1 } else { 0 };
    local lt_b = if b0 < b1 { 1 } else { 0 };
    len(b2) + sl.len + g0 + g1 + gm + eq_b + lt_b
};

test_range(r_bound: Range(int[0..=5])) -> int = {
    local r = 10..=20;
    local r_ex = 0..<5;
    local r_open = 100..;
    local sl = r.slice(2, 6);
    local in_r = if 15 in r { 1 } else { 0 };
    local out_r = if 99 not in r { 1 } else { 0 };
    local in_o = if 500 in r_open { 1 } else { 0 };
    local hit = r[2] else #outOfBounds -> 0;
    local hit_g = r.get(4) else #outOfBounds -> 0;
    local miss = r[11] else #outOfBounds -> 3;
    local eq_r = if (0..=4) == (0..=4) { 1 } else { 0 };
    len(r) + r_ex.len + sl.len + r_bound.len + in_r + out_r + in_o + hit + hit_g + miss + eq_r
};

main() -> int =
    test_vec([1, 2, 3]) + test_map() + test_set() + test_bytes() + test_range(0..=3);
"#;
    let mut interner = Interner::new();
    let (_, resolved, typed, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    assert!(resolved.errors.is_empty());
    assert!(!typed.has_errors());

    // Confirm first-class collection ZIR prim ops were emitted (not tuple/array stubs).
    let prims: Vec<PrimOp> = elab
        .module
        .nodes
        .iter_enumerated()
        .filter_map(|(_, n)| match n.kind {
            NodeKind::Prim(op) => Some(op),
            _ => None,
        })
        .collect();
    for expected in [
        PrimOp::ArrayPush,
        PrimOp::ArrayPop,
        PrimOp::ArraySet,
        PrimOp::ArraySlice,
        PrimOp::ArrayConcat,
        PrimOp::MapMake,
        PrimOp::MapGet,
        PrimOp::MapSet,
        PrimOp::MapRemove,
        PrimOp::MapLen,
        PrimOp::MapContains,
        PrimOp::MapKeys,
        PrimOp::MapValues,
        PrimOp::SetMake,
        PrimOp::SetInsert,
        PrimOp::SetRemove,
        PrimOp::SetUnion,
        PrimOp::SetInter,
        PrimOp::SetDiff,
        PrimOp::BytesMake,
        PrimOp::BytesGet,
        PrimOp::BytesSlice,
        PrimOp::BytesConcat,
        PrimOp::RangeMake { inclusive: true },
        PrimOp::RangeMake { inclusive: false },
        PrimOp::RangeMakeOpen,
        PrimOp::RangeSlice,
    ] {
        assert!(
            prims.contains(&expected),
            "missing ZIR PrimOp::{expected:?}"
        );
    }

    // Verify exact kernel execution result:
    // test_vec: 20 + 7 + 6 + 6 + 4 + 40 = 83
    // test_map: 5 + 300 + 100 + 11 + 2 + 2 + 2 + 2 + 1 + 1 + 1 + 1 = 428
    // test_set: 3 + 3 + 1 + 1 + 1 + 1 + 1 + 3 + 6 + 1 = 21
    // test_bytes: 5 + 3 + 10 + 40 + 9 + 1 + 1 = 69
    // test_range: 11 + 5 + 4 + 4 + 1 + 1 + 1 + 12 + 14 + 3 + 1 = 57
    // total = 83 + 428 + 21 + 69 + 57 = 658
    let val = elab.kernel.eval_entry(&mut interner)?;
    assert_eq!(val, Some(Value::Int(Int::from(658))));
    Ok(())
}

#[test]
fn float_nan_key_rejection_and_nan_free_acceptance() {
    // NaN-free float domains are accepted as Map and Set keys.
    let ok_src = r#"
type UnitMap = Map(f64[0.0..=1.0], int);
type NoNanMap = Map(f64 \ NaN, int);
type NoNanSet = Set(f32 \ NaN);
use_ok(a: UnitMap, b: NoNanMap, c: NoNanSet) -> int = a.len + b.len + c.len;
"#;
    let mut i_ok = Interner::new();
    let (_, r_ok, t_ok) = check_module_source(FileId(0), ok_src, &mut i_ok);
    assert!(r_ok.errors.is_empty());
    assert!(!t_ok.has_errors(), "{:?}", t_ok.diags);

    // NaN-capable float keys, function keys, and `#_` / `#_ \ #none` MUST be rejected with E_INVALID_KEY_TYPE.
    for bad in [
        "f(m: Map(f64, int)) -> int = m.len;\n",
        "f(s: Set(f32)) -> int = s.len;\n",
        "f(m: f64 ->? int) -> int | #notFound = m[1.0];\n",
        "f(m: Map(int -> int, int)) -> int = m.len;\n",
        "f(m: Map(#_, int)) -> int = m.len;\n",
        "f(s: Set(#_)) -> int = s.len;\n",
        "f(m: Map(#_ \\ #none, int)) -> int = m.len;\n",
        "f(x: f64) -> int = Map((x, 1)).len;\n",
        "f(x: f64) -> int = Set(x).len;\n",
        "f(m: Map(int, int), x: f64) -> int = m.set(x, 1).len;\n",
        "f(s: Set(int), x: f64) -> int = s.insert(x).len;\n",
    ] {
        let mut i = Interner::new();
        let (_, _, t) = check_module_source(FileId(0), bad, &mut i);
        assert!(
            t.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_INVALID_KEY_TYPE),
            "expected E_INVALID_KEY_TYPE for `{bad}`, got: {:?}",
            t.diags
                .as_slice()
                .iter()
                .map(|d| (&d.code, &d.headline))
                .collect::<Vec<_>>()
        );
    }
}

#[test]
fn finite_enforcement_and_lookup_miss_atom_law() -> TestRes {
    // Non-finite operations MUST fail with E_NON_FINITE_OP.
    for bad in [
        "f() -> bool = (0..) == (0..);\n",
        "f() -> bool = (0..) != (0..);\n",
        "f() -> int = (0..).len;\n",
        "f() -> int = len(0..);\n",
        "f(r: Range(int)) -> int = r.count;\n",
        "f(m: int ->? int) -> int = m.len;\n",
        "f(m: int ->? int) -> [int] = m.keys;\n",
        "f(m: int ->? int) -> [int] = m.values;\n",
        "f(a: int -> int, b: int -> int) -> bool = a == b;\n",
        "f(m: int ->? int) -> int = m.len();\n",
        "f(r: Range(int)) -> int = r.len();\n",
    ] {
        let mut i = Interner::new();
        let (_, _, t) = check_module_source(FileId(0), bad, &mut i);
        assert!(
            t.diags.as_slice().iter().any(|d| d.code == E_NON_FINITE_OP),
            "expected E_NON_FINITE_OP for `{bad}`, got: {:?}",
            t.diags
                .as_slice()
                .iter()
                .map(|d| (&d.code, &d.headline))
                .collect::<Vec<_>>()
        );
    }

    // Wrong-carrier indexing and method argument errors emit clean diagnostics.
    let bad_ops = r#"
bad_arr_idx(xs: [int]) -> int = xs["hi"];
bad_map_idx(m: Map(int, int)) -> int = m["hi"];
bad_in() -> bool = 1 in [1, 2];
bad_rng_in() -> bool = "x" in (0..=5);
bad_map_ctor() -> int = Map(42).len;
bad_bytes_ctor() -> Bytes = Bytes(300);
bad_arr_arity(xs: [int]) -> [int] = xs.push(1, 2);
bad_map_arity(m: Map(int, int)) -> int = m.set(1).len;
bad_set_union(s: Set(int)) -> Set(int) = s.union(42);
bad_bytes_concat(b: Bytes) -> Bytes = b.concat("hi");
bad_slice(xs: [int]) -> [int] = xs.slice("a", 2);
bad_not_idx() -> int = (42)[0];
bad_fixed_oob() -> int = [10, 20, 30][9];
"#;
    let mut i_err = Interner::new();
    let (_, _, t_err) = check_module_source(FileId(0), bad_ops, &mut i_err);
    let codes: Vec<&str> = t_err
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(codes.contains(&E_INVALID_OPERATOR));
    assert!(codes.contains(&E_TYPE_MISMATCH));
    assert!(codes.contains(&E_ARITY_MISMATCH));

    // Exact total indexing on `[10, 20, 30][0]` requires no `else` handler and evaluates cleanly.
    assert_eq!(
        eval_src("main() -> int = [10, 20, 30][2];\n")?,
        Value::Int(Int::from(30))
    );
    Ok(())
}

#[test]
fn collection_methods_puns_atom_bubbling_and_error_edges() -> TestRes {
    // 1. Method-call syntax, length-refined array methods, pun args, bounded morphism `.get`,
    //    `any` indexing, intersection of int intervals, and atom bubbling through all ops.
    let ok_src = r#"
test_methods(xs: Vec(int), m: Map(int, int), s: Set(int), b: Bytes, r: Range(int[0..=5])) -> int = {
    local a = [10, 20];
    local a1 = a.push(30);
    local a2 = a1.set(0, 99);
    local a_tot = a2[0];
    local p = (2, 200);
    local x = 7;
    local m_pun = Map((1, 100), p:);
    local s_pun = Set(x:);
    local has_r = if r.contains(3) { 1 } else { 0 };
    a_tot + a2.len + a2.len() + xs.count() + m.len() + m.count() + m.keys().len() + m.values().len()
        + s.len() + s.count() + b.len() + b.count() + r.len() + r.count()
        + m_pun.len() + s_pun.len() + has_r
};

test_bubble(cond: bool, bm: int[0..=2] ->? int, dyn_v: Any, iv: int[0..=10] & int[5..=15]) -> int = {
    local mv = if cond { Map((1, 10)) } else { #none };
    local sv = if cond { Set(1, 2) } else { #none };
    local bv = if cond { Bytes(1, 2) } else { #none };
    local av = if cond { [1, 2] } else { #none };
    local rv = if cond { 0..=4 } else { #none };
    local e = if cond { 1 } else { #none };
    local b_b = Bytes(e);
    local g1 = mv[1] else _ -> 0;
    local g2 = av[0] else _ -> 0;
    local g3 = (av.push(3)).len() else _ -> 0;
    local g3b = av.len else _ -> 0;
    local g4 = (av ++ [4]).len() else _ -> 0;
    local g5 = (bv ++ Bytes(3)).len() else _ -> 0;
    local g6 = (sv.insert(3)).len() else _ -> 0;
    local g7 = (rv.slice(0, 2)).len() else _ -> 0;
    local g8 = (av.set(e, 99)).len() else _ -> 0;
    local g9 = bv.get(e) else _ -> 0;
    local g10 = (b_b.len()) else _ -> 0;
    local g11 = rv.get(e) else _ -> 0;
    _ = (1 in sv) else _ -> false;
    _ = (sv.union(sv)).len() else _ -> 0;
    _ = dyn_v[0] else _ -> 0;
    local hit_tot = bm.get(1) else _ -> 0;
    local miss_bm = bm.get(9) else _ -> 0;
    iv + hit_tot + miss_bm + g1 + g2 + g3 + g3b + g4 + g5 + g6 + g7 + g8 + g9 + g10 + g11
};

main() -> int =
    test_methods([1], Map((1, 2)), Set(1), Bytes(1, 2), 0..=3);
"#;
    let mut i_chk = Interner::new();
    let (_, r_chk, t_chk) = check_module_source(FileId(0), ok_src, &mut i_chk);
    assert!(r_chk.errors.is_empty(), "{:?}", r_chk.errors);
    assert!(
        !t_chk.has_errors(),
        "{:?}",
        t_chk
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    let mut interner = Interner::new();
    let (_, _, _, elab) = elaborate_module_source(FileId(0), ok_src, &mut interner)?;
    assert!(elab.kernel.eval_entry(&mut interner)?.is_some());

    // 2. Comprehensive arity, carrier, and unknown-method errors across all 5 collection carriers.
    let err_src = r#"
e1(v: [int]) -> [int] = v.set(0);
e2(v: [int]) -> int = v.nope();
e3(m: Map(int, int)) -> Map(int, int) = m.remove();
e4(m: Map(int, int)) -> bool = m.contains();
e5(m: Map(int, int)) -> int | #notFound = m.get();
e6(m: Map(int, int)) -> int = m.nope();
e7(s: Set(int)) -> Set(int) = s.insert();
e8(s: Set(int)) -> Set(int) = s.remove();
e9(s: Set(int)) -> bool = s.contains();
e10(s: Set(int)) -> Set(int) = s.union();
e11(s: Set(int)) -> int = s.nope();
e12(b: Bytes) -> int | #outOfBounds = b.get();
e13(b: Bytes) -> Bytes = b.slice(0);
e14(b: Bytes) -> Bytes = b.concat();
e15(b: Bytes) -> int = b.nope();
e16(r: Range(int)) -> int | #outOfBounds = r.get();
e17(r: Range(int)) -> bool = r.contains();
e18(r: Range(int)) -> Range(int) = r.slice(0);
e19(r: Range(int)) -> int = r.nope();
e20(v: [int]) -> [int] = v ++ "str";
e21(b: Bytes) -> Bytes = b ++ [1];
e22() -> int = (#none)[0];
e23(x: int) -> bool = x in "abc";
e24(cond: bool) -> Map(int, int) = { local p = if cond { (1, 2) } else { #err }; Map(p) };
e25(r: Range(int[10..=20])) -> int = r[-1];
e26() -> bool = #none in (0..=5);
"#;
    let mut i2 = Interner::new();
    let (_, _, t2) = check_module_source(FileId(0), err_src, &mut i2);
    assert!(t2.diags.as_slice().len() >= 23, "got {:?}", t2.diags);
    Ok(())
}

#[test]
fn data_atoms_range_ordinal_and_user_type_shadowing_regressions() -> TestRes {
    // 1. Data atoms in Set, Map, Array, indexing, `in`/`not in`, and collection methods
    //    typecheck WITHOUT failure-atom stripping and execute with exact kernel parity.
    let atom_src = r#"
test_atoms(r_hi: Range(int[10..=20])) -> int = {
    local s: Set(#red | #blue) = Set(#red, #blue);
    local s2 = s.insert(#green).remove(#red);
    local in_s = if #blue in s2 && #red not in s2 && s2.contains(#green) { 1 } else { 0 };
    local s_hit = match s2[#blue] { #blue -> 10, _ -> 0 };

    local m: Map(#red | #blue, #ok | #err) = Map((#red, #ok), (#blue, #err));
    local m2 = m.set(#green, #ok).remove(#red);
    local in_m = if #green in m2 && #red not in m2 && m2.contains(#blue) { 1 } else { 0 };
    local m_hit = match m2[#green] { #ok -> 20, _ -> 0 };
    local m_get = match m2.get(#blue) { #err -> 30, _ -> 0 };

    local arr = [#red].push(#blue);
    local arr2 = arr.set(0, #green);
    local a_hit = match arr2[0] { #green -> 40, _ -> 0 };

    local r0 = r_hi[0] else #outOfBounds -> -1;
    local r_oob = (10..=20)[11] else #outOfBounds -> 5;
    local r_open = (100..)[5] else #outOfBounds -> 0;
    in_s + s_hit + in_m + m_hit + m_get + a_hit + r0 + r_oob + r_open
};

main() -> int = test_atoms(10..=20);
"#;
    // Expected: 1 + 10 + 1 + 20 + 30 + 40 + 10 + 5 + 105 = 222.
    assert_eq!(eval_src(atom_src)?, Value::Int(Int::from(222)));

    // 2. User-defined types named `Set`/`Map`/`Range`/`Vec` shadow built-ins cleanly.
    let shadow_src = r#"
type Set = int;
struct Vec { x: int }
use_shadowed(a: Set(int), b: Vec(int)) -> int = a + b.x;
main() -> int = use_shadowed(40, Vec(x: 2));
"#;
    assert_eq!(eval_src(shadow_src)?, Value::Int(Int::from(42)));
    Ok(())
}
