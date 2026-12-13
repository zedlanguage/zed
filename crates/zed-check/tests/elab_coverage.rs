//! Comprehensive edge-case and branch coverage tests for `zed_check::elab`
//! (closure free-variable traversal, type lowering, ZIR lowering, and kernel bridge).

use std::error::Error;

use zed_check::{
    ElabError, check_module_source, elaborate_checked, elaborate_module_source,
    lower_type_to_edge_fact,
};
use zed_domains::{Bound, Interval};
use zed_intern::Interner;
use zed_kernel::{KernelError, Value};
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::FileId;
use zed_types::{TypeArena, TypeNode};
use zed_zir::{ValueRepr, ZirType};

type TestRes = Result<(), Box<dyn Error>>;

fn eval_src(src: &str) -> Result<(zed_check::ElaboratedUnit, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
    if !p.errors.is_empty() || r.has_errors() || t.has_errors() {
        return Err(format!(
            "check failed: parse={:?} resolve={:?} type={:?}",
            p.errors,
            r.errors,
            t.diags
                .as_slice()
                .iter()
                .map(|d| &d.headline)
                .collect::<Vec<_>>()
        )
        .into());
    }
    let (_, _, _, unit) = elaborate_module_source(FileId(0), src, &mut interner)?;
    Ok((unit, interner))
}

#[test]
fn closure_capture_traversal_covers_all_r1_expr_stmt_and_pat_forms() -> TestRes {
    let src = r#"
combine(a: int, b: int) -> int = a * 10 + b;
take_labeled(k: int, m: int) -> int = k + m;
may_fail(flag: bool) -> int | #e1(int) | #e2(int) =
    if flag { #e1(5) } else { 7 };

big_closure_host(cap: int, k: int, unused: int, pair: (int, int)) -> int = {
    f = (x: int) -> {
        _local_nested(z: int) -> int = z + 1;
        _ = _local_nested(0);
        neg_x = -x;
        arr = [cap, x, neg_x];
        elem = arr[0] else #outOfBounds -> 0;
        rng = 0..=3;
        _ = rng;
        _ = x + 1;
        infx = elem ~combine~ x;
        ufcs = neg_x.abs();
        pun = take_labeled(k:, m: ufcs);
        id_lam = (a: int) -> a;
        a = 0;
        pun_ind = id_lam(a:);
        handled = may_fail(x == 0)
            else #e1(v) -> v + cap
            else #e2(v) -> v;
        m_val = match pair {
            (p0, p1) -> p0 + p1 + cap,
        };
        m_guard = match x {
            0 -> 0,
            n -> n - n,
        };
        shadow = {
            s = 1;
            inner_s = {
                s = 2;
                s
            };
            inner_s - s - 1
        };
        if x < 0 {
            return neg_x;
        };
        inner = (y: int) -> y + infx + pun + pun_ind + handled + m_val + m_guard + shadow;
        inner(1)
    };
    f(2)
};

main() -> int = big_closure_host(3, 3, 999, (4, 6));
"#;
    let (unit, mut interner) = eval_src(src)?;
    let val = unit.kernel.eval_entry(&mut interner)?;
    // elem=3, infx=32, ufcs=2, pun=5, handled=7, m_val=13, inner(1)=1+32+5+7+13=58
    assert_eq!(val, Some(Value::Int(Int::from(58))));
    let host_sym = interner.intern("big_closure_host");
    let called = unit.kernel.eval_call(
        host_sym,
        &[
            Value::Int(Int::from(3)),
            Value::Int(Int::from(3)),
            Value::Int(Int::from(0)),
            Value::Tuple(vec![Value::Int(Int::from(1)), Value::Int(Int::from(2))]),
        ],
        &mut interner,
    )?;
    // m_val = 1 + 2 + 3 = 6 => 1 + 32 + 5 + 7 + 6 = 51
    assert_eq!(called, Value::Int(Int::from(51)));
    Ok(())
}

#[test]
fn closure_match_patterns_and_nested_decl_and_punned_calls() -> TestRes {
    let src = r#"
@checked
pair_out(flag: bool) -> (int, int) {
    if flag {
        return 10, 20;
    } else {
        (30, 40)
    }
}

unit_ret(flag: bool) -> () = {
    if flag {
        return;
    };
    if !flag {
        log <- "0";
    };
    ()
};

add_pair(x: int, y: int) -> int = x + y;

use_pun_and_infix(a: int, b: int) -> int = {
    sum = a ~add_pair~ b;
    p = pair_out(a == 1);
    p0, p1 = p;
    _ = unit_ret(a == 1);
    _ = unit_ret(a != 1);
    x = a;
    y = b;
    sum + p0 + p1 + add_pair(x:, y:)
};

match_rich(b: bool, x: int, p: (int, int)) -> int = {
    m1 = match b {
        true -> 10,
        false -> 20,
    };
    m2 = match x {
        0 -> 1,
        n -> n,
    };
    m3 = match p {
        (a, c) -> a + c,
    };
    f = (z: int) -> match x {
        0 -> z,
        _ -> z + 1,
    };
    m1 + m2 + m3 + f(5)
};

main() -> int = {
    r1 = use_pun_and_infix(1, 2);
    r2 = match_rich(true, 7, (3, 4));
    r3 = match_rich(false, 0, (1, 2));
    r4 = match_rich(true, 9, (0, 1));
    r1 + r2 + r3 + r4
};
"#;
    let (unit, mut interner) = eval_src(src)?;
    let val = unit.kernel.eval_entry(&mut interner)?;
    // r1 = 36, r2 = 10+7+7+6=30, r3 = 20+1+3+5=29, r4 = 10+9+1+6=26 => 121
    assert_eq!(val, Some(Value::Int(Int::from(121))));
    Ok(())
}

#[test]
fn else_multi_tag_multi_payload_catch_all_and_prelude_ufcs() -> TestRes {
    let src = r#"
emit_err(k: int) -> int | #a | #b | #pair(int, int) | #other =
    if k == 0 {
        #a
    } else if k == 1 {
        #b
    } else if k == 2 {
        #pair(4, 9)
    } else if k == 3 {
        #other
    } else {
        k
    };

handle_all(k: int) -> int =
    emit_err(k)
        else (#a | #b) -> 100
        else #pair(p) -> {
            x, y = p;
            x + y
        }
        else (e) -> if (e is #other) else _ -> false { 77 } else { 0 };

ops_and_prelude(x: int, y: int) -> int = {
    a = (-x).abs();
    i = int(a);
    f1 = f64(3.5);
    f2 = f32(2.0f32);
    _ = f1 / 0.5;
    _ = f2 / f32(1.0f32);
    _ = (10 / 2) else _ -> 0;
    _ = (1r / 2r) else _ -> 0r;
    c = (x != y) && (x < y) || (x <= y);
    n = !c;
    is_i = x is int;
    not_b = x is not bool;
    d = (x div y) else #divByZero -> 0;
    r = -0.5r;
    _ = r;
    s_esc = "a\r\t\0\\\"\n";
    _ = len(s_esc);
    open_rng = 0..;
    _ = open_rng;
    empty_atom = #empty();
    _ = empty_atom else #empty -> 0;
    if is_i && not_b && !n { i + d } else { 0 }
};

main() -> int =
    handle_all(0)
        + handle_all(1)
        + handle_all(2)
        + handle_all(3)
        + handle_all(5)
        + ops_and_prelude(6, 2);
"#;
    let (unit, mut interner) = eval_src(src)?;
    let val = unit.kernel.eval_entry(&mut interner)?;
    // handle_all: 100 + 100 + 13 + 77 + 5 = 295; ops_and_prelude(6, 2) = 0
    assert_eq!(val, Some(Value::Int(Int::from(295))));
    let ops_sym = interner.intern("ops_and_prelude");
    let ops_val = unit.kernel.eval_call(
        ops_sym,
        &[Value::Int(Int::from(4)), Value::Int(Int::from(8))],
        &mut interner,
    )?;
    assert_eq!(ops_val, Value::Int(Int::from(4)));
    Ok(())
}

#[test]
fn top_level_expr_module_and_oracle_lookup_edges() -> TestRes {
    // 1. Module with top-level expressions (no `main` function).
    let (top_unit, mut interner) = eval_src("1 + 2;\n10 + 32;\n")?;
    assert!(top_unit.module.entry.is_some());
    let val = top_unit.kernel.eval_entry(&mut interner)?;
    assert_eq!(val, Some(Value::Int(Int::from(42))));

    // 2. Module with helper only (no `main`, no top-level exprs) -> eval_entry returns Ok(None).
    let (lib_unit, mut lib_interner) = eval_src("helper(x: int) -> int = x + 1;\n")?;
    let none = lib_unit.kernel.eval_entry(&mut lib_interner)?;
    assert_eq!(none, None);

    // 3. eval_call on unknown name -> KernelError::UnboundVar.
    let missing_sym = lib_interner.intern("missing");
    let missing_name = lib_unit
        .kernel
        .eval_call(missing_sym, &[], &mut lib_interner);
    assert!(matches!(missing_name, Err(KernelError::UnboundVar(_))));

    // 4. eval_call_def on known and unknown DefId.
    let known_def = lib_unit
        .kernel
        .functions
        .first()
        .map(|&(_, d, _)| d)
        .ok_or("expected helper function in oracle")?;
    let def_res = lib_unit.kernel.eval_call_def(
        known_def,
        &[Value::Int(Int::from(41))],
        &mut lib_interner,
    )?;
    assert_eq!(def_res, Value::Int(Int::from(42)));

    let bad_def = lib_unit
        .kernel
        .eval_call_def(DefId(99_999), &[], &mut lib_interner);
    assert!(matches!(bad_def, Err(KernelError::UnboundVar(_))));
    Ok(())
}

#[test]
fn type_lowering_intersections_unions_empty_domains_and_literals() -> TestRes {
    let mut arena = TypeArena::new();

    // 1. Any and Neg -> ZirType::Unknown
    assert_eq!(
        lower_type_to_edge_fact(&arena, arena.any).ty,
        ZirType::Unknown
    );
    let neg_int = arena.intern(TypeNode::Neg(arena.int_ty));
    assert_eq!(
        lower_type_to_edge_fact(&arena, neg_int).ty,
        ZirType::Unknown
    );

    // 2. Inter with Int domains -> meets intervals and keeps UnboxedScalar!
    let d1 = arena.int_interval(Interval::closed(
        Bound::Finite(Int::from(0)),
        Bound::Finite(Int::from(100)),
    ));
    let d2 = arena.int_interval(Interval::closed(
        Bound::Finite(Int::from(50)),
        Bound::Finite(Int::from(200)),
    ));
    let inter_int = arena.intern(TypeNode::Inter(vec![d1, d2].into()));
    let fact_ii = lower_type_to_edge_fact(&arena, inter_int);
    assert_eq!(fact_ii.ty, ZirType::Int);
    assert_eq!(fact_ii.value_repr(), ValueRepr::UnboxedScalar);

    // 3. Inter with non-Int representative (`any & bool`) and all-Any/Neg (`!int & !bool`)
    let inter_bool = arena.intern(TypeNode::Inter(vec![arena.any, arena.bool_ty].into()));
    assert_eq!(
        lower_type_to_edge_fact(&arena, inter_bool).ty,
        ZirType::Bool
    );
    let neg_bool = arena.intern(TypeNode::Neg(arena.bool_ty));
    let inter_negs = arena.intern(TypeNode::Inter(vec![neg_int, neg_bool].into()));
    assert_eq!(
        lower_type_to_edge_fact(&arena, inter_negs).ty,
        ZirType::Unknown
    );

    // 4. Empty Int interval -> never (`Unknown` in ZIR so diverging `return` values are never unboxed as `Unit`)
    let empty_int = arena.int_interval(Interval::Empty);
    assert_eq!(
        lower_type_to_edge_fact(&arena, empty_int).ty,
        ZirType::Unknown
    );

    // 5. Empty tuple (`()`), empty union (`never`), and duplicate union collapse
    let empty_tup = arena.tuple(vec![]);
    assert_eq!(lower_type_to_edge_fact(&arena, empty_tup).ty, ZirType::Unit);
    let empty_union = arena.intern(TypeNode::Union(vec![].into()));
    assert_eq!(
        lower_type_to_edge_fact(&arena, empty_union).ty,
        ZirType::Unit
    );
    let u_dup = arena.intern(TypeNode::Union(vec![d1, d2].into()));
    let fact_u = lower_type_to_edge_fact(&arena, u_dup);
    assert_eq!(fact_u.ty, ZirType::Int);

    // 6. Invalid/missing TypeId -> Unknown
    let missing = zed_types::TypeId(999_999);
    assert_eq!(
        lower_type_to_edge_fact(&arena, missing).ty,
        ZirType::Unknown
    );

    // 7. Unsupported non-R1 expression (`Record`) returns ElabError::UnsupportedExpr.
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), "f() -> any = { x: 1 };\n", &mut interner);
    if p.errors.is_empty() && !r.has_errors() && !t.has_errors() {
        let err = elaborate_checked(&p.arena, &r, &t, &interner);
        assert!(matches!(err, Err(ElabError::UnsupportedExpr { .. })));
    }
    Ok(())
}

#[test]
fn match_float_and_nested_decl_and_discard() -> TestRes {
    let src = r#"
classify_float(x: f64) -> int = match x {
    1.5 -> 10,
    -2.5 -> 20,
    _ -> 30,
};

nested_decl_host(x: int) -> int = {
    _ = x + 1;
    _local_helper(y: int) -> int = y * 2;
    _ = _local_helper(0);
    x + 5
};

main() -> int =
    classify_float(1.5)
        + classify_float(-2.5)
        + classify_float(0.0)
        + nested_decl_host(4);
"#;
    let (unit, mut interner) = eval_src(src)?;
    let val = unit.kernel.eval_entry(&mut interner)?;
    assert_eq!(val, Some(Value::Int(Int::from(69))));
    Ok(())
}

#[test]
fn methods_defaults_nested_atoms_zero_fn_and_unsupported_expr() -> TestRes {
    // 1. Method-only module (sets entry to method) + default params + positional/labeled args.
    let method_src = r#"
int.mix(a: int = 1, b: int = 2) -> int = this + a + b;
"#;
    let (m_unit, mut m_int) = eval_src(method_src)?;
    assert!(m_unit.module.entry.is_some());
    let mix_sym = m_int.intern("mix");
    let m_res = m_unit.kernel.eval_call(
        mix_sym,
        &[
            Value::Int(Int::from(10)),
            Value::Int(Int::from(3)),
            Value::Int(Int::from(4)),
        ],
        &mut m_int,
    )?;
    assert_eq!(m_res, Value::Int(Int::from(17)));

    // 2. Method call with mixed positional+labeled + lambda with default param + nested atom else + duplicate catch-all.
    let rich_src = r#"
int.mix(a: int = 1, b: int = 2) -> int = this + a + b;
may_nested(flag: bool) -> int | #outer(#inner(int)) =
    if flag { #outer(#inner(9)) } else { 4 };

@checked
run_rich(cap: int) -> int = {
    _local_sub(z: int) -> int = z + 1;
    _ = _local_sub(0);
    f = (x: int = cap) -> x + 1;
    m1 = 10.mix(2, b: 5);
    m2 = 10.mix(b: 5);
    n1 = may_nested(true) else #outer(p) -> match p { #inner(v) -> v };
    n2 = (10 div 0) else _ -> 3 else _ -> 4;
    f(cap) + m1 + m2 + n1 + n2
};

main() -> int = run_rich(3);
"#;
    let mut r_int = Interner::new();
    let (rp, rr, rt) = check_module_source(FileId(0), rich_src, &mut r_int);
    assert!(rp.errors.is_empty() && !rr.has_errors() && !rt.has_errors());
    // Use `elaborate_checked` (without top_decls) so `collect_top_decls` scans `@checked` + `Stmt::Decl`!
    let r_unit = elaborate_checked(&rp.arena, &rr, &rt, &r_int)?;
    let r_val = r_unit.kernel.eval_entry(&mut r_int)?;
    // f(3)=4, m1=17, m2=16, n1=9, n2=3 => 49
    assert_eq!(r_val, Some(Value::Int(Int::from(49))));

    // 3. Zero-function module (`type Alias = int;`) -> eval_entry is Ok(None).
    let (z_unit, mut z_int) = eval_src("type MyInt = int;\n")?;
    assert_eq!(z_unit.kernel.eval_entry(&mut z_int)?, None);

    // 4. Direct `lower_unit_to_zir` on unsupported prelude `round` -> `ElabError::UnsupportedExpr`,
    //    while Wave-2 `show(x)` now lowers cleanly.
    let mut u_int = Interner::new();
    let (up, ur, ut) = check_module_source(FileId(0), "f(x: f64) -> int = round(x);\n", &mut u_int);
    let zir_err =
        zed_check::elab::lower_expr::lower_unit_to_zir(&up.arena, &up.top_decls, &ur, &ut, &u_int);
    assert!(matches!(zir_err, Err(ElabError::UnsupportedExpr { .. })));
    let mut s_int = Interner::new();
    let (sp, sr, st) = check_module_source(
        FileId(0),
        "f(x: int) -> Utf8String = show(x);\n",
        &mut s_int,
    );
    assert!(
        zed_check::elab::lower_expr::lower_unit_to_zir(&sp.arena, &sp.top_decls, &sr, &st, &s_int)
            .is_ok()
    );

    // 5. Kernel & ZIR lowering reject standalone generation statement (`break;`), handle
    //    block-local decl, empty block, `~infix~`, and reject unsupported expr in kernel.
    let mut b_int = Interner::new();
    let (bp, br, bt) = check_module_source(FileId(0), "f() -> int = { break; 1 };\n", &mut b_int);
    let k_err = zed_check::elab::lower_unit_to_kernel(&bp.arena, &bp.top_decls, &br, &bt, &b_int);
    assert!(matches!(k_err, Err(ElabError::UnsupportedExpr { .. })));
    let z_err =
        zed_check::elab::lower_expr::lower_unit_to_zir(&bp.arena, &bp.top_decls, &br, &bt, &b_int);
    assert!(matches!(z_err, Err(ElabError::UnsupportedExpr { .. })));

    let mut h_int = Interner::new();
    let (hp, hr, ht) = check_module_source(FileId(0), "f() -> int = ?;\n", &mut h_int);
    let kh_err = zed_check::elab::lower_unit_to_kernel(&hp.arena, &hp.top_decls, &hr, &ht, &h_int);
    assert!(matches!(kh_err, Err(ElabError::UnsupportedExpr { .. })));

    let (g_unit, mut g_int) = eval_src(
        "add2(a: int, b: int) -> int = a + b;\n\
         nop() -> () = ();\n\
         g(c: bool) -> int = { _ = nop(); if c { return 3 ~add2~ 4; }; 0 };\n\
         main() -> int = g(true);\n",
    )?;
    assert_eq!(
        g_unit.kernel.eval_entry(&mut g_int)?,
        Some(Value::Int(Int::from(7)))
    );
    Ok(())
}
