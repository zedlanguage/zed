//! Unit tests sealing `>= 95.0%` R/F/L coverage on `bounds_prop_ext.rs`.

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Expr};
use zed_zir::{DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, ZirType};

use super::{
    MAX_RUNTIME_COLL_LEN, is_runtime_coll_len_op, step_var_const_offset, tighten_prim_int_fact,
    tighten_runtime_len_bounds,
};
use crate::coll_ops::CollectionOp;

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn bounds_prop_ext_covers_len_ops_step_offsets_and_prim_tightening() {
    for op in [
        CollectionOp::ArrayLen,
        CollectionOp::BytesLen,
        CollectionOp::StrLen,
        CollectionOp::StrByteLen,
        CollectionOp::SetLen,
        CollectionOp::MapLen,
        CollectionOp::IntervalSetLen,
    ] {
        assert!(is_runtime_coll_len_op(op));
    }
    assert!(!is_runtime_coll_len_op(CollectionOp::ArrayGet));

    let mut it = Interner::new();
    let mut ast = AstArena::default();
    let sv = it.intern("i");
    let other = it.intern("j");
    let e_sv = ast.alloc_expr(Expr::Name(sv), sp());
    let e_other = ast.alloc_expr(Expr::Name(other), sp());
    let e_k = ast.alloc_expr(Expr::Int(it.intern("3")), sp());
    let e_add = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_sv,
            rhs: e_k,
        },
        sp(),
    );
    let e_sub = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Sub,
            lhs: e_sv,
            rhs: e_k,
        },
        sp(),
    );
    let e_comm = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_k,
            rhs: e_sv,
        },
        sp(),
    );
    let e_bad = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Sub,
            lhs: e_k,
            rhs: e_sv,
        },
        sp(),
    );
    let e_nonconst = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_sv,
            rhs: e_other,
        },
        sp(),
    );
    assert_eq!(step_var_const_offset(&ast, &it, e_sv, sv), Some(0));
    assert_eq!(step_var_const_offset(&ast, &it, e_add, sv), Some(3));
    assert_eq!(step_var_const_offset(&ast, &it, e_sub, sv), Some(-3));
    assert_eq!(step_var_const_offset(&ast, &it, e_comm, sv), Some(3));
    assert_eq!(step_var_const_offset(&ast, &it, e_bad, sv), None);
    assert_eq!(step_var_const_offset(&ast, &it, e_nonconst, sv), None);
    assert_eq!(step_var_const_offset(&ast, &it, e_other, sv), None);

    let (_, _, mut typed) =
        crate::check_module_source(zed_span::FileId(0), "main() -> int = 0;", &mut it);
    typed.coll_ops.insert(e_sv, CollectionOp::ArrayLen);
    assert_eq!(
        tighten_runtime_len_bounds(&typed, e_sv, None),
        Some((Some(Int::zero()), Some(Int::from(MAX_RUNTIME_COLL_LEN))))
    );
    assert_eq!(
        tighten_runtime_len_bounds(&typed, e_sv, Some((None, None))),
        Some((Some(Int::zero()), Some(Int::from(MAX_RUNTIME_COLL_LEN))))
    );
    assert_eq!(tighten_runtime_len_bounds(&typed, e_other, None), None);

    // tighten_prim_int_fact: ArrayLen, Add (interval + finite_set), Sub, existing bounds, non-int, already closed
    let mut b = ModuleBuilder::new();
    let f_iv = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(10)),
    ));
    let f_fs = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: None,
        congruence: None,
        finite_set: Some(vec![Int::from(1), Int::from(5)]),
        is_bottom: false,
    });
    let f_half = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::at_least(Int::from(0)),
    ));
    let f_unb = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let (_, rid, ps) = b
        .begin_function(
            it.intern("f"),
            &[
                ParamSpec {
                    name: Some(sv),
                    fact: f_iv.clone(),
                },
                ParamSpec {
                    name: Some(other),
                    fact: f_fs,
                },
                ParamSpec {
                    name: None,
                    fact: f_unb.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: f_bool.clone(),
                },
                ParamSpec {
                    name: None,
                    fact: f_half,
                },
            ],
            true,
            sp(),
        )
        .expect("fn");
    b.set_region_results(rid, &[ps[0]]).expect("res");
    let m = b.finish();

    assert_eq!(
        tighten_prim_int_fact(&m, PrimOp::Add, &[ps[0], ps[1]], f_bool.clone()),
        f_bool
    );
    assert_eq!(
        tighten_prim_int_fact(&m, PrimOp::Add, &[ps[0], ps[1]], f_iv.clone()),
        f_iv
    );
    let len_f = tighten_prim_int_fact(&m, PrimOp::ArrayLen, &[ps[0]], f_unb.clone());
    assert!(len_f.domain.is_some());
    let add_f = tighten_prim_int_fact(&m, PrimOp::Add, &[ps[0], ps[1]], f_unb.clone());
    assert_eq!(
        add_f.domain.and_then(|d| d.interval),
        Some(IntInterval::closed(Int::from(1), Int::from(15)))
    );
    let sub_base = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::at_least(Int::from(0)),
    ));
    let sub_f = tighten_prim_int_fact(&m, PrimOp::Sub, &[ps[0], ps[1]], sub_base);
    assert_eq!(
        sub_f.domain.and_then(|d| d.interval),
        Some(IntInterval::closed(Int::from(0), Int::from(9)))
    );
    let hi_base = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::at_most(Int::from(5)),
    ));
    let hi_f = tighten_prim_int_fact(&m, PrimOp::Add, &[ps[0], ps[1]], hi_base);
    assert_eq!(
        hi_f.domain.and_then(|d| d.interval),
        Some(IntInterval::closed(Int::from(1), Int::from(5)))
    );
    // Impossible intersection (lo > hi) leaves fact untouched
    let bad_base = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::at_least(Int::from(100)),
    ));
    assert_eq!(
        tighten_prim_int_fact(&m, PrimOp::Sub, &[ps[0], ps[1]], bad_base.clone()),
        bad_base
    );
    assert_eq!(
        tighten_prim_int_fact(&m, PrimOp::Add, &[ps[0], ps[2]], f_unb.clone()),
        f_unb
    );
    assert_eq!(
        tighten_prim_int_fact(&m, PrimOp::Sub, &[ps[0], ps[3]], f_unb.clone()),
        f_unb
    );
    assert_eq!(
        tighten_prim_int_fact(&m, PrimOp::Add, &[ps[0], ps[4]], f_unb.clone()),
        f_unb
    );
    assert_eq!(
        tighten_prim_int_fact(&m, PrimOp::Mul, &[ps[0], ps[1]], f_unb.clone()),
        f_unb
    );
}

#[test]
fn d4_widen_atom_and_carrier_mask_top() {
    use crate::gen_check::widen::widen_gen_carrier;
    use zed_intern::Interner;
    use zed_types::TypeArena;

    let mut arena = TypeArena::new();
    let mut interner = Interner::new();
    let a = interner.intern("err_a");
    let b = interner.intern("err_b");
    let ta = arena.atom(a);
    let tb = arena.atom_payload(b, arena.int_ty);
    let u_ab = arena.union([ta, tb]);
    let w1 = widen_gen_carrier(&mut arena, ta, u_ab, 1);
    {
        let _nv = arena.never;
        let _it = arena.int_ty;
        let _ = widen_gen_carrier(&mut arena, w1, _nv, 1);
    }
    {
        let _nv = arena.never;
        let _it = arena.int_ty;
        let _ = widen_gen_carrier(&mut arena, _nv, ta, 1);
    }

    // Trigger carrier_mask_top across diverse carriers (step >= 2)
    let carriers = [
        arena.bool_ty,
        arena.int_ty,
        arena.f16_ty,
        arena.bf16_ty,
        arena.f32_ty,
        arena.f64_ty,
        arena.str_ty,
        arena.array(arena.int_ty),
        arena.set(arena.int_ty),
        arena.morphism(arena.int_ty, arena.int_ty, true),
        arena.range(arena.int_ty),
        arena.tuple(vec![arena.int_ty, arena.bool_ty]),
    ];
    let mixed = arena.union(carriers);
    let widened = {
        let _it = arena.int_ty;
        widen_gen_carrier(&mut arena, _it, mixed, 2)
    };
    assert_ne!(widened, arena.never);
    let a1 = arena.atom(zed_intern::SymId(10));
    let a2 = arena.atom_payload(zed_intern::SymId(11), arena.int_ty);
    let u_atoms = arena.union(vec![a1, a2, arena.never]);
    let a3 = arena.atom(zed_intern::SymId(12));
    let wa = widen_gen_carrier(&mut arena, u_atoms, a3, 2);
    assert_ne!(wa, arena.never);
    let _ = widen_gen_carrier(&mut arena, a1, a1, 2);
    let nv = arena.never;
    assert_eq!(widen_gen_carrier(&mut arena, nv, a1, 2), a1);
    assert_eq!(widen_gen_carrier(&mut arena, a1, nv, 2), a1);
}

#[test]
fn d4_gen_surface_presburger_eq_md_lookback_facets_and_bounds_prop() {
    use crate::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
    use zed_intern::Interner;
    use zed_resolve::resolve_unit;
    use zed_span::FileId;
    use zed_syntax::{SyntaxMode, parse_module_with_mode};

    let src = r#"
        eq_break(k: int) -> int = loop(t) {
            initial s = k;
            while t < 20;
            if t == 5 { break };
            s' = s + 1;
        } .s;
        and_or_break(k: int) -> int = loop(t) {
            initial s = k;
            while t < 20;
            if t >= 3 && t == 5 { break };
            if t == 2 || t == 7 { break };
            s' = s + 1;
        } .s;
        facets_check(s: str, s2: str | :err, f: (int) -> int) = {
            local n1 = s#len;
            local n2 = s2#len;
            local r = f#readsExternal;
            local w = f#writesExternal;
            (n1, n2, r, w)
        };
        empty_wm(xs: [int]) = for x in xs where match x { };
        boundary_exprs() = {
            local a[0] = 1;
            local a[t: int[1..(2 + 3)]] = a[t - 0] + a[t + 1] + a[t * 2] + a[1 + 2];
            a[1]
        };
    "#;
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);

    let _ = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        CheckConfig::default(),
    );
}

#[test]
fn d4_boundary_expr_classify_and_const_eval_edges() {
    use crate::gen_check::boundary_expr::{
        RelativeOffset, classify_relative_offset, extract_const_i64,
    };
    use zed_intern::Interner;
    use zed_span::{BytePos, FileId, Span};
    use zed_syntax::ast::{AstArena, BinOp, Expr, UnaryOp};

    let mut interner = Interner::new();
    let (iv, x) = (interner.intern("t"), interner.intern("x"));
    let (s0, s1, s2) = (
        interner.intern("0"),
        interner.intern("1"),
        interner.intern("2"),
    );
    let sp = Span::new(FileId(0), BytePos(0), BytePos(1));
    let mut ast = AstArena::new();
    let e_iv = ast.alloc_expr(Expr::Name(iv), sp);
    let e_x = ast.alloc_expr(Expr::Name(x), sp);
    let e_0 = ast.alloc_expr(Expr::Int(s0), sp);
    let e_1 = ast.alloc_expr(Expr::Int(s1), sp);
    let e_2 = ast.alloc_expr(Expr::Int(s2), sp);
    let e_neg1 = ast.alloc_expr(
        Expr::Unary {
            op: UnaryOp::Neg,
            operand: e_1,
        },
        sp,
    );
    let e_add_c = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_1,
            rhs: e_2,
        },
        sp,
    );
    let e_sub0 = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Sub,
            lhs: e_iv,
            rhs: e_0,
        },
        sp,
    );
    let e_subn = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Sub,
            lhs: e_iv,
            rhs: e_neg1,
        },
        sp,
    );
    let e_add0 = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_iv,
            rhs: e_0,
        },
        sp,
    );
    let e_addx = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_iv,
            rhs: e_x,
        },
        sp,
    );
    let e_mul = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Mul,
            lhs: e_iv,
            rhs: e_2,
        },
        sp,
    );
    let e_mula = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_mul,
            rhs: e_1,
        },
        sp,
    );
    let e_unrel = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_x,
            rhs: e_1,
        },
        sp,
    );
    let s_max = interner.intern("9223372036854775807");
    let s_big = interner.intern("99999999999999999999999");
    let s_bad = interner.intern("abc");
    let e_max = ast.alloc_expr(Expr::Int(s_max), sp);
    let e_big = ast.alloc_expr(Expr::Int(s_big), sp);
    let e_bad = ast.alloc_expr(Expr::Int(s_bad), sp);
    let e_unk = ast.alloc_expr(Expr::Int(zed_intern::SymId(999_999)), sp);
    let e_ov_add = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_max,
            rhs: e_1,
        },
        sp,
    );
    let e_neg_max = ast.alloc_expr(
        Expr::Unary {
            op: UnaryOp::Neg,
            operand: e_max,
        },
        sp,
    );
    let e_min = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Sub,
            lhs: e_neg_max,
            rhs: e_1,
        },
        sp,
    );
    let e_ov_neg = ast.alloc_expr(
        Expr::Unary {
            op: UnaryOp::Neg,
            operand: e_min,
        },
        sp,
    );
    let e_ov_sub = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Sub,
            lhs: e_min,
            rhs: e_1,
        },
        sp,
    );
    let e_add1 = ast.alloc_expr(
        Expr::Binary {
            op: BinOp::Add,
            lhs: e_iv,
            rhs: e_1,
        },
        sp,
    );
    assert_eq!(extract_const_i64(&ast, &interner, e_add_c), Some(3));
    assert_eq!(extract_const_i64(&ast, &interner, e_big), None);
    assert_eq!(extract_const_i64(&ast, &interner, e_bad), None);
    assert_eq!(extract_const_i64(&ast, &interner, e_unk), None);
    assert_eq!(extract_const_i64(&ast, &interner, e_ov_add), None);
    assert_eq!(extract_const_i64(&ast, &interner, e_ov_neg), None);
    assert_eq!(extract_const_i64(&ast, &interner, e_ov_sub), None);
    assert_eq!(
        classify_relative_offset(&ast, &interner, e_add1, Some(iv)),
        RelativeOffset::ForwardRead(1)
    );
    assert_eq!(
        classify_relative_offset(&ast, &interner, e_sub0, Some(iv)),
        RelativeOffset::ZeroOffset
    );
    assert_eq!(
        classify_relative_offset(&ast, &interner, e_subn, Some(iv)),
        RelativeOffset::ForwardRead(1)
    );
    assert_eq!(
        classify_relative_offset(&ast, &interner, e_add0, Some(iv)),
        RelativeOffset::ZeroOffset
    );
    assert_eq!(
        classify_relative_offset(&ast, &interner, e_addx, Some(iv)),
        RelativeOffset::UnboundedLookback
    );
    assert_eq!(
        classify_relative_offset(&ast, &interner, e_mula, Some(iv)),
        RelativeOffset::UnboundedLookback
    );
    assert_eq!(
        classify_relative_offset(&ast, &interner, e_unrel, Some(iv)),
        RelativeOffset::Unrelated
    );
}
