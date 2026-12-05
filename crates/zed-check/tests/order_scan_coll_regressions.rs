//! End-to-end soundness, typing, ZIR elaboration, and `KernelOracle` parity
//! regressions for ordered sequence callbacks, `rangeSummary`, per-key
//! `filter`/`where`/`discardTopDown` failure propagation, `sliceByKey`
//! key-projector and descending-order preservation, and prefix-scan
//! canonical-tree homomorphism and `scanExclusive` identity lowering.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::diag::{E_INVALID_OPERATOR, E_TYPE_MISMATCH, E_UNHANDLED_FAILURE};
use zed_check::{
    E_SCAN_MISSING_IDENTITY, E_SCAN_NON_ASSOCIATIVE, E_UNPROVED_KEY_ORDER, check_module_source,
    elaborate_module_source,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::{CanonF64, Int};
use zed_span::FileId;
use zed_syntax::ast::{Decl, Expr, ExprId, Stmt};
use zed_zir::{ConstVal, NodeKind, PrimOp, ScanExecutionStrategy, ZirType};

type TestRes = Result<(), Box<dyn Error>>;

fn check(
    src: &str,
) -> (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    (parsed, resolved, typed, interner)
}

fn eval_main(src: &str) -> Result<Value, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (_, res, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        res.errors.is_empty(),
        "resolve errs for `{src}`: {:?}",
        res.errors
    );
    assert!(
        !typed.has_errors(),
        "type errs for `{src}`: {:?}",
        typed.diags.as_slice()
    );
    let mut interner2 = Interner::new();
    let (_, _, _, elab) = elaborate_module_source(FileId(0), src, &mut interner2)?;
    elab.kernel
        .eval_entry(&mut interner2)?
        .ok_or_else(|| "missing main".into())
}

fn stmt_rhs(
    parsed: &zed_syntax::ParseOutput,
    interner: &Interner,
    fn_name: &str,
    bind_name: &str,
) -> Result<ExprId, Box<dyn Error>> {
    for &did in &parsed.top_decls {
        if let Some(Decl::Function { name, body, .. }) = parsed.arena.decl(did)
            && interner.resolve(*name) == Some(fn_name)
            && let Some(Expr::Block { stmts, .. }) = parsed.arena.expr(*body)
        {
            for &sid in stmts {
                if let Some(Stmt::Bind { targets, value, .. }) = parsed.arena.stmt(sid)
                    && let Some(zed_syntax::ast::BindTarget::Name(sym)) = targets.first()
                    && interner.resolve(*sym) == Some(bind_name)
                {
                    return Ok(*value);
                }
            }
        }
    }
    Err(format!("missing binding `{bind_name}` in `{fn_name}`").into())
}

fn int_v(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn seq_ints(xs: &[i64]) -> Value {
    Value::Tuple(xs.iter().copied().map(int_v).collect())
}

#[test]
fn two_arg_key_value_callbacks_typecheck_and_run_in_order_methods() -> TestRes {
    let src = r#"
key_idx(k: int, v: int) -> int = k;
demo(m: Map(Utf8String, int)) = {
    local a = [2, 1].sortBy((k, v) -> k);
    local b = ["b", "a"].sortBy((k, v) -> k + 1);
    local c = [10, 20, 30].sortByDesc((k, v) -> k);
    local d = [10, 20, 30, 40].chunkBy((k, v) -> k mod 2);
    local e = m.sortBy((k, v) -> v + 1);
    local f = [10, 20, 30].filter((k, v) -> (k + v) > 20);
    local g = [30, 10, 20].sortBy((_k, v) -> v).sliceByKey((_k, v) -> v, 10..=20);
    local h = m.sliceByKey((k, _v) -> k, "a", "z");
    (a, b, c, d, e, f, g, h)
};
"#;
    let (_, resolved, typed, _) = check(src);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());

    // Opaque 2-arg named functions may depend on positional index `k` and must NOT stamp `Ordered`.
    let bad_opaque_2arg = "\
key_idx(k: int, _v: int) -> int = 0 - k;
bad() = [10, 20, 30].sortBy(key_idx).sliceByKey(key_idx, -2..=0);
";
    let (_, _, bad_typed, _) = check(bad_opaque_2arg);
    assert!(bad_typed.has_errors());

    let val_a = eval_main("main() = [2, 1].sortBy((k, v) -> k);\n")?;
    assert_eq!(val_a, seq_ints(&[2, 1]));

    let val_c = eval_main("main() = [10, 20, 30].sortByDesc((k, v) -> k);\n")?;
    assert_eq!(val_c, seq_ints(&[30, 20, 10]));

    let val_f = eval_main("main() = [10, 20, 30].filter((k, v) -> (k + v) > 20);\n")?;
    assert_eq!(val_f, seq_ints(&[20, 30]));
    Ok(())
}

#[test]
fn range_summary_enforces_numeric_carrier_and_propagates_element_atoms() -> TestRes {
    let ok_src = r#"
ok_summaries(xs: [int], fs: [f64], rs: [rat], y: int) = {
    local s_i: int = xs.rangeSummary(0, 2);
    local s_f: f64 = fs.rangeSummary(0..=1);
    local s_r: rat = rs.rangeSummary(0, 1);
    local s_empty: int = Seq().rangeSummary(0, 0);
    local fallible = Seq(1, 1 div y);
    local s_div: int = fallible.rangeSummary(0, 2) else #divByZero -> 0;
    (s_i, s_f, s_r, s_empty, s_div)
};
"#;
    let (_, resolved, typed, _) = check(ok_src);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());

    for bad_src in [
        "bad_str() = Seq(\"a\", \"b\").rangeSummary(0, 2);\n",
        "bad_bool() = [true, false].rangeSummary(0, 2);\n",
        "bad_mixed() = Seq(1, 2.5).rangeSummary(0, 2);\n",
    ] {
        let (_, _, bad_typed, _) = check(bad_src);
        assert!(
            bad_typed
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_TYPE_MISMATCH),
            "expected E_TYPE_MISMATCH for `{bad_src}`, got {:?}",
            bad_typed.diags.as_slice()
        );
    }

    // Unhandled #divByZero from element must fail return-type check against pure `int`.
    let (_, _, bad_div, _) =
        check("bad_unhandled(y: int) -> int = Seq(1, 1 div y).rangeSummary(0, 2);\n");
    assert!(
        bad_div
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_UNHANDLED_FAILURE),
        "expected E_UNHANDLED_FAILURE, got {:?}",
        bad_div.diags.as_slice()
    );

    // Exercise rangeSummary error edges, Seq concat (ok + error edges), and singleton Map.get.
    let extra_ok = r#"
extra_ok(xs: [int], ys: [int]) = {
    local c = xs.concat(ys);
    local v: int = Map((1, 42)).get(1) else #notFound -> 0;
    (c, v)
};
"#;
    let (_, ex_res, ex_ty, _) = check(extra_ok);
    assert!(ex_res.errors.is_empty());
    assert!(!ex_ty.has_errors(), "{:?}", ex_ty.diags.as_slice());

    for bad_coll in [
        "b1(xs: [int]) = xs.rangeSummary(5);\n",
        "b2(xs: [int]) = xs.rangeSummary();\n",
        "b3(xs: [int]) = xs.concat(5);\n",
        "b4(xs: [int]) = xs.concat();\n",
    ] {
        let (_, _, bt, _) = check(bad_coll);
        assert!(bt.has_errors(), "expected error for `{bad_coll}`");
    }

    let ok_val = eval_main("main() = Seq(10, 20, 30).rangeSummary(0, 2);\n")?;
    assert_eq!(ok_val, int_v(30));
    Ok(())
}

#[test]
fn filter_where_discard_per_key_failure_typing_and_empty_atom_pred_guard() -> TestRes {
    // Predicate failure atoms belong per-key/per-element, not on the outer collection.
    let ok_src = r#"
per_key_ok(m: Map(int, int), xs: [int], s: Set(int), nested: Map(int, Map(int, int)), flag: bool) -> int = {
    local w = m.where(v -> (10 div v) > 0);
    local wv: int = (w[1] else #notFound -> 0) else #divByZero -> 0;
    local f_arr = xs.filter(v -> (10 div v) > 0);
    local fv: int = (f_arr[0] else #outOfBounds -> 0) else #divByZero -> 0;
    local f_set = s.filter(v -> (10 div v) > 0);
    local sv: int = (f_set[1] else #notFound -> 0) else #divByZero -> 0;
    local td = nested.discardTopDown(v -> (v is Map(int, int)) || ((10 div v) > 0));
    local td_inner = (td[1] else #notFound -> Map()) else #divByZero -> Map();
    local tdv: int = (td_inner[1] else #notFound -> 0) else #divByZero -> 0;
    // Atom-valued predicate itself bubbles on the outer collection.
    local pred_fn = if flag { (x: int) -> x > 0 } else { #missing };
    local outer_f = xs.filter(pred_fn) else #missing -> [];
    local outer_w = m.where(pred_fn) else #missing -> Map();
    _ = (outer_f, outer_w);
    wv + fv + sv + tdv
};
"#;
    let (_, resolved, typed, _) = check(ok_src);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());

    // Claiming pure output type without handling per-key #divByZero must fail.
    for bad_src in [
        "bad_w(m: Map(int, int)) -> Map(int, int) = m.where(v -> (10 div v) > 0);\n",
        "bad_f(xs: [int]) -> [int] = xs.filter(v -> (10 div v) > 0);\n",
        "bad_td(nested: Map(int, Map(int, int))) -> Map(int, Map(int, int)) = nested.discardTopDown(v -> (v is Map(int, int)) || ((10 div v) > 0));\n",
    ] {
        let (_, _, bad_typed, _) = check(bad_src);
        assert!(
            bad_typed.has_errors(),
            "expected failure-atom mismatch for `{bad_src}`"
        );
    }

    // Kernel lowering for `[].filter(#missing)` and `Set().filter(#missing)` must bubble `#missing`.
    for (src, label) in [
        ("main() = [].filter(#missing);\n", "empty array"),
        ("main() = Set().filter(#missing);\n", "empty set"),
        ("main() = [1, 2].filter(#missing);\n", "non-empty array"),
    ] {
        let mut interner = Interner::new();
        let (_, _, _, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
        let missing_sym = interner.intern("missing");
        let val = elab
            .kernel
            .eval_entry(&mut interner)?
            .ok_or("missing main")?;
        assert_eq!(
            val,
            Value::Atom {
                name: missing_sym,
                payload: Vec::new(),
            },
            "{label} must bubble #missing"
        );
    }

    // Surface elaboration for 0-arg `Seq()`, plus elaboration & kernel parity for `Map()`, `Set()`, `.group(...)`.
    let mut seq_int = Interner::new();
    let (_, seq_res, seq_ty, seq_elab) =
        elaborate_module_source(FileId(0), "main() = Seq();\n", &mut seq_int)?;
    assert!(seq_res.errors.is_empty());
    assert!(!seq_ty.has_errors(), "{:?}", seq_ty.diags.as_slice());
    assert!(
        seq_elab
            .module
            .nodes
            .as_slice()
            .iter()
            .any(|n| n.kind == NodeKind::Prim(PrimOp::SeqMake)),
        "0-arg Seq() must elaborate to PrimOp::SeqMake"
    );

    let v_map = eval_main("main() = Map();\n")?;
    assert_eq!(v_map, Value::Family(Default::default()));

    let v_set = eval_main("main() = Set();\n")?;
    assert_eq!(v_set, Value::Family(Default::default()));

    let v_grp = eval_main("main() = [1, 2, 3, 4].group(x -> x mod 2);\n")?;
    assert!(matches!(v_grp, Value::Family(ref f) if f.len() == 2));
    Ok(())
}

#[test]
fn slice_by_key_descending_order_and_non_identity_projector_enforcement() -> TestRes {
    // 2-arg bare sliceByKey on descending identity-ordered sequence must preserve Desc flag.
    let v_desc = eval_main("main() = Seq(30, 10, 20).sortByDesc(x -> x).sliceByKey(15, 25);\n")?;
    assert_eq!(v_desc, seq_ints(&[20]));

    // Descending singleton range slice (where output_order collapses to Trivial) must STILL emit Desc.
    let v_single = eval_main("main() = (1..=5).reverse().sliceByKey(3..=3);\n")?;
    assert_eq!(v_single, seq_ints(&[3]));

    // Explicit projector on non-identity sorted sequence succeeds and slices accurately.
    let v_proj = eval_main(
        "main() = Seq(10, 20, 30).sortBy(x -> 100 - x).sliceByKey(x -> 100 - x, 75, 85);\n",
    )?;
    assert_eq!(v_proj, seq_ints(&[20]));

    // Bare 2-arg sliceByKey on non-identity sorted sequence is rejected statically.
    let (_, _, bad_typed, _) =
        check("bad() = Seq(10, 20, 30).sortBy(x -> 100 - x).sliceByKey(75, 85);\n");
    assert!(
        bad_typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_UNPROVED_KEY_ORDER),
        "expected E_UNPROVED_KEY_ORDER, got {:?}",
        bad_typed.diags.as_slice()
    );
    Ok(())
}

#[test]
fn scan_canonical_tree_homomorphism_soundness_and_exclusive_identities() -> TestRes {
    // Non-homomorphic float step must fall back to SequentialLeftToRight and compute exact `[4.0, 13.0]`.
    let sq_src = "main() = [2.0, 3.0].scan(0.0, (acc: f64, x: f64) -> acc + x * x);\n";
    let (parsed, resolved, typed, interner) = check(sq_src);
    assert!(resolved.errors.is_empty());
    assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
    let main_body = match parsed.arena.decl(parsed.top_decls[0]) {
        Some(Decl::Function { body, .. }) => *body,
        _ => return Err("expected main fn".into()),
    };
    let sq_plan = typed.scan_plan(main_body).ok_or("missing sq scan plan")?;
    assert_eq!(
        sq_plan.plan.strategy,
        ScanExecutionStrategy::SequentialLeftToRight
    );
    let _ = interner;
    let sq_val = eval_main(sq_src)?;
    assert_eq!(
        sq_val,
        Value::Tuple(vec![
            Value::F64(CanonF64::new(4.0)),
            Value::F64(CanonF64::new(13.0)),
        ])
    );

    // Heterogeneous / non-homomorphic steps explicitly requesting #canonicalTree must be refused.
    for bad_tree in [
        "f() = [1, 2, 3].scan(0.0, (acc: f64, x: int) -> acc + 1.0, #canonicalTree);\n",
        "f() = [2.0, 3.0].scan(0.0, (acc: f64, x: f64) -> acc + x * x, #canonicalTree);\n",
        "f() = [1, 2, 3].scan(0, (acc: int, x: int) -> 2 * acc + x, #canonicalTree);\n",
    ] {
        let (_, _, bad_t, _) = check(bad_tree);
        assert!(
            bad_t
                .diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_SCAN_NON_ASSOCIATIVE),
            "expected E_SCAN_NON_ASSOCIATIVE for `{bad_tree}`, got {:?}",
            bad_t.diags.as_slice()
        );
    }

    // Homogeneous float scan still dispatches to CanonicalTreeScan.
    let hom_src = "hom(fs: [f64]) = { local y = fs.scan(0.0, (a: f64, x: f64) -> a + x); y };\n";
    let (hp, _, ht, hi) = check(hom_src);
    assert!(!ht.has_errors(), "{:?}", ht.diags.as_slice());
    let hy = stmt_rhs(&hp, &hi, "hom", "y")?;
    assert_eq!(
        ht.scan_plan(hy).ok_or("hom plan")?.plan.strategy,
        ScanExecutionStrategy::CanonicalTreeScan
    );

    // 1-arg scanExclusive on EmptyArray (`[[1], [2]]`), EmptyBytes, and Tuple identities.
    let arr_exc = eval_main("main() = [[1], [2]].scanExclusive((a, b) -> a ++ b);\n")?;
    assert_eq!(arr_exc, Value::Tuple(vec![seq_ints(&[]), seq_ints(&[1])]));

    let bytes_exc = eval_main("main() = [Bytes(1), Bytes(2)].scanExclusive((a, b) -> a ++ b);\n")?;
    assert_eq!(
        bytes_exc,
        Value::Tuple(vec![Value::Bytes(vec![]), Value::Bytes(vec![1])])
    );

    let tup_exc = eval_main(
        "main() = [(1, 2), (3, 4)].scanExclusive((a, x) -> (a[0] + x[0], a[1] + x[1]));\n",
    )?;
    assert_eq!(
        tup_exc,
        Value::Tuple(vec![seq_ints(&[0, 0]), seq_ints(&[1, 2])])
    );

    // 1-arg scanExclusive on both `struct` (`with`) and record literals must emit `RecordMake`
    // in ZIR and `Term::Record` in `zed-kernel`, returning `[{ a: 0, b: 0 }, { a: 1, b: 2 }]`.
    let struct_exc_src = "\
struct Pair { a: int, b: int }
main() = [Pair(a: 1, b: 2), Pair(a: 3, b: 4)].scanExclusive((acc, x) -> acc with { a = acc.a + x.a, b = acc.b + x.b });
";
    let rec_exc_src = "\
main() = [{ a: 1, b: 2 }, { a: 3, b: 4 }].scanExclusive((acc, x) -> ({ a: acc.a + x.a, b: acc.b + x.b }));
";
    for (src, label) in [(struct_exc_src, "struct Pair"), (rec_exc_src, "record lit")] {
        let mut int_rec = Interner::new();
        let (_, r_rec, t_rec, elab_rec) = elaborate_module_source(FileId(0), src, &mut int_rec)?;
        assert!(r_rec.errors.is_empty(), "{label}: {:?}", r_rec.errors);
        assert!(!t_rec.has_errors(), "{label}: {:?}", t_rec.diags.as_slice());
        let has_rec_make = elab_rec
            .module
            .nodes
            .as_slice()
            .iter()
            .any(|n| n.kind == NodeKind::Prim(PrimOp::RecordMake));
        assert!(has_rec_make, "{label}: expected PrimOp::RecordMake in ZIR");
        let a_sym = int_rec.intern("a");
        let b_sym = int_rec.intern("b");
        let val = elab_rec
            .kernel
            .eval_entry(&mut int_rec)?
            .ok_or("missing main")?;
        let r0 = Value::Record([(a_sym, int_v(0)), (b_sym, int_v(0))].into_iter().collect());
        let r1 = Value::Record([(a_sym, int_v(1)), (b_sym, int_v(2))].into_iter().collect());
        assert_eq!(val, Value::Tuple(vec![r0, r1]), "{label} kernel result");
    }

    // Heterogeneous record field identities (`z_prod` uses `*` -> 1, `a_sum` uses `+` -> 0)
    // preserve canonical field-to-identity alignment regardless of declaration order.
    let mix_rec_src = "\
struct Mix { z_prod: int, a_sum: int }
main() = [Mix(z_prod: 3, a_sum: 2), Mix(z_prod: 4, a_sum: 5)].scanExclusive((acc, x) -> acc with { z_prod = acc.z_prod * x.z_prod, a_sum = acc.a_sum + x.a_sum });
";
    let mut int_mix = Interner::new();
    let (_, r_mix, t_mix, elab_mix) =
        elaborate_module_source(FileId(0), mix_rec_src, &mut int_mix)?;
    assert!(r_mix.errors.is_empty(), "{:?}", r_mix.errors);
    assert!(!t_mix.has_errors(), "{:?}", t_mix.diags.as_slice());
    let z_sym = int_mix.intern("z_prod");
    let a_sym = int_mix.intern("a_sum");
    let mix_val = elab_mix
        .kernel
        .eval_entry(&mut int_mix)?
        .ok_or("missing main")?;
    let m0 = Value::Record([(z_sym, int_v(1)), (a_sym, int_v(0))].into_iter().collect());
    let m1 = Value::Record([(z_sym, int_v(3)), (a_sym, int_v(2))].into_iter().collect());
    assert_eq!(mix_val, Value::Tuple(vec![m0, m1]));

    // 1-arg scanExclusive over f32 emits ConstVal::F32 in ZIR; exact tuple `(int, [int])`
    // emits `Tuple([IntZero, EmptyArray])`.
    let f32_src = r#"
f32_scans(fs: [f32], pairs: [(int, [int])]) = {
    local a = fs.scanExclusive((x, y) -> x + y);
    local b = fs.scanExclusive((x, y) -> x * y);
    local c = pairs.scanExclusive((acc, p) -> (acc[0] + p[0], acc[1] ++ p[1]));
    (a, b, c)
};
"#;
    let mut interner_f32 = Interner::new();
    let (_, res_f32, ty_f32, elab_f32) =
        elaborate_module_source(FileId(0), f32_src, &mut interner_f32)?;
    assert!(res_f32.errors.is_empty());
    assert!(!ty_f32.has_errors(), "{:?}", ty_f32.diags.as_slice());
    let mut f32_consts = 0usize;
    let mut scan_prims = 0usize;
    for (idx, node) in elab_f32.module.nodes.as_slice().iter().enumerate() {
        let nid = zed_zir::NodeId(u32::try_from(idx)?);
        match node.kind {
            NodeKind::Const(cid)
                if matches!(elab_f32.module.consts.get(cid), Some(ConstVal::F32(_))) =>
            {
                let out_v = elab_f32
                    .module
                    .node_outputs(nid)
                    .and_then(|s| s.first().copied())
                    .ok_or("const output")?;
                assert_eq!(
                    elab_f32.module.edge_fact(out_v).map(|f| &f.ty),
                    Some(&ZirType::F32)
                );
                f32_consts += 1;
            }
            NodeKind::Prim(PrimOp::PrefixScan) => scan_prims += 1,
            _ => {}
        }
    }
    assert_eq!(scan_prims, 3);
    assert_eq!(f32_consts, 2);

    // 1-arg scanExclusive on lifted Affine/Matrix/FSM combiners lacks a direct state-carrier identity.
    for bad_exc in [
        "f(xs: [int]) = xs.scanExclusive((a, x) -> 2 * a + x);\n",
        "f(bs: [bool]) = bs.scanExclusive((a, x) -> if x { !a } else { a });\n",
    ] {
        let (_, _, bt, _) = check(bad_exc);
        assert!(
            bt.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_SCAN_MISSING_IDENTITY || d.code == E_INVALID_OPERATOR),
            "expected E_SCAN_MISSING_IDENTITY for `{bad_exc}`, got {:?}",
            bt.diags.as_slice()
        );
    }
    Ok(())
}
