//! ZIR-vs-kernel parity tests for direct call failure-atom bubbling (`A4-03`):
//! positive controls, payload atoms, partial acceptance, mixed/labeled/default
//! args, multi-arg short-circuiting, and `AnyAtom` (`#_`).

mod common_tc_elab;

use std::collections::BTreeSet;
use std::error::Error;

use common_tc_elab::{TestRes, ZVal, assert_zir_valid_and_roundtrips, eval_zir_func, int_v};
use zed_check::{
    AtomBubblePolicy, ElaboratedUnit, TypedUnit, check_module_source, elaborate_unit_checked,
};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_span::FileId;
use zed_syntax::ast::{Expr, ExprId};
use zed_zir::{NodeKind, PrimOp, RegionId, ZirModule};

fn compile_and_check(
    src: &str,
) -> Result<(zed_syntax::ParseOutput, TypedUnit, ElaboratedUnit, Interner), Box<dyn Error>> {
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
                .map(|d| (&d.code, &d.headline))
                .collect::<Vec<_>>()
        )
        .into());
    }
    let elab = elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    assert_zir_valid_and_roundtrips(&elab.module, &elab.rc_plan, &interner)?;
    Ok((p, t, elab, interner))
}

fn assert_call_parity(
    elab: &ElaboratedUnit,
    interner: &mut Interner,
    fname: &str,
    args: &[Value],
    want: Value,
) -> TestRes {
    let fsym = interner.intern(fname);
    let k_got = elab.kernel.eval_call(fsym, args, interner)?;
    let fid = elab
        .module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == fsym)
        .map(|(id, _)| id)
        .ok_or("missing ZIR function")?;
    let zargs: Vec<ZVal> = args
        .iter()
        .map(ZVal::from_kernel)
        .collect::<Result<_, _>>()
        .map_err(std::io::Error::other)?;
    let z_got = eval_zir_func(&elab.module, fid, &zargs)
        .map_err(std::io::Error::other)?
        .to_kernel()
        .map_err(std::io::Error::other)?;
    assert_eq!(k_got, want, "kernel mismatch on {fname}({args:?})");
    assert_eq!(z_got, want, "ZIR mismatch on {fname}({args:?})");
    Ok(())
}

fn collect_func_nodes(
    module: &ZirModule,
    func_sym: SymId,
) -> Result<Vec<NodeKind>, Box<dyn Error>> {
    let fid = module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == func_sym)
        .map(|(id, _)| id)
        .ok_or("missing func")?;
    let root = module.funcs.get(fid).ok_or("bad fid")?.body;
    let mut stack: Vec<RegionId> = vec![root];
    let mut seen = BTreeSet::new();
    let mut kinds = Vec::new();
    while let Some(rid) = stack.pop() {
        if !seen.insert(rid) {
            continue;
        }
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            kinds.push(node.kind);
            match node.kind {
                NodeKind::Gamma { branches } => {
                    if let Some(brs) = module.gamma_branches(branches) {
                        stack.extend(brs.iter().copied());
                    }
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    if let Some(aslice) = module.else_arms(arms) {
                        stack.extend(aslice.iter().map(|a| a.handler));
                    }
                    if let Some(d) = default_arm {
                        stack.push(d);
                    }
                }
                NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => stack.push(body),
                _ => {}
            }
        }
    }
    Ok(kinds)
}

#[test]
fn a4_03_direct_call_bubbling_positive_control_and_payload_atoms() -> TestRes {
    let src = r#"
ignore(x: int) -> int = 7;
f(x: int | #bad) -> int | #bad = ignore(x);

keep(x: int | #bad) -> int = x else #bad -> 99;
g(x: int | #bad) -> int = keep(x);

f_pay(x: int | #bad(Utf8String)) -> int | #bad(Utf8String) = ignore(x);
"#;
    let (p, typed, elab, mut interner) = compile_and_check(src)?;
    let bad = interner.intern("bad");

    assert_call_parity(
        &elab,
        &mut interner,
        "f",
        &[Value::atom(bad)],
        Value::atom(bad),
    )?;
    assert_call_parity(&elab, &mut interner, "f", &[int_v(42)], int_v(7))?;

    // Positive control: callee accepts `#bad` -> enters `keep` with zero runtime guard.
    assert_call_parity(&elab, &mut interner, "g", &[Value::atom(bad)], int_v(99))?;
    assert_call_parity(&elab, &mut interner, "g", &[int_v(5)], int_v(5))?;
    let g_nodes = collect_func_nodes(&elab.module, interner.intern("g"))?;
    assert!(
        !g_nodes.iter().any(|k| matches!(
            k,
            NodeKind::Gamma { .. } | NodeKind::Prim(PrimOp::AtomIs(_) | PrimOp::IsAnyAtom)
        )),
        "accepted atom call must emit zero bubbling guards in ZIR: {g_nodes:?}"
    );
    let keep_sym = interner.intern("keep");
    let ignore_sym = interner.intern("ignore");
    let (mut saw_keep_none, mut saw_ignore_bad) = (false, false);
    for raw in 0..p.arena.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(Expr::Call { callee, .. }) = p.arena.expr(eid)
            && let Some(Expr::Name(name)) = p.arena.expr(*callee)
        {
            if *name == keep_sym {
                assert!(typed.call_arg_bubbles(eid).is_none());
                saw_keep_none = true;
            } else if *name == ignore_sym
                && typed.call_arg_bubbles(eid)
                    == Some(std::slice::from_ref(&AtomBubblePolicy::OnlyTags(vec![bad])))
            {
                saw_ignore_bad = true;
            }
        }
    }
    assert!(saw_keep_none && saw_ignore_bad);

    let pay_bad = Value::Atom {
        name: bad,
        payload: vec![Value::Str("boom".into())],
    };
    assert_call_parity(
        &elab,
        &mut interner,
        "f_pay",
        std::slice::from_ref(&pay_bad),
        pay_bad.clone(),
    )?;
    assert_call_parity(&elab, &mut interner, "f_pay", &[int_v(1)], int_v(7))?;
    Ok(())
}

#[test]
fn a4_03_partial_acceptance_mixed_labeled_defaults_and_any_atom() -> TestRes {
    let src = r#"
ignore(x: int) -> int = 7;
accept_ok(x: int | #ok) -> int = x else #ok -> 11;
f_part(x: int | #ok | #bad) -> int | #bad = accept_ok(x);

mix(a: int | #ok, b: int, c: int = 100) -> int = (a else #ok -> 10) + b + c;
f_mix(x: int | #ok, y: int | #bad) -> int | #bad = mix(b: y, a: x);

add2(a: int, b: int) -> int = a + b;
f_two(x: int | #a, y: int | #b) -> int | #a | #b = add2(x, y);
f_multi(x: int | #a | #b) -> int | #a | #b = ignore(x);

f_any(x: int | #_) -> int | #_ = ignore(x);
accept_ok_any(x: int | #ok | #ok(_)) -> int = x else _ -> { 11 };
f_any_keep_ok(x: int | #_) -> int | #_ = accept_ok_any(x);

narrow_ok(x: int | #e(int[0..=5])) -> int = x else _ -> { 55 };
f_narrow(x: int | #e(int)) -> int | #e(int) = narrow_ok(x);
"#;
    let (_, _, elab, mut interner) = compile_and_check(src)?;
    let (ok, bad, a, b, e, unk) = (
        interner.intern("ok"),
        interner.intern("bad"),
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("e"),
        interner.intern("unknown"),
    );

    assert_call_parity(&elab, &mut interner, "f_part", &[int_v(5)], int_v(5))?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_part",
        &[Value::atom(ok)],
        int_v(11),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_part",
        &[Value::atom(bad)],
        Value::atom(bad),
    )?;

    assert_call_parity(
        &elab,
        &mut interner,
        "f_mix",
        &[Value::atom(ok), int_v(2)],
        int_v(112),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_mix",
        &[Value::atom(ok), Value::atom(bad)],
        Value::atom(bad),
    )?;

    assert_call_parity(
        &elab,
        &mut interner,
        "f_two",
        &[Value::atom(a), Value::atom(b)],
        Value::atom(a),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_two",
        &[int_v(1), Value::atom(b)],
        Value::atom(b),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_two",
        &[int_v(1), int_v(2)],
        int_v(3),
    )?;

    assert_call_parity(
        &elab,
        &mut interner,
        "f_multi",
        &[Value::atom(a)],
        Value::atom(a),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_multi",
        &[Value::atom(b)],
        Value::atom(b),
    )?;
    assert_call_parity(&elab, &mut interner, "f_multi", &[int_v(3)], int_v(7))?;

    assert_call_parity(
        &elab,
        &mut interner,
        "f_any",
        &[Value::atom(unk)],
        Value::atom(unk),
    )?;
    assert_call_parity(&elab, &mut interner, "f_any", &[int_v(4)], int_v(7))?;

    assert_call_parity(
        &elab,
        &mut interner,
        "f_any_keep_ok",
        &[Value::atom(ok)],
        int_v(11),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_any_keep_ok",
        &[Value::Atom {
            name: ok,
            payload: vec![int_v(9)],
        }],
        int_v(11),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_any_keep_ok",
        &[Value::atom(unk)],
        Value::atom(unk),
    )?;
    assert_call_parity(&elab, &mut interner, "f_any_keep_ok", &[int_v(4)], int_v(4))?;

    let e_hi = Value::Atom {
        name: e,
        payload: vec![int_v(99)],
    };
    assert_call_parity(
        &elab,
        &mut interner,
        "f_narrow",
        std::slice::from_ref(&e_hi),
        e_hi.clone(),
    )?;
    assert_call_parity(&elab, &mut interner, "f_narrow", &[int_v(3)], int_v(3))?;

    // Direct policy helper checks (documents contract for downstream zed-stage PE).
    assert!(AtomBubblePolicy::None.is_none());
    assert!(!AtomBubblePolicy::None.should_bubble_tag(bad));
    let only = AtomBubblePolicy::OnlyTags(vec![bad]);
    assert!(!only.is_none() && only.should_bubble_tag(bad) && !only.should_bubble_tag(ok));
    let except = AtomBubblePolicy::AllExcept(vec![ok]);
    assert!(!except.is_none() && !except.should_bubble_tag(ok) && except.should_bubble_tag(bad));
    Ok(())
}

#[test]
fn round2_indirect_ho_local_fn_and_inter_arrow_atom_bubbling() -> TestRes {
    let src = r#"
apply_int(g: int -> int, x: int | #bad) -> int | #bad = g(x);
run_apply_const(x: int | #bad) -> int | #bad = apply_int((n: int) -> 7, x);
run_apply_add(x: int | #bad) -> int | #bad = apply_int((n: int) -> n + 1, x);

local_ignore(x: int | #bad) -> int | #bad = {
    ignore(n: int) -> int = 7;
    ignore(x)
};

apply_partial(g: (int | #ok) -> int, x: int | #ok | #bad) -> int | #bad = g(x);
run_partial(x: int | #ok | #bad) -> int | #bad =
    apply_partial((v: int | #ok) -> match v { #ok -> 99, n -> n + 1 }, x);

use_ok(f: #ok -> int) -> int = f(#ok);
run_ok() -> int = use_ok((a: #ok) -> 42);
"#;
    let (_p, _t, elab, mut interner) = compile_and_check(src)?;
    let bad = interner.intern("bad");
    let ok = interner.intern("ok");

    // Higher-order `apply_int`: both constant-returning and unboxed-arithmetic lambdas bubble `#bad`.
    assert_call_parity(
        &elab,
        &mut interner,
        "run_apply_const",
        &[int_v(5)],
        int_v(7),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "run_apply_const",
        &[Value::atom(bad)],
        Value::atom(bad),
    )?;
    assert_call_parity(&elab, &mut interner, "run_apply_add", &[int_v(5)], int_v(6))?;
    assert_call_parity(
        &elab,
        &mut interner,
        "run_apply_add",
        &[Value::atom(bad)],
        Value::atom(bad),
    )?;

    // Block-local `fn` (`C4-12` + `A4-03`): closure indirect call bubbles `#bad` in ZIR and kernel.
    assert_call_parity(&elab, &mut interner, "local_ignore", &[int_v(5)], int_v(7))?;
    assert_call_parity(
        &elab,
        &mut interner,
        "local_ignore",
        &[Value::atom(bad)],
        Value::atom(bad),
    )?;

    // Partial acceptance on indirect call: `#ok` enters callee, `#bad` bubbles.
    assert_call_parity(&elab, &mut interner, "run_partial", &[int_v(4)], int_v(5))?;
    assert_call_parity(
        &elab,
        &mut interner,
        "run_partial",
        &[Value::atom(ok)],
        int_v(99),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "run_partial",
        &[Value::atom(bad)],
        Value::atom(bad),
    )?;

    // Positive control: accepted-atom indirect call emits zero Gamma/AtomIs/IsAnyAtom guard.
    assert_call_parity(&elab, &mut interner, "run_ok", &[], int_v(42))?;
    let use_ok_sym = interner.intern("use_ok");
    let use_ok_nodes = collect_func_nodes(&elab.module, use_ok_sym)?;
    assert!(
        !use_ok_nodes.iter().any(|k| matches!(
            k,
            NodeKind::Gamma { .. } | NodeKind::Prim(PrimOp::AtomIs(_) | PrimOp::IsAnyAtom)
        )),
        "accepted-atom indirect call must not emit bubbling guard: {use_ok_nodes:?}"
    );

    // Intersection-arrow bubbling persists OnlyTags on Phase 2 and None on Phase 1.
    let inter_src = r#"
inter_bub(f: (int -> int) & (Utf8String -> bool), x: int | #bad) -> int | #bad = f(x);
inter_ok(f: (#ok -> int) & (Utf8String -> bool)) -> int = f(#ok);
"#;
    let mut inter_interner = Interner::new();
    let (ip, ir, it) = check_module_source(FileId(0), inter_src, &mut inter_interner);
    assert!(ip.errors.is_empty() && !ir.has_errors() && !it.has_errors());
    let ibad = inter_interner.intern("bad");
    let inter_bub_sym = inter_interner.intern("inter_bub");
    let inter_ok_sym = inter_interner.intern("inter_ok");
    let (mut found_bub, mut found_ok) = (false, false);
    for &did in &ip.top_decls {
        if let Some(zed_syntax::ast::Decl::Function { name, body, .. }) = ip.arena.decl(did) {
            if *name == inter_bub_sym {
                assert_eq!(
                    it.call_arg_bubbles(*body),
                    Some(&[AtomBubblePolicy::OnlyTags(vec![ibad])][..])
                );
                found_bub = true;
            } else if *name == inter_ok_sym {
                assert_eq!(it.call_arg_bubbles(*body), None);
                found_ok = true;
            }
        }
    }
    assert!(found_bub && found_ok);
    Ok(())
}
