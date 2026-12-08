//! ZIR-vs-kernel parity tests for UFCS, zero-arg UFCS, infix, overload, and
//! prelude atom bubbling (`A4-03`) plus ordered `else` catch-all termination (`A4-04`).

mod common_tc_elab;

use std::collections::BTreeSet;
use std::error::Error;

use common_tc_elab::{TestRes, ZVal, assert_zir_valid_and_roundtrips, eval_zir_func, int_v};
use zed_check::{ElaboratedUnit, check_module_source, elaborate_unit_checked};
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_span::FileId;
use zed_zir::{NodeKind, RegionId, ZirModule};

fn compile_and_check(src: &str) -> Result<(ElaboratedUnit, Interner), Box<dyn Error>> {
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
    Ok((elab, interner))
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

fn find_first_else_handle(
    module: &ZirModule,
    func_sym: SymId,
) -> Result<(Vec<SymId>, Option<RegionId>), Box<dyn Error>> {
    let fid = module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == func_sym)
        .map(|(id, _)| id)
        .ok_or("missing func")?;
    let root = module.funcs.get(fid).ok_or("bad fid")?.body;
    let mut stack = vec![root];
    let mut seen = BTreeSet::new();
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
            if let NodeKind::ElseHandle {
                arms, default_arm, ..
            } = node.kind
            {
                let tags = module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .map(|a| a.atom)
                    .collect();
                return Ok((tags, default_arm));
            }
            if let NodeKind::Gamma { branches } = node.kind
                && let Some(brs) = module.gamma_branches(branches)
            {
                stack.extend(brs.iter().copied());
            }
        }
    }
    Err("missing ElseHandle".into())
}

#[test]
fn a4_03_ufcs_zero_arg_ufcs_infix_overloads_and_preludes() -> TestRes {
    let src = r#"
int.bump(d: int) -> int = this + d;
f_meth(x: int | #bad, d: int | #err) -> int | #bad | #err = x.bump(d);

int.dbl() -> int = this + this;
f_z(x: int | #bad) -> int | #bad = x.dbl;

comb(a: int, b: int) -> int = a * b + 1;
f_inf(x: int | #bad, y: int | #err) -> int | #bad | #err = x ~comb~ y;

pick(x: int) -> int = 10;
pick(x: int | #ok) -> int = x else #ok -> 20;
f_p1(x: int | #ok) -> int = pick(x);
f_p2(x: int | #bad) -> int | #bad = pick(x);

f_abs(x: int | #bad) -> int | #bad = abs(x);
f_min(a: int | #a, b: int | #b) -> int | #a | #b = min(a, b);
f_len(s: Utf8String | #bad) -> int | #bad = len(s);
f_int(x: int | #bad) -> int | #bad = int(x);
f_pure_abs() -> int | #bad = abs(#bad);
f_pure_int() -> int | #bad = int(#bad);
"#;
    let (elab, mut interner) = compile_and_check(src)?;
    let (ok, bad, err, a, b) = (
        interner.intern("ok"),
        interner.intern("bad"),
        interner.intern("err"),
        interner.intern("a"),
        interner.intern("b"),
    );

    assert_call_parity(
        &elab,
        &mut interner,
        "f_meth",
        &[Value::atom(bad), int_v(1)],
        Value::atom(bad),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_meth",
        &[int_v(2), Value::atom(err)],
        Value::atom(err),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_meth",
        &[int_v(2), int_v(3)],
        int_v(5),
    )?;

    assert_call_parity(
        &elab,
        &mut interner,
        "f_z",
        &[Value::atom(bad)],
        Value::atom(bad),
    )?;
    assert_call_parity(&elab, &mut interner, "f_z", &[int_v(5)], int_v(10))?;

    assert_call_parity(
        &elab,
        &mut interner,
        "f_inf",
        &[Value::atom(bad), int_v(3)],
        Value::atom(bad),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_inf",
        &[int_v(2), Value::atom(err)],
        Value::atom(err),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_inf",
        &[int_v(2), int_v(3)],
        int_v(7),
    )?;

    assert_call_parity(&elab, &mut interner, "f_p1", &[Value::atom(ok)], int_v(20))?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_p2",
        &[Value::atom(bad)],
        Value::atom(bad),
    )?;
    assert_call_parity(&elab, &mut interner, "f_p2", &[int_v(5)], int_v(10))?;

    assert_call_parity(
        &elab,
        &mut interner,
        "f_abs",
        &[Value::atom(bad)],
        Value::atom(bad),
    )?;
    assert_call_parity(&elab, &mut interner, "f_abs", &[int_v(-3)], int_v(3))?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_min",
        &[Value::atom(a), int_v(2)],
        Value::atom(a),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_min",
        &[int_v(5), Value::atom(b)],
        Value::atom(b),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_min",
        &[int_v(5), int_v(2)],
        int_v(2),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_len",
        &[Value::atom(bad)],
        Value::atom(bad),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_len",
        &[Value::Str("hi".into())],
        int_v(2),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "f_int",
        &[Value::atom(bad)],
        Value::atom(bad),
    )?;
    assert_call_parity(&elab, &mut interner, "f_int", &[int_v(9)], int_v(9))?;
    assert_call_parity(&elab, &mut interner, "f_pure_abs", &[], Value::atom(bad))?;
    assert_call_parity(&elab, &mut interner, "f_pure_int", &[], Value::atom(bad))?;
    Ok(())
}

#[test]
fn a4_04_ordered_else_catch_all_variants_zir_and_kernel() -> TestRes {
    let src = r#"
catch_first(x: int | #e) -> int = x else _ -> { 1 } else #e -> 2;
catch_binder(x: int | #e | #other) -> int = x else (e) -> 10 else #e -> 20;
tag_then_catch_then_dead(x: int | #a | #b | #c) -> int = x else #a -> 10 else _ -> { 1 } else #b -> 20;
dup_catch(x: int | #e) -> int = x else _ -> { 1 } else _ -> { 2 };
catch_last(x: int | #e | #other) -> int = x else #e -> 2 else _ -> { 1 };
"#;
    let (elab, mut interner) = compile_and_check(src)?;
    let (e, other, a, b, c) = (
        interner.intern("e"),
        interner.intern("other"),
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("c"),
    );

    assert_call_parity(
        &elab,
        &mut interner,
        "catch_first",
        &[Value::atom(e)],
        int_v(1),
    )?;
    assert_call_parity(&elab, &mut interner, "catch_first", &[int_v(42)], int_v(42))?;

    assert_call_parity(
        &elab,
        &mut interner,
        "catch_binder",
        &[Value::atom(e)],
        int_v(10),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "catch_binder",
        &[Value::atom(other)],
        int_v(10),
    )?;
    assert_call_parity(&elab, &mut interner, "catch_binder", &[int_v(5)], int_v(5))?;

    assert_call_parity(
        &elab,
        &mut interner,
        "tag_then_catch_then_dead",
        &[Value::atom(a)],
        int_v(10),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "tag_then_catch_then_dead",
        &[Value::atom(b)],
        int_v(1),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "tag_then_catch_then_dead",
        &[Value::atom(c)],
        int_v(1),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "tag_then_catch_then_dead",
        &[int_v(5)],
        int_v(5),
    )?;

    assert_call_parity(
        &elab,
        &mut interner,
        "dup_catch",
        &[Value::atom(e)],
        int_v(1),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "catch_last",
        &[Value::atom(e)],
        int_v(2),
    )?;
    assert_call_parity(
        &elab,
        &mut interner,
        "catch_last",
        &[Value::atom(other)],
        int_v(1),
    )?;
    assert_call_parity(&elab, &mut interner, "catch_last", &[int_v(7)], int_v(7))?;

    let (cf_arms, cf_def) = find_first_else_handle(&elab.module, interner.intern("catch_first"))?;
    assert!(cf_arms.is_empty());
    assert!(cf_def.is_some());

    let (td_arms, td_def) =
        find_first_else_handle(&elab.module, interner.intern("tag_then_catch_then_dead"))?;
    assert_eq!(td_arms, vec![a]);
    assert!(td_def.is_some());
    Ok(())
}
