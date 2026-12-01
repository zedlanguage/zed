//! ZIR-vs-kernel parity and hash-differentiation tests for reduced calculus-register
//! `as`/`into` lowering (`A4-02`).

mod common_tc_elab;

use std::error::Error;

use common_tc_elab::{TestRes, ZVal, assert_zir_valid_and_roundtrips, eval_zir_func, int_v};
use zed_check::{
    ElaboratedAsInto, TypeEnv, check_as_into_source, infer_nested_morphism,
    lower_as_into_to_zir_and_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::parse_module;
use zed_zir::{FuncId, ZirModule, alpha_hash_func, alpha_hash_module};

fn fam_of(pairs: Vec<(Value, Value)>) -> Value {
    Value::Family(pairs.into_iter().collect())
}

fn empty_env() -> (TypeEnv, Interner) {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), "", &mut interner);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let env = TypeEnv::new(&resolved, &mut interner);
    (env, interner)
}

fn entry_func(module: &ZirModule, interner: &Interner) -> Result<FuncId, Box<dyn Error>> {
    if let Some(entry) = module.entry {
        return Ok(entry);
    }
    let target = interner.get("as_into_remap").ok_or("missing remap sym")?;
    module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == target)
        .map(|(id, _)| id)
        .ok_or_else(|| "missing as_into_remap func".into())
}

fn check_parity(
    elab: &ElaboratedAsInto,
    input: Value,
    expected: Value,
    interner: &mut Interner,
) -> TestRes {
    assert_zir_valid_and_roundtrips(&elab.module, &elab.rc_plan, interner)?;
    let k_val = elab.eval_on(input.clone(), interner)?;
    assert_eq!(k_val, expected, "kernel mismatch");
    let fid = entry_func(&elab.module, interner)?;
    let z_in = ZVal::from_kernel(&input).map_err(std::io::Error::other)?;
    let z_out = eval_zir_func(&elab.module, fid, &[z_in]).map_err(std::io::Error::other)?;
    let z_as_k = z_out.to_kernel().map_err(std::io::Error::other)?;
    assert_eq!(z_as_k, k_val, "ZIR vs kernel mismatch");
    Ok(())
}

fn check_zir_only(
    elab: &ElaboratedAsInto,
    input: ZVal,
    expected: ZVal,
    interner: &Interner,
) -> TestRes {
    assert_zir_valid_and_roundtrips(&elab.module, &elab.rc_plan, interner)?;
    let fid = entry_func(&elab.module, interner)?;
    let z_out = eval_zir_func(&elab.module, fid, &[input]).map_err(std::io::Error::other)?;
    assert_eq!(z_out, expected, "ZIR mismatch");
    Ok(())
}

fn assert_distinct_hashes(
    a: &ElaboratedAsInto,
    b: &ElaboratedAsInto,
    interner: &Interner,
    msg: &str,
) -> TestRes {
    assert_ne!(
        alpha_hash_module(&a.module, interner)?,
        alpha_hash_module(&b.module, interner)?,
        "{msg}: module hashes must differ"
    );
    let fa = entry_func(&a.module, interner)?;
    let fb = entry_func(&b.module, interner)?;
    assert_ne!(
        alpha_hash_func(&a.module, fa, interner)?,
        alpha_hash_func(&b.module, fb, interner)?,
        "{msg}: entry function hashes must differ"
    );
    Ok(())
}

fn elab_clause(
    src: &str,
    ty: zed_types::TypeId,
    env: &mut TypeEnv,
    interner: &mut Interner,
) -> Result<ElaboratedAsInto, Box<dyn Error>> {
    let ck = check_as_into_source(FileId(0), src, ty, env, interner)?;
    Ok(lower_as_into_to_zir_and_kernel(&ck, &env.arena, interner)?)
}

#[test]
fn a4_02_reduced_as_into_add_vs_mul_distinct_zir_hashes_and_parity() -> TestRes {
    let (mut env, mut interner) = empty_env();
    let (int_ty, never) = (env.arena.int_ty, env.arena.never);
    let mat_ty = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty)],
        int_ty,
        true,
    );
    let elab_add = elab_clause(
        "m as r -> c -> v into r -> v >< (+)",
        mat_ty,
        &mut env,
        &mut interner,
    )?;
    let elab_mul = elab_clause(
        "m as r -> c -> v into r -> v >< (*)",
        mat_ty,
        &mut env,
        &mut interner,
    )?;
    assert_distinct_hashes(&elab_add, &elab_mul, &interner, "int + vs *")?;

    let mat = fam_of(vec![
        (
            int_v(0),
            fam_of(vec![
                (int_v(1), int_v(2)),
                (int_v(2), int_v(3)),
                (int_v(3), int_v(5)),
            ]),
        ),
        (int_v(1), fam_of(vec![(int_v(1), int_v(4))])),
        (int_v(2), fam_of(vec![])),
    ]);
    check_parity(
        &elab_add,
        mat.clone(),
        fam_of(vec![
            (int_v(0), int_v(10)),
            (int_v(1), int_v(4)),
            (int_v(2), int_v(0)),
        ]),
        &mut interner,
    )?;
    check_parity(
        &elab_mul,
        mat,
        fam_of(vec![
            (int_v(0), int_v(30)),
            (int_v(1), int_v(4)),
            (int_v(2), int_v(1)),
        ]),
        &mut interner,
    )?;
    // Empty outer map hits the empty branch of `emit_fold_map_level`.
    check_parity(&elab_add, fam_of(vec![]), fam_of(vec![]), &mut interner)?;
    Ok(())
}

#[test]
fn a4_02_reduced_as_into_bool_str_bytes_and_array_reducers() -> TestRes {
    let (mut env, mut interner) = empty_env();
    let (int_ty, bool_ty, str_ty, bytes_ty, never) = (
        env.arena.int_ty,
        env.arena.bool_ty,
        env.arena.str_ty,
        env.arena.bytes_ty,
        env.arena.never,
    );
    let bool_mat = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty)],
        bool_ty,
        true,
    );
    let elab_and = elab_clause(
        "m as r -> c -> v into r -> v >< (&&)",
        bool_mat,
        &mut env,
        &mut interner,
    )?;
    let elab_or = elab_clause(
        "m as r -> c -> v into r -> v >< (||)",
        bool_mat,
        &mut env,
        &mut interner,
    )?;
    assert_distinct_hashes(&elab_and, &elab_or, &interner, "bool && vs ||")?;
    let bmat = fam_of(vec![
        (
            int_v(0),
            fam_of(vec![
                (int_v(1), Value::Bool(true)),
                (int_v(2), Value::Bool(false)),
            ]),
        ),
        (int_v(1), fam_of(vec![])),
    ]);
    check_parity(
        &elab_and,
        bmat.clone(),
        fam_of(vec![
            (int_v(0), Value::Bool(false)),
            (int_v(1), Value::Bool(true)),
        ]),
        &mut interner,
    )?;
    check_parity(
        &elab_or,
        bmat,
        fam_of(vec![
            (int_v(0), Value::Bool(true)),
            (int_v(1), Value::Bool(false)),
        ]),
        &mut interner,
    )?;

    let str_mat = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty)],
        str_ty,
        true,
    );
    let elab_str = elab_clause(
        "m as r -> c -> v into r -> v >< (++)",
        str_mat,
        &mut env,
        &mut interner,
    )?;
    check_parity(
        &elab_str,
        fam_of(vec![
            (
                int_v(0),
                fam_of(vec![
                    (int_v(1), Value::Str("a".into())),
                    (int_v(2), Value::Str("bc".into())),
                ]),
            ),
            (int_v(1), fam_of(vec![])),
        ]),
        fam_of(vec![
            (int_v(0), Value::Str("abc".into())),
            (int_v(1), Value::Str(String::new())),
        ]),
        &mut interner,
    )?;

    let bytes_mat = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty)],
        bytes_ty,
        true,
    );
    let elab_bytes = elab_clause(
        "m as r -> c -> v into r -> v >< (++)",
        bytes_mat,
        &mut env,
        &mut interner,
    )?;
    check_zir_only(
        &elab_bytes,
        ZVal::Map(vec![
            (
                ZVal::Int(Int::from(0)),
                ZVal::Map(vec![
                    (ZVal::Int(Int::from(1)), ZVal::Bytes(vec![1, 2])),
                    (ZVal::Int(Int::from(2)), ZVal::Bytes(vec![3])),
                ]),
            ),
            (ZVal::Int(Int::from(1)), ZVal::Map(vec![])),
        ]),
        ZVal::Map(vec![
            (ZVal::Int(Int::from(0)), ZVal::Bytes(vec![1, 2, 3])),
            (ZVal::Int(Int::from(1)), ZVal::Bytes(vec![])),
        ]),
        &interner,
    )?;

    let arr_ty = env.arena.array(int_ty);
    let arr_mat = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty)],
        arr_ty,
        true,
    );
    let elab_arr = elab_clause(
        "m as r -> c -> v into r -> v >< (++)",
        arr_mat,
        &mut env,
        &mut interner,
    )?;
    check_zir_only(
        &elab_arr,
        ZVal::Map(vec![
            (
                ZVal::Int(Int::from(0)),
                ZVal::Map(vec![
                    (
                        ZVal::Int(Int::from(1)),
                        ZVal::Array(vec![ZVal::Int(Int::from(1))]),
                    ),
                    (
                        ZVal::Int(Int::from(2)),
                        ZVal::Array(vec![ZVal::Int(Int::from(2))]),
                    ),
                ]),
            ),
            (ZVal::Int(Int::from(1)), ZVal::Map(vec![])),
        ]),
        ZVal::Map(vec![
            (
                ZVal::Int(Int::from(0)),
                ZVal::Array(vec![ZVal::Int(Int::from(1)), ZVal::Int(Int::from(2))]),
            ),
            (ZVal::Int(Int::from(1)), ZVal::Array(vec![])),
        ]),
        &interner,
    )?;
    Ok(())
}
