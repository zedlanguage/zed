//! Extended ZIR-vs-kernel parity tests for reduced `as`/`into` lowering (`A4-02`):
//! `rat`, `f64`, `f32`, 3-level cubes, same-level reduction, flat-tuple input,
//! and unsupported reducer rejection.

mod common_tc_elab;

use std::error::Error;

use common_tc_elab::{TestRes, ZVal, assert_zir_valid_and_roundtrips, eval_zir_func, int_v};
use zed_check::{
    ElabError, ElaboratedAsInto, TypeEnv, check_as_into_source, infer_nested_morphism,
    lower_as_into_to_zir_and_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::{CanonF64, Int, Rat};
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

fn elab_clause(
    src: &str,
    ty: zed_types::TypeId,
    env: &mut TypeEnv,
    interner: &mut Interner,
) -> Result<ElaboratedAsInto, Box<dyn Error>> {
    let ck = check_as_into_source(FileId(0), src, ty, env, interner)?;
    Ok(lower_as_into_to_zir_and_kernel(&ck, &env.arena, interner)?)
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

#[test]
fn a4_02_reduced_as_into_rat_floats_cube_same_level_and_flat_tuple() -> TestRes {
    let (mut env, mut interner) = empty_env();
    let (int_ty, rat_ty, f64_ty, f32_ty, never) = (
        env.arena.int_ty,
        env.arena.rat_ty,
        env.arena.f64_ty,
        env.arena.f32_ty,
        env.arena.never,
    );

    // Rat and float (+ vs *) identities & parity.
    for &(val_ty, is_rat) in &[(rat_ty, true), (f64_ty, false), (f32_ty, false)] {
        let mty = infer_nested_morphism(
            &mut env.arena,
            &[(never, int_ty), (never, int_ty)],
            val_ty,
            true,
        );
        let ea = elab_clause(
            "m as r -> c -> v into r -> v >< (+)",
            mty,
            &mut env,
            &mut interner,
        )?;
        let em = elab_clause(
            "m as r -> c -> v into r -> v >< (*)",
            mty,
            &mut env,
            &mut interner,
        )?;
        assert_distinct_hashes(&ea, &em, &interner, "rat/float + vs *")?;
        if is_rat {
            let (half, third) = (
                Rat::new(Int::from(1), Int::from(2))?,
                Rat::new(Int::from(1), Int::from(3))?,
            );
            let sum = Rat::new(Int::from(5), Int::from(6))?;
            let prod = Rat::new(Int::from(1), Int::from(6))?;
            let rm = fam_of(vec![(
                int_v(0),
                fam_of(vec![
                    (int_v(1), Value::Rat(half)),
                    (int_v(2), Value::Rat(third)),
                ]),
            )]);
            check_parity(
                &ea,
                rm.clone(),
                fam_of(vec![(int_v(0), Value::Rat(sum))]),
                &mut interner,
            )?;
            check_parity(
                &em,
                rm,
                fam_of(vec![(int_v(0), Value::Rat(prod))]),
                &mut interner,
            )?;
            check_zir_only(
                &ea,
                ZVal::Map(vec![(ZVal::Int(Int::from(0)), ZVal::Map(vec![]))]),
                ZVal::Map(vec![(ZVal::Int(Int::from(0)), ZVal::Rat(Rat::zero()))]),
                &interner,
            )?;
            check_zir_only(
                &em,
                ZVal::Map(vec![(ZVal::Int(Int::from(0)), ZVal::Map(vec![]))]),
                ZVal::Map(vec![(ZVal::Int(Int::from(0)), ZVal::Rat(Rat::one()))]),
                &interner,
            )?;
        } else {
            let fm = fam_of(vec![(
                int_v(0),
                fam_of(vec![
                    (int_v(1), Value::F64(CanonF64::new(0.5))),
                    (int_v(2), Value::F64(CanonF64::new(1.5))),
                ]),
            )]);
            check_parity(
                &ea,
                fm.clone(),
                fam_of(vec![(int_v(0), Value::F64(CanonF64::new(2.0)))]),
                &mut interner,
            )?;
            check_parity(
                &em,
                fm,
                fam_of(vec![(int_v(0), Value::F64(CanonF64::new(0.75)))]),
                &mut interner,
            )?;
            check_zir_only(
                &ea,
                ZVal::Map(vec![(ZVal::Int(Int::from(0)), ZVal::Map(vec![]))]),
                ZVal::Map(vec![(
                    ZVal::Int(Int::from(0)),
                    ZVal::F64(CanonF64::new(-0.0)),
                )]),
                &interner,
            )?;
            check_zir_only(
                &em,
                ZVal::Map(vec![(ZVal::Int(Int::from(0)), ZVal::Map(vec![]))]),
                ZVal::Map(vec![(
                    ZVal::Int(Int::from(0)),
                    ZVal::F64(CanonF64::new(1.0)),
                )]),
                &interner,
            )?;
        }
    }

    // 3-level cube dropping 2 levels (depth 3 then depth 2) and dropping 1 level (depth 3).
    let cube_ty = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty), (never, int_ty)],
        int_ty,
        true,
    );
    let cube_in = fam_of(vec![(
        int_v(0),
        fam_of(vec![
            (
                int_v(1),
                fam_of(vec![(int_v(10), int_v(2)), (int_v(11), int_v(3))]),
            ),
            (int_v(2), fam_of(vec![(int_v(10), int_v(5))])),
        ]),
    )]);
    let e_c2_add = elab_clause(
        "m as a -> b -> c -> v into a -> v >< (+)",
        cube_ty,
        &mut env,
        &mut interner,
    )?;
    let e_c2_mul = elab_clause(
        "m as a -> b -> c -> v into a -> v >< (*)",
        cube_ty,
        &mut env,
        &mut interner,
    )?;
    assert_distinct_hashes(&e_c2_add, &e_c2_mul, &interner, "cube drop-2")?;
    check_parity(
        &e_c2_add,
        cube_in.clone(),
        fam_of(vec![(int_v(0), int_v(10))]),
        &mut interner,
    )?;
    check_parity(
        &e_c2_mul,
        cube_in.clone(),
        fam_of(vec![(int_v(0), int_v(30))]),
        &mut interner,
    )?;

    let e_c1_mul = elab_clause(
        "m as a -> b -> c -> v into a -> b -> v >< (*)",
        cube_ty,
        &mut env,
        &mut interner,
    )?;
    check_parity(
        &e_c1_mul,
        cube_in,
        fam_of(vec![(
            int_v(0),
            fam_of(vec![(int_v(1), int_v(6)), (int_v(2), int_v(5))]),
        )]),
        &mut interner,
    )?;

    // Same-level reduction (`out_count == in_count == 1`).
    let vec_ty = infer_nested_morphism(&mut env.arena, &[(never, int_ty)], int_ty, true);
    let s_add = check_as_into_source(
        FileId(0),
        "m as k -> v into k -> v >< (+)",
        vec_ty,
        &mut env,
        &mut interner,
    )?;
    let es_add = lower_as_into_to_zir_and_kernel(&s_add, &env.arena, &mut interner)?;
    let es_mul = elab_clause(
        "m as k -> v into k -> v >< (*)",
        vec_ty,
        &mut env,
        &mut interner,
    )?;
    assert_distinct_hashes(&es_add, &es_mul, &interner, "same-level + vs *")?;
    let v_in = fam_of(vec![(int_v(0), int_v(3)), (int_v(1), int_v(4))]);
    check_parity(&es_add, v_in.clone(), int_v(7), &mut interner)?;
    check_parity(&es_mul, v_in, int_v(12), &mut interner)?;

    // Flat-tuple input `m as (r, c) -> v into r -> v >< (*)`.
    let pair_ty = env.arena.tuple([int_ty, int_ty]);
    let tup_mat = infer_nested_morphism(&mut env.arena, &[(never, pair_ty)], int_ty, true);
    let e_tup = elab_clause(
        "m as (r, c) -> v into r -> v >< (*)",
        tup_mat,
        &mut env,
        &mut interner,
    )?;
    check_parity(
        &e_tup,
        fam_of(vec![
            (Value::Tuple(vec![int_v(0), int_v(1)]), int_v(3)),
            (Value::Tuple(vec![int_v(0), int_v(2)]), int_v(5)),
        ]),
        fam_of(vec![(int_v(0), int_v(15))]),
        &mut interner,
    )?;

    // Unsupported reducer operator returns explicit ElabError.
    let mut bad_ck = s_add;
    bad_ck.clause.reduced_op = Some("xor".to_string());
    let err = lower_as_into_to_zir_and_kernel(&bad_ck, &env.arena, &mut interner);
    assert!(matches!(err, Err(ElabError::UnsupportedExpr { .. })));
    Ok(())
}
