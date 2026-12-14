//! Exhaustive unit tests for [`super`] (`ssa_loop_vec_par` and `ssa_loop_vec_par_ir`).

#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::error::Error;

use cranelift_codegen::ir::types;
use zed_rt::{HeartbeatConfig, HeartbeatScheduler};

use crate::{OptLevel, invoke_simd_jit_6};

use super::{
    LoopDivByZero, LoopIntElem, LoopVecParOp, compile_loop_vec_par_jit, dump_loop_vec_par_clif,
    exec_array_add_scalar_i64, exec_data_parallel_mul_add_i64, exec_dependent_nested_mod_loop_i64,
    exec_dot_product_i64, exec_wrap_mod_sum,
};

type TestRes = Result<(), Box<dyn Error>>;

fn ref_wrap_mod_sum(base: i64, n: i64, u: i64) -> i64 {
    (0..n).map(|j| (base + j).rem_euclid(u)).sum()
}

#[test]
fn types_display_error_and_clif_dumps_for_all_ops_and_opt_levels() -> TestRes {
    assert_eq!(LoopIntElem::I64.scalar_ty(), types::I64);
    assert_eq!(LoopIntElem::I32.scalar_ty(), types::I32);
    assert_eq!(LoopIntElem::I64.vec_ty(), types::I64X2);
    assert_eq!(LoopIntElem::I32.vec_ty(), types::I32X4);
    assert_eq!((LoopIntElem::I64.lanes(), LoopIntElem::I32.lanes()), (2, 4));

    assert_eq!(LoopDivByZero.to_string(), "#divByZero");
    let err_ref: &dyn Error = &LoopDivByZero;
    assert!(err_ref.source().is_none());
    let err_copy = LoopDivByZero;
    assert_eq!(LoopDivByZero, err_copy);
    assert!(!format!("{LoopDivByZero:?}").is_empty());

    let mut set = HashSet::new();
    for elem in [LoopIntElem::I64, LoopIntElem::I32] {
        let vt = if elem == LoopIntElem::I64 {
            "i64x2"
        } else {
            "i32x4"
        };
        for op in [
            LoopVecParOp::WrapModSum { elem },
            LoopVecParOp::ArrayMulAddMap { elem },
            LoopVecParOp::ArrayAddScalar { elem },
            LoopVecParOp::DotProductReduce { elem },
        ] {
            assert_eq!(op.elem(), elem);
            assert!(set.insert(op));
            for opt in [OptLevel::None, OptLevel::Speed, OptLevel::SpeedAndSize] {
                let clif = dump_loop_vec_par_clif(op, opt)?;
                assert!(clif.contains(vt) && clif.contains("iadd"));
                for div_tok in ["sdiv", "udiv", "srem", "urem"] {
                    assert!(!clif.contains(div_tok));
                }
            }
        }
    }
    assert_eq!(set.len(), 8);
    Ok(())
}

#[test]
fn wrap_mod_sum_fallbacks_traps_small_moduli_and_scalar_tails() -> TestRes {
    let k64 = compile_loop_vec_par_jit(
        LoopVecParOp::WrapModSum {
            elem: LoopIntElem::I64,
        },
        OptLevel::Speed,
    )?;
    let k32 = compile_loop_vec_par_jit(
        LoopVecParOp::WrapModSum {
            elem: LoopIntElem::I32,
        },
        OptLevel::Speed,
    )?;
    let k_dot = compile_loop_vec_par_jit(
        LoopVecParOp::DotProductReduce {
            elem: LoopIntElem::I64,
        },
        OptLevel::Speed,
    )?;
    assert_eq!(
        k64.op(),
        LoopVecParOp::WrapModSum {
            elem: LoopIntElem::I64
        }
    );

    assert_eq!(exec_wrap_mod_sum(&k_dot, 5, 16, 0), Ok(0));
    for k in [&k64, &k32] {
        assert_eq!(exec_wrap_mod_sum(k, 0, 0, 0), Ok(0));
        assert_eq!(exec_wrap_mod_sum(k, 7, -4, -2), Ok(0));
        assert_eq!(exec_wrap_mod_sum(k, 0, 1, 0), Err(LoopDivByZero));
        assert_eq!(exec_wrap_mod_sum(k, 3, 9, -5), Err(LoopDivByZero));
    }

    for u in [1i64, 2, 3, 4, 5, 11, 64] {
        for base in [-13i64, 0, 1, 9] {
            for n in [0i64, 1, 2, 3, 4, 5, 7, 18, 35] {
                let exp = ref_wrap_mod_sum(base, n, u);
                assert_eq!(exec_wrap_mod_sum(&k64, base, n, u)?, exp);
                assert_eq!(exec_wrap_mod_sum(&k32, base, n, u)?, exp);
            }
        }
    }
    Ok(())
}

#[test]
fn i32_simd_array_kernels_execute_vector_and_tail_paths() -> TestRes {
    let elem = LoopIntElem::I32;
    let k_fma = compile_loop_vec_par_jit(LoopVecParOp::ArrayMulAddMap { elem }, OptLevel::Speed)?;
    let k_add = compile_loop_vec_par_jit(LoopVecParOp::ArrayAddScalar { elem }, OptLevel::Speed)?;
    let k_dot = compile_loop_vec_par_jit(LoopVecParOp::DotProductReduce { elem }, OptLevel::Speed)?;

    for len in [0usize, 1, 3, 4, 7, 19] {
        let b: Vec<i32> = (0..len).map(|i| (i as i32 * 3) - 11).collect();
        let c: Vec<i32> = (0..len).map(|i| (i as i32 % 7) + 2).collect();
        let d: Vec<i32> = (0..len).map(|i| 5 - (i as i32)).collect();
        let mut out = vec![0i32; len];
        let ret_fma = invoke_simd_jit_6(
            &k_fma.token(),
            b.as_ptr().cast::<u8>(),
            c.as_ptr().cast::<u8>(),
            d.as_ptr().cast_mut().cast::<u8>(),
            out.as_mut_ptr().cast::<u8>(),
            len as i64,
            0,
        );
        assert_eq!(ret_fma, len as i64);
        for i in 0..len {
            assert_eq!(out[i], b[i] * c[i] + d[i]);
        }

        let _ = invoke_simd_jit_6(
            &k_add.token(),
            std::ptr::null(),
            std::ptr::null(),
            out.as_mut_ptr().cast::<u8>(),
            std::ptr::null_mut(),
            len as i64,
            17,
        );
        for i in 0..len {
            assert_eq!(out[i], b[i] * c[i] + d[i] + 17);
        }

        let got_dot = invoke_simd_jit_6(
            &k_dot.token(),
            b.as_ptr().cast::<u8>(),
            c.as_ptr().cast::<u8>(),
            std::ptr::null_mut(),
            std::ptr::null_mut(),
            len as i64,
            0,
        );
        let sum_i32: i32 = b.iter().zip(&c).map(|(&x, &y)| x * y).sum();
        assert_eq!(got_dot, i64::from(sum_i32));
    }
    Ok(())
}

#[test]
fn dependent_nested_mod_loop_guards_fallbacks_and_parallel_chunks() -> TestRes {
    let k_mod = compile_loop_vec_par_jit(
        LoopVecParOp::WrapModSum {
            elem: LoopIntElem::I64,
        },
        OptLevel::Speed,
    )?;
    let k_wrong = compile_loop_vec_par_jit(
        LoopVecParOp::ArrayAddScalar {
            elem: LoopIntElem::I64,
        },
        OptLevel::Speed,
    )?;
    let sched1 = HeartbeatScheduler::new(HeartbeatConfig::with_workers(1))?;
    let sched4 = HeartbeatScheduler::new(HeartbeatConfig::with_workers(4))?;

    let mut empty: [i64; 0] = [];
    assert_eq!(
        exec_dependent_nested_mod_loop_i64(&k_mod, &sched4, &mut empty, 8, 0, 3, false),
        Ok(())
    );
    let mut untouched = [42i64, 99];
    assert_eq!(
        exec_dependent_nested_mod_loop_i64(&k_wrong, &sched4, &mut untouched, 8, 0, 3, false),
        Ok(())
    );
    assert_eq!(untouched, [42, 99]);

    let mut zero_m = [10i64, 20, 30];
    exec_dependent_nested_mod_loop_i64(&k_mod, &sched4, &mut zero_m, 0, 0, 5, false)?;
    assert_eq!(zero_m, [15, 25, 35]);

    assert_eq!(
        exec_dependent_nested_mod_loop_i64(&k_mod, &sched4, &mut zero_m, 4, 0, 5, false),
        Err(LoopDivByZero)
    );
    assert_eq!(
        exec_dependent_nested_mod_loop_i64(&k_mod, &sched4, &mut zero_m, 4, -3, 5, false),
        Err(LoopDivByZero)
    );

    let mut small = vec![1i64; 17];
    exec_dependent_nested_mod_loop_i64(&k_mod, &sched4, &mut small, 9, 5, 2, false)?;
    for (i, &v) in small.iter().enumerate() {
        assert_eq!(v, 1 + ref_wrap_mod_sum(i as i64, 9, 5) + 2);
    }

    let (mut a_s1, mut a_nt, mut a_par) = (vec![3i64; 520], vec![3i64; 520], vec![3i64; 520]);
    exec_dependent_nested_mod_loop_i64(&k_mod, &sched1, &mut a_s1, 140, 23, 7, false)?;
    exec_dependent_nested_mod_loop_i64(&k_mod, &sched4, &mut a_nt, 140, 23, 7, true)?;
    exec_dependent_nested_mod_loop_i64(&k_mod, &sched4, &mut a_par, 140, 23, 7, false)?;
    sched1.shutdown();
    sched4.shutdown();
    assert_eq!(a_s1[519], 3 + ref_wrap_mod_sum(519, 140, 23) + 7);
    assert_eq!((&a_nt, &a_par), (&a_s1, &a_s1));
    Ok(())
}

#[test]
fn data_parallel_maps_and_dot_product_fallbacks_and_parallel_chunks() -> TestRes {
    let k_fma = compile_loop_vec_par_jit(
        LoopVecParOp::ArrayMulAddMap {
            elem: LoopIntElem::I64,
        },
        OptLevel::Speed,
    )?;
    let k_add = compile_loop_vec_par_jit(
        LoopVecParOp::ArrayAddScalar {
            elem: LoopIntElem::I64,
        },
        OptLevel::Speed,
    )?;
    let k_dot = compile_loop_vec_par_jit(
        LoopVecParOp::DotProductReduce {
            elem: LoopIntElem::I64,
        },
        OptLevel::Speed,
    )?;
    let k_fma32 = compile_loop_vec_par_jit(
        LoopVecParOp::ArrayMulAddMap {
            elem: LoopIntElem::I32,
        },
        OptLevel::Speed,
    )?;
    let sched1 = HeartbeatScheduler::new(HeartbeatConfig::with_workers(1))?;
    let sched4 = HeartbeatScheduler::new(HeartbeatConfig::with_workers(4))?;

    let mut guard_out = [77i64; 4];
    exec_data_parallel_mul_add_i64(
        &k_fma32,
        &sched4,
        (&[1, 2], &[3, 4], &[5, 6]),
        &mut guard_out,
        false,
    );
    assert_eq!(guard_out, [77; 4]);
    exec_data_parallel_mul_add_i64(&k_fma, &sched4, (&[], &[1], &[2]), &mut guard_out, false);
    assert_eq!(guard_out, [77; 4]);
    exec_data_parallel_mul_add_i64(
        &k_fma,
        &sched4,
        (&[2, 3, 4], &[5, 6, 7], &[1, 1, 1]),
        &mut guard_out,
        false,
    );
    assert_eq!(guard_out, [11, 19, 29, 77]);

    let mut empty_a: [i64; 0] = [];
    exec_array_add_scalar_i64(&k_add, &sched4, &mut empty_a, 9, false);
    exec_array_add_scalar_i64(&k_fma, &sched4, &mut guard_out, 9, false);
    assert_eq!(guard_out, [11, 19, 29, 77]);
    exec_array_add_scalar_i64(&k_add, &sched4, &mut guard_out[..3], 10, false);
    assert_eq!(guard_out, [21, 29, 39, 77]);

    assert_eq!(exec_dot_product_i64(&k_fma, &[1, 2, 3], &[4, 5, 6]), 0);
    assert_eq!(exec_dot_product_i64(&k_dot, &[], &[4, 5]), 0);
    assert_eq!(exec_dot_product_i64(&k_dot, &[3], &[7, 9]), 21);
    assert_eq!(exec_dot_product_i64(&k_dot, &[2, 3, 4], &[5, 6, 7]), 56);

    verify_large_parallel_maps(&k_fma, &k_add, &sched1, &sched4);
    sched1.shutdown();
    sched4.shutdown();
    Ok(())
}

fn verify_large_parallel_maps(
    k_fma: &super::CompiledLoopVecParKernel,
    k_add: &super::CompiledLoopVecParKernel,
    sched1: &HeartbeatScheduler,
    sched4: &HeartbeatScheduler,
) {
    let n = 66_005usize;
    let b: Vec<i64> = (0..n).map(|i| (i as i64 % 61) - 29).collect();
    let c: Vec<i64> = (0..n).map(|i| (i as i64 % 47) + 2).collect();
    let d: Vec<i64> = (0..n).map(|i| 13 - (i as i64 % 31)).collect();
    let (mut o1, mut ont, mut opar) = (vec![0i64; n], vec![0i64; n], vec![0i64; n]);

    exec_data_parallel_mul_add_i64(k_fma, sched1, (&b, &c, &d), &mut o1, false);
    exec_data_parallel_mul_add_i64(k_fma, sched4, (&b, &c, &d), &mut ont, true);
    exec_data_parallel_mul_add_i64(k_fma, sched4, (&b, &c, &d), &mut opar, false);
    exec_array_add_scalar_i64(k_add, sched1, &mut o1, -17, false);
    exec_array_add_scalar_i64(k_add, sched4, &mut ont, -17, true);
    exec_array_add_scalar_i64(k_add, sched4, &mut opar, -17, false);

    assert_eq!(o1[66_004], b[66_004] * c[66_004] + d[66_004] - 17);
    assert_eq!((&ont, &opar), (&o1, &o1));
}
