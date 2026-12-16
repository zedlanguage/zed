//! Wave O32 coverage tests for `rt_arith` BigInt bitwise/shift and f32 fallback paths.

use zed_num::Int;
use zed_rt::{RtContext, Word};

use crate::abi_map::{AtomTable, F32_OP_FLAG};
use crate::rt_arith::{int_to_word_with_atom, zed_jit_prim_binary, zed_jit_prim_unary};

const OP_ADD: u32 = 1;
const OP_NEG: u32 = 6;
const OP_ABS: u32 = 7;
const OP_BIT_AND: u32 = 19;
const OP_BIT_OR: u32 = 20;
const OP_BIT_XOR: u32 = 21;
const OP_SHL: u32 = 23;

#[test]
#[expect(
    unsafe_code,
    reason = "testing C-ABI BigInt bitwise/shift/f32 fallbacks"
)]
fn wave_o32_rt_arith_bigint_and_f32_fallbacks() {
    let mut ctx = RtContext::new(64);
    let at = AtomTable::default();
    let big = int_to_word_with_atom(
        &mut ctx,
        &Int::from(i128::from(i64::MAX) + 7),
        at.alloc_failed,
    );
    let mask = Word::int(0xFF);
    let zero = Word::int(0);
    let flt = Word::f64(2.5);
    // SAFETY: `ctx`, `at`, `big`, `mask`, `zero`, and `flt` are valid live values in `ctx.heap`.
    unsafe {
        for op in [OP_BIT_AND, OP_BIT_OR, OP_BIT_XOR] {
            let res = zed_jit_prim_binary(
                &mut ctx,
                op,
                &at,
                big.tag(),
                big.payload(),
                mask.tag(),
                mask.payload(),
            );
            ctx.heap.dec_rc(res).ok();
        }
        let sh0 = zed_jit_prim_binary(
            &mut ctx,
            OP_SHL,
            &at,
            zero.tag(),
            zero.payload(),
            big.tag(),
            big.payload(),
        );
        assert_eq!(sh0, zero);
        let sho = zed_jit_prim_binary(
            &mut ctx,
            OP_SHL,
            &at,
            mask.tag(),
            mask.payload(),
            big.tag(),
            big.payload(),
        );
        assert_eq!(sho, Word::atom(at.int_overflow));
        let u = zed_jit_prim_unary(
            &mut ctx,
            OP_NEG | F32_OP_FLAG,
            &at,
            flt.tag(),
            flt.payload(),
        );
        let a = zed_jit_prim_unary(&mut ctx, OP_ABS | F32_OP_FLAG, &at, u.tag(), u.payload());
        assert_eq!(a, flt);
        let b32 = zed_jit_prim_binary(
            &mut ctx,
            OP_ADD | F32_OP_FLAG,
            &at,
            flt.tag(),
            flt.payload(),
            flt.tag(),
            flt.payload(),
        );
        assert_eq!(b32, Word::f64(5.0));
        ctx.heap.dec_rc(big).ok();
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}
