//! Constant-divisor Euclidean `FastDiv` (`div`/`mod`) and verified scalar `i64`
//! `bv_peephole` SSA lowering (`Wave O1-A`).
//!
//! For any positive constant divisor `d > 0` and any signed `i64` dividend `a`:
//! - `d == 1`: `a div 1 == a`, `a mod 1 == 0`.
//! - `d == 2^k` (`1 <= k <= 62`): `a div 2^k == a >>_s k`, `a mod 2^k == a & (2^k - 1)`.
//! - General odd/composite `d >= 3`:
//!   - `mask = a >>_s 63` (`0` for `a >= 0`, `-1` for `a < 0`)
//!   - `u = a ^ mask` (`u ∈ [0, 2^63 - 1]`, never overflows even for `a = i64::MIN`)
//!   - `s = floor(log2(d))` (`1 <= s <= 62`), `m = ceil(2^(64 + s) / d)` (`m <= 2^64 - 1`)
//!   - `q = (umulhi(u, m) >>>_u s) ^ mask` == `a.div_euclid(d)` for ALL `a ∈ [i64::MIN, i64::MAX]`
//!   - `r = a - q * d` == `a.rem_euclid(d)` for ALL `a ∈ [i64::MIN, i64::MAX]`

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module;
use zed_zir::{ConstVal, NodeKind, PrimOp, ValueId, ValueOrigin};

use crate::abi_map::SsaVal;
use crate::proof_fold::{domain_i128_bounds, domain_singleton_i64};
use crate::proof_opts::ConstScalar;
use crate::ssa_lower::FuncLowerCtx;

/// Resolves a compile-time `i64` constant for `vid` in `O(1)` from `NodeKind::Const`,
/// `NodeOptInfo::const_fold`, or a singleton `EdgeFact` domain.
pub(crate) fn resolve_const_i64<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    vid: ValueId,
) -> Option<i64> {
    if let Some(vinfo) = fl.mctx.zir.values.get(vid)
        && let ValueOrigin::NodeOutput { node, .. } = vinfo.origin
    {
        if let Some(ConstScalar::Int(k)) = fl.mctx.opt.node(node).const_fold {
            return Some(k);
        }
        if let Some(nd) = fl.mctx.zir.nodes.get(node)
            && let NodeKind::Const(cid) = nd.kind
            && let Some(ConstVal::Int(n)) = fl.mctx.zir.const_val(cid)
            && let Some(k) = n.to_i64()
        {
            return Some(k);
        }
    }
    fl.mctx
        .zir
        .edge_fact(vid)
        .and_then(|f| f.domain.as_ref().and_then(domain_singleton_i64))
}

/// Returns `true` when `vid` is statically proved non-negative (`>= 0`) via
/// constant value or `EdgeFact` domain lower bound.
pub(crate) fn resolve_nonneg_i64<M: Module>(fl: &FuncLowerCtx<'_, '_, M>, vid: ValueId) -> bool {
    if let Some(k) = resolve_const_i64(fl, vid) {
        return k >= 0;
    }
    fl.mctx
        .zir
        .edge_fact(vid)
        .and_then(|f| f.domain.as_ref().and_then(domain_i128_bounds))
        .is_some_and(|(lo, _)| lo >= 0)
}

/// Computes exact `(magic, shift)` for branchless Euclidean division by any
/// non-power-of-two positive divisor `d >= 3`.
///
/// Since `u = a ^ (a >>_s 63) <= 2^63 - 1` and `m * d - 2^(64 + s) <= d - 1 < 2^(s + 1)`,
/// `(m * d - 2^(64 + s)) * u < 2^(64 + s)` holds unconditionally for every `a: i64`
/// and every non-power-of-two `d ∈ [3, i64::MAX]`, so `m` always fits in `u64` with
/// zero overflow correction.
#[must_use]
pub(crate) const fn compute_euclid_magic(d: i64) -> Option<(u64, u8)> {
    if d < 3 {
        return None;
    }
    let du = d.cast_unsigned();
    if du.is_power_of_two() {
        return None;
    }
    let shift = (63 - du.leading_zeros()) as u8;
    let num = (1u128 << (64 + shift as u32)) + (du as u128) - 1;
    let magic = (num / (du as u128)) as u64;
    Some((magic, shift))
}

/// Emits strength-reduced wrapping `i64` multiplication `x * c` (called ONLY when
/// `opt.elide_overflow` holds or inside `a - q * d` where `q * d` never overflows).
pub(crate) fn emit_i64_mul_const<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    x: Value,
    c: i64,
) -> Value {
    let emit_pos = |fl: &mut FuncLowerCtx<'_, '_, M>, cu: u64, neg: bool| -> Option<Value> {
        if cu.is_power_of_two() {
            let sh = fl
                .builder
                .ins()
                .ishl_imm_u(x, i64::from(cu.trailing_zeros()));
            return Some(if neg { fl.builder.ins().ineg(sh) } else { sh });
        }
        if (cu - 1).is_power_of_two() {
            let sh = fl
                .builder
                .ins()
                .ishl_imm_u(x, i64::from((cu - 1).trailing_zeros()));
            let sum = fl.builder.ins().iadd(sh, x);
            return Some(if neg { fl.builder.ins().ineg(sum) } else { sum });
        }
        if (cu + 1).is_power_of_two() {
            let sh = fl
                .builder
                .ins()
                .ishl_imm_u(x, i64::from((cu + 1).trailing_zeros()));
            return Some(if neg {
                fl.builder.ins().isub(x, sh)
            } else {
                fl.builder.ins().isub(sh, x)
            });
        }
        None
    };
    match c {
        0 => fl.builder.ins().iconst(types::I64, 0),
        1 => x,
        -1 => fl.builder.ins().ineg(x),
        _ if c > 1 => emit_pos(fl, c.cast_unsigned(), false)
            .unwrap_or_else(|| fl.builder.ins().imul_imm_s(x, c)),
        _ if c != i64::MIN => emit_pos(fl, c.unsigned_abs(), true)
            .unwrap_or_else(|| fl.builder.ins().imul_imm_s(x, c)),
        _ => fl.builder.ins().imul_imm_s(x, c),
    }
}

/// Emits division-free Euclidean `a div d` for compile-time constant `d`
/// (`d > 0`, `d <= -2` including `i64::MIN`, or `d == -1` when `i64::MIN / -1`
/// is already guarded or elided).
///
/// Z3-proved Pass 5 identities across all `a ∈ [i64::MIN, i64::MAX]`:
/// - `d == i64::MIN` (`-2^63`): `a.div_euclid(i64::MIN) == (a >>>_u 63)` (1 instruction).
/// - `d <= -2` (`d != i64::MIN`): `a.div_euclid(d) == -a.div_euclid(-d)` (zero overflow).
pub(crate) fn emit_const_euclid_div<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    a: Value,
    d: i64,
    a_nonneg: bool,
) -> Option<Value> {
    if d == 1 {
        return Some(a);
    }
    if d == -1 {
        return Some(fl.builder.ins().ineg(a));
    }
    if d == i64::MIN {
        return Some(fl.builder.ins().ushr_imm_u(a, 63));
    }
    if d <= -2 {
        let q_pos = emit_const_euclid_div(fl, a, d.wrapping_neg(), a_nonneg)?;
        return Some(fl.builder.ins().ineg(q_pos));
    }
    if d < 2 {
        return None;
    }
    let du = d.cast_unsigned();
    if du.is_power_of_two() {
        let k = i64::from(du.trailing_zeros());
        return Some(fl.builder.ins().sshr_imm_s(a, k));
    }
    let (magic, shift) = compute_euclid_magic(d)?;
    let m_val = fl.builder.ins().iconst(types::I64, magic.cast_signed());
    if a_nonneg {
        let hi = fl.builder.ins().umulhi(a, m_val);
        Some(fl.builder.ins().ushr_imm_u(hi, i64::from(shift)))
    } else {
        let mask = fl.builder.ins().sshr_imm_s(a, 63);
        let u = fl.builder.ins().bxor(a, mask);
        let hi = fl.builder.ins().umulhi(u, m_val);
        let uq = fl.builder.ins().ushr_imm_u(hi, i64::from(shift));
        Some(fl.builder.ins().bxor(uq, mask))
    }
}

/// Emits division-free positive Euclidean `a mod d` for compile-time constant `d > 0`.
pub(crate) fn emit_const_euclid_mod_pos<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    a: Value,
    d: i64,
    a_nonneg: bool,
) -> Option<Value> {
    if d == 1 {
        return Some(fl.builder.ins().iconst(types::I64, 0));
    }
    if d < 2 {
        return None;
    }
    let du = d.cast_unsigned();
    if du.is_power_of_two() {
        return Some(fl.builder.ins().band_imm_s(a, d - 1));
    }
    let q = emit_const_euclid_div(fl, a, d, a_nonneg)?;
    let qd = emit_i64_mul_const(fl, q, d);
    Some(fl.builder.ins().isub(a, qd))
}

/// Lowers overflow-proved unboxed `i64` `Add`/`Sub`/`Mul` with constant-operand peepholes.
pub(crate) fn emit_fast_i64_arith<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    a: Value,
    b: Value,
) -> Option<Value> {
    let ca = inputs.first().and_then(|&v| resolve_const_i64(fl, v));
    let cb = inputs.get(1).and_then(|&v| resolve_const_i64(fl, v));
    match op {
        PrimOp::Add => Some(if cb == Some(0) {
            a
        } else if ca == Some(0) {
            b
        } else {
            fl.builder.ins().iadd(a, b)
        }),
        PrimOp::Sub => Some(if cb == Some(0) {
            a
        } else {
            fl.builder.ins().isub(a, b)
        }),
        PrimOp::Mul => Some(if let Some(c) = cb {
            emit_i64_mul_const(fl, a, c)
        } else if let Some(c) = ca {
            emit_i64_mul_const(fl, b, c)
        } else {
            fl.builder.ins().imul(a, b)
        }),
        _ => None,
    }
}

/// Fast path when `lhs` is unboxed `I64` and `rhs` is a compile-time `i64`
/// constant (even if `rhs` itself was lowered as a boxed `Word`).
pub(crate) fn try_emit_i64_const_rhs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    a: Value,
    elide_overflow: bool,
) -> Option<SsaVal> {
    let rhs_vid = *inputs.get(1)?;
    let c = resolve_const_i64(fl, rhs_vid)?;
    let a_nonneg = inputs.first().is_some_and(|&v| resolve_nonneg_i64(fl, v));
    match op {
        PrimOp::Div if c > 0 || c <= -2 => {
            emit_const_euclid_div(fl, a, c, a_nonneg).map(SsaVal::I64)
        }
        PrimOp::Mod if c > 0 => emit_const_euclid_mod_pos(fl, a, c, a_nonneg).map(SsaVal::I64),
        PrimOp::Add | PrimOp::Sub | PrimOp::Mul if elide_overflow => {
            let b = fl.builder.ins().iconst(types::I64, c);
            emit_fast_i64_arith(fl, op, inputs, a, b).map(SsaVal::I64)
        }
        _ => None,
    }
}

/// Fast path when `rhs` is unboxed `I64` and `lhs` is a compile-time `i64`
/// constant (even if `lhs` itself was lowered as a boxed `Word`).
pub(crate) fn try_emit_i64_const_lhs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    op: PrimOp,
    inputs: &[ValueId],
    b: Value,
    elide_overflow: bool,
) -> Option<SsaVal> {
    if !elide_overflow || !matches!(op, PrimOp::Add | PrimOp::Sub | PrimOp::Mul) {
        return None;
    }
    let lhs_vid = *inputs.first()?;
    let c = resolve_const_i64(fl, lhs_vid)?;
    let a = fl.builder.ins().iconst(types::I64, c);
    emit_fast_i64_arith(fl, op, inputs, a, b).map(SsaVal::I64)
}

#[cfg(test)]
mod tests {
    use super::compute_euclid_magic;

    fn eval_magic_div(a: i64, m: u64, s: u8) -> i64 {
        let mask = a >> 63;
        let u = (a ^ mask).cast_unsigned();
        let hi = ((u128::from(u) * u128::from(m)) >> 64) as u64;
        let uq = hi >> s;
        (uq ^ mask.cast_unsigned()).cast_signed()
    }

    #[test]
    fn fast_div_magic_exact_across_all_boundaries_and_bench_divisors() {
        let divisors: &[i64] = &[
            3,
            5,
            6,
            7,
            9,
            10,
            11,
            12,
            26,
            100,
            255,
            257,
            1000,
            3808,
            65535,
            100_000,
            1_000_000_000,
            (1i64 << 31) - 1,
            (1i64 << 62) - 1,
            (1i64 << 62) + 1,
            i64::MAX - 1,
            i64::MAX,
        ];
        for &d in divisors {
            let magic = compute_euclid_magic(d);
            assert!(magic.is_some(), "expected magic for divisor {d}");
            let (m, s) = magic.unwrap_or((0, 0));
            let candidates: &[i64] = &[
                i64::MIN,
                i64::MIN + 1,
                i64::MIN + 2,
                -d.saturating_mul(2).saturating_add(1),
                -d.saturating_mul(2),
                -d.saturating_add(1),
                -d,
                -d + 1,
                -2,
                -1,
                0,
                1,
                2,
                d - 1,
                d,
                d.saturating_add(1),
                i64::MAX - 2,
                i64::MAX - 1,
                i64::MAX,
            ];
            for &a in candidates {
                let q = eval_magic_div(a, m, s);
                assert_eq!(q, a.div_euclid(d), "div mismatch for a={a}, d={d}");
                let r = a.wrapping_sub(q.wrapping_mul(d));
                assert_eq!(r, a.rem_euclid(d), "mod mismatch for a={a}, d={d}");
            }
        }
        assert!(compute_euclid_magic(0).is_none());
        assert!(compute_euclid_magic(1).is_none());
        assert!(compute_euclid_magic(2).is_none());
        assert!(compute_euclid_magic(256).is_none());
        assert!(compute_euclid_magic(-3).is_none());
    }

    #[test]
    fn fast_div_negative_const_divisors_exact_across_all_boundaries() {
        let candidates: &[i64] = &[
            i64::MIN,
            i64::MIN + 1,
            i64::MIN + 2,
            -1024,
            -15,
            -8,
            -7,
            -2,
            -1,
            0,
            1,
            2,
            7,
            8,
            15,
            1024,
            i64::MAX - 1,
            i64::MAX,
        ];
        // d == i64::MIN -> ushr(a, 63)
        for &a in candidates {
            let q = (a.cast_unsigned() >> 63).cast_signed();
            assert_eq!(q, a.div_euclid(i64::MIN), "i64::MIN mismatch for a={a}");
        }
        // d == -(2^k) -> -(a >>_s k)
        for k in [1u32, 2, 3, 7, 16, 62] {
            let d = -(1i64 << k);
            for &a in candidates {
                let q = (a >> k).wrapping_neg();
                assert_eq!(q, a.div_euclid(d), "neg pow2 mismatch for a={a}, d={d}");
            }
        }
        // d <= -3 non-pow2 -> -eval_magic_div(a, m, s)
        for &d in &[-3i64, -5, -7, -10, -255, -((1i64 << 62) - 1), -i64::MAX] {
            let (m, s) = compute_euclid_magic(-d).expect("pos magic");
            for &a in candidates {
                let q = eval_magic_div(a, m, s).wrapping_neg();
                assert_eq!(q, a.div_euclid(d), "neg magic mismatch for a={a}, d={d}");
            }
        }
    }

    #[test]
    fn fast_div_and_arith_lowering_covers_nonneg_mul_and_sub_paths() {
        use crate::{AtomTable, JitConfig, JitModule, OptLevel};
        use zed_intern::Interner;
        use zed_num::Int;
        use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
        use zed_span::Span;
        use zed_zir::{
            ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
            ZirType, plan_module_rc,
        };

        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let mut mb = ModuleBuilder::new();
        let int_range = |lo: i64, hi: i64| {
            EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
                IntInterval::closed(Int::from(lo), Int::from(hi)),
            ))
        };
        let u_fact = int_range(0, 100_000);
        let s_fact = int_range(-1_000, 1_000);
        let wide_fact = int_range(-100_000_000, 100_000_000);
        let fname = interner.intern("cov_fast_div_arith");
        let (_, r, params) = mb
            .begin_function(
                fname,
                &[
                    ParamSpec {
                        name: Some(interner.intern("u")),
                        fact: u_fact,
                    },
                    ParamSpec {
                        name: Some(interner.intern("x")),
                        fact: s_fact.clone(),
                    },
                    ParamSpec {
                        name: Some(interner.intern("y")),
                        fact: s_fact,
                    },
                    ParamSpec {
                        name: Some(interner.intern("b")),
                        fact: int_range(0, 1),
                    },
                ],
                true,
                sp,
            )
            .expect("begin_function");
        let (u, x, y, b) = (params[0], params[1], params[2], params[3]);
        let c = |mb: &mut ModuleBuilder, v: i64| {
            mb.emit_const(r, ConstVal::Int(v.into()), int_range(v, v), sp)
                .expect("const")
                .1
        };
        let [c0, c1, cm1, c3, cm7, c11, cmin] =
            [0, 1, -1, 3, -7, 11, i64::MIN].map(|v| c(&mut mb, v));
        let c5 = mb
            .emit_const(r, ConstVal::Int(5.into()), EdgeFact::default(), sp)
            .expect("c5")
            .1;
        let mut p_op = |op: PrimOp, a, b| {
            mb.emit_prim(r, op, &[a, b], wide_fact.clone(), sp)
                .expect("prim")
                .1
        };
        let terms = [
            p_op(PrimOp::Div, u, c3),
            p_op(PrimOp::Div, u, cm7),
            p_op(PrimOp::Sub, x, y),
            p_op(PrimOp::Mul, x, y),
            p_op(PrimOp::Mul, x, c0),
            p_op(PrimOp::Mul, x, c1),
            p_op(PrimOp::Mul, x, cm1),
            p_op(PrimOp::Mul, x, c11),
            p_op(PrimOp::Mul, b, cmin),
            p_op(PrimOp::Add, x, c5),
            p_op(PrimOp::Sub, x, c5),
        ];
        let acc = terms
            .into_iter()
            .reduce(|a, v| p_op(PrimOp::Add, a, v))
            .expect("acc");
        mb.set_region_results(r, &[acc]).expect("results");
        let module = mb.finish();
        let rc_plan = plan_module_rc(&module).expect("rc");
        let jit = JitModule::compile(
            &module,
            &rc_plan,
            JitConfig {
                atoms: AtomTable::default(),
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
            },
        )
        .expect("jit compile");
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let (au, ax, ay, ab) = (
            OwnedWord::int(700),
            OwnedWord::int(17),
            OwnedWord::int(-9),
            OwnedWord::int(0),
        );
        let out = jit
            .call_by_name_owned(fname, &mut ctx, &[&au, &ax, &ay, &ab])
            .expect("jit call");
        // 700/3=233, 700.div_euclid(-7)=-100, (17-(-9))=26, 17*(-9)=-153,
        // 0 + 17 + (-17) + 187 + 22 + 12 = 221 => 233 - 100 + 26 - 153 + 221 = 227.
        assert_eq!(out.as_int(), Some(227));
        ctx.heap.release(out).expect("release");
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}
