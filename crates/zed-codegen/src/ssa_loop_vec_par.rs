//! Native Cranelift SIMD (`I64X2` / `I32X4`) and multi-core `HeartbeatScheduler`
//! loop-nest code generator (`Wave O23`, `100% #![forbid(unsafe_code)]`).
//!
//! Lowers strength-reduced unit-stride wraparound modulo reductions
//! (`sum_{j=0}^{N-1} ((base + j) mod u)` with **zero** `sdiv`/`srem`/`udiv`/`urem`),
//! data-parallel elementwise maps (`a[i] = b[i] * c[i] + d[i]`, `a[i] += val`),
//! SIMD dot-product reductions, and multi-core parallel chunk execution over
//! [`zed_rt::HeartbeatScheduler`] above `WAVEFRONT_MIN_WORK_QUANTUM (65_536)` with
//! S0 PE `--no-threads` stripping (`1-core == N-core` bit-identical determinism).

#![forbid(unsafe_code)]

use std::fmt;
use std::marker::PhantomData;

use cranelift_codegen::ir::{Type, types};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_rt::{HeartbeatScheduler, SplitResult, WAVEFRONT_MIN_WORK_QUANTUM};

use crate::simd::ir_vec::init_simd_sig;
use crate::ssa_loop_vec_par_ir::build_kernel_ir;
use crate::{CodegenError, JitEntry6, OptLevel, host_isa, host_isa_pic, invoke_simd_jit_6};

/// Exact integer SIMD lane width family (`I64X2` or `I32X4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LoopIntElem {
    /// 64-bit signed integer lanes (`I64X2`, `W = 2`).
    I64,
    /// 32-bit signed integer lanes (`I32X4`, `W = 4`).
    I32,
}

impl LoopIntElem {
    /// Scalar Cranelift integer type (`I64` or `I32`).
    #[inline]
    #[must_use]
    pub const fn scalar_ty(self) -> Type {
        match self {
            Self::I64 => types::I64,
            Self::I32 => types::I32,
        }
    }

    /// 128-bit SIMD vector Cranelift type (`I64X2` or `I32X4`).
    #[inline]
    #[must_use]
    pub const fn vec_ty(self) -> Type {
        match self {
            Self::I64 => types::I64X2,
            Self::I32 => types::I32X4,
        }
    }

    /// Number of lanes per 128-bit vector register (`2` or `4`).
    #[inline]
    #[must_use]
    pub const fn lanes(self) -> i64 {
        match self {
            Self::I64 => 2,
            Self::I32 => 4,
        }
    }
}

/// Vectorized loop kernel family compiled by [`compile_loop_vec_par_jit`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LoopVecParOp {
    /// Unit-stride wraparound modulo sum `sum_{j=0}^{n-1} ((base + j) mod u)` (zero `idiv`/`srem`).
    WrapModSum {
        /// Integer lane width (`I64X2` or `I32X4`).
        elem: LoopIntElem,
    },
    /// Data-parallel fused multiply-add map `a[i] = b[i] * c[i] + d[i]`.
    ArrayMulAddMap {
        /// Integer lane width (`I64X2` or `I32X4`).
        elem: LoopIntElem,
    },
    /// In-place data-parallel scalar broadcast addition `a[i] = a[i] + val`.
    ArrayAddScalar {
        /// Integer lane width (`I64X2` or `I32X4`).
        elem: LoopIntElem,
    },
    /// SIMD dot-product reduction `sum_{i=0}^{n-1} (b[i] * c[i])`.
    DotProductReduce {
        /// Integer lane width (`I64X2` or `I32X4`).
        elem: LoopIntElem,
    },
}

impl LoopVecParOp {
    pub(crate) const fn elem(self) -> LoopIntElem {
        match self {
            Self::WrapModSum { elem }
            | Self::ArrayMulAddMap { elem }
            | Self::ArrayAddScalar { elem }
            | Self::DotProductReduce { elem } => elem,
        }
    }
}

/// `#divByZero` failure raised when `u <= 0` on a non-empty modulo reduction (`n > 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LoopDivByZero;

impl fmt::Display for LoopDivByZero {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("#divByZero")
    }
}

impl std::error::Error for LoopDivByZero {}

#[derive(Clone, Copy)]
struct ValidatedJitAddr6<'a> {
    addr: usize,
    _life: PhantomData<&'a ()>,
}

impl JitEntry6 for ValidatedJitAddr6<'_> {
    fn entry_ptr(&self) -> *const u8 {
        self.addr as *const u8
    }
}

/// Finalized native Cranelift JIT SIMD loop kernel.
pub struct CompiledLoopVecParKernel {
    _jit: JITModule,
    op: LoopVecParOp,
    entry_addr: usize,
}

impl CompiledLoopVecParKernel {
    /// Returns the [`LoopVecParOp`] lowered into this JIT kernel.
    #[inline]
    #[must_use]
    pub const fn op(&self) -> LoopVecParOp {
        self.op
    }

    fn token(&self) -> ValidatedJitAddr6<'_> {
        ValidatedJitAddr6 {
            addr: self.entry_addr,
            _life: PhantomData,
        }
    }
}

/// Dumps the Cranelift IR (CLIF) text emitted for `op` at `opt` so tests can verify
/// `i64x2` / `i32x4` vector ops and zero `sdiv`/`srem`/`udiv`/`urem` instructions.
///
/// # Errors
/// Returns [`CodegenError`] if host target ISA construction or function definition fails.
pub fn dump_loop_vec_par_clif(op: LoopVecParOp, opt: OptLevel) -> Result<String, CodegenError> {
    let isa = host_isa_pic(opt)?;
    let builder = ObjectBuilder::new(isa, "zed_loop_vec_par", default_libcall_names())?;
    let mut obj = ObjectModule::new(builder);
    let target_cfg = obj.target_config();
    let mut sig = obj.make_signature();
    init_simd_sig(&mut sig, target_cfg.pointer_type());
    let fid = obj.declare_function("zed_loop_vec_par_kernel", Linkage::Export, &sig)?;
    let mut ctx = obj.make_context();
    ctx.func.signature = sig;
    build_kernel_ir(&mut ctx.func, target_cfg, op);
    let clif = ctx.func.display().to_string();
    obj.define_function(fid, &mut ctx)?;
    Ok(clif)
}

/// Compiles `op` into an executable native Cranelift SIMD [`CompiledLoopVecParKernel`].
///
/// # Errors
/// Returns [`CodegenError`] if host JIT compilation or finalization fails.
pub fn compile_loop_vec_par_jit(
    op: LoopVecParOp,
    opt: OptLevel,
) -> Result<CompiledLoopVecParKernel, CodegenError> {
    let isa = host_isa(opt)?;
    let mut jit = JITModule::new(JITBuilder::with_isa(isa, default_libcall_names()));
    let target_cfg = jit.target_config();
    let mut sig = jit.make_signature();
    init_simd_sig(&mut sig, target_cfg.pointer_type());
    let fid = jit.declare_function("zed_loop_vec_par_kernel", Linkage::Export, &sig)?;
    let mut ctx = jit.make_context();
    ctx.func.signature = sig;
    build_kernel_ir(&mut ctx.func, target_cfg, op);
    jit.define_function(fid, &mut ctx)?;
    jit.clear_context(&mut ctx);
    jit.finalize_definitions()?;
    let entry_addr = jit.get_finalized_function(fid) as usize;
    Ok(CompiledLoopVecParKernel {
        _jit: jit,
        op,
        entry_addr,
    })
}

fn eval_wrap_mod_token(
    tok: ValidatedJitAddr6<'_>,
    base: i64,
    n: i64,
    u: i64,
) -> Result<i64, LoopDivByZero> {
    let rem0 = if u > 0 { base.rem_euclid(u) } else { 0 };
    let mut state = [rem0, 0i64];
    let sum = invoke_simd_jit_6(
        &tok,
        std::ptr::null(),
        std::ptr::null(),
        state.as_mut_ptr().cast::<u8>(),
        std::ptr::null_mut(),
        n,
        u,
    );
    if state[1] != 0 {
        Err(LoopDivByZero)
    } else {
        Ok(sum)
    }
}

/// Evaluates `sum_{j=0}^{n-1} ((base + j) mod u)` via the compiled SIMD `WrapModSum` kernel.
///
/// # Errors
/// Returns [`LoopDivByZero`] iff `n > 0 && u <= 0` (0-trip `n <= 0` never traps).
pub fn exec_wrap_mod_sum(
    kernel: &CompiledLoopVecParKernel,
    base: i64,
    n: i64,
    u: i64,
) -> Result<i64, LoopDivByZero> {
    if !matches!(kernel.op, LoopVecParOp::WrapModSum { .. }) {
        return Ok(0);
    }
    eval_wrap_mod_token(kernel.token(), base, n, u)
}

/// Executes the dependent nested loop `for i in 0..a.len() { a[i] += sum_{j=0}^{m-1} ((i + j) mod u) + r; }`
/// using the SIMD `WrapModSum` kernel and `HeartbeatScheduler` multi-core parallel chunking
/// when `!no_threads && workers > 1 && a.len() * m >= WAVEFRONT_MIN_WORK_QUANTUM`
/// (`1-core == N-core` bit-identical determinism; 0-trip `a.is_empty()` never traps).
///
/// # Errors
/// Returns [`LoopDivByZero`] iff `!a.is_empty() && m > 0 && u <= 0`.
pub fn exec_dependent_nested_mod_loop_i64(
    wrap_mod_kernel: &CompiledLoopVecParKernel,
    sched: &HeartbeatScheduler,
    a: &mut [i64],
    m_inner: usize,
    u: i64,
    r_add: i64,
    no_threads: bool,
) -> Result<(), LoopDivByZero> {
    if a.is_empty() || !matches!(wrap_mod_kernel.op, LoopVecParOp::WrapModSum { .. }) {
        return Ok(());
    }
    if m_inner > 0 && u <= 0 {
        return Err(LoopDivByZero);
    }
    let tok = wrap_mod_kernel.token();
    let m_i64 = m_inner as i64;
    let total_work = a.len().saturating_mul(m_inner);
    if no_threads || sched.worker_count() <= 1 || total_work < WAVEFRONT_MIN_WORK_QUANTUM {
        for (i, slot) in a.iter_mut().enumerate() {
            let s = eval_wrap_mod_token(tok, i as i64, m_i64, u)?;
            *slot = slot.wrapping_add(s).wrapping_add(r_add);
        }
        return Ok(());
    }
    let grain = (a.len() / (sched.worker_count() * 2)).max(16);
    sched.scope(|ctx| {
        ctx.divide_and_conquer(
            (0usize, a),
            &|(off, slice): (usize, &mut [i64])| {
                if slice.len() <= grain {
                    SplitResult::Leaf((off, slice))
                } else {
                    let mid = slice.len() / 2;
                    let (l, r) = slice.split_at_mut(mid);
                    SplitResult::Split((off, l), (off + mid, r))
                }
            },
            &|(off, leaf): (usize, &mut [i64])| {
                for (k, slot) in leaf.iter_mut().enumerate() {
                    let s = eval_wrap_mod_token(tok, (off + k) as i64, m_i64, u).unwrap_or(0);
                    *slot = slot.wrapping_add(s).wrapping_add(r_add);
                }
            },
            &|(), ()| {},
        );
    });
    Ok(())
}

/// Executes `out[i] = b[i] * c[i] + d[i]` via the compiled `I64X2` SIMD `ArrayMulAddMap`
/// kernel, dispatching disjoint chunks across `sched` when `!no_threads && workers > 1
/// && out.len() >= WAVEFRONT_MIN_WORK_QUANTUM` (`1-core == N-core` bit-identical).
pub fn exec_data_parallel_mul_add_i64(
    kernel: &CompiledLoopVecParKernel,
    sched: &HeartbeatScheduler,
    (b, c, d): (&[i64], &[i64], &[i64]),
    out: &mut [i64],
    no_threads: bool,
) {
    if kernel.op
        != (LoopVecParOp::ArrayMulAddMap {
            elem: LoopIntElem::I64,
        })
    {
        return;
    }
    let len = out.len().min(b.len()).min(c.len()).min(d.len());
    if len == 0 {
        return;
    }
    let tok = kernel.token();
    let run_leaf = |(bs, cs, ds, os): (&[i64], &[i64], &[i64], &mut [i64])| {
        let _ = invoke_simd_jit_6(
            &tok,
            bs.as_ptr().cast::<u8>(),
            cs.as_ptr().cast::<u8>(),
            ds.as_ptr().cast_mut().cast::<u8>(),
            os.as_mut_ptr().cast::<u8>(),
            os.len() as i64,
            0,
        );
    };
    if no_threads || sched.worker_count() <= 1 || len < WAVEFRONT_MIN_WORK_QUANTUM {
        run_leaf((&b[..len], &c[..len], &d[..len], &mut out[..len]));
        return;
    }
    let grain = (len / (sched.worker_count() * 2)).max(1024);
    sched.scope(|ctx| {
        ctx.divide_and_conquer(
            (&b[..len], &c[..len], &d[..len], &mut out[..len]),
            &|(bs, cs, ds, os): (&[i64], &[i64], &[i64], &mut [i64])| {
                if os.len() <= grain {
                    SplitResult::Leaf((bs, cs, ds, os))
                } else {
                    let mid = os.len() / 2;
                    let (bl, br) = bs.split_at(mid);
                    let (cl, cr) = cs.split_at(mid);
                    let (dl, dr) = ds.split_at(mid);
                    let (ol, or_) = os.split_at_mut(mid);
                    SplitResult::Split((bl, cl, dl, ol), (br, cr, dr, or_))
                }
            },
            &run_leaf,
            &|(), ()| {},
        );
    });
}

/// Executes in-place `a[i] += val` via the compiled `I64X2` SIMD `ArrayAddScalar` kernel
/// (multi-core parallel above `WAVEFRONT_MIN_WORK_QUANTUM` unless `no_threads`).
pub fn exec_array_add_scalar_i64(
    kernel: &CompiledLoopVecParKernel,
    sched: &HeartbeatScheduler,
    a: &mut [i64],
    val: i64,
    no_threads: bool,
) {
    if a.is_empty()
        || kernel.op
            != (LoopVecParOp::ArrayAddScalar {
                elem: LoopIntElem::I64,
            })
    {
        return;
    }
    let tok = kernel.token();
    let run_leaf = |chunk: &mut [i64]| {
        let _ = invoke_simd_jit_6(
            &tok,
            std::ptr::null(),
            std::ptr::null(),
            chunk.as_mut_ptr().cast::<u8>(),
            std::ptr::null_mut(),
            chunk.len() as i64,
            val,
        );
    };
    if no_threads || sched.worker_count() <= 1 || a.len() < WAVEFRONT_MIN_WORK_QUANTUM {
        run_leaf(a);
        return;
    }
    let grain = (a.len() / (sched.worker_count() * 2)).max(1024);
    sched.scope(|ctx| {
        ctx.divide_and_conquer(
            a,
            &|s: &mut [i64]| {
                if s.len() <= grain {
                    SplitResult::Leaf(s)
                } else {
                    let mid = s.len() / 2;
                    let (l, r) = s.split_at_mut(mid);
                    SplitResult::Split(l, r)
                }
            },
            &run_leaf,
            &|(), ()| {},
        );
    });
}

/// Evaluates `sum_{i=0}^{len-1} (b[i] * c[i])` via the compiled `I64X2` SIMD `DotProductReduce` kernel.
#[must_use]
pub fn exec_dot_product_i64(kernel: &CompiledLoopVecParKernel, b: &[i64], c: &[i64]) -> i64 {
    if kernel.op
        != (LoopVecParOp::DotProductReduce {
            elem: LoopIntElem::I64,
        })
    {
        return 0;
    }
    let len = b.len().min(c.len());
    if len == 0 {
        return 0;
    }
    invoke_simd_jit_6(
        &kernel.token(),
        b.as_ptr().cast::<u8>(),
        c.as_ptr().cast::<u8>(),
        std::ptr::null_mut(),
        std::ptr::null_mut(),
        len as i64,
        0,
    )
}

#[cfg(test)]
#[path = "ssa_loop_vec_par_tests.rs"]
mod tests;
