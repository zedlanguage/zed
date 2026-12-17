//! Linear-ownership (`JitArg::Move`) JIT invocation and argument validation helpers.

use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext, Word};
use zed_zir::{FuncId, OwnershipMode};

use super::{FUNC_MAY_INDIRECT, FUNC_MAY_LAMBDA, JitModule, ParamExpectation};
use crate::CodegenError;
use crate::jit_config::validate_arg_word;
use crate::rt_owned::contains_closure;

/// Argument passed to [`JitModule::call_func_move`] or [`JitModule::call_by_name_move`].
pub enum JitArg<'a> {
    /// Borrows `OwnedWord` (retained automatically if the callee expects `OwnershipMode::Owned`).
    Borrow(&'a OwnedWord),
    /// Transfers linear ownership directly into an `Owned` parameter (zero extra `inc_rc`,
    /// preserving `rc == 1` Perceus in-place mutation) or releases after a `Borrowed` call.
    Move(OwnedWord),
}

impl JitArg<'_> {
    fn as_owned(&self) -> &OwnedWord {
        match self {
            Self::Borrow(w) => w,
            Self::Move(w) => w,
        }
    }

    const fn is_move(&self) -> bool {
        matches!(self, Self::Move(_))
    }
}

fn map_rt_err(e: zed_rt::RtError) -> CodegenError {
    CodegenError::Runtime(e.to_string())
}

fn release_all_moved(ctx: &mut RtContext, args: &mut [JitArg<'_>]) {
    for slot in args.iter_mut() {
        if slot.is_move() {
            let taken = std::mem::replace(slot, JitArg::Move(OwnedWord::unit()));
            if let JitArg::Move(w) = taken {
                let _ = ctx.heap.release(w);
            }
        }
    }
}

#[expect(
    unsafe_code,
    reason = "validating heap-verified OwnedWord arguments and retaining Borrowed->Owned args"
)]
fn stage_move_args(
    ctx: &mut RtContext,
    args: &mut [JitArg<'_>],
    specs: &[ParamExpectation],
    modes: &[OwnershipMode],
    cflags: u8,
) -> Result<[Word; 16], CodegenError> {
    let mut raw = [Word::unit(); 16];
    let mut retained = [false; 16];
    for (idx, ((arg, &spec), &mode)) in args.iter().zip(specs.iter()).zip(modes.iter()).enumerate()
    {
        let ow = arg.as_owned();
        let w = ow.as_raw_word();
        raw[idx] = w;
        // SAFETY: `owns_word(ow)` verifies `w` belongs to `ctx.heap` before any heap deref.
        let step = unsafe {
            if !ctx.heap.owns_word(ow) {
                Err(CodegenError::Runtime(
                    "argument OwnedWord does not belong to this RtHeap".to_owned(),
                ))
            } else if let Err(err) = validate_arg_word(ctx, w, spec) {
                Err(err)
            } else if (cflags & FUNC_MAY_INDIRECT) != 0 && contains_closure(ctx, w) {
                Err(CodegenError::Runtime(
                    "closure argument cannot cross safe JitModule boundary".to_owned(),
                ))
            } else if mode == OwnershipMode::Owned && !arg.is_move() {
                ctx.heap.inc_rc(w).map_err(map_rt_err).map(|()| {
                    retained[idx] = true;
                })
            } else {
                Ok(())
            }
        };
        if let Err(err) = step {
            for (j, &did) in retained[..idx].iter().enumerate() {
                if did {
                    // SAFETY: `raw[j]` was retained above in `ctx.heap`.
                    let _ = unsafe { ctx.heap.dec_rc(raw[j]) };
                }
            }
            release_all_moved(ctx, args);
            return Err(err);
        }
    }
    Ok(raw)
}

impl JitModule {
    /// Invokes a named top-level function with per-argument [`JitArg::Borrow`] /
    /// [`JitArg::Move`] ownership transfer.
    pub fn call_by_name_move(
        &self,
        name: SymId,
        ctx: &mut RtContext,
        args: &mut [JitArg<'_>],
    ) -> Result<OwnedWord, CodegenError> {
        let fid = match self.resolve_unique_func(name) {
            Ok(fid) => fid,
            Err(err) => {
                release_all_moved(ctx, args);
                return Err(err);
            }
        };
        self.call_func_move(fid, ctx, args)
    }

    /// Invokes compiled top-level function `func`, transferring [`JitArg::Move`] arguments
    /// linearly into `OwnershipMode::Owned` parameters with zero extra `inc_rc` so
    /// uniquely owned arrays (`rc == 1`) mutate in place with zero heap allocation.
    #[expect(
        unsafe_code,
        reason = "heap-verified OwnedWord linear-transfer bridge to compiled JIT wrapper"
    )]
    pub fn call_func_move(
        &self,
        func: FuncId,
        ctx: &mut RtContext,
        args: &mut [JitArg<'_>],
    ) -> Result<OwnedWord, CodegenError> {
        let Some(&code_ptr) = self.wrappers.get(func) else {
            release_all_moved(ctx, args);
            return Err(CodegenError::InvalidFuncId(func));
        };
        let modes = self.param_modes.get(func).map_or(&[][..], Vec::as_slice);
        let specs = self.param_specs.get(func).map_or(&[][..], Vec::as_slice);
        let cflags = self.func_closure_flags.get(func).copied().unwrap_or(0);
        if args.len() != modes.len() || args.len() > 16 {
            release_all_moved(ctx, args);
            return Err(CodegenError::ArityMismatch {
                func,
                expected: modes.len(),
                got: args.len(),
            });
        }
        let raw = stage_move_args(ctx, args, specs, modes, cflags)?;
        for (&mode, slot) in modes.iter().zip(args.iter_mut()) {
            if mode == OwnershipMode::Owned && slot.is_move() {
                let taken = std::mem::replace(slot, JitArg::Move(OwnedWord::unit()));
                if let JitArg::Move(w) = taken {
                    let _ = w.into_raw_word();
                }
            }
        }
        let (ctx_ptr, args_ptr, args_len) = (&raw mut *ctx, raw.as_ptr(), args.len());
        // SAFETY: `code_ptr` is a finalized entry wrapper matching
        // `(*mut RtContext, *const Word, usize) -> Word`.
        let result = unsafe {
            let entry: unsafe extern "C" fn(*mut RtContext, *const Word, usize) -> Word =
                std::mem::transmute(code_ptr);
            entry(ctx_ptr, args_ptr, args_len)
        };
        let _ = &self.jit;
        release_all_moved(ctx, args);
        // SAFETY: `result` was just returned by JIT code operating exclusively on `ctx.heap`.
        unsafe {
            if (cflags & FUNC_MAY_LAMBDA) != 0 && contains_closure(ctx, result) {
                let _ = ctx.heap.dec_rc(result);
                return Err(CodegenError::Runtime(
                    "closure value cannot escape JitModule lifetime".to_owned(),
                ));
            }
            OwnedWord::from_raw_word(&ctx.heap, result).map_err(map_rt_err)
        }
    }
}
