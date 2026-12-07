//! DWARF5 Call Frame Information (`.debug_frame`) capture and table assembly.
//!
//! Wraps [`ObjectModule`] transparently during AOT compilation to record
//! Cranelift System V unwind instructions for each defined function without
//! altering public debug-metadata structs.

use cranelift_codegen::control::ControlPlane;
use cranelift_codegen::isa::unwind::UnwindInfo;
use cranelift_codegen::isa::unwind::systemv::UnwindInfo as SysVUnwindInfo;
use cranelift_codegen::{Context, ir, isa};
use cranelift_module::{
    DataDescription, DataId, FuncId as ClifFuncId, Linkage, Module, ModuleDeclarations,
    ModuleReloc, ModuleResult,
};
use cranelift_object::{ObjectModule, ObjectProduct};
use gimli::write::{Address, CommonInformationEntry, Expression, FrameTable};
use zed_hash::FastHashMap;

/// Transparent [`ObjectModule`] wrapper that captures System V unwind metadata
/// for every compiled function when `capture_unwind` is enabled.
pub(crate) struct UnwindObjectModule {
    inner: ObjectModule,
    capture_unwind: bool,
    unwinds: FastHashMap<ClifFuncId, SysVUnwindInfo>,
}

impl UnwindObjectModule {
    pub(crate) fn new(inner: ObjectModule, capture_unwind: bool) -> Self {
        Self {
            inner,
            capture_unwind,
            unwinds: FastHashMap::default(),
        }
    }

    /// Consumes the wrapper, capturing the target System V CIE prior to
    /// finalizing the underlying [`ObjectProduct`].
    pub(crate) fn finish(
        self,
    ) -> (
        ObjectProduct,
        Option<CommonInformationEntry>,
        FastHashMap<ClifFuncId, SysVUnwindInfo>,
    ) {
        let cie = self
            .capture_unwind
            .then(|| self.inner.isa().create_systemv_cie())
            .flatten();
        (self.inner.finish(), cie, self.unwinds)
    }
}

impl Module for UnwindObjectModule {
    fn isa(&self) -> &dyn isa::TargetIsa {
        self.inner.isa()
    }

    fn declarations(&self) -> &ModuleDeclarations {
        self.inner.declarations()
    }

    fn declare_function(
        &mut self,
        name: &str,
        linkage: Linkage,
        signature: &ir::Signature,
    ) -> ModuleResult<ClifFuncId> {
        self.inner.declare_function(name, linkage, signature)
    }

    fn declare_anonymous_function(
        &mut self,
        signature: &ir::Signature,
    ) -> ModuleResult<ClifFuncId> {
        self.inner.declare_anonymous_function(signature)
    }

    fn declare_data(
        &mut self,
        name: &str,
        linkage: Linkage,
        writable: bool,
        tls: bool,
    ) -> ModuleResult<DataId> {
        self.inner.declare_data(name, linkage, writable, tls)
    }

    fn declare_anonymous_data(&mut self, writable: bool, tls: bool) -> ModuleResult<DataId> {
        self.inner.declare_anonymous_data(writable, tls)
    }

    fn define_function_with_control_plane(
        &mut self,
        func: ClifFuncId,
        ctx: &mut Context,
        ctrl_plane: &mut ControlPlane,
    ) -> ModuleResult<()> {
        self.inner
            .define_function_with_control_plane(func, ctx, ctrl_plane)?;
        if self.capture_unwind
            && let Some(code) = ctx.compiled_code()
            && let Ok(Some(UnwindInfo::SystemV(sysv))) = code.create_unwind_info(self.inner.isa())
        {
            self.unwinds.insert(func, sysv);
        }
        Ok(())
    }

    fn define_function_bytes(
        &mut self,
        func_id: ClifFuncId,
        alignment: u64,
        bytes: &[u8],
        relocs: &[ModuleReloc],
    ) -> ModuleResult<()> {
        self.inner
            .define_function_bytes(func_id, alignment, bytes, relocs)
    }

    fn define_data(&mut self, data_id: DataId, data: &DataDescription) -> ModuleResult<()> {
        self.inner.define_data(data_id, data)
    }
}

/// Builds a DWARF `.debug_frame` [`FrameTable`] from `cie` and per-function
/// System V unwind entries aligned with `sym_table` indices.
pub(crate) fn build_frame_table(
    cie: Option<CommonInformationEntry>,
    entries: &[(ClifFuncId, usize)],
    unwinds: &FastHashMap<ClifFuncId, SysVUnwindInfo>,
) -> Option<FrameTable> {
    let cie = cie?;
    let mut table = FrameTable::default();
    let cie_id = table.add_cie(cie);
    for &(clif_id, sym_idx) in entries {
        if let Some(sysv) = unwinds.get(&clif_id) {
            let addr = Address::Symbol {
                symbol: sym_idx,
                addend: 0,
            };
            table.add_fde(cie_id, sysv.to_fde(addr));
        }
    }
    (table.fde_count() > 0).then_some(table)
}

/// Returns the DWARF location expression `DW_OP_call_frame_cfa` for `DW_AT_frame_base`.
pub(crate) fn frame_base_cfa_expr() -> Expression {
    let mut expr = Expression::new();
    expr.op(gimli::DW_OP_call_frame_cfa);
    expr
}

#[cfg(test)]
mod tests {
    use cranelift_codegen::ir::InstBuilder;
    use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
    use cranelift_module::{Module, default_libcall_names};
    use cranelift_object::{ObjectBuilder, ObjectModule};

    use super::*;
    use crate::{OptLevel, host_isa_pic};

    fn make_ret_ctx(m: &UnwindObjectModule, sig: &ir::Signature) -> Context {
        let fe_cfg = m.isa().frontend_config();
        let mut ctx = m.make_context();
        ctx.func.signature = sig.clone();
        let mut fbc = FunctionBuilderContext::new();
        {
            let mut fb = FunctionBuilder::new(&mut ctx.func, &mut fbc);
            let entry = fb.create_block();
            fb.switch_to_block(entry);
            fb.seal_block(entry);
            fb.ins().return_(&[]);
            fb.finalize(fe_cfg);
        }
        ctx
    }

    #[test]
    fn unwind_module_delegates_anonymous_and_raw_bytes_definitions() {
        let ok = host_isa_pic(OptLevel::Fast)
            .ok()
            .and_then(|isa| {
                ObjectBuilder::new(isa, "frame_unit".to_owned(), default_libcall_names()).ok()
            })
            .and_then(|builder| {
                let mut wrapped = UnwindObjectModule::new(ObjectModule::new(builder), true);
                let sig = wrapped.make_signature();
                let _ = wrapped.declarations();
                let dd_ok = wrapped
                    .declare_anonymous_data(false, false)
                    .ok()
                    .map(|did| {
                        let mut dd = DataDescription::new();
                        dd.define(vec![0_u8].into_boxed_slice());
                        wrapped.define_data(did, &dd).is_ok()
                    });
                assert_eq!(dd_ok, Some(true));
                wrapped
                    .declare_anonymous_function(&sig)
                    .ok()
                    .and_then(|fid| {
                        assert!(wrapped.define_function_bytes(fid, 1, &[0xC3], &[]).is_ok());
                        wrapped.declare_anonymous_function(&sig).ok().map(|fid2| {
                            let mut ok_ctx = make_ret_ctx(&wrapped, &sig);
                            let mut dup_ctx = make_ret_ctx(&wrapped, &sig);
                            let mut ctrl = ControlPlane::default();
                            assert!(
                                wrapped
                                    .define_function_with_control_plane(
                                        fid2,
                                        &mut ok_ctx,
                                        &mut ctrl
                                    )
                                    .is_ok()
                            );
                            assert!(
                                wrapped
                                    .define_function_with_control_plane(
                                        fid,
                                        &mut dup_ctx,
                                        &mut ctrl
                                    )
                                    .is_err()
                            );
                            let (_product, cie, unwinds) = wrapped.finish();
                            assert!(cie.is_some());
                            assert_eq!(unwinds.len(), 1);
                            assert!(build_frame_table(None, &[], &unwinds).is_none());
                            assert!(
                                build_frame_table(cie, &[(fid2, 0), (fid, 1)], &unwinds).is_some()
                            );
                            fid
                        })
                    })
            })
            .and_then(|fid| {
                host_isa_pic(OptLevel::Fast)
                    .ok()
                    .and_then(|isa2| {
                        ObjectBuilder::new(isa2, "empty_unit".to_owned(), default_libcall_names())
                            .ok()
                    })
                    .map(|b2| {
                        let (_p2, cie2, u2) =
                            UnwindObjectModule::new(ObjectModule::new(b2), true).finish();
                        assert!(build_frame_table(cie2, &[(fid, 0)], &u2).is_none());
                    })
            });
        assert!(ok.is_some());
    }
}
