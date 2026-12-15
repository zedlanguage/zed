//! ZIR side-table metadata for `@foreign` native/isolated imports and
//! `@export("c")` exports (`R7-03a/foreign-call`, `R7-03a/dag-export`,
//! `R7-03a/proc-isolate`, `design/05-06 §§3-9`).

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, Id};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};

use crate::builder::ModuleBuilder;
use crate::error::ZirError;
use crate::ir::{FuncId, ZirModule};

/// C ABI scalar/pointer marshaling tag stored on [`ZirForeignImport`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ZirFfiPrim {
    /// C `void` (`()` return).
    Void = 0,
    /// C11 `_Bool`.
    Bool = 1,
    /// `int8_t`.
    I8 = 2,
    /// `uint8_t`.
    U8 = 3,
    /// `int16_t`.
    I16 = 4,
    /// `uint16_t`.
    U16 = 5,
    /// `int32_t` or `Fd`.
    I32 = 6,
    /// `uint32_t`.
    U32 = 7,
    /// `int64_t`.
    I64 = 8,
    /// `uint64_t`.
    U64 = 9,
    /// `intptr_t` / `isize`.
    ISize = 10,
    /// `size_t` / `usize`.
    USize = 11,
    /// IEEE 754 binary32 (`float`).
    F32 = 12,
    /// IEEE 754 binary64 (`double`).
    F64 = 13,
    /// Non-null raw pointer `Ptr(T)`.
    Ptr = 14,
    /// Nullable raw pointer `Ptr(T) | #none`.
    NullablePtr = 15,
    /// Opaque linear/managed handle `Ptr(Opaque)`.
    Handle = 16,
    /// Nullable opaque handle `Ptr(Opaque) | #none`.
    NullableHandle = 17,
}

impl ZirFfiPrim {
    /// Stable integer discriminant for binary encoding and BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        self as u8
    }

    /// Decodes a wire tag into [`ZirFfiPrim`].
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Void),
            1 => Some(Self::Bool),
            2 => Some(Self::I8),
            3 => Some(Self::U8),
            4 => Some(Self::I16),
            5 => Some(Self::U16),
            6 => Some(Self::I32),
            7 => Some(Self::U32),
            8 => Some(Self::I64),
            9 => Some(Self::U64),
            10 => Some(Self::ISize),
            11 => Some(Self::USize),
            12 => Some(Self::F32),
            13 => Some(Self::F64),
            14 => Some(Self::Ptr),
            15 => Some(Self::NullablePtr),
            16 => Some(Self::Handle),
            17 => Some(Self::NullableHandle),
            _ => None,
        }
    }
}

/// Post-condition return refinement enforced at the `@foreign` FFI return wrapper
/// so untrusted native code cannot smuggle out-of-domain values into proven Zed code.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ZirFfiRetRefinement {
    /// Optional inclusive lower bound on returned integer values.
    pub min: Option<i64>,
    /// Optional inclusive upper bound on returned integer values.
    pub max: Option<i64>,
    /// `true` when returned pointers/handles/integers must be non-null / non-zero.
    pub non_empty: bool,
    /// Interned `SymId` of the boundary failure atom emitted on post-condition violation.
    pub fail_atom: u32,
}

/// Side-table record describing one `@foreign("lib", "sym", ...)` function stub.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ZirForeignImport {
    /// Top-level stub function handle in [`ZirModule::funcs`].
    pub func: FuncId,
    /// Target native library name or path (e.g. `"m"`, `"/path/to/libdemo.so"`).
    pub library: String,
    /// Target C symbol name (e.g. `"sin"`, `"counter_new"`).
    pub symbol: String,
    /// `true` when `@foreign(..., isolate: true)` routes calls through a sandboxed child worker.
    pub isolated: bool,
    /// `true` when `@foreign(..., commutes: #all)` marks calls free of cross-call ordering deps.
    pub commutes_all: bool,
    /// Ordered C ABI parameter marshaling kinds.
    pub params: Vec<ZirFfiPrim>,
    /// Per-parameter `with consumes()` linear-handle consumption markers (same length as `params`).
    pub param_consumes: Vec<bool>,
    /// Return value C ABI marshaling kind.
    pub ret: ZirFfiPrim,
    /// `true` when the return value registers a linear `mustConsume` handle in `FfiHandleRegistry`.
    pub ret_must_consume: bool,
    /// Optional C finalizer symbol attached via `with release(fn)` / `with onAbort(fn)`.
    pub release_symbol: Option<String>,
    /// Interned `SymId` for `#lost` (`u32::MAX` when absent).
    pub lost_atom: u32,
    /// Interned `SymId` for `#signal` (`u32::MAX` when absent).
    pub signal_atom: u32,
    /// Interned `SymId` for `#exit` (`u32::MAX` when absent).
    pub exit_atom: u32,
    /// Interned `SymId` for `#none` (`u32::MAX` when absent).
    pub none_atom: u32,
    /// Optional post-condition return refinement verified at the FFI return wrapper.
    pub ret_refinement: Option<ZirFfiRetRefinement>,
}

/// Side-table record describing one `@export("c", ...)` function in [`ZirModule`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ZirCExport {
    /// Exported Zed function handle in [`ZirModule::funcs`].
    pub func: FuncId,
    /// Exported C symbol name (may be empty if default `<prefix>_<zed_name>` applies).
    pub c_symbol: String,
    /// Original Zed function name.
    pub zed_name: String,
    /// `true` when `@export("c", arena: true)` enables DAG-arena / lent-string marshaling.
    pub arena_mode: bool,
}

impl ModuleBuilder {
    /// Records one `@foreign` import side-table entry on the module under construction.
    pub fn record_foreign_import(&mut self, imp: ZirForeignImport) {
        self.module_mut().foreign_imports.push(imp);
    }

    /// Records one `@export("c")` side-table entry on the module under construction.
    pub fn record_c_export(&mut self, exp: ZirCExport) {
        self.module_mut().c_exports.push(exp);
    }

    /// Copies and remaps all FFI import and C export side-table entries from `src`.
    pub fn copy_ffi_metadata_from(
        &mut self,
        src: &ZirModule,
        mut map_fid: impl FnMut(FuncId) -> Option<FuncId>,
    ) {
        self.copy_ffi_metadata_dyn(src, &mut map_fid);
    }

    fn copy_ffi_metadata_dyn(
        &mut self,
        src: &ZirModule,
        map_fid: &mut dyn FnMut(FuncId) -> Option<FuncId>,
    ) {
        let mut seen_imp = zed_hash::FastHashSet::default();
        for imp in &src.foreign_imports {
            if let Some(new_fid) = map_fid(imp.func)
                && seen_imp.insert(new_fid)
            {
                let mut cloned = imp.clone();
                cloned.func = new_fid;
                self.record_foreign_import(cloned);
            }
        }
        let mut seen_exp = zed_hash::FastHashSet::default();
        for exp in &src.c_exports {
            if let Some(new_fid) = map_fid(exp.func)
                && seen_exp.insert(new_fid)
            {
                let mut cloned = exp.clone();
                cloned.func = new_fid;
                self.record_c_export(cloned);
            }
        }
    }
}

impl ZirModule {
    /// Returns the `@foreign` import descriptor for `fid`, if any.
    #[must_use]
    pub fn foreign_import_of(&self, fid: FuncId) -> Option<&ZirForeignImport> {
        self.foreign_imports.iter().find(|imp| imp.func == fid)
    }

    /// Returns `true` iff `fid` is a `@foreign` import stub.
    #[must_use]
    pub fn is_foreign_import(&self, fid: FuncId) -> bool {
        self.foreign_import_of(fid).is_some()
    }

    /// Returns the `@export("c")` descriptor for `fid`, if any.
    #[must_use]
    pub fn c_export_of(&self, fid: FuncId) -> Option<&ZirCExport> {
        self.c_exports.iter().find(|exp| exp.func == fid)
    }
}

/// Validates all [`ZirForeignImport`] and [`ZirCExport`] side-table entries.
pub(crate) fn validate_ffi_metadata(module: &ZirModule) -> Result<(), ZirError> {
    let fcount = module.funcs.len();
    let mut seen_imp = vec![false; fcount];
    for (index, imp) in module.foreign_imports.iter().enumerate() {
        let fi = imp.func.index();
        if fi >= fcount {
            return Err(ZirError::FuncOutOfBounds {
                func: imp.func,
                count: fcount,
            });
        }
        if std::mem::replace(&mut seen_imp[fi], true) {
            return Err(ZirError::InvalidAttachedPlan {
                kind: "foreign_import",
                index,
                detail: "duplicate foreign_import for function".to_owned(),
            });
        }
        if imp.param_consumes.len() != imp.params.len() {
            return Err(ZirError::InvalidAttachedPlan {
                kind: "foreign_import",
                index,
                detail: "param_consumes length does not match params length".to_owned(),
            });
        }
        if let Some(rr) = imp.ret_refinement
            && let (Some(lo), Some(hi)) = (rr.min, rr.max)
            && lo > hi
        {
            return Err(ZirError::InvalidAttachedPlan {
                kind: "foreign_import",
                index,
                detail: "ret_refinement min exceeds max".to_owned(),
            });
        }
    }
    let mut seen_exp = vec![false; fcount];
    for (index, exp) in module.c_exports.iter().enumerate() {
        let fi = exp.func.index();
        if fi >= fcount {
            return Err(ZirError::FuncOutOfBounds {
                func: exp.func,
                count: fcount,
            });
        }
        if std::mem::replace(&mut seen_exp[fi], true) {
            return Err(ZirError::InvalidAttachedPlan {
                kind: "c_export",
                index,
                detail: "duplicate c_export for function".to_owned(),
            });
        }
    }
    Ok(())
}

/// Mixes FFI import and C export side-tables α-invariantly into `base` using
/// finalized `func_digests` and interner-resolved atom names (returns `base`
/// unchanged when both tables are empty so pure modules keep identical digests).
#[must_use]
pub(crate) fn mix_ffi_digest(
    base: Digest,
    module: &ZirModule,
    interner: &Interner,
    func_digests: &DenseMap<FuncId, Digest>,
) -> Digest {
    if module.foreign_imports.is_empty() && module.c_exports.is_empty() {
        return base;
    }
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(0xA9);
    h.write_digest(base);

    let mut imp_entries: Vec<Digest> = module
        .foreign_imports
        .iter()
        .map(|imp| hash_foreign_import(imp, interner, func_digests))
        .collect();
    imp_entries.sort_unstable();
    h.write_u64(imp_entries.len() as u64);
    for d in imp_entries {
        h.write_digest(d);
    }

    let mut exp_entries: Vec<Digest> = module
        .c_exports
        .iter()
        .map(|exp| {
            let mut eh = Hasher::new(Domain::Zir);
            eh.write_tag(0x5E);
            let fd = func_digests.get(exp.func).copied();
            eh.write_option(fd.as_ref(), |eh, &d| eh.write_digest(d));
            eh.write_str(&exp.c_symbol);
            eh.write_str(&exp.zed_name);
            eh.write_bool(exp.arena_mode);
            eh.finish()
        })
        .collect();
    exp_entries.sort_unstable();
    h.write_u64(exp_entries.len() as u64);
    for d in exp_entries {
        h.write_digest(d);
    }
    h.finish()
}

fn hash_foreign_import(
    imp: &ZirForeignImport,
    interner: &Interner,
    func_digests: &DenseMap<FuncId, Digest>,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(0x5D);
    let fd = func_digests.get(imp.func).copied();
    h.write_option(fd.as_ref(), |h, &d| h.write_digest(d));
    h.write_str(&imp.library);
    h.write_str(&imp.symbol);
    h.write_bool(imp.isolated);
    h.write_bool(imp.commutes_all);
    h.write_u64(imp.params.len() as u64);
    for &p in &imp.params {
        h.write_tag(p.tag());
    }
    h.write_u64(imp.param_consumes.len() as u64);
    for &c in &imp.param_consumes {
        h.write_bool(c);
    }
    h.write_tag(imp.ret.tag());
    h.write_bool(imp.ret_must_consume);
    h.write_bool(imp.release_symbol.is_some());
    if let Some(rel) = &imp.release_symbol {
        h.write_str(rel);
    }
    for raw in [imp.lost_atom, imp.signal_atom, imp.exit_atom, imp.none_atom] {
        if raw == u32::MAX {
            h.write_bool(false);
        } else {
            h.write_bool(true);
            h.write_str(interner.resolve_or_empty(SymId(raw)));
        }
    }
    if let Some(rr) = imp.ret_refinement {
        h.write_tag(0x5F);
        h.write_option(rr.min.as_ref(), |h, &v| h.write_i64(v));
        h.write_option(rr.max.as_ref(), |h, &v| h.write_i64(v));
        h.write_bool(rr.non_empty);
        if rr.fail_atom == u32::MAX {
            h.write_bool(false);
        } else {
            h.write_bool(true);
            h.write_str(interner.resolve_or_empty(SymId(rr.fail_atom)));
        }
    }
    h.finish()
}

/// Compacts and remaps FFI import and C export side-tables across
/// [`crate::tree_shake_module`].
pub(crate) fn remap_ffi_metadata(
    module: &ZirModule,
    func_remap: &[Option<FuncId>],
    shaken: &mut ZirModule,
) {
    for imp in &module.foreign_imports {
        if let Some(func) = func_remap.get(imp.func.index()).copied().flatten() {
            let mut cloned = imp.clone();
            cloned.func = func;
            shaken.foreign_imports.push(cloned);
        }
    }
    for exp in &module.c_exports {
        if let Some(func) = func_remap.get(exp.func.index()).copied().flatten() {
            let mut cloned = exp.clone();
            cloned.func = func;
            shaken.c_exports.push(cloned);
        }
    }
}
