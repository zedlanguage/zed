//! Strictly iterative `O(V + E)` `@export("c")` / `@export("dlpack")` ABI
//! trampoline planner, canonical [`TypeNamePlan`], target FP isolation
//! selection, boundary validation plan synthesis, and BLAKE3 [`ExportManifest`]
//! (`design/05-06 §§8–9`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, FastHashMap, FastHashSet};

use crate::c_abi::{
    AbiStandard, CAbiTarget, CLayoutError, CType, CTypeArena, CTypeId, CallAbiPlan, LayoutCache,
    compute_type_abi_digest, solve_all_layouts,
};

use super::plan_wrapper::{
    classify_all_wrapper_abis, collect_nested_struct_checks, compute_manifest_digest,
};

use super::spec::{
    ExportFnSpec, ExportKind, ExportModuleSpec, ExportParamContract, ExportReturnMode,
    FfiExportError,
};
use super::spec_validate::{is_valid_c_ident, validate_module_spec};

/// Framed BLAKE3 domain tag for [`ExportManifest::abi_hash`].
pub const EXPORT_MANIFEST_HASH_DOMAIN: &str = "zed.codegen.ffi_export.manifest.v1";

/// Target floating-point control register save/restore sequence executed around
/// every `@export("c")` entrypoint (`design/05-06 §§8(3), 9.3(3)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FpIsolationPlan {
    /// Save caller `MXCSR`, install round-to-nearest-even no-FTZ/DAZ, restore on exit.
    SaveRestoreMxcsr,
    /// Save caller `FPCR`, install canonical IEEE 754 mode, restore on exit.
    SaveRestoreFpcr,
    /// Save caller RISC-V `fcsr`, install RNE, restore on exit.
    SaveRestoreFcsr,
    /// Save caller ARMv7-M/v8-M `FPSCR`, install RNE, restore on exit.
    SaveRestoreFpscr,
    /// WebAssembly fixes IEEE 754 round-to-nearest-even statically (zero prologue instructions).
    WasmFixedIeee,
}

impl FpIsolationPlan {
    /// Selects the exact normative FP environment isolation strategy for `target`.
    #[must_use]
    pub const fn for_target(target: CAbiTarget) -> Self {
        match target {
            CAbiTarget::SysVAmd64 | CAbiTarget::Win64 => Self::SaveRestoreMxcsr,
            CAbiTarget::Aarch64Aapcs64 | CAbiTarget::Aarch64Apple | CAbiTarget::Aarch64Windows => {
                Self::SaveRestoreFpcr
            }
            CAbiTarget::Rv32Im => Self::SaveRestoreFcsr,
            CAbiTarget::CortexM => Self::SaveRestoreFpscr,
            CAbiTarget::Wasm32 => Self::WasmFixedIeee,
        }
    }

    /// Stable discriminant tag for BLAKE3 manifest hashing.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::SaveRestoreMxcsr => 1,
            Self::SaveRestoreFpcr => 2,
            Self::SaveRestoreFcsr => 3,
            Self::SaveRestoreFpscr => 4,
            Self::WasmFixedIeee => 5,
        }
    }

    /// Human-readable canonical name for JSON ABI dumps.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SaveRestoreMxcsr => "mxcsr",
            Self::SaveRestoreFpcr => "fpcr",
            Self::SaveRestoreFcsr => "fcsr",
            Self::SaveRestoreFpscr => "fpscr",
            Self::WasmFixedIeee => "wasm_fixed_ieee",
        }
    }
}

/// Entry-boundary check kind synthesized for one parameter of an exported C wrapper.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum BoundaryCheckKind {
    /// Verify `ptr != NULL` when `len > 0`, `ptr[len] == '\0'`, and valid UTF-8.
    Utf8AndTrailingNul,
    /// Verify `items != NULL` when `len > 0`.
    NonNullIfNonEmpty,
    /// Verify `items != NULL` when `len > 0` and strictly ascending elements.
    NonNullAndAscendingKeys,
    /// Verify `keys != NULL && values != NULL` when `len > 0` and strictly ascending keys.
    NonNullPairAndAscendingKeys,
    /// Verify tagged-union `tag` belongs to `valid_tags`.
    ValidUnionTag {
        /// Allowed discriminant values.
        valid_tags: Vec<i128>,
    },
    /// Verify DLPack v1.0 tensor span, alignment, and read-only contract.
    DlPackTensorBoundary {
        /// Whether incoming tensor must be read-only.
        require_read_only: bool,
        /// Required buffer alignment in bytes.
        aligned: u32,
    },
}

/// One concrete entry-boundary validation step returning `<fn>_result_invalidArgument` on failure.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BoundaryCheckStep {
    /// Zero-based parameter index (`emit_wrapper` reports 1-based `invalid_param_index = param_index + 1`).
    pub param_index: u32,
    /// Parameter identifier.
    pub param_name: String,
    /// Nested field path inside a by-value struct parameter (empty for top-level params).
    pub field_path: Vec<String>,
    /// Invariant enforced before entering compiled Zed code.
    pub kind: BoundaryCheckKind,
}

/// Canonical entry in [`TypeNamePlan`] for one exported composite or enum type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeNameEntry {
    /// Type handle in [`CTypeArena`].
    pub tid: CTypeId,
    /// Deterministic C type tag name.
    pub canonical_name: String,
    /// Canonical BLAKE3 ABI layout digest of this type.
    pub abi_digest: Digest,
    /// Solved byte size.
    pub size: u64,
    /// Solved byte alignment.
    pub align: u64,
}

/// Deterministic topological type declaration plan deduplicating exported C types (`design/05-06 §9.1(3)`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TypeNamePlan {
    /// Exported composite/enum types in strict topological dependency order.
    pub ordered_types: Vec<TypeNameEntry>,
    /// Reachable opaque struct tag names requiring C forward declarations (`struct Name;`).
    pub opaque_names: Vec<String>,
    /// Fast lookup from [`CTypeId`] to canonical emitted C type name.
    pub name_by_tid: FastHashMap<CTypeId, String>,
}

/// Complete lowered ABI & wrapper plan for one `@export("c")` or `@export("dlpack")` function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportedFnPlan {
    /// Validated source specification.
    pub spec: ExportFnSpec,
    /// Target psABI register/stack/sret passing plan from `c_abi::classify_call_abi`.
    pub call_abi: CallAbiPlan,
    /// Canonical BLAKE3 call ABI digest from `c_abi::compute_call_abi_digest`.
    pub call_digest: Digest,
    /// Ordered entry-boundary checks run before compiled Zed code.
    pub boundary_checks: Vec<BoundaryCheckStep>,
    /// Target FP control-word save/restore strategy.
    pub fp_isolation: FpIsolationPlan,
    /// Optional `<c_symbol>_opts` struct name when any parameter has a Zed default.
    pub opts_struct_name: Option<String>,
    /// Result tagged-union struct name `<c_symbol>_result`.
    pub result_struct_name: String,
    /// `true` iff return marshaling uses a single contiguous `O(N)` DAG arena (`<prefix>_free`).
    pub needs_arena_return: bool,
    /// `true` iff this function exports or accepts DLPack v1.0 descriptors.
    pub needs_dlpack: bool,
}

/// Complete deterministic export manifest for one `--c-library` build (`design/05-06 §9.1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportManifest {
    /// C identifier prefix.
    pub prefix: String,
    /// Semantic version string.
    pub version: String,
    /// Target C psABI profile.
    pub target: CAbiTarget,
    /// Header dialect (`C11` or `Cpp11`).
    pub standard: AbiStandard,
    /// Canonical 32-byte BLAKE3 digest over every exported type, symbol, contract, and calling convention.
    pub abi_hash: Digest,
    /// Topologically ordered exported composite/enum types.
    pub type_plan: TypeNamePlan,
    /// Lowered per-function trampoline plans.
    pub functions: Vec<ExportedFnPlan>,
    /// `true` iff any exported function uses contiguous `O(N)` DAG-arena return marshaling.
    pub uses_arena: bool,
    /// `true` iff any exported function uses DLPack v1.0 descriptors.
    pub uses_dlpack: bool,
}

/// Validates `spec`, solves all target layouts in `O(V + E)`, builds a
/// topological [`TypeNamePlan`], classifies every exported function's psABI
/// trampoline, and computes the deterministic BLAKE3 [`ExportManifest`].
pub fn plan_c_exports(
    arena: &CTypeArena,
    spec: &ExportModuleSpec,
) -> Result<(LayoutCache, ExportManifest), FfiExportError> {
    validate_module_spec(arena, spec)?;
    let cache = solve_all_layouts(arena, spec.target, spec.standard)?;
    let type_plan = build_type_name_plan(arena, &cache, spec)?;
    let fp_isolation = FpIsolationPlan::for_target(spec.target);
    let wrapper_abis = classify_all_wrapper_abis(arena, spec)?;

    let mut functions = Vec::with_capacity(spec.functions.len());
    let mut uses_arena = false;
    let mut uses_dlpack = false;

    for (f, (w_entry, call_abi, call_digest)) in spec.functions.iter().zip(wrapper_abis) {
        let boundary_checks = build_boundary_checks(arena, &spec.prefix, f);
        let needs_arena_return = matches!(f.ret_mode, ExportReturnMode::ContiguousDagArena);
        let needs_dlpack = f.kind == ExportKind::DlPack
            || matches!(f.ret_mode, ExportReturnMode::DlPackReadOnlyTensor { .. })
            || f.params
                .iter()
                .any(|p| matches!(p.contract, ExportParamContract::HeldTensorInput { .. }));
        uses_arena |= needs_arena_return;
        uses_dlpack |= needs_dlpack;
        functions.push(ExportedFnPlan {
            spec: f.clone(),
            call_abi,
            call_digest,
            boundary_checks,
            fp_isolation,
            opts_struct_name: w_entry.opts_struct_name,
            result_struct_name: w_entry.result_struct_name,
            needs_arena_return,
            needs_dlpack,
        });
    }

    let abi_hash = compute_manifest_digest(spec, &type_plan, &functions, uses_arena, uses_dlpack);
    let manifest = ExportManifest {
        prefix: spec.prefix.clone(),
        version: spec.version.clone(),
        target: spec.target,
        standard: spec.standard,
        abi_hash,
        type_plan,
        functions,
        uses_arena,
        uses_dlpack,
    };
    Ok((cache, manifest))
}

fn build_boundary_checks(
    arena: &CTypeArena,
    prefix: &str,
    f: &ExportFnSpec,
) -> Vec<BoundaryCheckStep> {
    let str_name = format!("{prefix}_str");
    let mut out = Vec::new();
    for (idx, p) in f.params.iter().enumerate() {
        let kind = match &p.contract {
            ExportParamContract::ByValueScalarOrStruct => {
                collect_nested_struct_checks(
                    arena, &str_name, idx as u32, &p.name, p.c_ty, &mut out,
                );
                continue;
            }
            ExportParamContract::LentUtf8String => BoundaryCheckKind::Utf8AndTrailingNul,
            ExportParamContract::LentSlice => BoundaryCheckKind::NonNullIfNonEmpty,
            ExportParamContract::LentSet => BoundaryCheckKind::NonNullAndAscendingKeys,
            ExportParamContract::LentMap => BoundaryCheckKind::NonNullPairAndAscendingKeys,
            ExportParamContract::LentTaggedUnion { valid_tags } => {
                BoundaryCheckKind::ValidUnionTag {
                    valid_tags: valid_tags.clone(),
                }
            }
            ExportParamContract::HeldTensorInput {
                require_read_only,
                aligned,
                ..
            } => BoundaryCheckKind::DlPackTensorBoundary {
                require_read_only: *require_read_only,
                aligned: *aligned,
            },
        };
        out.push(BoundaryCheckStep {
            param_index: idx as u32,
            param_name: p.name.clone(),
            field_path: Vec::new(),
            kind,
        });
    }
    out
}

fn collect_reachable_types(
    arena: &CTypeArena,
    spec: &ExportModuleSpec,
) -> Result<(Vec<CTypeId>, Vec<CTypeId>), FfiExportError> {
    let mut pending_roots: Vec<CTypeId> = spec.exported_types.clone();
    for f in &spec.functions {
        for p in &f.params {
            pending_roots.push(p.c_ty);
        }
        pending_roots.push(f.ret_c_ty);
    }

    let mut state: FastHashMap<CTypeId, u8> = FastHashMap::default();
    let mut order: Vec<CTypeId> = Vec::new();
    let mut opaque_tids: Vec<CTypeId> = Vec::new();
    let mut stack: Vec<(CTypeId, bool)> = Vec::new();
    let mut root_cursor = 0usize;

    // Expand strictly by-value dependencies before emitting a type, queuing pointer and
    // function-pointer pointees as deferred roots so mutual/cyclic pointer graphs never
    // invert value-embedding order (`B { A a; }` always follows `A { const B *b; }`).
    while root_cursor < pending_roots.len() {
        let root = pending_roots[root_cursor];
        root_cursor += 1;
        if state.contains_key(&root) {
            continue;
        }
        stack.push((root, false));
        while let Some((tid, expanded)) = stack.pop() {
            if expanded {
                if state.get(&tid).copied() != Some(2) {
                    state.insert(tid, 2);
                    if is_declared_composite(arena.get(tid)) {
                        order.push(tid);
                    } else if matches!(arena.get(tid), Some(CType::Opaque { .. })) {
                        opaque_tids.push(tid);
                    }
                }
                continue;
            }
            if state.contains_key(&tid) {
                continue;
            }
            let ty = arena.get(tid).ok_or(CLayoutError::UnknownTypeId(tid))?;
            state.insert(tid, 1);
            stack.push((tid, true));
            push_value_and_deferred_deps(ty, &mut stack, &mut pending_roots);
        }
    }
    Ok((order, opaque_tids))
}

fn build_type_name_plan(
    arena: &CTypeArena,
    cache: &LayoutCache,
    spec: &ExportModuleSpec,
) -> Result<TypeNamePlan, FfiExportError> {
    let (order, opaque_tids) = collect_reachable_types(arena, spec)?;
    let mut plan = TypeNamePlan::default();
    let mut concrete_names: FastHashSet<String> = FastHashSet::default();
    let mut concrete_struct_names: FastHashSet<String> = FastHashSet::default();
    for tid in order {
        let ty = arena.get(tid).ok_or(CLayoutError::UnknownTypeId(tid))?;
        let layout = cache.get(tid).ok_or(CLayoutError::UnknownTypeId(tid))?;
        let raw_name = composite_name(ty).unwrap_or("");
        if !is_valid_c_ident(raw_name) {
            return Err(FfiExportError::InvalidIdentifier {
                role: "type_name",
                name: raw_name.to_owned(),
            });
        }
        if !concrete_names.insert(raw_name.to_owned()) {
            return Err(FfiExportError::DuplicateTypeName(raw_name.to_owned()));
        }
        if matches!(ty, CType::Struct(_) | CType::TaggedUnion(_)) {
            concrete_struct_names.insert(raw_name.to_owned());
        }
        let abi_digest = compute_type_abi_digest(arena, cache, tid)?;
        plan.name_by_tid.insert(tid, raw_name.to_owned());
        plan.ordered_types.push(TypeNameEntry {
            tid,
            canonical_name: raw_name.to_owned(),
            abi_digest,
            size: layout.size,
            align: layout.align,
        });
    }
    let mut seen_opaques: FastHashSet<String> = FastHashSet::default();
    for tid in opaque_tids {
        if let Some(CType::Opaque { name }) = arena.get(tid) {
            if !is_valid_c_ident(name) {
                return Err(FfiExportError::InvalidIdentifier {
                    role: "type_name",
                    name: name.clone(),
                });
            }
            if concrete_struct_names.contains(name) {
                continue;
            }
            if concrete_names.contains(name) {
                return Err(FfiExportError::DuplicateTypeName(name.clone()));
            }
            if seen_opaques.insert(name.clone()) {
                plan.opaque_names.push(name.clone());
            }
        }
    }
    Ok(plan)
}

fn is_declared_composite(ty: Option<&CType>) -> bool {
    matches!(
        ty,
        Some(CType::Struct(_) | CType::Union(_) | CType::Enum(_) | CType::TaggedUnion(_))
    )
}

fn composite_name(ty: &CType) -> Option<&str> {
    match ty {
        CType::Struct(d) => Some(d.name.as_str()),
        CType::Union(d) => Some(d.name.as_str()),
        CType::Enum(d) => Some(d.name.as_str()),
        CType::TaggedUnion(d) => Some(d.name.as_str()),
        _ => None,
    }
}

fn push_value_and_deferred_deps(
    ty: &CType,
    stack: &mut Vec<(CTypeId, bool)>,
    deferred_roots: &mut Vec<CTypeId>,
) {
    match ty {
        CType::Array { elem, .. } => stack.push((*elem, false)),
        CType::Pointer { pointee, .. } => deferred_roots.push(*pointee),
        CType::FnPtr(sig) => {
            for &p in &sig.params {
                deferred_roots.push(p);
            }
            deferred_roots.push(sig.ret);
        }
        CType::Struct(d) => {
            for f in d.fields.iter().rev() {
                stack.push((f.ty, false));
            }
        }
        CType::Union(d) => {
            for f in d.fields.iter().rev() {
                stack.push((f.ty, false));
            }
        }
        CType::TaggedUnion(d) => {
            for v in d.variants.iter().rev() {
                if let Some(pid) = v.payload {
                    stack.push((pid, false));
                }
            }
        }
        CType::Prim(_) | CType::Enum(_) | CType::Opaque { .. } => {}
    }
}
