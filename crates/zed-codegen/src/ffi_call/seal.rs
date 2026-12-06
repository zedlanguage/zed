//! Sealed Object Boundary local-binding symbol allowlist auditor and host-path
//! leak verifier (`design/05-04 §1.4`, `design/05-06 §9.1(4)`, `R7-03a/foreign-call`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use object::{Object, ObjectSymbol, SymbolFlags, elf};
use zed_hash::{Digest, Domain, FastHashSet, Hasher};

use crate::obj_emit::COMPILER_SYMBOL_DENYLIST;

use super::elf_note::extract_elf_rpaths;
use super::error::FfiCallError;
pub use super::seal_paths::audit_link_plan_paths;
use super::seal_paths::audit_rpath_list;

/// Framed BLAKE3 domain tag for [`compute_sealed_boundary_digest`].
pub const SEALED_BOUNDARY_HASH_DOMAIN: &str = "zed.codegen.ffi_call.sealed_boundary.v1";

/// Runtime symbol prefixes that MUST be localized to `STB_LOCAL` before linking
/// foreign code (`design/05-04 §1.4(2)`).
pub const RUNTIME_OWNED_PREFIXES: &[&str] = &["zed_rt_", "zed_aot_", "__zed_rt_"];

/// ELF symbol binding class (`STB_LOCAL`, `STB_GLOBAL`, `STB_WEAK`, or other).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SymbolBinding {
    /// Local binding (`STB_LOCAL`): strictly private to the sealed relocatable object.
    Local,
    /// Global binding (`STB_GLOBAL`): participates in cross-object linking.
    Global,
    /// Weak binding (`STB_WEAK`): interposable / overridable symbol (rejected by default).
    Weak,
    /// Non-standard OS/processor-specific binding.
    Other(u8),
}

impl SymbolBinding {
    /// Stable discriminant tag for BLAKE3 digests.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Local => 1,
            Self::Global => 2,
            Self::Weak => 3,
            Self::Other(_) => 4,
        }
    }
}

/// ELF symbol visibility class (`STV_DEFAULT`, `STV_INTERNAL`, `STV_HIDDEN`, `STV_PROTECTED`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SymbolVisibility {
    /// Default external visibility (`STV_DEFAULT`).
    Default,
    /// Internal visibility (`STV_INTERNAL`).
    Internal,
    /// Hidden visibility (`STV_HIDDEN`, still weaker than `STB_LOCAL`).
    Hidden,
    /// Protected visibility (`STV_PROTECTED`).
    Protected,
}

impl SymbolVisibility {
    /// Stable discriminant tag for BLAKE3 digests.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Default => 0,
            Self::Internal => 1,
            Self::Hidden => 2,
            Self::Protected => 3,
        }
    }
}

/// Format-neutral symbol table record audited by [`audit_sealed_object_symbols`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ObjectSymbolRecord {
    /// Raw symbol name.
    pub name: String,
    /// Symbol binding (`Local`, `Global`, `Weak`, `Other`).
    pub binding: SymbolBinding,
    /// Symbol visibility (`Default`, `Hidden`, etc.).
    pub visibility: SymbolVisibility,
    /// `true` iff defined in a section of this object (`false` iff `SHN_UNDEF` import).
    pub is_defined: bool,
}

/// Exact Sealed Object Boundary allowlist policy (`design/05-04 §1.4(2)`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SealedBoundaryPolicy {
    /// Exact permitted defined global exports (`@export("c")` and optional `main`).
    pub allowed_exports: BTreeSet<String>,
    /// Permitted undefined global `@foreign` symbols declared by the package.
    pub allowed_foreign_imports: BTreeSet<String>,
    /// Permitted fixed OS ABI undefined symbols (e.g. `malloc`, `free`, `abort`, `memcpy`).
    pub fixed_os_abi_imports: BTreeSet<String>,
    /// Explicit undefined non-runtime weak OS import symbols allowed (empty by default;
    /// defined weak symbols are always rejected).
    pub allowed_weak_os_symbols: BTreeSet<String>,
    /// When `true`, every symbol in `allowed_exports` MUST appear as a defined global.
    pub require_all_exports: bool,
}

impl SealedBoundaryPolicy {
    /// Creates a policy pre-populated with minimal fixed C/POSIX OS ABI undefined imports.
    #[must_use]
    pub fn with_standard_os_abi(
        exports: impl IntoIterator<Item = String>,
        foreign_imports: impl IntoIterator<Item = String>,
    ) -> Self {
        let fixed_os_abi_imports = [
            "abort", "calloc", "free", "malloc", "memcmp", "memcpy", "memmove", "memset",
            "realloc", "strlen",
        ]
        .into_iter()
        .map(ToOwned::to_owned)
        .collect();
        Self {
            allowed_exports: exports.into_iter().collect(),
            allowed_foreign_imports: foreign_imports.into_iter().collect(),
            fixed_os_abi_imports,
            allowed_weak_os_symbols: BTreeSet::new(),
            require_all_exports: true,
        }
    }
}

/// Certified summary emitted when an object passes Sealed Object Boundary auditing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedBoundaryReport {
    /// Sorted list of verified defined global exports.
    pub verified_exports: Vec<String>,
    /// Sorted list of verified undefined global imports (`@foreign ∪ fixed_os_abi`).
    pub verified_imports: Vec<String>,
    /// Count of verified `STB_LOCAL` internal/runtime symbols.
    pub localized_internal_count: usize,
    /// Framed BLAKE3 digest of the verified sealed symbol table.
    pub digest: Digest,
}

/// Extracts [`ObjectSymbolRecord`] entries from raw ELF relocatable `.o` or linked binary bytes.
pub fn extract_elf_symbol_records(
    elf_bytes: &[u8],
) -> Result<Vec<ObjectSymbolRecord>, FfiCallError> {
    let file = match object::File::parse(elf_bytes) {
        Ok(f) => f,
        Err(err) => return Err(FfiCallError::ElfFormat(err.to_string())),
    };
    let mut out = Vec::new();
    for sym in file.symbols().chain(file.dynamic_symbols()) {
        let name = match sym.name() {
            Ok(n) => n,
            Err(err) => return Err(FfiCallError::ElfFormat(err.to_string())),
        };
        if name.is_empty() {
            continue;
        }
        let (binding, visibility) = match sym.flags() {
            SymbolFlags::Elf { st_info, st_other } => {
                let bind = match st_info.st_bind() {
                    elf::STB_LOCAL => SymbolBinding::Local,
                    elf::STB_GLOBAL => SymbolBinding::Global,
                    elf::STB_WEAK => SymbolBinding::Weak,
                    other => SymbolBinding::Other(other.0),
                };
                let vis = match st_other.visibility() {
                    elf::STV_INTERNAL => SymbolVisibility::Internal,
                    elf::STV_HIDDEN => SymbolVisibility::Hidden,
                    elf::STV_PROTECTED => SymbolVisibility::Protected,
                    _ => SymbolVisibility::Default,
                };
                (bind, vis)
            }
            _ => {
                let bind = if sym.is_weak() {
                    SymbolBinding::Weak
                } else if sym.is_local() {
                    SymbolBinding::Local
                } else {
                    SymbolBinding::Global
                };
                (bind, SymbolVisibility::Default)
            }
        };
        out.push(ObjectSymbolRecord {
            name: name.to_owned(),
            binding,
            visibility,
            is_defined: !sym.is_undefined(),
        });
    }
    Ok(out)
}

type PolicySets<'a> = (
    FastHashSet<&'a str>,
    FastHashSet<&'a str>,
    FastHashSet<&'a str>,
);

fn build_policy_sets(policy: &SealedBoundaryPolicy) -> PolicySets<'_> {
    let mut allowed_exports =
        FastHashSet::with_capacity_and_hasher(policy.allowed_exports.len(), Default::default());
    for s in &policy.allowed_exports {
        allowed_exports.insert(s.as_str());
    }
    let imp_cap = policy.allowed_foreign_imports.len() + policy.fixed_os_abi_imports.len();
    let mut allowed_imports = FastHashSet::with_capacity_and_hasher(imp_cap, Default::default());
    for s in &policy.allowed_foreign_imports {
        allowed_imports.insert(s.as_str());
    }
    for s in &policy.fixed_os_abi_imports {
        allowed_imports.insert(s.as_str());
    }
    let mut allowed_weak = FastHashSet::with_capacity_and_hasher(
        policy.allowed_weak_os_symbols.len(),
        Default::default(),
    );
    for s in &policy.allowed_weak_os_symbols {
        allowed_weak.insert(s.as_str());
    }
    (allowed_exports, allowed_imports, allowed_weak)
}

/// Audits `symbols` against `policy` under the Sealed Object Boundary rules
/// (`defined_global == @export("c")`, `undefined_global ⊆ @foreign ∪ fixed_os_abi`,
/// `zed_rt_*` strictly `STB_LOCAL`, zero weak overrides, zero compiler symbols).
pub fn audit_sealed_object_symbols(
    symbols: &[ObjectSymbolRecord],
    policy: &SealedBoundaryPolicy,
) -> Result<SealedBoundaryReport, FfiCallError> {
    let (allowed_exports, allowed_imports, allowed_weak) = build_policy_sets(policy);
    let mut exports: FastHashSet<&str> =
        FastHashSet::with_capacity_and_hasher(policy.allowed_exports.len(), Default::default());
    let mut imports: FastHashSet<&str> = FastHashSet::with_capacity_and_hasher(
        policy.allowed_foreign_imports.len(),
        Default::default(),
    );
    let mut localized_internal_count = 0usize;

    for sym in symbols {
        check_no_compiler_symbol(&sym.name)?;
        match sym.binding {
            SymbolBinding::Local => {
                localized_internal_count += 1;
            }
            SymbolBinding::Weak => {
                if is_runtime_owned_symbol(&sym.name) {
                    return Err(FfiCallError::UnlocalizedRuntimeSymbol {
                        symbol: sym.name.clone(),
                    });
                }
                if sym.is_defined || !allowed_weak.contains(sym.name.as_str()) {
                    return Err(FfiCallError::WeakSymbolOverride {
                        symbol: sym.name.clone(),
                    });
                }
                imports.insert(sym.name.as_str());
            }
            SymbolBinding::Other(_) => {
                return Err(FfiCallError::WeakSymbolOverride {
                    symbol: sym.name.clone(),
                });
            }
            SymbolBinding::Global => {
                audit_global_symbol(
                    sym,
                    &allowed_exports,
                    &allowed_imports,
                    &mut exports,
                    &mut imports,
                )?;
            }
        }
    }

    if policy.require_all_exports {
        for req in &policy.allowed_exports {
            if !exports.contains(req.as_str()) {
                return Err(FfiCallError::MissingRequiredExport {
                    symbol: req.clone(),
                });
            }
        }
    }

    let mut verified_exports: Vec<String> = exports.into_iter().map(ToOwned::to_owned).collect();
    verified_exports.sort_unstable();
    let mut verified_imports: Vec<String> = imports.into_iter().map(ToOwned::to_owned).collect();
    verified_imports.sort_unstable();
    let digest = compute_sealed_boundary_digest(
        &verified_exports,
        &verified_imports,
        localized_internal_count,
    );
    Ok(SealedBoundaryReport {
        verified_exports,
        verified_imports,
        localized_internal_count,
        digest,
    })
}

fn check_no_compiler_symbol(name: &str) -> Result<(), FfiCallError> {
    let hay = name.as_bytes();
    for bad in COMPILER_SYMBOL_DENYLIST {
        if contains_ascii_ci(hay, bad.as_bytes()) {
            return Err(FfiCallError::CompilerSymbolLeak {
                symbol: name.to_owned(),
            });
        }
    }
    Ok(())
}

fn contains_ascii_ci(haystack: &[u8], needle_lower: &[u8]) -> bool {
    let n = needle_lower.len();
    if n == 0 || n > haystack.len() {
        return false;
    }
    let first = needle_lower[0];
    for start in 0..=(haystack.len() - n) {
        if haystack[start].to_ascii_lowercase() != first {
            continue;
        }
        if haystack[start..start + n]
            .iter()
            .zip(needle_lower.iter())
            .all(|(&a, &b)| a.to_ascii_lowercase() == b)
        {
            return true;
        }
    }
    false
}

fn is_runtime_owned_symbol(name: &str) -> bool {
    RUNTIME_OWNED_PREFIXES
        .iter()
        .any(|prefix| name.starts_with(prefix))
}

fn audit_global_symbol<'a>(
    sym: &'a ObjectSymbolRecord,
    allowed_exports: &FastHashSet<&str>,
    allowed_imports: &FastHashSet<&str>,
    exports: &mut FastHashSet<&'a str>,
    imports: &mut FastHashSet<&'a str>,
) -> Result<(), FfiCallError> {
    if sym.is_defined {
        if is_runtime_owned_symbol(&sym.name) {
            return Err(FfiCallError::UnlocalizedRuntimeSymbol {
                symbol: sym.name.clone(),
            });
        }
        if !allowed_exports.contains(sym.name.as_str()) {
            if matches!(
                sym.visibility,
                SymbolVisibility::Hidden | SymbolVisibility::Internal
            ) {
                return Err(FfiCallError::InsufficientLocalization {
                    symbol: sym.name.clone(),
                });
            }
            return Err(FfiCallError::UnexpectedGlobalExport {
                symbol: sym.name.clone(),
            });
        }
        exports.insert(sym.name.as_str());
    } else {
        if is_runtime_owned_symbol(&sym.name) {
            return Err(FfiCallError::UnlocalizedRuntimeSymbol {
                symbol: sym.name.clone(),
            });
        }
        if !allowed_imports.contains(sym.name.as_str()) {
            return Err(FfiCallError::UndeclaredImportSymbol {
                symbol: sym.name.clone(),
            });
        }
        imports.insert(sym.name.as_str());
    }
    Ok(())
}

/// Parses raw ELF bytes, audits all static/dynamic symbols against `policy`,
/// and verifies any embedded `DT_RPATH` / `DT_RUNPATH` entries contain zero
/// leaked host filesystem paths.
pub fn audit_sealed_elf_bytes(
    elf_bytes: &[u8],
    policy: &SealedBoundaryPolicy,
) -> Result<SealedBoundaryReport, FfiCallError> {
    let symbols = extract_elf_symbol_records(elf_bytes)?;
    let rpaths = extract_elf_rpaths(elf_bytes)?;
    for rp in &rpaths {
        audit_rpath_list(rp, rp)?;
    }
    audit_sealed_object_symbols(&symbols, policy)
}

/// Computes a deterministic framed BLAKE3 digest of a verified sealed boundary report.
#[must_use]
pub fn compute_sealed_boundary_digest(
    exports: &[String],
    imports: &[String],
    localized_internal_count: usize,
) -> Digest {
    let mut h = Hasher::new(Domain::Module);
    h.write_str(SEALED_BOUNDARY_HASH_DOMAIN);
    h.write_u64(exports.len() as u64);
    for e in exports {
        h.write_str(e);
    }
    h.write_u64(imports.len() as u64);
    for i in imports {
        h.write_str(i);
    }
    h.write_u64(localized_internal_count as u64);
    h.finish()
}
