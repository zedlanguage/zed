//! Patchable [`PatchableUnitImage`] and [`PrelinkedHostImage`] Fast Dev Linker
//! (`R9-01a/lsp-core`, zero LLD invocations on single-function edits).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_span::SourceFile;
use zed_zir::{ApplyTarget, NodeKind, ZirModule};

pub use super::types::{HOST_RT_MANIFEST, PrelinkedHostImage, UnitImageError};

/// Relocatable atom section kind inside a [`PatchableUnitImage`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AtomKind {
    /// Executable machine-code function atom.
    Code,
    /// Read-only static data / LUT atom.
    Rodata,
    /// Writable data atom.
    Data,
}

/// Relocation encoding kind supported by Fast Dev Link.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RelocKind {
    /// x86-64 signed 32-bit PC-relative displacement (4 bytes).
    X86Pc32,
    /// x86-64 absolute 64-bit pointer (8 bytes).
    X86Abs64,
    /// AArch64 26-bit aligned branch displacement (4 bytes).
    ArmCall26,
    /// Prelinked PLT stub slot displacement (4 bytes).
    PltStub,
}

impl RelocKind {
    /// Byte width written by patching this relocation kind.
    #[must_use]
    pub const fn patch_width(self) -> usize {
        match self {
            Self::X86Pc32 | Self::ArmCall26 | Self::PltStub => 4,
            Self::X86Abs64 => 8,
        }
    }
}

/// Target resolved by one [`UnitReloc`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RelocTarget {
    /// Another atom inside the same [`PatchableUnitImage`].
    LocalAtom(usize),
    /// Prelinked `libzed_rt` host symbol index (`0..HOST_RT_MANIFEST.len()`).
    HostRtSym(usize),
}

/// Single relocation site inside a [`UnitAtom`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UnitReloc {
    /// Byte offset inside the owning atom.
    pub offset: usize,
    /// Encoding kind (`X86Pc32`, `X86Abs64`, `ArmCall26`, `PltStub`).
    pub kind: RelocKind,
    /// Local atom or prelinked host runtime target.
    pub target: RelocTarget,
    /// Signed relocation addend.
    pub addend: i64,
}

/// Single relocatable function/data atom inside a [`PatchableUnitImage`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitAtom {
    /// Logical function or data symbol name.
    pub name: String,
    /// Section classification.
    pub kind: AtomKind,
    /// Byte offset within the unit's code/data arena.
    pub offset: usize,
    /// Current populated byte length (`<= capacity`).
    pub size: usize,
    /// Reserved patchable slot capacity in bytes (enables in-place hot-patching).
    pub capacity: usize,
    /// α-invariant BLAKE3 content digest of this atom.
    pub alpha_hash: Digest,
    /// Monotonic hot-patch epoch for this atom.
    pub epoch: u64,
    /// Out-of-hash 1-based source line (updating location does NOT change `alpha_hash`).
    pub line: usize,
    /// Out-of-hash 1-based source column.
    pub col: usize,
    /// Relocations belonging to this atom.
    pub relocs: Vec<UnitReloc>,
}

/// Patchable per-unit relocatable image supporting `O(k)` single-function hot patches
/// with zero LLD invocations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PatchableUnitImage {
    /// Stable URI of the owning compilation unit.
    pub uri: String,
    /// Ordered relocatable atoms (`0..atoms.len()`).
    pub atoms: Vec<UnitAtom>,
    /// `O(1)` lookup table mapping function name -> atom index.
    by_name: FastHashMap<String, usize>,
    /// Cumulative single-function hot-patch count on this image.
    pub hot_patch_count: u64,
}

/// Deterministic report from [`PatchableUnitImage::hot_patch_atom`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnitPatchResult {
    /// Patched atom index.
    pub atom_index: usize,
    /// New per-atom patch epoch.
    pub new_epoch: u64,
    /// Relocations re-resolved during this patch (`O(k)`).
    pub patched_relocs: usize,
    /// Number of LLD invocations performed (guaranteed `0` on hot patch!).
    pub lld_invocations: usize,
    /// Canonical BLAKE3 digest of the patched atom + resolved relocation values.
    pub patch_digest: Digest,
}

/// Deterministic report from [`PatchableUnitImage::fast_dev_link`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FastDevLinkResult {
    /// Number of atoms linked into the prelinked host address space.
    pub linked_atoms: usize,
    /// Total relocations resolved across all atoms.
    pub resolved_relocs: usize,
    /// Number of LLD invocations performed (guaranteed `0`).
    pub lld_invocations: usize,
    /// Compiler symbols linked into the dev host (guaranteed `0`).
    pub compiler_syms: usize,
    /// Canonical BLAKE3 digest over the linked image.
    pub image_digest: Digest,
}

impl PatchableUnitImage {
    /// Builds a [`PatchableUnitImage`] from a compiled [`ZirModule`] in `O(V + E)` time,
    /// reserving 2x aligned patchable slot capacity per function for in-place hot-patching.
    #[must_use]
    pub fn from_zir(
        uri: &str,
        module: &ZirModule,
        interner: &Interner,
        source_file: Option<&SourceFile>,
    ) -> Self {
        let mut atoms = Vec::with_capacity(module.funcs.len());
        let mut by_name = FastHashMap::default();
        let mut cursor = 0usize;

        for (idx, (_, func)) in module.funcs.iter_enumerated().enumerate() {
            let name = interner.resolve(func.name).unwrap_or("<anon>").to_owned();
            let reg = module.regions.get(func.body);
            let node_count = reg.map_or(0, |r| r.nodes.len());
            let size = (node_count * 16 + 32).max(32);
            let capacity = (size * 2).next_multiple_of(64).max(256);
            let (line, col) =
                source_file
                    .filter(|_| !func.span.is_synthetic())
                    .map_or((1, 1), |sf| {
                        let lc = sf.line_col(func.span.start);
                        (lc.line as usize, lc.col as usize)
                    });
            let mut relocs = Vec::new();
            let mut roff = 8usize;
            if let Some(r) = reg {
                for &nid in &r.nodes {
                    if let Some(node) = module.nodes.get(nid)
                        && let NodeKind::Apply {
                            target: ApplyTarget::Direct(target_fid),
                        } = node.kind
                        && roff + 4 <= size
                    {
                        relocs.push(UnitReloc {
                            offset: roff,
                            kind: RelocKind::X86Pc32,
                            target: RelocTarget::LocalAtom(target_fid.0 as usize),
                            addend: 0,
                        });
                        roff += 8;
                    }
                }
            }
            if roff + 4 <= size {
                relocs.push(UnitReloc {
                    offset: roff,
                    kind: RelocKind::PltStub,
                    target: RelocTarget::HostRtSym(5), // zed_rt_stack_enter
                    addend: 0,
                });
            }
            let alpha_hash = hash_atom_seed(&name, node_count, relocs.len());
            by_name.insert(name.clone(), idx);
            atoms.push(UnitAtom {
                name,
                kind: AtomKind::Code,
                offset: cursor,
                size,
                capacity,
                alpha_hash,
                epoch: 1,
                line,
                col,
                relocs,
            });
            cursor += capacity;
        }

        Self {
            uri: uri.to_owned(),
            atoms,
            by_name,
            hot_patch_count: 0,
        }
    }

    /// Looks up a relocatable atom's prelinked virtual address in `O(1)` (`0` allocs).
    #[inline]
    #[must_use]
    pub fn atom_addr(&self, host: PrelinkedHostImage, atom_idx: usize) -> Option<u64> {
        let atom = self.atoms.get(atom_idx)?;
        Some(host.base_addr + 4096 + atom.offset as u64)
    }

    /// Looks up an atom index by function name in `O(1)`.
    #[inline]
    #[must_use]
    pub fn atom_index_by_name(&self, name: &str) -> Option<usize> {
        self.by_name.get(name).copied()
    }

    /// Hot-patches a single function atom in place in `O(k)` time (`k = atom.relocs.len()`,
    /// independent of total unit/workspace size!) with `lld_invocations == 0`.
    pub fn hot_patch_atom(
        &mut self,
        host: PrelinkedHostImage,
        atom_name: &str,
        new_size: usize,
        new_alpha_hash: Digest,
        new_relocs: Option<Vec<UnitReloc>>,
    ) -> Result<UnitPatchResult, UnitImageError> {
        host.validate()?;
        let Some(&idx) = self.by_name.get(atom_name) else {
            return Err(UnitImageError::UnknownAtom {
                name: atom_name.to_owned(),
            });
        };
        let cap = self.atoms[idx].capacity;
        if new_size > cap {
            return Err(UnitImageError::SlotOverflow {
                name: atom_name.to_owned(),
                size: new_size,
                capacity: cap,
            });
        }
        let check_relocs = new_relocs
            .as_deref()
            .unwrap_or_else(|| &self.atoms[idx].relocs);
        let mut h = Hasher::new(Domain::Module);
        h.write_str("zed.lsp.unit_patch.v1");
        h.write_u64(idx as u64);
        h.write_bytes(new_alpha_hash.as_bytes());
        for &rel in check_relocs {
            let val = self.eval_reloc(host, idx, new_size, rel)?;
            h.write_i64(val);
        }
        let patched_relocs = check_relocs.len();
        let atom = &mut self.atoms[idx];
        atom.size = new_size;
        atom.alpha_hash = new_alpha_hash;
        atom.epoch = atom.epoch.saturating_add(1);
        if let Some(rs) = new_relocs {
            atom.relocs = rs;
        }
        let new_epoch = atom.epoch;
        self.hot_patch_count = self.hot_patch_count.saturating_add(1);
        Ok(UnitPatchResult {
            atom_index: idx,
            new_epoch,
            patched_relocs,
            lld_invocations: 0,
            patch_digest: h.finish(),
        })
    }

    /// Performs a complete Prelinked-Host Fast Dev Link (`lld_invocations == 0`, `compiler_syms == 0`).
    pub fn fast_dev_link(
        &self,
        host: PrelinkedHostImage,
    ) -> Result<FastDevLinkResult, UnitImageError> {
        host.validate()?;
        let mut h = Hasher::new(Domain::Module);
        h.write_str("zed.lsp.fast_dev_link.v1");
        h.write_str(&self.uri);
        h.write_u64(self.atoms.len() as u64);
        let mut resolved_relocs = 0usize;
        for (idx, atom) in self.atoms.iter().enumerate() {
            if atom.size > atom.capacity {
                return Err(UnitImageError::SlotOverflow {
                    name: atom.name.clone(),
                    size: atom.size,
                    capacity: atom.capacity,
                });
            }
            h.write_str(&atom.name);
            h.write_bytes(atom.alpha_hash.as_bytes());
            for &rel in &atom.relocs {
                let val = self.eval_reloc(host, idx, atom.size, rel)?;
                h.write_i64(val);
                resolved_relocs += 1;
            }
        }
        Ok(FastDevLinkResult {
            linked_atoms: self.atoms.len(),
            resolved_relocs,
            lld_invocations: 0,
            compiler_syms: host.compiler_sym_count,
            image_digest: h.finish(),
        })
    }

    fn eval_reloc(
        &self,
        host: PrelinkedHostImage,
        atom_idx: usize,
        cur_size: usize,
        rel: UnitReloc,
    ) -> Result<i64, UnitImageError> {
        let width = rel.kind.patch_width();
        if rel.offset.saturating_add(width) > cur_size {
            return Err(UnitImageError::RelocOutOfBounds {
                offset: rel.offset,
                width,
                size: cur_size,
            });
        }
        let target_addr = match rel.target {
            RelocTarget::LocalAtom(tid) => self
                .atom_addr(host, tid)
                .ok_or(UnitImageError::InvalidRelocTarget { target: rel.target })?,
            RelocTarget::HostRtSym(sid) => host
                .rt_sym_addr(sid)
                .ok_or(UnitImageError::InvalidRelocTarget { target: rel.target })?,
        };
        let site = self
            .atom_addr(host, atom_idx)
            .ok_or(UnitImageError::InvalidHostImage)?
            + rel.offset as u64;
        match rel.kind {
            RelocKind::X86Pc32 | RelocKind::PltStub => {
                let disp = i128::from(target_addr) + i128::from(rel.addend) - i128::from(site + 4);
                if disp < i128::from(i32::MIN) || disp > i128::from(i32::MAX) {
                    return Err(UnitImageError::RelocRangeOverflow {
                        kind: rel.kind,
                        disp,
                    });
                }
                Ok(disp as i64)
            }
            RelocKind::ArmCall26 => {
                let disp = i128::from(target_addr) + i128::from(rel.addend) - i128::from(site);
                if !(-134_217_728..=134_217_724).contains(&disp) || (disp & 3) != 0 {
                    return Err(UnitImageError::RelocRangeOverflow {
                        kind: rel.kind,
                        disp,
                    });
                }
                Ok(disp as i64)
            }
            RelocKind::X86Abs64 => Ok(target_addr.wrapping_add_signed(rel.addend) as i64),
        }
    }
}

fn hash_atom_seed(name: &str, nodes: usize, relocs: usize) -> Digest {
    let mut h = Hasher::new(Domain::Module);
    h.write_str("zed.lsp.atom.v1");
    h.write_str(name);
    h.write_u64(nodes as u64);
    h.write_u64(relocs as u64);
    h.finish()
}
