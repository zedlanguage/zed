//! Canonical ZIR metadata side-tables for production linear-algebra kernel
//! lowering (`R6-02a/linalg-lower`) and surface automatic/symbolic
//! differentiation (`R6-02b/{sym-expr,fwd-jvp,rev-vjp,ad-verify}`).

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, Id};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};

use crate::builder::ModuleBuilder;
use crate::error::ZirError;
use crate::ir::{FuncId, ZirModule};
use crate::layout::{LayoutSwizzle, ZirLayout};

/// Structured matrix family tag for native linalg codegen dispatch (`R6-02a`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ZirStructuredKind {
    /// Diagonal `n x n` matrix stored as its `n`-element diagonal vector.
    Diagonal,
    /// Upper-triangular `n x n` matrix (`a[i][j] == 0` for `i > j`).
    UpperTriangular,
    /// Lower-triangular `n x n` matrix (`a[i][j] == 0` for `i < j`).
    LowerTriangular,
    /// Symmetric `n x n` matrix (`a[i][j] == a[j][i]`).
    Symmetric,
}

impl ZirStructuredKind {
    /// Compact canonical discriminator tag for hashing.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Diagonal => 1,
            Self::UpperTriangular => 2,
            Self::LowerTriangular => 3,
            Self::Symmetric => 4,
        }
    }
}

/// Linear-algebra kernel operation lowered directly via `zed-codegen/src/linalg/`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZirLinalgOp {
    /// Dense 2D `f64` matrix multiplication `C = A * B`, optionally with static dims and GF(2) swizzle.
    MatmulDense {
        /// Optional static row count `M`.
        m: Option<usize>,
        /// Optional static inner contraction dimension `K`.
        k: Option<usize>,
        /// Optional static column count `N`.
        n: Option<usize>,
        /// Optional verified GF(2) bank-conflict-free swizzle attached to the operand layout.
        swizzle: Option<LayoutSwizzle>,
    },
    /// Batched 3D `f64` matrix multiplication `C[b] = A[b] * B[b]`.
    MatmulBatched {
        /// Optional static batch count `B`.
        batch: Option<usize>,
        /// Optional static row count `M`.
        m: Option<usize>,
        /// Optional static inner contraction dimension `K`.
        k: Option<usize>,
        /// Optional static column count `N`.
        n: Option<usize>,
    },
    /// Structured matrix-matrix multiplication (`Diagonal`/`UpperTriangular`/`LowerTriangular`/`Symmetric`).
    MatmulStructured {
        /// Matrix structure family.
        kind: ZirStructuredKind,
        /// Optional static square dimension `N`.
        n: Option<usize>,
        /// Optional static RHS column count `P`.
        rhs_cols: Option<usize>,
    },
    /// Dense matrix-vector product `y = A * x`.
    MatvecDense {
        /// Optional static row count `M`.
        m: Option<usize>,
        /// Optional static column count `K`.
        k: Option<usize>,
    },
    /// Structured matrix-vector product (`Diagonal`/`UpperTriangular`/`LowerTriangular`/`Symmetric`).
    MatvecStructured {
        /// Matrix structure family.
        kind: ZirStructuredKind,
        /// Optional static square dimension `N`.
        n: Option<usize>,
    },
    /// Vector dot product `sum_k a[k] * b[k]`.
    Dot {
        /// Optional static vector length `K`.
        k: Option<usize>,
    },
    /// Outer product `C[i][j] = a[i] * b[j]`.
    Outer {
        /// Optional static left length `M`.
        m: Option<usize>,
        /// Optional static right length `N`.
        n: Option<usize>,
    },
    /// 3D cross product `cross3(a, b)`.
    Cross3,
    /// 7D octonionic cross product `cross7(a, b)`.
    Cross7,
    /// Dense linear system solver `solve(a, b)` via partial-pivoting Gaussian elimination.
    Solve,
    /// Dense matrix inverse `inv(a)` via partial-pivoting Gauss-Jordan elimination.
    Inv,
}

/// Function-level tag binding a top-level [`FuncId`] to a native Cranelift linalg kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZirLinalgTag {
    /// Target function lowered directly into `zed-codegen/src/linalg/`.
    pub func: FuncId,
    /// Linear-algebra kernel operation and optional static dimensions/swizzle.
    pub op: ZirLinalgOp,
    /// Optional hierarchical ZIR layout facet attached at the call site.
    pub layout: Option<ZirLayout>,
    /// Interned `#dimensionMismatch` atom symbol for exact error-atom parity.
    pub dim_mismatch_atom: SymId,
    /// Interned `#singularMatrix` atom symbol for exact error-atom parity.
    pub singular_atom: SymId,
}

/// Automatic or symbolic differentiation transform kind recorded in [`ZirAdSite`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ZirAdKind {
    /// Forward-mode Jacobian-vector product (`jvp`).
    Jvp,
    /// Reverse-mode vector-Jacobian product (`vjp`).
    Vjp,
    /// Reverse-mode scalar gradient (`grad` / `gradient`).
    Grad,
    /// Forward-over-reverse Hessian-vector product (`hvp`).
    Hvp,
    /// Symbolic derivative (`diff` / `derivative`).
    SymDiff,
    /// Symbolic algebraic simplification (`simplify`).
    SymSimplify,
    /// Symbolic polynomial expansion (`expand`).
    SymExpand,
    /// Symbolic indefinite antiderivative (`integral`).
    SymIntegral,
    /// Boolean / bit-word negation normal form (`nnf`).
    SymNnf,
    /// Boolean / bit-word algebraic normal form (`anf`).
    SymAnf,
    /// Boolean / bit-word disjunctive normal form (`dnf`).
    SymDnf,
    /// Boolean / bit-word conjunctive normal form (`cnf`).
    SymCnf,
    /// Common-literal factoring (`collect`).
    SymCollect,
}

impl ZirAdKind {
    /// Compact canonical discriminator tag for hashing.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Jvp => 1,
            Self::Vjp => 2,
            Self::Grad => 3,
            Self::Hvp => 4,
            Self::SymDiff => 5,
            Self::SymSimplify => 6,
            Self::SymExpand => 7,
            Self::SymIntegral => 8,
            Self::SymNnf => 9,
            Self::SymAnf => 10,
            Self::SymDnf => 11,
            Self::SymCnf => 12,
            Self::SymCollect => 13,
        }
    }
}

/// Function-level metadata entry describing a synthesized or pending AD / symbolic function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZirAdSite {
    /// Synthesized (or pending stub) function representing this AD / symbolic transform.
    pub func: FuncId,
    /// Primal function differentiated or transformed.
    pub primal_func: FuncId,
    /// Transform kind (`Jvp`, `Vjp`, `Grad`, `Hvp`, `SymDiff`, `SymSimplify`, `SymExpand`).
    pub kind: ZirAdKind,
    /// Differentiated parameter axis for `SymDiff` (`0` by default).
    pub axis: usize,
    /// `true` when `laws: #reals` is enabled for floating-point symbolic algebraic rewrites.
    pub use_reals: bool,
    /// `true` when `kinks: #zero` is requested instead of fail-closed `#notDifferentiable`.
    pub kinks_zero: bool,
    /// Optional Revolve checkpoint budget (`checkpoints: k`).
    pub checkpoints: Option<usize>,
    /// Optional Revolve step count (`steps: n`) validated via `plan_revolve` + `simulate_revolve_plan`.
    pub steps: Option<usize>,
    /// `true` once the function body holds its finalized AD / symbolic ZIR graph.
    pub lowered: bool,
}

impl ModuleBuilder {
    /// Records a [`ZirLinalgTag`] on top-level function `tag.func`.
    pub fn record_linalg_tag(&mut self, tag: ZirLinalgTag) {
        self.module_mut().linalg_tags.push(tag);
    }

    /// Records a [`ZirAdSite`] describing a synthesized or pending AD / symbolic function.
    pub fn record_ad_site(&mut self, site: ZirAdSite) {
        self.module_mut().ad_sites.push(site);
    }

    /// Copies and remaps [`ZirModule::linalg_tags`] and [`ZirModule::ad_sites`] from
    /// `src` through dense function map `func_map`, deduplicating target `linalg_tags`.
    pub fn copy_linalg_ad_metadata(&mut self, src: &ZirModule, func_map: &[FuncId]) {
        let mut seen_linalg: zed_hash::FastHashSet<FuncId> =
            self.module().linalg_tags.iter().map(|t| t.func).collect();
        for tag in &src.linalg_tags {
            if let Some(&nf) = func_map.get(tag.func.index())
                && seen_linalg.insert(nf)
            {
                let mut cloned = tag.clone();
                cloned.func = nf;
                self.record_linalg_tag(cloned);
            }
        }
        let mut seen_ad: zed_hash::FastHashSet<FuncId> =
            self.module().ad_sites.iter().map(|s| s.func).collect();
        for site in &src.ad_sites {
            if let (Some(&nf), Some(&np)) = (
                func_map.get(site.func.index()),
                func_map.get(site.primal_func.index()),
            ) && seen_ad.insert(nf)
            {
                let mut cloned = site.clone();
                cloned.func = nf;
                cloned.primal_func = np;
                self.record_ad_site(cloned);
            }
        }
    }

    /// Copies module-level function/tier/FFI metadata tags verbatim from `src`.
    pub fn copy_module_tags(&mut self, src: &ZirModule) {
        let dst = self.module_mut();
        dst.cryptosafe_funcs = src.cryptosafe_funcs.clone();
        dst.memoized_funcs = src.memoized_funcs.clone();
        dst.cpu_tiers = src.cpu_tiers.clone();
        dst.tier_variants = src.tier_variants.clone();
        dst.foreign_imports = src.foreign_imports.clone();
        dst.c_exports = src.c_exports.clone();
    }
}

/// Validates all [`ZirModule::linalg_tags`] and [`ZirModule::ad_sites`] handles.
pub(crate) fn validate_linalg_ad_metadata(module: &ZirModule) -> Result<(), ZirError> {
    let fcount = module.funcs.len();
    let check_fid = |func: FuncId| -> Result<(), ZirError> {
        if func.index() >= fcount {
            return Err(ZirError::FuncOutOfBounds {
                func,
                count: fcount,
            });
        }
        Ok(())
    };
    for tag in &module.linalg_tags {
        check_fid(tag.func)?;
    }
    for site in &module.ad_sites {
        check_fid(site.func)?;
        check_fid(site.primal_func)?;
    }
    Ok(())
}

/// Mixes [`ZirModule::linalg_tags`] and [`ZirModule::ad_sites`] into the α-invariant
/// module digest (returns `base` unchanged when both tables are empty).
#[must_use]
pub(crate) fn mix_linalg_ad_digest(
    base: Digest,
    module: &ZirModule,
    interner: &Interner,
    func_digests: &DenseMap<FuncId, Digest>,
) -> Digest {
    if module.linalg_tags.is_empty() && module.ad_sites.is_empty() {
        return base;
    }
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(0xA8);
    h.write_digest(base);

    let mut linalg_entries: Vec<Digest> = Vec::with_capacity(module.linalg_tags.len());
    for tag in &module.linalg_tags {
        linalg_entries.push(hash_linalg_tag(tag, interner, func_digests));
    }
    linalg_entries.sort_unstable();
    h.write_u64(linalg_entries.len() as u64);
    for d in linalg_entries {
        h.write_digest(d);
    }

    let mut ad_entries: Vec<Digest> = Vec::with_capacity(module.ad_sites.len());
    for site in &module.ad_sites {
        ad_entries.push(hash_ad_site(site, func_digests));
    }
    ad_entries.sort_unstable();
    h.write_u64(ad_entries.len() as u64);
    for d in ad_entries {
        h.write_digest(d);
    }
    h.finish()
}

fn hash_linalg_tag(
    tag: &ZirLinalgTag,
    interner: &Interner,
    func_digests: &DenseMap<FuncId, Digest>,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(0x59);
    let fdig = func_digests.get(tag.func).copied();
    h.write_option(fdig.as_ref(), |h, &d| h.write_digest(d));
    hash_linalg_op(&mut h, &tag.op);
    h.write_option(tag.layout.as_ref(), |h, lay| h.write_digest(lay.digest()));
    h.write_str(interner.resolve_or_empty(tag.dim_mismatch_atom));
    h.write_str(interner.resolve_or_empty(tag.singular_atom));
    h.finish()
}

fn hash_opt_usize(h: &mut Hasher, v: Option<usize>) {
    h.write_option(v.as_ref(), |h, &n| h.write_u64(n as u64));
}

fn hash_linalg_op(h: &mut Hasher, op: &ZirLinalgOp) {
    match op {
        ZirLinalgOp::MatmulDense { m, k, n, swizzle } => {
            h.write_tag(1);
            hash_opt_usize(h, *m);
            hash_opt_usize(h, *k);
            hash_opt_usize(h, *n);
            h.write_option(swizzle.as_ref(), |h, sw| {
                h.write_tag(sw.width_bits);
                for &mask in &sw.basis_masks {
                    h.write_u64(mask);
                }
            });
        }
        ZirLinalgOp::MatmulBatched { batch, m, k, n } => {
            h.write_tag(2);
            hash_opt_usize(h, *batch);
            hash_opt_usize(h, *m);
            hash_opt_usize(h, *k);
            hash_opt_usize(h, *n);
        }
        ZirLinalgOp::MatmulStructured { kind, n, rhs_cols } => {
            h.write_tag(3);
            h.write_tag(kind.tag());
            hash_opt_usize(h, *n);
            hash_opt_usize(h, *rhs_cols);
        }
        ZirLinalgOp::MatvecDense { m, k } => {
            h.write_tag(4);
            hash_opt_usize(h, *m);
            hash_opt_usize(h, *k);
        }
        ZirLinalgOp::MatvecStructured { kind, n } => {
            h.write_tag(5);
            h.write_tag(kind.tag());
            hash_opt_usize(h, *n);
        }
        ZirLinalgOp::Dot { k } => {
            h.write_tag(6);
            hash_opt_usize(h, *k);
        }
        ZirLinalgOp::Outer { m, n } => {
            h.write_tag(7);
            hash_opt_usize(h, *m);
            hash_opt_usize(h, *n);
        }
        ZirLinalgOp::Cross3 => h.write_tag(8),
        ZirLinalgOp::Cross7 => h.write_tag(9),
        ZirLinalgOp::Solve => h.write_tag(10),
        ZirLinalgOp::Inv => h.write_tag(11),
    }
}

fn hash_ad_site(site: &ZirAdSite, func_digests: &DenseMap<FuncId, Digest>) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(0x5A);
    let fdig = func_digests.get(site.func).copied();
    let pdig = func_digests.get(site.primal_func).copied();
    h.write_option(fdig.as_ref(), |h, &d| h.write_digest(d));
    h.write_option(pdig.as_ref(), |h, &d| h.write_digest(d));
    h.write_tag(site.kind.tag());
    h.write_u64(site.axis as u64);
    h.write_bool(site.use_reals);
    h.write_bool(site.kinks_zero);
    hash_opt_usize(&mut h, site.checkpoints);
    hash_opt_usize(&mut h, site.steps);
    h.write_bool(site.lowered);
    h.finish()
}

/// Compacts and remaps [`ZirModule::linalg_tags`] and [`ZirModule::ad_sites`] across
/// [`crate::tree_shake_module`] and [`crate::contify_module`].
pub(crate) fn remap_linalg_ad_metadata(
    module: &ZirModule,
    func_remap: &[Option<FuncId>],
    out: &mut ZirModule,
) {
    for tag in &module.linalg_tags {
        if let Some(func) = func_remap.get(tag.func.index()).copied().flatten() {
            let mut cloned = tag.clone();
            cloned.func = func;
            out.linalg_tags.push(cloned);
        }
    }
    for site in &module.ad_sites {
        if let Some(func) = func_remap.get(site.func.index()).copied().flatten() {
            let primal_func = func_remap
                .get(site.primal_func.index())
                .copied()
                .flatten()
                .unwrap_or(func);
            let mut cloned = site.clone();
            cloned.func = func;
            cloned.primal_func = primal_func;
            out.ad_sites.push(cloned);
        }
    }
}

const AD_SPLICED_HELPER_SYM_BASE: u32 = 0x7800_0000;
const AD_SPLICED_HELPER_SYM_LIMIT: u32 = 0x7FFF_FFFF;

/// Returns a synthetic [`SymId`] cursor strictly above every prior spliced AD
/// helper symbol in `dst` and disjoint from interned user/prelude symbols.
#[must_use]
pub fn ad_helper_sym_seed(dst: &ZirModule) -> u32 {
    dst.funcs
        .iter_enumerated()
        .filter_map(|(_, f)| {
            (AD_SPLICED_HELPER_SYM_BASE..AD_SPLICED_HELPER_SYM_LIMIT)
                .contains(&f.name.0)
                .then_some(f.name.0)
        })
        .max()
        .unwrap_or(AD_SPLICED_HELPER_SYM_BASE)
        .saturating_add(1)
}
