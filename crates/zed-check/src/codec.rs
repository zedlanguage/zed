//! Lossless codec protocol lattice (`CanonicalCodec > Codec > LossyCodec`),
//! push-pull invertibility tiers (`Bijective > Injective > FinitelyInvertible > Backlinked`),
//! `then` meet-class composition, base-byte offset remapping, and directional
//! `port via codec` checking (`R5-01b/codec-trait`, `design/03-03 §§3.7-3.8`).

#![forbid(unsafe_code)]

pub mod compose;
pub mod offset;
pub(crate) mod surface;

/// Checks port descriptors at typed codec attachments after staged inference.
pub fn check_staged_port_views(
    env: &mut crate::TypeEnv,
    ast: &zed_syntax::ast::AstArena,
    decls: &[zed_syntax::ast::DeclId],
    resolved: &zed_resolve::ResolvedUnit,
    interner: &mut zed_intern::Interner,
) {
    if !env.codec_facts.via.is_empty() {
        crate::ports_consume::check_unit_ports(env, ast, decls, resolved, interner);
    }
}

pub mod via;

use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::{TypeArena, TypeId, TypeNode};

pub use compose::{check_codec_class_requirement, compose_codec_chain, compose_codec_then};
pub use offset::{
    CodecDiagnosticPos, LayerOffsetMap, OffsetMapError, OffsetSegment, OffsetStack, OpenRuleFrame,
};
pub use via::{
    CheckedViaPort, PortStreamType, ViaViewCheck, check_port_via_codec, check_via_out_push,
};

/// Diagnostic code emitted for codec lattice, wire-type, or port-attachment violations.
pub const E_CODEC_CONTRACT: &str = "E_TYPE_MISMATCH";

/// Four push-pull invertibility tiers from `design/03-03 §3.7`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InvertibilityTier {
    /// Tier 1: closed-form bijection (`O(1)` pull, `O(1)` push; e.g. `CanonicalCodec`).
    Bijective,
    /// Tier 2: injective with analytic inverse or monotone `O(log n)` bisection (e.g. `Codec`).
    Injective,
    /// Tier 3: bounded finite preimage (`card(preimage) <= B`; e.g. stencil / tile window).
    FinitelyInvertible,
    /// Tier 4: unbounded or data-dependent preimage requiring secondary index (e.g. `LossyCodec`).
    Backlinked,
}

impl InvertibilityTier {
    /// Monotone lattice rank (`Bijective=3 > Injective=2 > FinitelyInvertible=1 > Backlinked=0`).
    #[must_use]
    pub const fn rank(self) -> u8 {
        match self {
            Self::Bijective => 3,
            Self::Injective => 2,
            Self::FinitelyInvertible => 1,
            Self::Backlinked => 0,
        }
    }

    /// Compositional lattice meet (weakest tier) for stacked edges (`design/03-03 §3.7`).
    #[must_use]
    pub const fn meet(self, other: Self) -> Self {
        if self.rank() <= other.rank() {
            self
        } else {
            other
        }
    }

    /// Returns `true` iff `self` is at least as strong as `required`.
    #[must_use]
    pub const fn satisfies(self, required: Self) -> bool {
        self.rank() >= required.rank()
    }

    /// Canonical surface atom tag matching `zed/prelude/codec.zed`.
    #[must_use]
    pub const fn as_atom(self) -> &'static str {
        match self {
            Self::Bijective => "#bijective",
            Self::Injective => "#injective",
            Self::FinitelyInvertible => "#finitelyInvertible",
            Self::Backlinked => "#backlinked",
        }
    }
}

/// Three codec protocol classes from `design/03-03 §3.8`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CodecClass {
    /// Obeys both `roundTrip` (`decode(encode(v)) == v`) and `canonical` (`encode(decode(w)) == w`).
    CanonicalCodec,
    /// Lossless codec obeying `roundTrip` (`decode(encode(v)) == v`).
    Codec,
    /// Lossy transformation without a lossless round-trip law (e.g. `utf8Text(onError: #replace)`).
    LossyCodec,
}

impl CodecClass {
    /// Monotone lattice rank (`CanonicalCodec=2 > Codec=1 > LossyCodec=0`).
    #[must_use]
    pub const fn rank(self) -> u8 {
        match self {
            Self::CanonicalCodec => 2,
            Self::Codec => 1,
            Self::LossyCodec => 0,
        }
    }

    /// Strict lattice meet for `c1.then(c2)` (`design/03-03 §3.8`):
    /// `CanonicalCodec ⊓ Codec = Codec`, `Codec ⊓ LossyCodec = LossyCodec`,
    /// `CanonicalCodec ⊓ LossyCodec = LossyCodec`.
    #[must_use]
    pub const fn meet(self, other: Self) -> Self {
        if self.rank() <= other.rank() {
            self
        } else {
            other
        }
    }

    /// Returns `true` iff `self` satisfies a context requiring `required`.
    #[must_use]
    pub const fn satisfies(self, required: Self) -> bool {
        self.rank() >= required.rank()
    }

    /// Returns `true` iff this class guarantees lossless `roundTrip` (`Codec` or `CanonicalCodec`).
    #[must_use]
    pub const fn is_lossless(self) -> bool {
        !matches!(self, Self::LossyCodec)
    }

    /// Returns `true` iff this class guarantees canonical bijective encoding.
    #[must_use]
    pub const fn is_canonical(self) -> bool {
        matches!(self, Self::CanonicalCodec)
    }

    /// Default push-pull invertibility tier implied by this codec class.
    #[must_use]
    pub const fn default_invertibility(self) -> InvertibilityTier {
        match self {
            Self::CanonicalCodec => InvertibilityTier::Bijective,
            Self::Codec => InvertibilityTier::Injective,
            Self::LossyCodec => InvertibilityTier::Backlinked,
        }
    }

    /// Surface protocol name matching `zed/prelude/codec.zed`.
    #[must_use]
    pub const fn as_surface_name(self) -> &'static str {
        match self {
            Self::CanonicalCodec => "CanonicalCodec",
            Self::Codec => "Codec",
            Self::LossyCodec => "LossyCodec",
        }
    }
}

/// Decoded stream count unit (`design/03-03 §3.8`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CodecCountUnit {
    /// Byte offsets `B` (`u8`, `char8`, `Bytes`).
    Bytes,
    /// UTF-16 code units (`char16`).
    Char16,
    /// Unicode scalar values (`char32`).
    Codepoint,
    /// Explicitly declared count unit `countedIn(u)`.
    Declared(SymId),
    /// Dimensionless item count `1`.
    Items,
}

impl CodecCountUnit {
    /// Infers the default stream count unit for `ty` in `arena`.
    #[must_use]
    pub fn infer(arena: &TypeArena, ty: TypeId) -> Self {
        if ty == arena.bytes_ty {
            return Self::Bytes;
        }
        if let Some(TypeNode::Int(dom)) = arena.get(ty)
            && let zed_domains::Interval::Range {
                lo: zed_domains::Bound::Finite(lo),
                hi: zed_domains::Bound::Finite(hi),
            } = dom.interval()
            && *lo == zed_num::Int::zero()
            && *hi == zed_num::Int::from(255)
        {
            return Self::Bytes;
        }
        Self::Items
    }
}

/// Static certification route discharging `Codec` / `CanonicalCodec` laws (`design/03-03 §3.8`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CodecProofRoute {
    /// Route 1: struct grammar emission-disjointness by construction.
    StructGrammarDisjoint,
    /// Route 2: stack induction across `c1.then(c2)`.
    StackInduction,
    /// Route 3: unit-checked prelude/library proof.
    PreludeLibraryProof,
    /// Route 4: pointwise ladder proof over `map` inverses.
    PointwiseMapInverse,
    /// Route 5: explicit user `proof` block.
    ExplicitProofBlock,
    /// Unproved / lossy transformation (can only certify [`CodecClass::LossyCodec`]).
    UnprovedLossy,
}

impl CodecProofRoute {
    /// Returns `true` iff this proof route can soundly certify `class`.
    #[must_use]
    pub const fn certifies(self, class: CodecClass) -> bool {
        match self {
            Self::UnprovedLossy => matches!(class, CodecClass::LossyCodec),
            Self::StructGrammarDisjoint
            | Self::StackInduction
            | Self::PreludeLibraryProof
            | Self::PointwiseMapInverse
            | Self::ExplicitProofBlock => true,
        }
    }
}

/// Compact `Copy` bitmask for the three fixed prelude codec failure atoms
/// (`#badEncoding`, `#syntaxError`, `#parseError`), enabling `O(1)` zero-allocation
/// error unioning along deep `then` chains.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct CodecErrorMask(u8);

impl CodecErrorMask {
    /// Empty failure set (infallible decode).
    pub const EMPTY: Self = Self(0);
    /// `#badEncoding(at: int, layer: Utf8String, why: Utf8String)`.
    pub const BAD_ENCODING: Self = Self(1 << 0);
    /// `#syntaxError(pos: int, expected: [Utf8String], open: [#open(rule: Utf8String, pos: int)])`.
    pub const SYNTAX_ERROR: Self = Self(1 << 1);
    /// `#parseError(pos: int, expected: [Utf8String], open: [#open(rule: Utf8String, pos: int)], msg: Utf8String)`.
    pub const PARSE_ERROR: Self = Self(1 << 2);
    /// All three fixed prelude decode failure atoms.
    pub const ALL: Self = Self(0b111);

    /// Bitwise union of two error masks.
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Returns `true` iff every bit in `flag` is present in `self`.
    #[must_use]
    pub const fn contains(self, flag: Self) -> bool {
        (self.0 & flag.0) == flag.0
    }

    /// Returns `true` iff no standard decode failure bits are set.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    /// Maps a standard prelude failure atom name to its single-bit mask.
    #[must_use]
    pub fn from_atom_name(name: &str) -> Option<Self> {
        match name {
            "badEncoding" => Some(Self::BAD_ENCODING),
            "syntaxError" => Some(Self::SYNTAX_ERROR),
            "parseError" => Some(Self::PARSE_ERROR),
            _ => None,
        }
    }

    /// Interns all enabled standard failure atom tags into `out`.
    pub fn push_syms(self, interner: &mut Interner, out: &mut Vec<SymId>) {
        if self.contains(Self::BAD_ENCODING) {
            out.push(interner.intern("badEncoding"));
        }
        if self.contains(Self::SYNTAX_ERROR) {
            out.push(interner.intern("syntaxError"));
        }
        if self.contains(Self::PARSE_ERROR) {
            out.push(interner.intern("parseError"));
        }
    }
}

/// Returns `true` iff `sym` names one of the three fixed prelude codec failure atoms.
#[must_use]
pub fn is_standard_codec_failure_atom(interner: &Interner, sym: SymId) -> bool {
    interner
        .resolve(sym)
        .and_then(CodecErrorMask::from_atom_name)
        .is_some()
}

/// Interned [`TypeId`] shapes for the fixed prelude decode failure atoms (`design/03-03 §3.8`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodecFailureTypes {
    /// `#open(rule: Utf8String, pos: int)`.
    pub open_rule: TypeId,
    /// `#badEncoding(at: int, layer: Utf8String, why: Utf8String)`.
    pub bad_encoding: TypeId,
    /// `#syntaxError(pos: int, expected: [Utf8String], open: [#open(...)])`.
    pub syntax_error: TypeId,
    /// `#parseError(pos: int, expected: [Utf8String], open: [#open(...)], msg: Utf8String)`.
    pub parse_error: TypeId,
    /// Full union `#badEncoding(...) | #syntaxError(...) | #parseError(...)`.
    pub all: TypeId,
}

/// Builds the exact normative codec failure atom types inside `arena` (`design/03-03 §3.8`).
#[must_use]
pub fn build_codec_failure_types(
    arena: &mut TypeArena,
    interner: &mut Interner,
) -> CodecFailureTypes {
    let open_sym = interner.intern("open");
    let bad_sym = interner.intern("badEncoding");
    let syn_sym = interner.intern("syntaxError");
    let parse_sym = interner.intern("parseError");

    let int_ty = arena.int_ty;
    let str_ty = arena.str_ty;
    let str_arr = arena.array(str_ty);

    let open_payload = arena.tuple([str_ty, int_ty]);
    let open_rule = arena.atom_payload(open_sym, open_payload);
    let open_arr = arena.array(open_rule);

    let bad_payload = arena.tuple([int_ty, str_ty, str_ty]);
    let bad_encoding = arena.atom_payload(bad_sym, bad_payload);

    let syn_payload = arena.tuple([int_ty, str_arr, open_arr]);
    let syntax_error = arena.atom_payload(syn_sym, syn_payload);

    let parse_payload = arena.tuple([int_ty, str_arr, open_arr, str_ty]);
    let parse_error = arena.atom_payload(parse_sym, parse_payload);

    let all = arena.union([bad_encoding, syntax_error, parse_error]);
    CodecFailureTypes {
        open_rule,
        bad_encoding,
        syntax_error,
        parse_error,
        all,
    }
}

/// Static descriptor for a codec layer or composed `then` stack `Codec(W, V, E)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CodecSpec {
    /// Interned display name of the top-most codec layer.
    pub name: SymId,
    /// Codec protocol class (`CanonicalCodec > Codec > LossyCodec`).
    pub class: CodecClass,
    /// Push-pull invertibility tier (`Bijective > Injective > FinitelyInvertible > Backlinked`).
    pub invertibility: InvertibilityTier,
    /// Static law certification route.
    pub proof_route: CodecProofRoute,
    /// Wire input/output element type `W`.
    pub wire_ty: TypeId,
    /// Decoded value element type `V`.
    pub value_ty: TypeId,
    /// Union of decode failure atom types `E` (`arena.never` when infallible).
    pub error_ty: TypeId,
    /// Compact mask of fixed prelude failure atoms present in `E`.
    pub error_mask: CodecErrorMask,
    /// Optional non-standard failure atom tags (kept sorted & deduplicated).
    pub extra_error_atoms: Vec<SymId>,
    /// Count unit of the decoded value stream `V`.
    pub count_unit: CodecCountUnit,
    /// Number of atomic codec layers composed in this stack (`>= 1`).
    pub layer_count: u32,
    /// Source span of the codec declaration or composition site.
    pub span: Span,
}

impl CodecSpec {
    /// Constructs an infallible atomic single-layer codec descriptor with default
    /// invertibility and inferred count unit. Chain [`Self::with_errors`] for fallible codecs.
    #[must_use]
    pub fn new(
        name: SymId,
        class: CodecClass,
        proof_route: CodecProofRoute,
        wire_ty: TypeId,
        value_ty: TypeId,
        arena: &TypeArena,
        span: Span,
    ) -> Self {
        Self {
            name,
            class,
            invertibility: class.default_invertibility(),
            proof_route,
            wire_ty,
            value_ty,
            error_ty: arena.never,
            error_mask: CodecErrorMask::EMPTY,
            extra_error_atoms: Vec::new(),
            count_unit: CodecCountUnit::infer(arena, value_ty),
            layer_count: 1,
            span,
        }
    }

    /// Attaches decode failure union type `error_ty` and fixed failure mask `error_mask`.
    #[must_use]
    pub const fn with_errors(mut self, error_ty: TypeId, error_mask: CodecErrorMask) -> Self {
        self.error_ty = error_ty;
        self.error_mask = error_mask;
        self
    }

    /// Overrides the push-pull invertibility tier (e.g. `FinitelyInvertible`).
    #[must_use]
    pub const fn with_invertibility(mut self, tier: InvertibilityTier) -> Self {
        self.invertibility = tier;
        self
    }

    /// Overrides the decoded stream count unit (`design/03-03 §3.8`).
    #[must_use]
    pub const fn with_count_unit(mut self, unit: CodecCountUnit) -> Self {
        self.count_unit = unit;
        self
    }

    /// Adds a custom failure atom tag to `extra_error_atoms` while keeping it sorted.
    #[must_use]
    pub fn with_extra_error_atom(mut self, atom: SymId) -> Self {
        if let Err(pos) = self.extra_error_atoms.binary_search(&atom) {
            self.extra_error_atoms.insert(pos, atom);
        }
        self
    }

    /// Collects all decode failure atom symbols (standard mask + extra tags), sorted & deduplicated.
    #[must_use]
    pub fn all_error_atoms(&self, interner: &mut Interner) -> Vec<SymId> {
        let mut out = Vec::with_capacity(3 + self.extra_error_atoms.len());
        self.error_mask.push_syms(interner, &mut out);
        out.extend_from_slice(&self.extra_error_atoms);
        out.sort_unstable();
        out.dedup();
        out
    }
}
