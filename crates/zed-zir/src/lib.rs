//! Canonical flat-arena RVSDG intermediate representation (`ZirModule`),
//! explicit [`EdgeFact`] annotations, α-invariant BLAKE3 content addressing,
//! iterative structural validation, lossless text/binary codecs, and static
//! memory ownership planning.

/// Scoped RVSDG builder for constructing valid flat-arena [`ZirModule`] graphs.
pub mod builder;
/// Versioned binary encoder and bounds-checked iterative decoder.
pub mod codec_bin;
mod codec_bin_dec;
mod codec_bin_dec_nodes;
mod codec_bin_dec_reader;
mod codec_bin_nodes;
/// Deterministic lossless S-expression text encoder and streaming parser.
pub mod codec_text;
mod codec_text_lex;
mod codec_text_ops;
mod codec_text_parse;
mod codec_text_parse_nodes;
/// Typed structural validation and codec error enums.
pub mod error;
/// Explicit edge facts ([`EdgeFact`], [`ZirType`], [`DomainSummary`], [`AliasClass`], [`Purity`], [`CostHint`]).
pub mod facts;
/// Iterative `O(V + E)` α-invariant BLAKE3 content addressing.
pub mod hash;
mod hash_facts;
mod hash_region;
/// Compact `Copy` handles and flat-arena RVSDG IR types.
pub mod ir;
mod ir_ops;
/// Human-readable pretty-printer, summary formatter, and round-trip parser facade.
pub mod pretty;
/// Static last-use memory planning stub and backwards-compatible [`ZirGraph`] surface.
pub mod rc_plan;
/// Iterative `O((V + E) log V)` structural, acyclicity, arity, and dominance validator.
pub mod validate;
mod validate_arity;
mod validate_scope;

pub use builder::{ModuleBuilder, ParamSpec};
pub use codec_bin::{
    BINARY_FLAGS_FULL, BINARY_MAGIC, BINARY_VERSION, decode_binary, encode_binary,
};
pub use codec_text::{TEXT_FORMAT_VERSION, decode_text, encode_text};
pub use error::{CodecError, ZirError};
pub use facts::{
    AliasClass, Congruence, CostHint, DomainSummary, EdgeFact, FactAddress, IntInterval, Purity,
    ZirType,
};
pub use hash::{alpha_hash_func, alpha_hash_module, alpha_hash_region};
pub use ir::{
    ApplyTarget, ConstId, ConstVal, ElseArm, FuncDef, FuncId, IdSpan, Node, NodeId, NodeKind,
    PortOp, PrimArity, PrimOp, Region, RegionId, RegionKind, ValueDef, ValueId, ValueOrigin,
    ZirModule,
};
pub use pretty::{format_module, format_summary, parse_module};
pub use rc_plan::{MemoryPlan, OwnershipMode, ZirGraph, ZirNode, ZirOp, ZirRegion};
pub use validate::validate_module;
