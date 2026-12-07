//! Typed structural validation and codec error definitions for `zed-zir`.

use thiserror::Error;
use zed_intern::SymId;

use crate::facts::ValueRepr;
use crate::ir::{ConstId, FuncId, NodeId, RegionId, RegionKind, ValueId};

/// Structural validation errors for legacy [`crate::ZirGraph`] and canonical [`crate::ZirModule`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ZirError {
    /// Graph has no root region.
    #[error("ZIR graph has no root region")]
    EmptyGraph,
    /// A node references itself or a later node, violating topological DAG ordering.
    #[error("node {node:?} in region {region:?} has non-topological input {input:?}")]
    NonTopologicalInput {
        /// Enclosing region.
        region: RegionId,
        /// Offending node.
        node: NodeId,
        /// Invalid input reference.
        input: NodeId,
    },
    /// Region result handle is out of bounds.
    #[error("region {region:?} result {result:?} is out of bounds")]
    InvalidResult {
        /// Enclosing region.
        region: RegionId,
        /// Out-of-bounds result handle.
        result: NodeId,
    },
    /// Node arity does not match its operation.
    #[error("node {node:?} in region {region:?} expected {expected} inputs, got {got}")]
    ArityMismatch {
        /// Enclosing region.
        region: RegionId,
        /// Offending node.
        node: NodeId,
        /// Expected number of inputs.
        expected: usize,
        /// Actual number of inputs.
        got: usize,
    },
    /// Node output arity does not match its operation.
    #[error("node {node:?} in region {region:?} expected {expected} outputs, got {got}")]
    OutputArityMismatch {
        /// Enclosing region.
        region: RegionId,
        /// Offending node.
        node: NodeId,
        /// Expected number of outputs.
        expected: usize,
        /// Actual number of outputs.
        got: usize,
    },
    /// Region handle is out of bounds for the module region arena.
    #[error("region {region:?} is out of bounds (region count: {count})")]
    RegionOutOfBounds {
        /// Out-of-bounds region handle.
        region: RegionId,
        /// Total regions in the module.
        count: usize,
    },
    /// Node handle is out of bounds for the module node arena.
    #[error("node {node:?} is out of bounds (node count: {count})")]
    NodeOutOfBounds {
        /// Out-of-bounds node handle.
        node: NodeId,
        /// Total nodes in the module.
        count: usize,
    },
    /// Value handle is out of bounds for the module value arena.
    #[error("value {value:?} is out of bounds (value count: {count})")]
    ValueOutOfBounds {
        /// Out-of-bounds value handle.
        value: ValueId,
        /// Total values in the module.
        count: usize,
    },
    /// Function handle is out of bounds for the module function arena.
    #[error("function {func:?} is out of bounds (function count: {count})")]
    FuncOutOfBounds {
        /// Out-of-bounds function handle.
        func: FuncId,
        /// Total functions in the module.
        count: usize,
    },
    /// Constant handle is out of bounds for the module constant arena.
    #[error("constant {constant:?} is out of bounds (constant count: {count})")]
    ConstOutOfBounds {
        /// Out-of-bounds constant handle.
        constant: ConstId,
        /// Total constants in the module.
        count: usize,
    },
    /// Flat pool slice range exceeds pool bounds or overflows `u32`.
    #[error("{pool} range [{start}..+{len}] exceeds pool length {pool_len}")]
    PoolRangeOutOfBounds {
        /// Pool name.
        pool: &'static str,
        /// Start offset.
        start: u32,
        /// Slice length.
        len: u32,
        /// Actual length of the backing pool.
        pool_len: usize,
    },
    /// The parallel `edge_facts` table length does not equal the `values` arena length.
    #[error("edge_facts table length ({facts}) does not match values arena length ({values})")]
    EdgeFactTableMismatch {
        /// Number of values in the module.
        values: usize,
        /// Number of edge facts in the module.
        facts: usize,
    },
    /// The parallel `node_spans` table length does not equal the `nodes` arena length.
    #[error("node_spans table length ({spans}) does not match nodes arena length ({nodes})")]
    NodeSpanTableMismatch {
        /// Number of nodes in the module.
        nodes: usize,
        /// Number of spans in the module.
        spans: usize,
    },
    /// An [`crate::EdgeFact`] contains an invalid domain or region reference.
    #[error("invalid edge fact on {value:?}: {reason}")]
    InvalidEdgeFact {
        /// Value carrying the malformed fact.
        value: ValueId,
        /// Description of the violated invariant.
        reason: &'static str,
    },
    /// A [`crate::ValueKeyPath`] attachment violates structural keypath invariants.
    #[error("invalid keypath on {value:?}: {reason}")]
    InvalidKeyPath {
        /// Value carrying the malformed keypath attachment.
        value: ValueId,
        /// Description of the violated invariant.
        reason: &'static str,
    },
    /// A [`crate::NodeRemapInfo`] attachment violates remap or certificate invariants.
    #[error("invalid remap metadata on {node:?}: {reason}")]
    InvalidRemap {
        /// Node carrying the malformed remap attachment.
        node: NodeId,
        /// Description of the violated invariant.
        reason: &'static str,
    },
    /// A [`crate::ValueDdgRank`] attachment violates DDG rank or version-order invariants.
    #[error("invalid DDG rank on {value:?}: {reason}")]
    InvalidDdgRank {
        /// Value carrying the malformed DDG rank attachment.
        value: ValueId,
        /// Description of the violated invariant.
        reason: &'static str,
    },
    /// An attached specialized ZIR plan failed its domain validator.
    #[error("invalid attached {kind} at index {index}: {detail}")]
    InvalidAttachedPlan {
        /// Plan table kind (`theta_plan`, `frame_plan`, `patch_plan`, `splice_plan`, `stream_plan`).
        kind: &'static str,
        /// Zero-based index inside the module's plan vector.
        index: usize,
        /// Underlying plan validator error message.
        detail: String,
    },
    /// A region is owned by more than one function or structural node.
    #[error("region {region:?} is owned by multiple parents")]
    DuplicateRegionOwnership {
        /// Region claimed by more than one parent.
        region: RegionId,
    },
    /// A node appears in more than one region or multiple times in the same region.
    #[error("node {node:?} is listed in multiple region slots")]
    DuplicateNodeOwnership {
        /// Duplicated node handle.
        node: NodeId,
    },
    /// A node exists in the module node arena but is not listed by any region.
    #[error("orphan node {node:?} claiming parent {region:?} is not listed in any region")]
    OrphanNode {
        /// Unowned node handle.
        node: NodeId,
        /// Parent region recorded on the orphan node.
        region: RegionId,
    },
    /// A region exists in the module region arena but is neither a function body
    /// nor owned by any structural node.
    #[error("orphan region {region:?} is neither a function body nor owned by any structural node")]
    OrphanRegion {
        /// Unowned region handle.
        region: RegionId,
    },
    /// A region contains more than one explicit `Return` node.
    #[error("region {region:?} contains multiple return nodes (duplicate {node:?})")]
    DuplicateReturn {
        /// Enclosing region.
        region: RegionId,
        /// Duplicate `Return` node handle.
        node: NodeId,
    },
    /// A `Return` node's input value does not match the enclosing region's result value.
    #[error(
        "return node {node:?} in region {region:?} slot {slot} returns {got:?}, expected region result {expected:?}"
    )]
    ReturnResultMismatch {
        /// Enclosing region.
        region: RegionId,
        /// Offending `Return` node handle.
        node: NodeId,
        /// Zero-based result slot index.
        slot: usize,
        /// Value declared in `region.results[slot]`.
        expected: ValueId,
        /// Value supplied in `Return`'s `inputs[slot]`.
        got: ValueId,
    },
    /// Region nesting forms a cycle rather than a strict hierarchy tree.
    #[error("region containment forms a cycle: {regions:?}")]
    RegionCycle {
        /// Regions participating in the cycle.
        regions: Vec<RegionId>,
    },
    /// Intra-region data-flow dependencies form a cycle.
    #[error("value dependency cycle in region {region:?}: {nodes:?}")]
    ValueCycle {
        /// Enclosing region.
        region: RegionId,
        /// Nodes forming the elementary dependency cycle.
        nodes: Vec<NodeId>,
    },
    /// Value used outside the lexical scope or dominance range of its definition.
    #[error(
        "value {value:?} defined in {def_region:?} is not in scope in {use_region:?} (node {use_node:?})"
    )]
    ScopeViolation {
        /// Out-of-scope value handle.
        value: ValueId,
        /// Defining region of `value`.
        def_region: RegionId,
        /// Region where `value` was referenced.
        use_region: RegionId,
        /// Optional node referencing `value` (`None` when referenced in `region.results`).
        use_node: Option<NodeId>,
    },
    /// Region kind does not match its owning construct.
    #[error("region {region:?} expected kind {expected:?}, got {got:?}")]
    RegionKindMismatch {
        /// Offending region.
        region: RegionId,
        /// Required region kind.
        expected: RegionKind,
        /// Actual region kind.
        got: RegionKind,
    },
    /// Node metadata claims a different parent region than the region listing it.
    #[error("node {node:?} listed in {expected:?} but records parent {got:?}")]
    NodeRegionMismatch {
        /// Offending node.
        node: NodeId,
        /// Region listing the node.
        expected: RegionId,
        /// Region stored on the node.
        got: RegionId,
    },
    /// Value definition metadata does not match its declaring region param or node output.
    #[error("value {value:?} origin metadata does not match {region:?}")]
    ValueOriginMismatch {
        /// Offending value handle.
        value: ValueId,
        /// Region being checked.
        region: RegionId,
    },
    /// Child region parameter or result count does not match its structural parent contract.
    #[error("region {region:?} {role} arity mismatch: expected {expected}, got {got}")]
    RegionArityMismatch {
        /// Offending child region.
        region: RegionId,
        /// Role description (e.g. `"gamma branch results"`).
        role: &'static str,
        /// Expected count.
        expected: usize,
        /// Actual count.
        got: usize,
    },
    /// An `ElseHandle` node declares two arms for the same failure atom.
    #[error("duplicate else-handle arm atom {atom:?} on {node:?} in {region:?}")]
    DuplicateElseAtom {
        /// Enclosing region.
        region: RegionId,
        /// Offending `ElseHandle` node.
        node: NodeId,
        /// Duplicated atom symbol.
        atom: SymId,
    },
    /// A `LoadParam` node references a parameter index beyond its region's parameters.
    #[error("load-param index {index} on {node:?} in {region:?} exceeds param count {param_count}")]
    ParamIndexOutOfBounds {
        /// Enclosing region.
        region: RegionId,
        /// Offending `LoadParam` node.
        node: NodeId,
        /// Requested parameter index.
        index: u32,
        /// Number of parameters declared on `region`.
        param_count: usize,
    },
    /// A port call violated linear `State(port)` typing or single-consumption rules.
    #[error("port state violation on {node:?} in {region:?} for {value:?}: {reason}")]
    PortStateViolation {
        /// Enclosing region.
        region: RegionId,
        /// Offending node.
        node: NodeId,
        /// Violating state value handle.
        value: ValueId,
        /// Description of the violated state-edge invariant.
        reason: &'static str,
    },
    /// A boundary edge pairs an [`ValueRepr::UnboxedScalar`] directly with a [`ValueRepr::HeapRc`].
    #[error(
        "boundary representation mismatch on {node:?} in {region:?} ({role} slot {slot}): outer {outer:?} vs inner {inner:?}"
    )]
    BoundaryReprMismatch {
        /// Enclosing region of the boundary node.
        region: RegionId,
        /// Structural or call node crossing the boundary.
        node: NodeId,
        /// Boundary role label (e.g. `"apply-arg"`, `"gamma-result"`).
        role: &'static str,
        /// Zero-based parameter, result, or capture slot index.
        slot: usize,
        /// Representation on the enclosing node's input/output side.
        outer: ValueRepr,
        /// Representation on the callee/child region's parameter/result side.
        inner: ValueRepr,
    },
    /// An internal `u32` handle arena reached capacity.
    #[error("{what} exceeded u32 handle capacity")]
    CapacityOverflow {
        /// Structure that overflowed.
        what: &'static str,
    },
}

/// Errors returned by ZIR text and binary codecs.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CodecError {
    /// Text syntax or semantic decode error at one-based `(line, col)`.
    #[error("ZIR text decode error at {line}:{col}: {message}")]
    Text {
        /// One-based line number.
        line: usize,
        /// One-based column number.
        col: usize,
        /// Error detail.
        message: String,
    },
    /// Binary stream does not begin with the `ZIR\0` magic header.
    #[error("invalid ZIR binary magic header")]
    InvalidMagic,
    /// Binary stream carries an unsupported format version.
    #[error("unsupported ZIR binary format version {version}")]
    UnsupportedVersion {
        /// Version number found in the header.
        version: u16,
    },
    /// Binary stream carries unsupported header flags.
    #[error("unsupported ZIR binary flags {flags:#06x}")]
    UnsupportedFlags {
        /// Flags field found in the header.
        flags: u16,
    },
    /// Binary stream ended before the required bytes were available.
    #[error("truncated ZIR binary at byte {offset}: needed {needed}, remaining {remaining}")]
    Truncated {
        /// Byte offset where the read failed.
        offset: usize,
        /// Minimum bytes required.
        needed: usize,
        /// Bytes actually remaining.
        remaining: usize,
    },
    /// Binary stream contained an unknown discriminant tag.
    #[error("unknown {what} tag {tag} at byte {offset}")]
    UnknownTag {
        /// Byte offset of the tag.
        offset: usize,
        /// Tagged entity kind.
        what: &'static str,
        /// Unknown tag byte.
        tag: u8,
    },
    /// Binary stream contained invalid UTF-8 bytes in a string or symbol entry.
    #[error("invalid UTF-8 sequence at byte {offset}")]
    InvalidUtf8 {
        /// Byte offset of the string payload.
        offset: usize,
    },
    /// Binary stream contained a non-boolean byte (`!= 0 && != 1`).
    #[error("invalid boolean byte {byte:#04x} at byte {offset}")]
    InvalidBool {
        /// Byte offset of the boolean.
        offset: usize,
        /// Invalid byte value.
        byte: u8,
    },
    /// Binary stream encoded a rational constant with a zero denominator.
    #[error("zero denominator in rational literal at byte {offset}")]
    InvalidRatDenominator {
        /// Byte offset of the rational literal.
        offset: usize,
    },
    /// Binary stream referenced an out-of-bounds local symbol table entry.
    #[error("symbol index {index} out of bounds at byte {offset} (table len: {table_len})")]
    SymbolOutOfBounds {
        /// Byte offset of the symbol reference.
        offset: usize,
        /// Out-of-bounds local symbol index.
        index: u32,
        /// Local symbol table length.
        table_len: usize,
    },
    /// Binary stream contained unexpected trailing bytes after the module payload.
    #[error("unexpected {remaining} trailing bytes after ZIR binary payload")]
    TrailingBytes {
        /// Number of unconsumed trailing bytes.
        remaining: usize,
    },
    /// Nested type expression exceeded safe codec nesting bounds or was malformed.
    #[error("malformed nested {what} in ZIR stream")]
    MalformedNested {
        /// Entity kind being decoded.
        what: &'static str,
    },
    /// Binary stream type or certificate nesting exceeded the safe iterative depth limit.
    #[error("ZIR type nesting at byte {offset} exceeds max depth {max}")]
    TypeTooDeep {
        /// Byte offset where the nesting limit was exceeded.
        offset: usize,
        /// Maximum permitted nesting depth.
        max: usize,
    },
    /// Decoded module failed structural validation.
    #[error("decoded ZIR failed validation: {0}")]
    Validation(#[from] ZirError),
}
