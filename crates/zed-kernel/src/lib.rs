//! Small trusted 7-generator Zed kernel: terms, values, lazy families,
//! deterministic reductions, ports, and iterative reference evaluator.
//!
//! Intentionally decoupled from type-emptiness search, pretty-printers, and
//! polynomial solvers so `zed-kernel` stays tiny, auditable, and fast to build.
//!
//! The seven kernel generators are:
//! 1. `Fam` — build a demand-driven morphism over a domain
//! 2. `Reindex` — change keys and/or transform values with an injectivity witness
//! 3. `Discard` — filter a morphism domain by a selector predicate
//! 4. `Fold` — collapse a level with an operator and canonical-tree/exact policy
//! 5. `Fix` — monotone lattice or definedness fixpoint (`Pull`/`Rounds`/`Chaotic`)
//! 6. `Gen` — generation sequence over steps with before/after guards
//! 7. `Port` — sole boundary to the outside world

#![forbid(unsafe_code)]

pub mod analysis;
mod analysis_ports;
mod coll_part_win_dedup;
mod coll_part_win_prims;
mod coll_part_win_seq;
#[cfg(test)]
mod coll_part_win_tests;
mod coll_prims;
mod coll_seq_prims;
mod diff_eq;
pub mod error;
pub mod eval;
mod eval_dispatch;
mod eval_fix_gen;
mod eval_fold_trampoline;
mod eval_frames;
pub mod eval_fuel;
mod eval_gen;
pub mod eval_memo;
mod eval_par_fork;
pub mod eval_trace;
#[cfg(test)]
mod eval_trace_tests;
mod eval_trampoline;
pub mod family;
mod family_demand;
mod family_demand_ops;
mod family_discard;
mod family_fold;
mod family_mat;
mod family_ops;
mod family_prims;
mod family_queries;
mod family_stream;
mod family_stream_step;
pub mod fix;
mod fix_bounded;
mod fix_tx;
mod gen_eval;
pub mod interval_set;
mod join_nway_prims;
mod join_prims;
pub mod keypath;
mod keypath_hash;
mod keypath_prims;
pub mod lineage;
mod lineage_hooks;
mod pmap;
pub mod port;
mod port_policy;
pub mod prim;
mod prim_cast;
mod prim_str;
mod prim_str_ext;
mod pseq;
pub mod reduce;
mod reduce_exact;
mod remap_prims;
mod scan_prims;
mod seq_prims;
pub mod term;
mod term_hash;
mod term_hash_nodes;
mod term_prim;
pub mod type_test;
mod type_test_dec;
pub mod unicode_norm;
mod unicode_norm_tables;
pub mod value;
mod value_debug;
mod value_into;
mod value_ord;
mod value_ord_traits;
mod value_traits;

use std::collections::BTreeMap;

use zed_hash::Digest;
use zed_intern::{Interner, SymId};

pub use crate::analysis::{collect_pattern_bindings, free_vars};
pub use crate::error::{BuiltinAtoms, KernelError};
pub use crate::eval::{EvalConfig, EvalSession};
pub use crate::eval_fuel::{FuncFuelEntry, FuncFuelTable};
pub use crate::eval_memo::FuncMemoTable;
pub use crate::eval_trace::{DEFAULT_MAX_TRACE_STAGES, EvalValueTrace, StageValue, VarValueTrace};
pub use crate::family::{FamilyArena, LazyFamilyNode};
pub use crate::fix::FixSchedule;
pub use crate::keypath::{FactAddr, KeyPath, KeyStep, Origin, OriginKind};
pub use crate::keypath_hash::{term_node_digest, term_node_digest_with_interner, try_value_digest};
pub use crate::lineage::{LineageEntry, LineageMap};
pub use crate::port::{
    BufferedPush, Commutes, MemoryPorts, PortEntry, PortHost, PortTxMark, PureRegionCtx,
    PureRegionKind,
};
pub use crate::prim::{eval_prim_scalar, f64_pow_int};
pub use crate::prim_cast::eval_prim_cast;
pub use crate::prim_str::eval_prim_str;
pub use crate::prim_str_ext::eval_prim_str_ext;
pub use crate::reduce::{
    CanonicalTreeFold, CompensatedSum, fold_values_prim, fold_values_prim_slice,
};
pub use crate::reduce_exact::ExactSum;
pub use crate::term::{
    ClassesMode, DiscardMode, FixKind, FoldOp, FoldPolicy, GrammarEvaluator, GuardPos,
    KernelDagChunk, MatchArm, ParBoolOp, ParForkJoinMode, Pattern, PortOp, Prim, ReindexWitness,
    StoreEvaluator, Term, TermArena, TermId,
};
pub use crate::value::{
    Closure, FamilyId, IntRange, SurfaceOrdering, Value, ieee_order, merge_failure_atoms,
    surface_eq, surface_max, surface_min, surface_order, try_surface_eq,
};
pub use crate::value_ord::canonical_value_cmp;

/// Deterministic reference evaluator over [`TermArena`] using an empty
/// [`MemoryPorts`] host and default [`EvalConfig`].
pub fn eval(
    arena: &TermArena,
    root: TermId,
    env: &mut BTreeMap<SymId, Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let mut ports = MemoryPorts::new();
    eval_with_ports(arena, root, env, &mut ports, atoms, EvalConfig::default())
}

/// Deterministic reference evaluator over [`TermArena`] with explicit port
/// host and [`EvalConfig`] (fuel budget and `fix` schedule).
pub fn eval_with_ports(
    arena: &TermArena,
    root: TermId,
    env: &mut BTreeMap<SymId, Value>,
    ports: &mut dyn PortHost,
    atoms: BuiltinAtoms,
    config: EvalConfig,
) -> Result<Value, KernelError> {
    let taken_env = std::mem::take(env);
    let mut session = EvalSession::new(arena, taken_env, ports, atoms, config);
    let res = session.eval(root);
    *env = session.into_env();
    res
}

/// Deterministic reference evaluator over [`TermArena`] with canonical UTF-8
/// symbol ordering and interner-independent `#interchangeable` draws.
pub fn eval_with_interner(
    arena: &TermArena,
    root: TermId,
    env: &mut BTreeMap<SymId, Value>,
    atoms: BuiltinAtoms,
    interner: &Interner,
) -> Result<Value, KernelError> {
    let mut ports = MemoryPorts::new();
    eval_with_ports_and_interner(
        arena,
        root,
        env,
        &mut ports,
        atoms,
        EvalConfig::default(),
        interner,
    )
}

/// Deterministic reference evaluator over [`TermArena`] with explicit port
/// host, [`EvalConfig`], and canonical [`Interner`] resolution.
pub fn eval_with_ports_and_interner(
    arena: &TermArena,
    root: TermId,
    env: &mut BTreeMap<SymId, Value>,
    ports: &mut dyn PortHost,
    atoms: BuiltinAtoms,
    config: EvalConfig,
    interner: &Interner,
) -> Result<Value, KernelError> {
    let taken_env = std::mem::take(env);
    let mut session =
        EvalSession::new(arena, taken_env, ports, atoms, config).with_interner(interner);
    let res = session.eval(root);
    *env = session.into_env();
    res
}

/// Opt-in reference evaluator recording full keypath provenance, opaque
/// `::origin` metadata, failure forensics, and an on-demand [`LineageMap`]
/// anchored at `root_node_addr`.
pub fn eval_with_provenance(
    arena: &TermArena,
    root: TermId,
    env: &mut BTreeMap<SymId, Value>,
    ports: &mut dyn PortHost,
    atoms: BuiltinAtoms,
    config: EvalConfig,
    root_node_addr: Digest,
) -> Result<(Value, LineageMap), KernelError> {
    let taken_env = std::mem::take(env);
    let mut session =
        EvalSession::with_provenance(arena, taken_env, ports, atoms, config, root_node_addr);
    let res = session.eval(root);
    let lineage = session.take_lineage().unwrap_or_default();
    *env = session.into_env();
    res.map(|val| (val, lineage))
}
