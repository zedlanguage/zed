//! First-class `idempotentWrite` effect fact and strictly `O(|ops|)` fail-closed
//! composition analyzer over external writes (`design/05-09 §2`).
//!
//! Distinguishes algebraic effect laws:
//! - Pure (`writesExternal == false`): `0 == 1 == 2`
//! - Idempotent external write (`writesExternal == true, idempotentWrite == true`):
//!   `0 != 1`, but `1 == 2 == k` (`k >= 1`)
//! - Non-idempotent external write (`writesExternal == true, idempotentWrite == false`):
//!   `0 != 1 != 2`

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;

/// Diagnostic code for `retry(...)` on a non-idempotent external write lacking
/// an explicit idempotency-key witness (`design/05-09 §4.1`).
pub const E_NON_IDEMPOTENT_RETRY: &str = "E_NON_IDEMPOTENT_RETRY";

/// Diagnostic code for `hedge(...)` on a non-idempotent external write lacking
/// an explicit idempotency-key witness (`design/05-09 §4.1`).
pub const E_NON_IDEMPOTENT_HEDGE: &str = "E_NON_IDEMPOTENT_HEDGE";

/// Diagnostic code when speculative execution attempts to include an external
/// write (even if `idempotentWrite == true`, since `0 != 1`; `design/05-09 §3.1`).
pub const E_IDEMPOTENT_SPECULATION: &str = "E_IDEMPOTENT_SPECULATION";

/// Diagnostic code when unguarded hoisting tries to move an external write out
/// of a potentially 0-trip `Theta` loop (`t_min == 0`; `design/05-09 §3.3`).
pub const E_IDEMPOTENT_ZERO_TRIP_HOIST: &str = "E_IDEMPOTENT_ZERO_TRIP_HOIST";

/// Diagnostic code for concurrent non-commuting external writes on overlapping
/// keys (even if both carry `idempotentWrite == true`; `design/05-09 §3.4`).
pub const E_IDEMPOTENT_CONCURRENT_CONFLICT: &str = "E_CONCURRENT_EXTERNAL_EFFECT";

/// Three-way algebraic effect classification for external writes (`design/05-09 §2.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WriteIdempotency {
    /// No external write (`0 == 1 == 2`).
    Pure,
    /// External write satisfying `0 != 1` and `1 == 2 == k` for `k >= 1`.
    IdempotentWrite,
    /// External write where `0 != 1 != 2` (default fail-closed class).
    NonIdempotentWrite,
}

/// Structured explanation for why `idempotent_write` is `true` or `false`,
/// surfaced in `--remarks=effects`, `DiagDoc`, LSP hover, and `LivePatchReport`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum IdempotencyReason {
    /// Operation performs zero external writes (`writesExternal == false`).
    PureVacuous,
    /// Single `idempotentWrite == true` call with deterministic arguments.
    SingleIdempotentCall,
    /// `ResourceSpec::close` hook (idempotent by default via `closed` latch).
    ResourceCloseDefault,
    /// Multiple idempotent writes targeting statically disjoint `#distinctKeys`/ports.
    DisjointKeyIdempotentWrites,
    /// Operation carries an explicit verified `@idempotent` port contract.
    ExplicitIdempotentContract,
    /// Reaches a non-idempotent external write (e.g. `log.append`, `tcp.send`, `ledger.debit`).
    NonIdempotentWriteCall {
        /// Offending operation name.
        op_name: String,
    },
    /// Read-modify-write self-interference (`x = get(k); put(k, x + 1)`).
    ReadModifyWriteSelfInterference {
        /// Port identifier or name exhibiting self-interference.
        port: String,
    },
    /// Non-disjoint conflicting writes (`put(k, 1); put(k, 2)` or unproved key overlap).
    OverlappingWriteOrderConflict {
        /// Port identifier or name exhibiting write overlap.
        port: String,
    },
    /// Idempotent operation received non-deterministic arguments.
    NonDeterministicArguments {
        /// Operation whose arguments are not proved deterministic.
        op_name: String,
    },
    /// Conservative fail-closed default when no idempotency proof is present.
    UnknownConservativeDefault,
}

/// Compiler-inferred `idempotentWrite` effect summary (`design/05-09 §§2, 4.8`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct IdempotentWriteSummary {
    /// `true` iff this expression or function mutates external state (`writesExternal`).
    pub writes_external: bool,
    /// `true` iff repeated execution with identical inputs is observationally
    /// equivalent to single execution (`1 == 2`; vacuously `true` when pure).
    pub idempotent_write: bool,
    /// Machine-readable justification for diagnostics and `--remarks=effects`.
    pub reason: IdempotencyReason,
}

impl Default for IdempotentWriteSummary {
    fn default() -> Self {
        Self::pure()
    }
}

impl IdempotentWriteSummary {
    /// Pure summary (`writes_external = false, idempotent_write = true`).
    #[must_use]
    pub const fn pure() -> Self {
        Self {
            writes_external: false,
            idempotent_write: true,
            reason: IdempotencyReason::PureVacuous,
        }
    }

    /// Single idempotent external write summary (`writes_external = true, idempotent_write = true`).
    #[must_use]
    pub const fn single_idempotent() -> Self {
        Self {
            writes_external: true,
            idempotent_write: true,
            reason: IdempotencyReason::SingleIdempotentCall,
        }
    }

    /// Default `ResourceSpec::close` idempotent summary.
    #[must_use]
    pub const fn resource_close() -> Self {
        Self {
            writes_external: true,
            idempotent_write: true,
            reason: IdempotencyReason::ResourceCloseDefault,
        }
    }

    /// Fail-closed non-idempotent external write summary.
    #[must_use]
    pub fn non_idempotent(op_name: impl Into<String>) -> Self {
        Self {
            writes_external: true,
            idempotent_write: false,
            reason: IdempotencyReason::NonIdempotentWriteCall {
                op_name: op_name.into(),
            },
        }
    }

    /// Fail-closed conservative default when external writes are present
    /// without an explicit idempotency proof (`design/05-09 §2.2`).
    #[must_use]
    pub const fn unknown_non_idempotent() -> Self {
        Self {
            writes_external: true,
            idempotent_write: false,
            reason: IdempotencyReason::UnknownConservativeDefault,
        }
    }

    /// Three-way algebraic classification in `O(1)` (zero allocation).
    #[must_use]
    pub const fn classify(&self) -> WriteIdempotency {
        if !self.writes_external {
            WriteIdempotency::Pure
        } else if self.idempotent_write {
            WriteIdempotency::IdempotentWrite
        } else {
            WriteIdempotency::NonIdempotentWrite
        }
    }

    /// `O(1)` retry/hedge admissibility (`design/05-09 §4.1`).
    #[must_use]
    pub const fn allows_retry_or_hedge(&self, has_idempotency_key: bool) -> bool {
        !self.writes_external || self.idempotent_write || has_idempotency_key
    }

    /// `O(1)` speculation admissibility: ALWAYS `false` when `writes_external == true`
    /// (even if `idempotent_write == true`, because `0 != 1`; `design/05-09 §3.1`).
    #[must_use]
    pub const fn allows_speculation(&self) -> bool {
        !self.writes_external
    }

    /// `O(1)` dead-code / Form-0 effectless test: ALWAYS `false` when `writes_external == true`
    /// (`1 != 0`; `design/05-09 §3.2`).
    #[must_use]
    pub const fn is_dead_effectless(&self) -> bool {
        !self.writes_external
    }

    /// `O(1)` unguarded 0-trip loop hoisting admissibility: ALWAYS `false` when
    /// `writes_external == true` (`0 != 1`; `design/05-09 §3.3`).
    #[must_use]
    pub const fn allows_zero_trip_hoist(&self) -> bool {
        !self.writes_external
    }

    /// Formats a deterministic `--remarks=effects` audit line (`design/05-09 §4.8`).
    #[must_use]
    pub fn remark_line(&self, subject: &str) -> String {
        format!(
            "remark[effects]: `{subject}` writesExternal={} idempotentWrite={} ({:?})",
            self.writes_external, self.idempotent_write, self.reason
        )
    }
}

/// Static descriptor for one external effect site in a sequential composition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EffectOpNode {
    /// Human-readable operation label (e.g. `"kv.put"`, `"log.append"`, `"ResourceSpec::close"`).
    pub op_name: String,
    /// Stable port identifier grouping writes/reads to the same external port.
    pub port_id: u64,
    /// Optional statically resolved key identity for `#distinctKeys` verification.
    pub key_expr_id: Option<u64>,
    /// Optional deterministic digest of call arguments for exact-duplicate checks.
    pub arg_digest: Option<[u8; 32]>,
    /// `true` iff this operation reads external state (`readsExternal`).
    pub is_read: bool,
    /// `true` iff a read is statically proved `orderIndependentRead`.
    pub is_order_independent_read: bool,
    /// `true` iff this operation mutates external state (`writesExternal`).
    pub is_write: bool,
    /// `true` iff this individual write satisfies `idempotentWrite == true`.
    pub op_idempotent_write: bool,
    /// `true` iff this operation is a `ResourceSpec::close` teardown hook.
    pub is_resource_close: bool,
    /// `true` iff any write argument depends on a prior non-order-independent read.
    pub args_depend_on_prior_read: bool,
    /// `true` iff the operation's arguments are statically deterministic.
    pub args_deterministic: bool,
    /// `true` iff `#distinctKeys` proves keys on this port do not alias.
    pub has_distinct_keys_proof: bool,
    /// `true` iff the composite carries an explicit verified `@idempotent` port contract.
    pub has_verified_idempotent_contract: bool,
    /// Source span of the operation site.
    pub span: Span,
}

impl EffectOpNode {
    /// Constructs a pure non-effectful operation descriptor.
    #[must_use]
    pub fn pure(op_name: impl Into<String>, span: Span) -> Self {
        Self {
            op_name: op_name.into(),
            port_id: 0,
            key_expr_id: None,
            arg_digest: None,
            is_read: false,
            is_order_independent_read: false,
            is_write: false,
            op_idempotent_write: true,
            is_resource_close: false,
            args_depend_on_prior_read: false,
            args_deterministic: true,
            has_distinct_keys_proof: false,
            has_verified_idempotent_contract: false,
            span,
        }
    }

    /// Constructs a `ResourceSpec::close` descriptor (idempotent by default).
    #[must_use]
    pub fn resource_close(port_id: u64, key_expr_id: Option<u64>, span: Span) -> Self {
        Self {
            op_name: "ResourceSpec::close".to_owned(),
            port_id,
            key_expr_id,
            arg_digest: Some([0u8; 32]),
            is_read: false,
            is_order_independent_read: false,
            is_write: true,
            op_idempotent_write: true,
            is_resource_close: true,
            args_depend_on_prior_read: false,
            args_deterministic: true,
            has_distinct_keys_proof: true,
            has_verified_idempotent_contract: false,
            span,
        }
    }

    /// Constructs an external write descriptor.
    #[must_use]
    pub fn write(
        op_name: impl Into<String>,
        port_id: u64,
        key_expr_id: Option<u64>,
        op_idempotent_write: bool,
        span: Span,
    ) -> Self {
        Self {
            op_name: op_name.into(),
            port_id,
            key_expr_id,
            arg_digest: None,
            is_read: false,
            is_order_independent_read: false,
            is_write: true,
            op_idempotent_write,
            is_resource_close: false,
            args_depend_on_prior_read: false,
            args_deterministic: true,
            has_distinct_keys_proof: false,
            has_verified_idempotent_contract: false,
            span,
        }
    }

    /// Constructs an external read descriptor (`readsExternal`).
    #[must_use]
    pub fn read(
        op_name: impl Into<String>,
        port_id: u64,
        order_independent: bool,
        span: Span,
    ) -> Self {
        Self {
            op_name: op_name.into(),
            port_id,
            key_expr_id: None,
            arg_digest: None,
            is_read: true,
            is_order_independent_read: order_independent,
            is_write: false,
            op_idempotent_write: true,
            is_resource_close: false,
            args_depend_on_prior_read: false,
            args_deterministic: true,
            has_distinct_keys_proof: false,
            has_verified_idempotent_contract: false,
            span,
        }
    }
}

struct PortWriteState<'a> {
    all_distinct_keys: bool,
    first_key: Option<u64>,
    first_op: &'a str,
    first_arg: Option<[u8; 32]>,
    multiple_distinct: bool,
}

/// Fail-closed sequential `idempotentWrite` composition analyzer (`design/05-09 §2.2`,
/// Normative Rule 2), executing in strictly `O(|ops|)` time.
#[must_use]
pub fn compose_effect_sequence(ops: &[EffectOpNode]) -> IdempotentWriteSummary {
    let mut write_indices: Vec<usize> = Vec::new();
    let mut order_dep_read_ports: FastHashSet<u64> = FastHashSet::default();
    let mut all_verified_contract = true;
    for (idx, op) in ops.iter().enumerate() {
        if op.is_read && !op.is_order_independent_read {
            order_dep_read_ports.insert(op.port_id);
        }
        if !op.is_write {
            continue;
        }
        if !op.op_idempotent_write {
            return IdempotentWriteSummary::non_idempotent(op.op_name.clone());
        }
        if !op.args_deterministic {
            return IdempotentWriteSummary {
                writes_external: true,
                idempotent_write: false,
                reason: IdempotencyReason::NonDeterministicArguments {
                    op_name: op.op_name.clone(),
                },
            };
        }
        if op.args_depend_on_prior_read || order_dep_read_ports.contains(&op.port_id) {
            return IdempotentWriteSummary {
                writes_external: true,
                idempotent_write: false,
                reason: IdempotencyReason::ReadModifyWriteSelfInterference {
                    port: format!("port#{}", op.port_id),
                },
            };
        }
        all_verified_contract &= op.has_verified_idempotent_contract;
        write_indices.push(idx);
    }
    if write_indices.is_empty() {
        return IdempotentWriteSummary::pure();
    }
    if write_indices.len() == 1 {
        return if ops[write_indices[0]].is_resource_close {
            IdempotentWriteSummary::resource_close()
        } else {
            IdempotentWriteSummary::single_idempotent()
        };
    }
    if all_verified_contract {
        return IdempotentWriteSummary {
            writes_external: true,
            idempotent_write: true,
            reason: IdempotencyReason::ExplicitIdempotentContract,
        };
    }
    check_multi_write_disjointness(ops, &write_indices)
}

type SeenPortKeys<'a> = FastHashMap<(u64, u64), (&'a str, Option<[u8; 32]>)>;

fn check_multi_write_disjointness(
    ops: &[EffectOpNode],
    write_indices: &[usize],
) -> IdempotentWriteSummary {
    let mut port_state: FastHashMap<u64, PortWriteState<'_>> = FastHashMap::default();
    let mut seen_port_keys: SeenPortKeys<'_> = FastHashMap::default();

    for &wi in write_indices {
        let w = &ops[wi];
        if let Some(st) = port_state.get_mut(&w.port_id) {
            if st.all_distinct_keys
                && w.has_distinct_keys_proof
                && let Some(key) = w.key_expr_id
            {
                if let Some(&(prev_op, prev_arg)) = seen_port_keys.get(&(w.port_id, key)) {
                    let identical_dup = prev_op == w.op_name.as_str()
                        && prev_arg.is_some()
                        && prev_arg == w.arg_digest;
                    if !identical_dup {
                        return overlapping_conflict(w.port_id);
                    }
                } else {
                    seen_port_keys.insert((w.port_id, key), (w.op_name.as_str(), w.arg_digest));
                    st.multiple_distinct = true;
                }
            } else {
                let identical_dup = !st.multiple_distinct
                    && st.first_key == w.key_expr_id
                    && st.first_op == w.op_name.as_str()
                    && st.first_arg.is_some()
                    && st.first_arg == w.arg_digest;
                if !identical_dup {
                    return overlapping_conflict(w.port_id);
                }
            }
        } else {
            let dk = w.has_distinct_keys_proof && w.key_expr_id.is_some();
            if dk && let Some(key) = w.key_expr_id {
                seen_port_keys.insert((w.port_id, key), (w.op_name.as_str(), w.arg_digest));
            }
            port_state.insert(
                w.port_id,
                PortWriteState {
                    all_distinct_keys: dk,
                    first_key: w.key_expr_id,
                    first_op: w.op_name.as_str(),
                    first_arg: w.arg_digest,
                    multiple_distinct: false,
                },
            );
        }
    }

    IdempotentWriteSummary {
        writes_external: true,
        idempotent_write: true,
        reason: IdempotencyReason::DisjointKeyIdempotentWrites,
    }
}

fn overlapping_conflict(port_id: u64) -> IdempotentWriteSummary {
    IdempotentWriteSummary {
        writes_external: true,
        idempotent_write: false,
        reason: IdempotencyReason::OverlappingWriteOrderConflict {
            port: format!("port#{port_id}"),
        },
    }
}
