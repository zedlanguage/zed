//! Pure-region port commutation checking and interner-independent
//! `#interchangeable` keypath PRNG derivation.

use zed_hash::{Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_num::Int;

use crate::error::KernelError;
use crate::keypath_hash::hash_value_iter_opt;
use crate::port::PortHost;
use crate::value::Value;

/// Declared commutation class of a port.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Commutes {
    /// Every pair of operations commutes regardless of order (`#all`).
    All,
    /// Operations may run in any order and draw results keyed by keypath (`#interchangeable`).
    Interchangeable,
    /// Output writes are ordered canonically by entry keypath (`#keypath`).
    Keypath,
    /// Reads commute; writes to distinct keys commute (`#distinctKeys`).
    DistinctKeys,
    /// No two operations commute (`#none`).
    None,
}

/// Pure region kind enclosing a port operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PureRegionKind {
    /// Family introduction (`fam`).
    Fam,
    /// Key/value reindex (`reindex`).
    Reindex,
    /// Domain filter (`discard`).
    Discard,
    /// Level reduction (`fold`).
    Fold,
    /// Fixpoint evaluation (`fix`).
    Fix,
}

/// Active pure-region context tracked on the evaluator stack.
#[derive(Clone, Debug)]
pub struct PureRegionCtx {
    /// Kind of enclosing pure region.
    pub kind: PureRegionKind,
    /// Entry keypath within this pure region (empty for `Fold` and `Fix`).
    pub keypath: Vec<Value>,
}

/// Validates whether a port operation is permitted inside all enclosing pure
/// regions in `pure_stack`.
pub fn check_port_in_pure_regions(
    pure_stack: &[PureRegionCtx],
    port: SymId,
    is_push: bool,
    ports: &dyn PortHost,
) -> Result<(), KernelError> {
    if pure_stack.is_empty() {
        return Ok(());
    }
    let commutes = ports.commutes(port).ok_or(KernelError::UnknownPort(port))?;
    let is_log = ports.is_log(port);

    for ctx in pure_stack {
        let allowed = match ctx.kind {
            PureRegionKind::Fam | PureRegionKind::Reindex | PureRegionKind::Discard => {
                if is_push {
                    is_log
                        || matches!(
                            commutes,
                            Commutes::All
                                | Commutes::Keypath
                                | Commutes::Interchangeable
                                | Commutes::DistinctKeys
                        )
                } else {
                    matches!(
                        commutes,
                        Commutes::All
                            | Commutes::Keypath
                            | Commutes::Interchangeable
                            | Commutes::DistinctKeys
                    )
                }
            }
            PureRegionKind::Fold | PureRegionKind::Fix => {
                if is_push {
                    is_log || matches!(commutes, Commutes::All)
                } else {
                    matches!(
                        commutes,
                        Commutes::All | Commutes::DistinctKeys | Commutes::Keypath
                    )
                }
            }
        };
        if !allowed {
            return Err(KernelError::DisallowedPortInPureRegion {
                port,
                commutes,
                region: ctx.kind,
            });
        }
    }
    Ok(())
}

/// Validates a port `push` inside pure regions, enforcing that `#distinctKeys`
/// pushes carry an explicit key (`design/appendix/01-kernel §1.8(h)`).
pub(crate) fn check_port_push_in_pure_regions(
    pure_stack: &[PureRegionCtx],
    port: SymId,
    has_key: bool,
    ports: &dyn PortHost,
) -> Result<(), KernelError> {
    check_port_in_pure_regions(pure_stack, port, true, ports)?;
    if has_key || ports.is_log(port) || ports.commutes(port) != Some(Commutes::DistinctKeys) {
        return Ok(());
    }
    match pure_stack.first() {
        Some(ctx) => Err(KernelError::DisallowedPortInPureRegion {
            port,
            commutes: Commutes::DistinctKeys,
            region: ctx.kind,
        }),
        None => Ok(()),
    }
}

/// Derives a deterministic, interner-independent integer draw for an
/// `#interchangeable` port from `(seed, keypath)` using canonical BLAKE3 framing.
pub(crate) fn derive_interchangeable_int(
    seed: u64,
    keypath: &[Value],
    interner: Option<&Interner>,
) -> Int {
    let mut hasher = Hasher::new(Domain::Value);
    hasher.write_tag(0x49);
    hasher.write_u64(seed);
    hasher.write_u64(keypath.len() as u64);
    for component in keypath {
        hash_value_iter_opt(&mut hasher, component, interner);
    }
    let bytes = hasher.finish();
    let raw = bytes.as_bytes();
    let low = u64::from_le_bytes([
        raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
    ]);
    Int::from(i128::from(low))
}
