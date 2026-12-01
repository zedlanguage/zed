//! Pure-region port commutation checking and interner-independent
//! `#interchangeable` keypath PRNG derivation.

use zed_hash::{Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_num::Int;

use crate::error::KernelError;
use crate::keypath_hash::hash_value_iter_opt;
use crate::port::{Commutes, PortHost, PureRegionCtx, PureRegionKind};
use crate::value::Value;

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
