//! Fail-closed boundary, capability, store-pin, cut-coverage, and route
//! identifier validation for [`super::plan`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_opt::rpc_cut::{AuthorityPin, CutDirection, CutEdge, RpcCutPlan, RpcSide};
use zed_stage::grammar_mix::StagedGrammarPlan;

use super::codegen::sanitize_ident;
use super::types::{RpcRouteBinding, RpcSplitError, RpcSplitRequest, RpcStorePin};

pub(super) struct ValidatedBoundary {
    pub(super) client_caps: Vec<String>,
    pub(super) server_caps: Vec<String>,
    pub(super) store_pins: Vec<RpcStorePin>,
}

pub(super) fn has_forbidden_wire_lit_chars(s: &str) -> bool {
    s.bytes()
        .any(|b| b < 0x20 || b == 0x7f || matches!(b, b'"' | b'\\' | b'$'))
}

pub(super) fn validate_request_basics(req: &RpcSplitRequest) -> Result<(), RpcSplitError> {
    if req.service_name.trim().is_empty() || has_forbidden_wire_lit_chars(&req.service_name) {
        return Err(RpcSplitError::InvalidSpec {
            detail: "service_name must be non-empty and free of control, quote, backslash, or `$` characters"
                .to_owned(),
        });
    }
    if req.routes.is_empty() {
        return Err(RpcSplitError::InvalidSpec {
            detail: "RPC split specification must declare at least one route".to_owned(),
        });
    }
    Ok(())
}

pub(super) fn validate_capabilities_and_stores(
    req: &RpcSplitRequest,
) -> Result<ValidatedBoundary, RpcSplitError> {
    let mut store_pins = req.store_pins.clone();
    store_pins.sort_by(|a, b| a.table_name.cmp(&b.table_name).then(a.node.cmp(&b.node)));
    let pinned_caps_norm = validate_store_pins(req, &store_pins)?;

    let mut server_caps = req.server_capabilities.clone();
    server_caps.sort();
    server_caps.dedup();
    let mut server_caps_norm: FastHashSet<String> = FastHashSet::default();
    server_caps_norm.reserve(server_caps.len());
    for cap in &server_caps {
        if cap.trim().is_empty() || has_forbidden_wire_lit_chars(cap) {
            return Err(RpcSplitError::InvalidSpec {
                detail: "server_capabilities entry must be non-empty without control, quote, backslash, or `$` characters"
                    .to_owned(),
            });
        }
        server_caps_norm.insert(cap.trim().to_ascii_lowercase());
    }

    let mut client_caps = req.client_capabilities.clone();
    client_caps.sort();
    client_caps.dedup();
    for cap in &client_caps {
        if cap.trim().is_empty() || has_forbidden_wire_lit_chars(cap) {
            return Err(RpcSplitError::InvalidSpec {
                detail: "client_capabilities entry must be non-empty without control, quote, backslash, or `$` characters"
                    .to_owned(),
            });
        }
        let norm = cap.trim().to_ascii_lowercase();
        if !is_allowed_client_capability(&norm)
            || pinned_caps_norm.contains(&norm)
            || server_caps_norm.contains(&norm)
        {
            return Err(RpcSplitError::CapabilityDenied {
                boundary: "client_capabilities".to_owned(),
                detail: format!(
                    "client partition capability `{cap}` is not in the client capability allowlist or conflicts with server/store/secret privileges"
                ),
            });
        }
    }

    Ok(ValidatedBoundary {
        client_caps,
        server_caps,
        store_pins,
    })
}

fn is_allowed_client_capability(norm: &str) -> bool {
    let Some(rest) = norm
        .strip_prefix("port:")
        .or_else(|| norm.strip_prefix("ui:"))
        .or_else(|| norm.strip_prefix("client:"))
    else {
        return false;
    };
    !rest.is_empty()
        && !rest.starts_with("fs")
        && !rest.starts_with("net")
        && !rest.starts_with("proc")
        && !rest.starts_with("env")
        && !rest.starts_with("store")
        && !rest.starts_with("secret")
}

fn validate_store_pins(
    req: &RpcSplitRequest,
    store_pins: &[RpcStorePin],
) -> Result<FastHashSet<String>, RpcSplitError> {
    let mut pinned_caps_norm: FastHashSet<String> = FastHashSet::default();
    let mut seen_tables: FastHashSet<&str> = FastHashSet::default();
    for pin in store_pins {
        if pin.table_name.trim().is_empty()
            || has_forbidden_wire_lit_chars(&pin.table_name)
            || pin.capability_name.trim().is_empty()
            || has_forbidden_wire_lit_chars(&pin.capability_name)
            || pin.schema_version == 0
        {
            return Err(RpcSplitError::StoreSchema {
                detail: format!(
                    "store pin `{}` requires valid table_name, capability_name, and schema_version >= 1",
                    pin.table_name
                ),
            });
        }
        if !seen_tables.insert(pin.table_name.as_str()) {
            return Err(RpcSplitError::StoreSchema {
                detail: format!("duplicate server store pin `{}`", pin.table_name),
            });
        }
        let Some(node) = req.graph.nodes.get(pin.node.0 as usize) else {
            return Err(RpcSplitError::StoreSchema {
                detail: format!(
                    "store pin `{}` references out-of-bounds node {}",
                    pin.table_name, pin.node
                ),
            });
        };
        if node.authority != AuthorityPin::ServerOnly || !node.capability_bearing {
            return Err(RpcSplitError::CapabilityDenied {
                boundary: pin.table_name.clone(),
                detail:
                    "persistent store(...) node must be AuthorityPin::ServerOnly and capability_bearing"
                        .to_owned(),
            });
        }
        pinned_caps_norm.insert(pin.capability_name.trim().to_ascii_lowercase());
    }
    Ok(pinned_caps_norm)
}

pub(super) fn verify_store_pins_on_server(
    store_pins: &[RpcStorePin],
    cut_plan: &RpcCutPlan,
) -> Result<(), RpcSplitError> {
    for pin in store_pins {
        if cut_plan.sides.get(pin.node.0 as usize) != Some(&RpcSide::Server) {
            return Err(RpcSplitError::CapabilityDenied {
                boundary: pin.table_name.clone(),
                detail: "persistent store(...) table was not assigned to Server partition"
                    .to_owned(),
            });
        }
    }
    Ok(())
}

pub(super) fn index_cut_edges(
    cut_plan: &RpcCutPlan,
) -> FastHashMap<(CutDirection, &str), &CutEdge> {
    let mut map: FastHashMap<(CutDirection, &str), &CutEdge> = FastHashMap::default();
    map.reserve(cut_plan.cut_edges.len());
    for ce in &cut_plan.cut_edges {
        map.insert((ce.direction, ce.keypath.as_str()), ce);
    }
    map
}

pub(super) fn validate_single_route<'a>(
    r: &'a RpcRouteBinding,
    seen_routes: &mut FastHashSet<&'a str>,
    seen_idents: &mut FastHashSet<String>,
    cut_by_dir_kp: &FastHashMap<(CutDirection, &'a str), &'a CutEdge>,
    bound_cut_keys: &mut FastHashSet<(CutDirection, &'a str)>,
    staged: &StagedGrammarPlan,
    server_cap_set: &FastHashSet<&str>,
) -> Result<(), RpcSplitError> {
    if r.route_id.trim().is_empty()
        || has_forbidden_wire_lit_chars(&r.route_id)
        || r.route_id.len() > usize::from(u16::MAX)
        || r.max_payload_bytes == 0
        || r.max_payload_bytes > super::frame::MAX_RPC_WIRE_FRAME_BYTES
    {
        return Err(RpcSplitError::InvalidSpec {
            detail: format!(
                "route `{}` requires valid route_id (<= u16::MAX, no control/quote/backslash/`$`) and max_payload_bytes >= 1",
                r.route_id
            ),
        });
    }
    if !seen_routes.insert(r.route_id.as_str()) {
        return Err(RpcSplitError::InvalidSpec {
            detail: format!("duplicate RPC route `{}`", r.route_id),
        });
    }
    let ident = sanitize_ident(&r.route_id);
    if !seen_idents.insert(ident.clone()) {
        return Err(RpcSplitError::InvalidSpec {
            detail: format!(
                "route `{}` collides with another route on sanitized identifier `{ident}`",
                r.route_id
            ),
        });
    }
    let req_key = (CutDirection::ClientToServer, r.request_keypath.as_str());
    if !cut_by_dir_kp.contains_key(&req_key) {
        return Err(RpcSplitError::InvalidSpec {
            detail: format!(
                "route `{}` request_keypath `{}` does not cross ClientToServer on the certified cut",
                r.route_id, r.request_keypath
            ),
        });
    }
    let resp_key = (CutDirection::ServerToClient, r.response_keypath.as_str());
    if !cut_by_dir_kp.contains_key(&resp_key) {
        return Err(RpcSplitError::InvalidSpec {
            detail: format!(
                "route `{}` response_keypath `{}` does not cross ServerToClient on the certified cut",
                r.route_id, r.response_keypath
            ),
        });
    }
    bound_cut_keys.insert(req_key);
    bound_cut_keys.insert(resp_key);
    if staged.compiled.rule_id(&r.request_rule).is_none()
        || staged.compiled.rule_id(&r.response_rule).is_none()
    {
        return Err(RpcSplitError::InvalidSpec {
            detail: format!(
                "route `{}` references undefined grammar rule `{}` or `{}`",
                r.route_id, r.request_rule, r.response_rule
            ),
        });
    }
    validate_route_server_cap(r, server_cap_set)
}

fn validate_route_server_cap(
    r: &RpcRouteBinding,
    server_cap_set: &FastHashSet<&str>,
) -> Result<(), RpcSplitError> {
    if r.required_server_cap.trim().is_empty()
        || has_forbidden_wire_lit_chars(&r.required_server_cap)
    {
        return Err(RpcSplitError::CapabilityDenied {
            boundary: r.route_id.clone(),
            detail: format!(
                "route `{}` targeting server partition must declare a non-empty required_server_cap without control/quote/backslash/`$` characters",
                r.route_id
            ),
        });
    }
    if !server_cap_set.contains(r.required_server_cap.as_str()) {
        return Err(RpcSplitError::CapabilityDenied {
            boundary: r.route_id.clone(),
            detail: format!(
                "route `{}` requires server capability `{}` not granted to server partition",
                r.route_id, r.required_server_cap
            ),
        });
    }
    Ok(())
}

pub(super) fn verify_all_cut_edges_bound(
    cut_plan: &RpcCutPlan,
    bound_cut_keys: &FastHashSet<(CutDirection, &str)>,
) -> Result<(), RpcSplitError> {
    for ce in &cut_plan.cut_edges {
        if !bound_cut_keys.contains(&(ce.direction, ce.keypath.as_str())) {
            return Err(RpcSplitError::InvalidSpec {
                detail: format!(
                    "unbound RPC cut edge `{}` ({:?}) crosses partition without a declared route",
                    ce.keypath, ce.direction
                ),
            });
        }
    }
    Ok(())
}
