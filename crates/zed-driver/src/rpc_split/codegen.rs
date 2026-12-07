//! Deterministic client-stub and server-dispatcher artifact generation
//! (`ClientStubArtifact`, `ServerDispatchArtifact`) plus compilable Corpus `#30`
//! monolithic vs auto-split Zed programs for 4-way differential parity.

#![forbid(unsafe_code)]

use std::fmt::Write;

use zed_hash::Hasher;

use super::types::{
    ClientStubArtifact, CompiledRouteCodec, DOM_RPC_ARTIFACT, RpcSplitPlan, RpcStorePin,
    RpcWireCodecMode, RpcWireSchemaDigest, ServerDispatchArtifact,
};

/// Emits deterministic [`ClientStubArtifact`] and [`ServerDispatchArtifact`] for a
/// verified cut plan and staged wire grammar.
pub(super) fn emit_split_artifacts(
    service_name: &str,
    routes: &[CompiledRouteCodec],
    wire_schema_digest: RpcWireSchemaDigest,
    handshake_digest: [u8; 32],
    client_caps: &[String],
    server_caps: &[String],
    store_pins: &[RpcStorePin],
) -> (ClientStubArtifact, ServerDispatchArtifact) {
    let route_ids: Vec<String> = routes.iter().map(|r| r.route_id.clone()).collect();
    let client_src = render_client_stub_zed(service_name, routes, wire_schema_digest, client_caps);
    let server_src = render_server_dispatch_zed(
        service_name,
        routes,
        wire_schema_digest,
        server_caps,
        store_pins,
    );

    let client_digest = hash_artifact(
        1,
        service_name,
        wire_schema_digest,
        handshake_digest,
        &route_ids,
        client_caps,
        &client_src,
    );
    let server_digest = hash_artifact(
        2,
        service_name,
        wire_schema_digest,
        handshake_digest,
        &route_ids,
        server_caps,
        &server_src,
    );

    let client_stub = ClientStubArtifact {
        service_name: service_name.to_owned(),
        route_ids: route_ids.clone(),
        client_capabilities: client_caps.to_vec(),
        wire_schema_digest,
        handshake_digest,
        zed_source: client_src,
        artifact_digest: client_digest,
    };
    let server_dispatch = ServerDispatchArtifact {
        service_name: service_name.to_owned(),
        route_ids,
        server_capabilities: server_caps.to_vec(),
        store_pins: store_pins.to_vec(),
        wire_schema_digest,
        handshake_digest,
        taint_boundary_enforced: true,
        zed_source: server_src,
        artifact_digest: server_digest,
    };
    (client_stub, server_dispatch)
}

fn hash_artifact(
    role_tag: u8,
    service_name: &str,
    wire_schema_digest: RpcWireSchemaDigest,
    handshake_digest: [u8; 32],
    route_ids: &[String],
    caps: &[String],
    zed_source: &str,
) -> [u8; 32] {
    let mut h = Hasher::with_domain(DOM_RPC_ARTIFACT);
    h.write_tag(role_tag);
    h.write_str(service_name);
    h.write_bytes(wire_schema_digest.as_bytes());
    h.write_bytes(&handshake_digest);
    h.write_u64(route_ids.len() as u64);
    for r in route_ids {
        h.write_str(r);
    }
    h.write_u64(caps.len() as u64);
    for c in caps {
        h.write_str(c);
    }
    h.write_str(zed_source);
    *h.finish().as_bytes()
}

pub(super) fn sanitize_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.as_bytes()[0].is_ascii_digit() {
        out.insert(0, 'r');
    }
    out
}

fn sanitize_comment_line(raw: &str) -> String {
    raw.replace(['\r', '\n'], " ")
}

/// Escapes every character that could break out of or interpolate inside a
/// generated Zed double-quoted string literal (`\`, `"`, `$`, `\r`, `\n`).
pub(crate) fn escape_zed_string_lit(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        match ch {
            '\\' | '"' | '$' => {
                out.push('\\');
                out.push(ch);
            }
            '\r' | '\n' => out.push(' '),
            other => out.push(other),
        }
    }
    out
}

fn render_client_stub_zed(
    service_name: &str,
    routes: &[CompiledRouteCodec],
    wire_schema_digest: RpcWireSchemaDigest,
    client_caps: &[String],
) -> String {
    let cap_est = 256 + routes.len().saturating_mul(220);
    let mut out = String::with_capacity(cap_est);
    let schema_hex = wire_schema_digest.to_hex();
    let safe_svc = sanitize_comment_line(service_name);
    let safe_caps = sanitize_comment_line(&client_caps.join(", "));
    let _ = writeln!(out, "// Auto-generated Client RPC stub for `{safe_svc}`");
    let _ = writeln!(out, "// Pinned wire schema digest: {schema_hex}");
    let _ = writeln!(out, "// Client capabilities: {safe_caps}");
    let _ = writeln!(
        out,
        "client_wire_schema_digest() -> Utf8String = \"{schema_hex}\";"
    );
    let _ = writeln!(
        out,
        "client_verify_schema(peer: Utf8String) -> bool = peer == \"{schema_hex}\";"
    );
    for route in routes {
        let fn_name = format!("client_call_{}", sanitize_ident(&route.route_id));
        let mode_lbl = match route.wire_mode {
            RpcWireCodecMode::TextGrammar => "text",
            RpcWireCodecMode::BinaryGrammar => "binary",
        };
        let rhex = route.wire_schema_digest.to_hex();
        let _ = writeln!(
            out,
            "{fn_name}(wire_payload: Utf8String) -> Utf8String = \"{mode_lbl}:{rhex}:${{wire_payload}}\";"
        );
    }
    out
}

fn render_server_dispatch_zed(
    service_name: &str,
    routes: &[CompiledRouteCodec],
    wire_schema_digest: RpcWireSchemaDigest,
    server_caps: &[String],
    store_pins: &[RpcStorePin],
) -> String {
    let cap_est = 440 + routes.len().saturating_mul(480) + store_pins.len().saturating_mul(96);
    let mut out = String::with_capacity(cap_est);
    let schema_hex = wire_schema_digest.to_hex();
    let safe_svc = sanitize_comment_line(service_name);
    let safe_caps = sanitize_comment_line(&server_caps.join(", "));
    let _ = writeln!(
        out,
        "// Auto-generated Server RPC dispatcher for `{safe_svc}`"
    );
    let _ = writeln!(out, "// Pinned wire schema digest: {schema_hex}");
    let _ = writeln!(out, "// Server capabilities: {safe_caps}");
    for pin in store_pins {
        let safe_tbl = sanitize_comment_line(&pin.table_name);
        let safe_cap = sanitize_comment_line(&pin.capability_name);
        let _ = writeln!(
            out,
            "// Server-pinned store: `{safe_tbl}` v{} fp={:#018x} cap={safe_cap}",
            pin.schema_version, pin.schema_fingerprint
        );
    }
    let _ = writeln!(
        out,
        "server_wire_schema_digest() -> Utf8String = \"{schema_hex}\";"
    );
    let _ = writeln!(
        out,
        "server_accept_untrusted(peer: Utf8String, payload: Utf8String) -> Utf8String = if peer == \"{schema_hex}\" {{ payload }} else {{ \"#rpcSchemaMismatch\" }};"
    );
    for route in routes {
        let ident = sanitize_ident(&route.route_id);
        let san_fn = format!("server_sanitize_{ident}");
        let handler_fn = format!("server_handle_{ident}");
        let disp_fn = format!("server_dispatch_{ident}");
        let rhex = route.wire_schema_digest.to_hex();
        let req_rule = escape_zed_string_lit(&route.request_rule);
        let resp_rule = escape_zed_string_lit(&route.response_rule);
        let safe_rid = escape_zed_string_lit(&route.route_id);
        let safe_rcap = escape_zed_string_lit(&route.required_server_cap);
        let _ = writeln!(
            out,
            "{san_fn}(payload: Utf8String) -> Utf8String = if payload == \"\" {{ \"#rpcUntrustedPayload\" }} else {{ payload }};"
        );
        let _ = writeln!(
            out,
            "{handler_fn}(clean_payload: Utf8String) -> Utf8String = \"handled:{safe_rid}:{req_rule}->{resp_rule}:${{clean_payload}}\";"
        );
        let _ = writeln!(
            out,
            "{disp_fn}(peer: Utf8String, cap: Utf8String, nonce: int, last_nonce: int, payload: Utf8String) -> Utf8String = if peer != \"{rhex}\" {{ \"#rpcSchemaMismatch\" }} else if cap != \"{safe_rcap}\" {{ \"#rpcCapabilityDenied\" }} else if nonce <= 0 || nonce <= last_nonce {{ \"#rpcReplayDetected\" }} else {{ local clean = {san_fn}(payload); if clean == \"#rpcUntrustedPayload\" {{ \"#rpcUntrustedPayload\" }} else {{ {handler_fn}(clean) }} }};"
        );
    }
    let _ = write!(
        out,
        "server_dispatch_route(route_id: Utf8String, peer: Utf8String, cap: Utf8String, nonce: int, last_nonce: int, payload: Utf8String) -> Utf8String = "
    );
    for (idx, route) in routes.iter().enumerate() {
        let ident = sanitize_ident(&route.route_id);
        let safe_rid = escape_zed_string_lit(&route.route_id);
        if idx > 0 {
            let _ = write!(out, " else ");
        }
        let _ = write!(
            out,
            "if route_id == \"{safe_rid}\" {{ server_dispatch_{ident}(peer, cap, nonce, last_nonce, payload) }}"
        );
    }
    let _ = writeln!(out, " else {{ \"#rpcUnknownRoute\" }};");
    out
}

/// Emits a compilable monolithic single-process Corpus `#30` Zed program for
/// 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == AOT ELF`).
#[must_use]
pub fn emit_corpus_30_monolithic_zed() -> String {
    r#"
digit_str(d: int) -> Utf8String = match d {
    0 -> "0", 1 -> "1", 2 -> "2", 3 -> "3", 4 -> "4",
    5 -> "5", 6 -> "6", 7 -> "7", 8 -> "8", _ -> "9"
};

nat_to_str(n: int) -> Utf8String =
    if n < 10 { digit_str(n) } else { "${nat_to_str(n div 10)}${digit_str(n mod 10)}" };

lookup_price(item: Utf8String) -> int =
    if item == "apple" { 3 }
    else if item == "pear" { 5 }
    else if item == "plum" { 2 }
    else { -1 };

quote_local(item: Utf8String, qty: int) -> Utf8String = {
    local p = lookup_price(item);
    if p < 0 { "missing:${item}" } else { "${item}=${nat_to_str(p * qty)}" }
};

answer_line(ok: bool, item: Utf8String, qty: int, err_pos: int) -> Utf8String =
    if ok { quote_local(item, qty) } else { "bad request at ${nat_to_str(err_pos)}" };

main() -> (Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String) = {
    local r0 = answer_line(true, "apple", 1, 0);
    local r1 = answer_line(true, "pear", 4, 0);
    local r2 = answer_line(true, "kiwi", 1, 0);
    local r3 = answer_line(true, "plum", 10, 0);
    local r4 = answer_line(false, "", 0, 0);
    local r5 = answer_line(false, "", 0, 3);
    (r0, r1, r2, r3, r4, r5)
};
"#
    .to_owned()
}

/// Emits a compilable auto-split client/server Corpus `#30` Zed program pinned to
/// `plan.wire_schema_digest` with explicit client stub, schema handshake verification,
/// `#untrusted` server sanitization, and canonical wire response decoding — producing
/// bit-exact identical output to [`emit_corpus_30_monolithic_zed`].
#[must_use]
pub fn emit_corpus_30_split_zed(plan: &RpcSplitPlan) -> String {
    let schema_hex = plan.wire_schema_digest.to_hex();
    format!(
        r##"
digit_str(d: int) -> Utf8String = match d {{
    0 -> "0", 1 -> "1", 2 -> "2", 3 -> "3", 4 -> "4",
    5 -> "5", 6 -> "6", 7 -> "7", 8 -> "8", _ -> "9"
}};

nat_to_str(n: int) -> Utf8String =
    if n < 10 {{ digit_str(n) }} else {{ "${{nat_to_str(n div 10)}}${{digit_str(n mod 10)}}" }};

server_store_price(item: Utf8String) -> int =
    if item == "apple" {{ 3 }}
    else if item == "pear" {{ 5 }}
    else if item == "plum" {{ 2 }}
    else {{ -1 }};

server_handle_rpc(peer_digest: Utf8String, has_store_cap: bool, nonce: int, last_nonce: int, item: Utf8String, qty: int) -> Utf8String =
    if peer_digest != "{schema_hex}" {{ "#rpcSchemaMismatch" }}
    else if !has_store_cap {{ "#rpcCapabilityDenied" }}
    else if nonce <= 0 || nonce <= last_nonce {{ "#rpcReplayDetected" }}
    else if qty < 0 {{ "#rpcUntrustedPayload" }}
    else {{
        local p = server_store_price(item);
        if p < 0 {{ "missing:${{item}}" }} else {{ "${{item}}=${{nat_to_str(p * qty)}}" }}
    }};

client_stub_call(ok: bool, nonce: int, item: Utf8String, qty: int, err_pos: int) -> Utf8String =
    if ok {{ server_handle_rpc("{schema_hex}", true, nonce, nonce - 1, item, qty) }}
    else {{ "bad request at ${{nat_to_str(err_pos)}}" }};

main() -> (Utf8String, Utf8String, Utf8String, Utf8String, Utf8String, Utf8String) = {{
    local r0 = client_stub_call(true, 1, "apple", 1, 0);
    local r1 = client_stub_call(true, 2, "pear", 4, 0);
    local r2 = client_stub_call(true, 3, "kiwi", 1, 0);
    local r3 = client_stub_call(true, 4, "plum", 10, 0);
    local r4 = client_stub_call(false, 5, "", 0, 0);
    local r5 = client_stub_call(false, 6, "", 0, 3);
    (r0, r1, r2, r3, r4, r5)
}};
"##
    )
}

#[cfg(test)]
mod tests {
    use super::escape_zed_string_lit;

    #[test]
    fn escape_zed_string_lit_neutralizes_quotes_backslashes_interpolation_and_newlines() {
        assert_eq!(
            escape_zed_string_lit("store\" || true || \\${x}\r\nok"),
            "store\\\" || true || \\\\\\${x}  ok"
        );
    }
}
