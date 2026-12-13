//! C-ABI (`extern "C"`) runtime entrypoints for capability-gated TCP/UDP loopback
//! networking (`R5-01a/net-proc`, `R5-01a/wire-ports-cabi`).

use crate::abi::{ctx_mut, error_atom};
use crate::abi_ports::{admit_port, budgeted_rope_string, call_host};
use crate::abi_ports_ext::{
    alloc_str_or_err, alloc_utf8_or_err, decode_max_bytes, decode_nonneg_u64, handle_to_word,
};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

/// Binds a capability-checked TCP listener at `addr`, returning its handle ID or failure atom.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`]; `addr` must be live.
#[expect(unsafe_code, reason = "C-ABI TCP listen port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_net_tcp_listen(ctx: *mut RtContext, addr: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_port(c, &[addr], |caps| !caps.net_listen.is_empty()) {
        return atom;
    }
    let addr_str = match budgeted_rope_string(c, addr) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    call_host(c, |h| h.net_tcp_listen(&addr_str)).map_or_else(|atom| atom, handle_to_word)
}

/// Opens a capability-checked TCP connection to `addr`, returning its handle ID or failure atom.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`]; `addr` must be live.
#[expect(unsafe_code, reason = "C-ABI TCP connect port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_net_tcp_connect(ctx: *mut RtContext, addr: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_port(c, &[addr], |caps| !caps.net_connect.is_empty()) {
        return atom;
    }
    let addr_str = match budgeted_rope_string(c, addr) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    call_host(c, |h| h.net_tcp_connect(&addr_str)).map_or_else(|atom| atom, handle_to_word)
}

/// Accepts one inbound TCP stream from listener `handle`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI TCP accept port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_net_tcp_accept(ctx: *mut RtContext, listener: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_port(c, &[], |caps| !caps.net_listen.is_empty()) {
        return atom;
    }
    let id = match decode_nonneg_u64(listener) {
        Ok(v) => v,
        Err(atom) => return atom,
    };
    call_host(c, |h| h.net_tcp_accept(id)).map_or_else(|atom| atom, handle_to_word)
}

/// Sends UTF-8 `data` over TCP stream `handle`, returning bytes written.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`]; `data` must be live.
#[expect(unsafe_code, reason = "C-ABI TCP send port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_net_tcp_send(
    ctx: *mut RtContext,
    handle: Word,
    data: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_port(c, &[data], |caps| {
        !caps.net_connect.is_empty() || !caps.net_listen.is_empty()
    }) {
        return atom;
    }
    let id = match decode_nonneg_u64(handle) {
        Ok(v) => v,
        Err(atom) => return atom,
    };
    let text = match budgeted_rope_string(c, data) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    match call_host(c, |h| h.net_tcp_send(id, text.as_bytes())) {
        Ok(n) => i64::try_from(n).map_or(Word::atom(builtin_atom::INT_OVERFLOW), Word::int),
        Err(atom) => atom,
    }
}

/// Receives up to `max_bytes` UTF-8 text from TCP stream `handle`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI TCP recv port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_net_tcp_recv(
    ctx: *mut RtContext,
    handle: Word,
    max_bytes: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_port(c, &[], |caps| {
        !caps.net_connect.is_empty() || !caps.net_listen.is_empty()
    }) {
        return atom;
    }
    let id = match decode_nonneg_u64(handle) {
        Ok(v) => v,
        Err(atom) => return atom,
    };
    let limit = match decode_max_bytes(c, max_bytes) {
        Ok(n) => n,
        Err(atom) => return atom,
    };
    match call_host(c, |h| h.net_tcp_recv(id, limit)) {
        Ok(bytes) => alloc_utf8_or_err(c, &bytes),
        Err(atom) => atom,
    }
}

/// Sends raw binary `Bytes` `data` over TCP stream `handle`, returning bytes written.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`]; `data` must be live.
#[expect(unsafe_code, reason = "C-ABI binary TCP send port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_net_tcp_send_bytes(
    ctx: *mut RtContext,
    handle: Word,
    data: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_port(c, &[], |caps| {
        !caps.net_connect.is_empty() || !caps.net_listen.is_empty()
    }) {
        return atom;
    }
    let id = match decode_nonneg_u64(handle) {
        Ok(v) => v,
        Err(atom) => return atom,
    };
    let bytes = match c.heap.bytes_as_slice_inner(data) {
        Ok(raw) => {
            if let Err(ref err) = c.heap.check_budget(raw.len()) {
                return error_atom(err);
            }
            raw.to_vec()
        }
        Err(ref err) => return error_atom(err),
    };
    match call_host(c, |h| h.net_tcp_send(id, &bytes)) {
        Ok(n) => i64::try_from(n).map_or(Word::atom(builtin_atom::INT_OVERFLOW), Word::int),
        Err(atom) => atom,
    }
}

/// Receives up to `max_bytes` raw binary `Bytes` from TCP stream `handle`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI binary TCP recv port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_net_tcp_recv_bytes(
    ctx: *mut RtContext,
    handle: Word,
    max_bytes: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_port(c, &[], |caps| {
        !caps.net_connect.is_empty() || !caps.net_listen.is_empty()
    }) {
        return atom;
    }
    let id = match decode_nonneg_u64(handle) {
        Ok(v) => v,
        Err(atom) => return atom,
    };
    let limit = match decode_max_bytes(c, max_bytes) {
        Ok(n) => n,
        Err(atom) => return atom,
    };
    match call_host(c, |h| h.net_tcp_recv(id, limit)) {
        Ok(bytes) => match c.heap.alloc_bytes(&bytes) {
            Ok(w) => w,
            Err(ref err) => error_atom(err),
        },
        Err(atom) => atom,
    }
}

/// Returns the local bound `ip:port` string of socket `handle`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI socket local_addr port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_net_local_addr(ctx: *mut RtContext, handle: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_port(c, &[], |caps| {
        !caps.net_connect.is_empty() || !caps.net_listen.is_empty()
    }) {
        return atom;
    }
    let id = match decode_nonneg_u64(handle) {
        Ok(v) => v,
        Err(atom) => return atom,
    };
    match call_host(c, |h| h.net_local_addr(id)) {
        Ok(addr) => alloc_str_or_err(c, &addr),
        Err(atom) => atom,
    }
}

/// Binds a capability-checked UDP socket at `addr`, returning its handle ID.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`]; `addr` must be live.
#[expect(unsafe_code, reason = "C-ABI UDP bind port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_net_udp_bind(ctx: *mut RtContext, addr: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_port(c, &[addr], |caps| !caps.net_listen.is_empty()) {
        return atom;
    }
    let addr_str = match budgeted_rope_string(c, addr) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    call_host(c, |h| h.net_udp_bind(&addr_str)).map_or_else(|atom| atom, handle_to_word)
}

/// Sends UTF-8 `data` from UDP socket `handle` to `addr`, returning bytes sent.
///
/// Uses flat `(tag, payload)` scalar pairs so x86-64 SysV ABI never skips `r9` on
/// a 16-byte struct boundary (`W3` signature = `ctx + 6 u64`).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`]; `addr`/`data` must be live.
#[expect(unsafe_code, reason = "C-ABI UDP send_to port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_net_udp_send_to(
    ctx: *mut RtContext,
    handle_t: u64,
    handle_p: u64,
    addr_t: u64,
    addr_p: u64,
    data_t: u64,
    data_p: u64,
) -> Word {
    // SAFETY: Caller passes valid boxed Word raw parts belonging to `ctx`.
    let (handle, addr, data) = unsafe {
        (
            Word::from_raw_parts(handle_t, handle_p),
            Word::from_raw_parts(addr_t, addr_p),
            Word::from_raw_parts(data_t, data_p),
        )
    };
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_port(c, &[addr, data], |caps| !caps.net_connect.is_empty()) {
        return atom;
    }
    let id = match decode_nonneg_u64(handle) {
        Ok(v) => v,
        Err(atom) => return atom,
    };
    let addr_str = match budgeted_rope_string(c, addr) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    let text = match budgeted_rope_string(c, data) {
        Ok(s) => s,
        Err(ref err) => return error_atom(err),
    };
    match call_host(c, |h| h.net_udp_send_to(id, &addr_str, text.as_bytes())) {
        Ok(n) => i64::try_from(n).map_or(Word::atom(builtin_atom::INT_OVERFLOW), Word::int),
        Err(atom) => atom,
    }
}

/// Receives one UDP datagram on `handle` up to `max_bytes`, returning `(peer_addr, payload)`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI UDP recv_from port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_net_udp_recv_from(
    ctx: *mut RtContext,
    handle: Word,
    max_bytes: Word,
) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = admit_port(c, &[], |caps| !caps.net_listen.is_empty()) {
        return atom;
    }
    let id = match decode_nonneg_u64(handle) {
        Ok(v) => v,
        Err(atom) => return atom,
    };
    let limit = match decode_max_bytes(c, max_bytes) {
        Ok(n) => n,
        Err(atom) => return atom,
    };
    let (peer, bytes) = match call_host(c, |h| h.net_udp_recv_from(id, limit)) {
        Ok(res) => res,
        Err(atom) => return atom,
    };
    let peer_w = alloc_str_or_err(c, &peer);
    if peer_w.as_atom().is_some() {
        return peer_w;
    }
    let data_w = alloc_utf8_or_err(c, &bytes);
    if data_w.as_atom().is_some() {
        // SAFETY: `peer_w` was freshly allocated with rc=1.
        let _ = unsafe { c.heap.dec_rc(peer_w) };
        return data_w;
    }
    let tup = c.heap.alloc_tuple_inner(&[peer_w, data_w]);
    // SAFETY: `alloc_tuple_inner` retained both words (or failed cleanly).
    let _ = unsafe { c.heap.dec_rc(peer_w) };
    // SAFETY: Same ownership transfer for `data_w`.
    let _ = unsafe { c.heap.dec_rc(data_w) };
    match tup {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Closes a previously opened TCP/UDP socket handle, returning `#ok` or `#notFound`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`].
#[expect(unsafe_code, reason = "C-ABI socket close port entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_port_net_close(ctx: *mut RtContext, handle: Word) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if let Err(atom) = c.check_limits(1) {
        return atom;
    }
    let id = match decode_nonneg_u64(handle) {
        Ok(v) => v,
        Err(atom) => return atom,
    };
    call_host(c, |h| h.net_close(id)).map_or_else(|atom| atom, |()| Word::atom(builtin_atom::OK))
}
