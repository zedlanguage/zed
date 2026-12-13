//! Prelude type seeding and built-in symbol pre-interning for Phase-2 capability
//! ports, `Store`/`StoreTxn`, and port resilience policies (`R5-01a/port-types`,
//! `R5-01a/net-proc`, `R5-01a/resilience`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_types::{TypeArena, TypeId};

use crate::env::TypeEnv;

/// Phase-2 capability port, transactional `Store`/`StoreTxn`, and resilience policy
/// prelude function names registered in [`crate::standard_prelude_with_collections`].
pub(crate) const PORT_PRELUDE_FUNCS: &[&str] = &[
    "readLine",
    "readStdinBytes",
    "readFile",
    "writeFile",
    "readBytes",
    "writeBytes",
    "readFileBytes",
    "writeFileBytes",
    "fileExists",
    "readDir",
    "clockNow",
    "now",
    "wallTime",
    "netTcpListen",
    "netTcpConnect",
    "netTcpAccept",
    "netTcpSend",
    "netTcpRecv",
    "netTcpSendBytes",
    "netTcpRecvBytes",
    "netLocalAddr",
    "netUdpBind",
    "netUdpSendTo",
    "netUdpRecvFrom",
    "netClose",
    "runProc",
    "logWrite",
    "storeNew",
    "storeNewGen",
    "storeBegin",
    "storeGet",
    "storePut",
    "storeDelete",
    "storeCommit",
    "storeRollback",
    "storeGen",
    "policyTimeout",
    "policyRetry",
    "policyHedge",
    "policyBreakerNew",
    "policyBreakerCall",
    "policyRateNew",
    "policyRateAllow",
    "policyBoundNew",
    "policyBoundPush",
    "policyBoundPop",
];

/// Pre-interns all Phase-2 port domain names, result/failure atom names, and
/// linear `StoreTxn` resource tags so elaboration (`&Interner`) always resolves them.
pub(crate) fn intern_port_builtins(interner: &mut Interner) {
    for sym in [
        "ok",
        "permissionDenied",
        "ioError",
        "invalidUtf8",
        "timeout",
        "invalidLimit",
        "collision",
        "intOverflow",
        "full",
        "breakerOpen",
        "contractMismatch",
        "rateLimited",
        "stdin",
        "stdout",
        "stderr",
        "clock",
        "fs",
        "net",
        "proc",
        "log",
        "store",
        "policy",
        "StoreTxn",
        "storeCommit",
        "storeRollback",
    ] {
        let _ = interner.intern(sym);
    }
}

fn atom_ty(arena: &mut TypeArena, interner: &Interner, name: &str) -> TypeId {
    match interner.get(name) {
        Some(sym) => arena.atom(sym),
        None => arena.any,
    }
}

struct PortAtoms {
    int_ty: TypeId,
    bool_ty: TypeId,
    str_ty: TypeId,
    bytes_ty: TypeId,
    unit_ty: TypeId,
    str_arr: TypeId,
    pair_int: TypeId,
    pair_str: TypeId,
    proc_tup: TypeId,
    ok: TypeId,
    perm: TypeId,
    io_e: TypeId,
    nf: TypeId,
    utf8: TypeId,
    empty: TypeId,
    to: TypeId,
    lim: TypeId,
    coll: TypeId,
    ovf: TypeId,
    full: TypeId,
    brk: TypeId,
    cm: TypeId,
    rl: TypeId,
}

impl PortAtoms {
    fn new(a: &mut TypeArena, interner: &Interner) -> Self {
        let (int_ty, bool_ty, str_ty, bytes_ty, unit_ty) =
            (a.int_ty, a.bool_ty, a.str_ty, a.bytes_ty, a.unit);
        Self {
            int_ty,
            bool_ty,
            str_ty,
            bytes_ty,
            unit_ty,
            str_arr: a.array(str_ty),
            pair_int: a.tuple([int_ty, int_ty]),
            pair_str: a.tuple([str_ty, str_ty]),
            proc_tup: a.tuple([int_ty, str_ty, str_ty]),
            ok: atom_ty(a, interner, "ok"),
            perm: atom_ty(a, interner, "permissionDenied"),
            io_e: atom_ty(a, interner, "ioError"),
            nf: atom_ty(a, interner, "notFound"),
            utf8: atom_ty(a, interner, "invalidUtf8"),
            empty: atom_ty(a, interner, "empty"),
            to: atom_ty(a, interner, "timeout"),
            lim: atom_ty(a, interner, "invalidLimit"),
            coll: atom_ty(a, interner, "collision"),
            ovf: atom_ty(a, interner, "intOverflow"),
            full: atom_ty(a, interner, "full"),
            brk: atom_ty(a, interner, "breakerOpen"),
            cm: atom_ty(a, interner, "contractMismatch"),
            rl: atom_ty(a, interner, "rateLimited"),
        }
    }
}

fn seed_io_net_sig(a: &mut TypeArena, p: &PortAtoms, name: &str) -> Option<(Vec<TypeId>, TypeId)> {
    let sig = match name {
        "readLine" => (
            vec![],
            a.union([p.str_ty, p.unit_ty, p.perm, p.utf8, p.io_e, p.to]),
        ),
        "readStdinBytes" => (
            vec![p.int_ty],
            a.union([p.bytes_ty, p.perm, p.lim, p.io_e, p.to]),
        ),
        "readFile" => (
            vec![p.str_ty],
            a.union([p.str_ty, p.nf, p.perm, p.utf8, p.io_e, p.to]),
        ),
        "writeFile" => (
            vec![p.str_ty, p.str_ty],
            a.union([p.unit_ty, p.perm, p.io_e, p.to]),
        ),
        "readBytes" | "readFileBytes" => (
            vec![p.str_ty],
            a.union([p.bytes_ty, p.nf, p.perm, p.io_e, p.to]),
        ),
        "writeBytes" | "writeFileBytes" => (
            vec![p.str_ty, p.bytes_ty],
            a.union([p.unit_ty, p.perm, p.io_e, p.to]),
        ),
        "fileExists" => (vec![p.str_ty], a.union([p.bool_ty, p.perm, p.io_e, p.to])),
        "readDir" => (
            vec![p.str_ty],
            a.union([p.str_arr, p.nf, p.perm, p.io_e, p.to]),
        ),
        "clockNow" => (vec![], a.union([p.pair_int, p.perm, p.ovf, p.io_e, p.to])),
        "now" | "wallTime" => (vec![], a.union([p.int_ty, p.perm, p.ovf, p.io_e, p.to])),
        "netTcpListen" | "netTcpConnect" | "netUdpBind" => {
            (vec![p.str_ty], a.union([p.int_ty, p.perm, p.io_e, p.to]))
        }
        "netTcpAccept" => (
            vec![p.int_ty],
            a.union([p.int_ty, p.nf, p.perm, p.io_e, p.to]),
        ),
        "netTcpSend" => (
            vec![p.int_ty, p.str_ty],
            a.union([p.int_ty, p.nf, p.perm, p.io_e, p.to]),
        ),
        "netTcpRecv" => (
            vec![p.int_ty, p.int_ty],
            a.union([p.str_ty, p.nf, p.perm, p.lim, p.utf8, p.io_e, p.to]),
        ),
        "netTcpSendBytes" => (
            vec![p.int_ty, p.bytes_ty],
            a.union([p.int_ty, p.nf, p.perm, p.io_e, p.to]),
        ),
        "netTcpRecvBytes" => (
            vec![p.int_ty, p.int_ty],
            a.union([p.bytes_ty, p.nf, p.perm, p.lim, p.io_e, p.to]),
        ),
        "netLocalAddr" => (
            vec![p.int_ty],
            a.union([p.str_ty, p.nf, p.perm, p.io_e, p.to]),
        ),
        "netUdpSendTo" => (
            vec![p.int_ty, p.str_ty, p.str_ty],
            a.union([p.int_ty, p.nf, p.perm, p.io_e, p.to]),
        ),
        "netUdpRecvFrom" => (
            vec![p.int_ty, p.int_ty],
            a.union([p.pair_str, p.nf, p.perm, p.lim, p.utf8, p.io_e, p.to]),
        ),
        "netClose" => (vec![p.int_ty], a.union([p.ok, p.nf, p.io_e, p.to])),
        "runProc" => (
            vec![p.str_ty, p.str_arr],
            a.union([p.proc_tup, p.nf, p.perm, p.utf8, p.io_e, p.to]),
        ),
        "logWrite" => (vec![p.str_ty], a.union([p.ok, p.perm, p.io_e, p.to])),
        _ => return None,
    };
    Some(sig)
}

fn seed_store_policy_sig(
    a: &mut TypeArena,
    p: &PortAtoms,
    name: &str,
) -> Option<(Vec<TypeId>, TypeId)> {
    let sig = match name {
        "storeNew" => (vec![], a.union([p.int_ty, p.cm, p.to])),
        "storeNewGen" => (vec![p.int_ty], a.union([p.int_ty, p.lim, p.cm, p.to])),
        "storeBegin" => (vec![p.int_ty], a.union([p.int_ty, p.nf, p.cm, p.to])),
        "storeGet" => (
            vec![p.int_ty, p.int_ty, p.str_ty],
            a.union([p.str_ty, p.nf, p.cm, p.to]),
        ),
        "storePut" => (
            vec![p.int_ty, p.int_ty, p.str_ty, p.str_ty],
            a.union([p.ok, p.nf, p.cm, p.to]),
        ),
        "storeDelete" => (
            vec![p.int_ty, p.int_ty, p.str_ty],
            a.union([p.ok, p.nf, p.cm, p.to]),
        ),
        "storeCommit" => (
            vec![p.int_ty, p.int_ty],
            a.union([p.int_ty, p.coll, p.ovf, p.nf, p.cm, p.to]),
        ),
        "storeRollback" => (vec![p.int_ty, p.int_ty], a.union([p.ok, p.nf, p.cm, p.to])),
        "storeGen" => (vec![p.int_ty], a.union([p.int_ty, p.nf, p.ovf, p.to])),
        "policyTimeout" => (vec![p.int_ty, p.int_ty], a.union([p.ok, p.to, p.lim])),
        "policyRetry" | "policyHedge" => (
            vec![p.int_ty, p.int_ty, p.int_ty, p.bool_ty],
            a.union([p.pair_int, p.cm, p.lim, p.to, p.io_e]),
        ),
        "policyBreakerNew" | "policyBoundNew" => {
            (vec![p.int_ty, p.int_ty], a.union([p.int_ty, p.lim, p.to]))
        }
        "policyBreakerCall" => (
            vec![p.int_ty, p.bool_ty, p.int_ty],
            a.union([p.ok, p.brk, p.io_e, p.nf, p.lim, p.to]),
        ),
        "policyRateNew" => (
            vec![p.int_ty, p.int_ty, p.int_ty],
            a.union([p.int_ty, p.lim, p.to]),
        ),
        "policyRateAllow" => (
            vec![p.int_ty, p.int_ty],
            a.union([p.ok, p.rl, p.full, p.nf, p.lim, p.to]),
        ),
        "policyBoundPush" => (
            vec![p.int_ty, p.int_ty],
            a.union([p.ok, p.full, p.nf, p.to]),
        ),
        "policyBoundPop" => (vec![p.int_ty], a.union([p.int_ty, p.empty, p.nf, p.to])),
        _ => return None,
    };
    Some(sig)
}

/// Returns `(param_types, return_type)` for a Phase-2 capability port, store, or
/// resilience policy prelude function, or `None` for non-port prelude functions.
#[must_use]
pub(crate) fn seed_port_prelude_sig(
    env: &mut TypeEnv,
    interner: &Interner,
    name: &str,
) -> Option<(Vec<TypeId>, TypeId)> {
    let p = PortAtoms::new(&mut env.arena, interner);
    seed_io_net_sig(&mut env.arena, &p, name)
        .or_else(|| seed_store_policy_sig(&mut env.arena, &p, name))
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_resolve::{PreludeConfig, resolve_unit};
    use zed_span::FileId;
    use zed_syntax::parse_module;

    #[test]
    fn seed_all_port_prelude_sigs_with_and_without_atoms() {
        let mut init = Interner::new();
        let parsed = parse_module(FileId(0), "", &mut init);
        let resolved = resolve_unit(
            &parsed.arena,
            &parsed.top_decls,
            &init,
            &PreludeConfig::default(),
        );
        let empty_interner = Interner::new();
        let mut env = TypeEnv::new(&resolved, &mut init);
        assert!(seed_port_prelude_sig(&mut env, &empty_interner, "unknownPortFn").is_none());
        for &name in PORT_PRELUDE_FUNCS {
            assert!(
                seed_port_prelude_sig(&mut env, &empty_interner, name).is_some(),
                "empty interner failed for {name}"
            );
        }
        let mut full = Interner::new();
        intern_port_builtins(&mut full);
        for &name in PORT_PRELUDE_FUNCS {
            assert!(seed_port_prelude_sig(&mut env, &full, name).is_some());
        }
    }
}
