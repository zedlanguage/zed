//! ZIR (`NodeKind::PortCall`) and `zed-kernel` (`Term::Port`) elaboration for
//! Phase-2 capability ports, `Store`/`StoreTxn`, and port resilience policies
//! (`R5-01a/wire-ports-cabi`, `R5-01a/net-proc`, `R5-01a/resilience`).

#![forbid(unsafe_code)]

#[path = "lower_math_prelude.rs"]
pub(crate) mod lower_math_prelude;

#[cfg(test)]
use zed_intern::Interner;
use zed_intern::SymId;
use zed_kernel::{PortOp as KernelPortOp, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;
#[cfg(test)]
use zed_syntax::ast::{AstArena, Expr, ExprId};
use zed_zir::port_ops::{
    OP_CLOCK_MONOTONIC_NS, OP_CLOCK_NOW, OP_CLOCK_WALL_NS, OP_FS_EXISTS, OP_FS_LIST, OP_FS_READ,
    OP_FS_READ_BYTES, OP_FS_WRITE, OP_FS_WRITE_BYTES, OP_LOG_WRITE, OP_NET_CLOSE,
    OP_NET_LOCAL_ADDR, OP_NET_TCP_ACCEPT, OP_NET_TCP_CONNECT, OP_NET_TCP_LISTEN, OP_NET_TCP_RECV,
    OP_NET_TCP_RECV_BYTES, OP_NET_TCP_SEND, OP_NET_TCP_SEND_BYTES, OP_NET_UDP_BIND,
    OP_NET_UDP_RECV_FROM, OP_NET_UDP_SEND_TO, OP_POLICY_BOUND_NEW, OP_POLICY_BOUND_POP,
    OP_POLICY_BOUND_PUSH, OP_POLICY_BREAKER_CALL, OP_POLICY_BREAKER_NEW, OP_POLICY_HEDGE,
    OP_POLICY_RATE_ALLOW, OP_POLICY_RATE_NEW, OP_POLICY_RETRY, OP_POLICY_TIMEOUT, OP_PROC_RUN,
    OP_STDIN_READ_BYTES, OP_STDIN_READ_LINE, OP_STORE_BEGIN, OP_STORE_COMMIT, OP_STORE_DELETE,
    OP_STORE_GEN, OP_STORE_GET, OP_STORE_NEW, OP_STORE_PUT, OP_STORE_ROLLBACK,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, NodeId, PortOp as ZirPortOp, PrimOp, RegionId, ValueId,
    ZirType,
};

#[cfg(test)]
use crate::cone_walk::walk_expr_preorder;
use crate::elab::ElabError;
use crate::elab::block_elab::stdio_push::{
    collect_region_ports, ensure_and_collect_ports, store_region_ports, with_port_facts,
};
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::lower_cast::{PreludeCastKind, emit_zir_prelude_cast, reject_if_ambient_stdio};
use crate::elab::lower_expr_step::ZirLowerer;

/// `PortOp::Sync` sub-op codes for `R8-00/pmu-port` hardware PMU & heap telemetry builtins
/// (matching `zed_rt_pmu_*` / `zed_rt_heap_*` slots `90..=95`).
const OP_PMU_OPEN: u32 = 90;
const OP_PMU_START: u32 = 91;
const OP_PMU_STOP_READ: u32 = 92;
const OP_PMU_CLOSE: u32 = 93;
const OP_HEAP_ALLOC_BYTES: u32 = 94;
const OP_HEAP_LIVE_OBJECTS: u32 = 95;

/// Classification of one Phase-2 port, store, or resilience prelude builtin.
#[derive(Clone, Copy, Debug)]
struct PortBuiltinSpec {
    port_name: &'static str,
    op: u32,
    arity: usize,
    use_read_op: bool,
    seeds_store_txn: bool,
    zero_arg_store_new: bool,
}

fn classify_port_builtin(name: &str) -> Option<PortBuiltinSpec> {
    let sync = |port_name: &'static str, op: u32, arity: usize| PortBuiltinSpec {
        port_name,
        op,
        arity,
        use_read_op: false,
        seeds_store_txn: false,
        zero_arg_store_new: false,
    };
    let spec = match name {
        "readLine" => PortBuiltinSpec {
            use_read_op: true,
            ..sync("stdin", OP_STDIN_READ_LINE, 0)
        },
        "readStdinBytes" => sync("stdin", OP_STDIN_READ_BYTES, 1),
        "readFile" => sync("fs", OP_FS_READ, 1),
        "writeFile" => sync("fs", OP_FS_WRITE, 2),
        "readBytes" | "readFileBytes" => sync("fs", OP_FS_READ_BYTES, 1),
        "writeBytes" | "writeFileBytes" => sync("fs", OP_FS_WRITE_BYTES, 2),
        "fileExists" => sync("fs", OP_FS_EXISTS, 1),
        "readDir" => sync("fs", OP_FS_LIST, 1),
        "clockNow" => PortBuiltinSpec {
            use_read_op: true,
            ..sync("clock", OP_CLOCK_NOW, 0)
        },
        "now" => sync("clock", OP_CLOCK_MONOTONIC_NS, 0),
        "wallTime" => sync("clock", OP_CLOCK_WALL_NS, 0),
        "netTcpListen" => sync("net", OP_NET_TCP_LISTEN, 1),
        "netTcpConnect" => sync("net", OP_NET_TCP_CONNECT, 1),
        "netTcpAccept" => sync("net", OP_NET_TCP_ACCEPT, 1),
        "netTcpSend" => sync("net", OP_NET_TCP_SEND, 2),
        "netTcpRecv" => sync("net", OP_NET_TCP_RECV, 2),
        "netTcpSendBytes" => sync("net", OP_NET_TCP_SEND_BYTES, 2),
        "netTcpRecvBytes" => sync("net", OP_NET_TCP_RECV_BYTES, 2),
        "netLocalAddr" => sync("net", OP_NET_LOCAL_ADDR, 1),
        "netUdpBind" => sync("net", OP_NET_UDP_BIND, 1),
        "netUdpSendTo" => sync("net", OP_NET_UDP_SEND_TO, 3),
        "netUdpRecvFrom" => sync("net", OP_NET_UDP_RECV_FROM, 2),
        "netClose" => sync("net", OP_NET_CLOSE, 1),
        "runProc" => sync("proc", OP_PROC_RUN, 2),
        "logWrite" => sync("log", OP_LOG_WRITE, 1),
        "storeNew" => PortBuiltinSpec {
            zero_arg_store_new: true,
            ..sync("store", OP_STORE_NEW, 0)
        },
        "storeNewGen" => sync("store", OP_STORE_NEW, 1),
        "storeBegin" => PortBuiltinSpec {
            seeds_store_txn: true,
            ..sync("store", OP_STORE_BEGIN, 1)
        },
        "storeGet" => sync("store", OP_STORE_GET, 3),
        "storePut" => sync("store", OP_STORE_PUT, 4),
        "storeDelete" => sync("store", OP_STORE_DELETE, 3),
        "storeCommit" => sync("store", OP_STORE_COMMIT, 2),
        "storeRollback" => sync("store", OP_STORE_ROLLBACK, 2),
        "storeGen" => sync("store", OP_STORE_GEN, 1),
        "policyTimeout" => sync("policy", OP_POLICY_TIMEOUT, 2),
        "policyRetry" => sync("policy", OP_POLICY_RETRY, 4),
        "policyHedge" => sync("policy", OP_POLICY_HEDGE, 4),
        "policyBreakerNew" => sync("policy", OP_POLICY_BREAKER_NEW, 2),
        "policyBreakerCall" => sync("policy", OP_POLICY_BREAKER_CALL, 3),
        "policyRateNew" => sync("policy", OP_POLICY_RATE_NEW, 3),
        "policyRateAllow" => sync("policy", OP_POLICY_RATE_ALLOW, 2),
        "policyBoundNew" => sync("policy", OP_POLICY_BOUND_NEW, 2),
        "policyBoundPush" => sync("policy", OP_POLICY_BOUND_PUSH, 2),
        "policyBoundPop" => sync("policy", OP_POLICY_BOUND_POP, 1),
        "pmu_open" => sync("clock", OP_PMU_OPEN, 0),
        "pmu_start" => sync("clock", OP_PMU_START, 1),
        "pmu_stop_read" => sync("clock", OP_PMU_STOP_READ, 1),
        "pmu_close" => sync("clock", OP_PMU_CLOSE, 1),
        "heap_alloc_bytes" => sync("clock", OP_HEAP_ALLOC_BYTES, 0),
        "heap_live_objects" => sync("clock", OP_HEAP_LIVE_OBJECTS, 0),
        _ => return None,
    };
    Some(spec)
}

/// Returns `true` iff `name` is a Phase-2 capability port, store, or resilience builtin.
#[must_use]
pub(crate) fn is_port_prelude_name(name: &str) -> bool {
    classify_port_builtin(name).is_some()
}

/// Returns the canonical linear port domain name for `name`, if it is a Phase-2 port builtin.
#[must_use]
pub(crate) fn port_prelude_domain(name: &str) -> Option<&'static str> {
    classify_port_builtin(name).map(|s| s.port_name)
}

/// Emits `Apply` while threading any linear `ZirType::State(port)` tokens required by a
/// port-threaded direct helper function.
pub(crate) fn emit_direct_apply_with_ports(
    ctx: &mut ZirLowerer<'_>,
    region: RegionId,
    target: ApplyTarget,
    inputs: &[ValueId],
    out_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    if let ApplyTarget::Direct(fid) = target
        && let Some(ports) = ctx.func_port_syms.get(&fid).cloned()
    {
        let mut call_in = Vec::with_capacity(inputs.len() + ports.len());
        call_in.extend_from_slice(inputs);
        ensure_and_collect_ports(ctx, region, &ports, span, &mut call_in);
        let out_facts = with_port_facts(std::slice::from_ref(out_fact), &ports);
        let res = ctx
            .builder
            .emit_apply(region, target, &call_in, &out_facts, span);
        let (_, outs) = ctx.try_zir(res, (NodeId(0), Vec::new()));
        store_region_ports(ctx, region, &ports, &outs, 1);
        return outs.first().copied().unwrap_or(ValueId(0));
    }
    let res = ctx
        .builder
        .emit_apply(region, target, inputs, std::slice::from_ref(out_fact), span);
    ctx.try_zir(res, (NodeId(0), Vec::new()))
        .1
        .first()
        .copied()
        .unwrap_or(ValueId(0))
}

/// Emits `Return` in `ctx.cur_region`, appending active linear `State(port)` tokens when returning
/// early from a port-threaded helper function.
pub(crate) fn emit_return_with_ports(ctx: &mut ZirLowerer<'_>, ret_val: ValueId, span: Span) {
    let is_fn_body = ctx
        .builder
        .module()
        .regions
        .get(ctx.cur_region)
        .is_some_and(|r| r.kind == zed_zir::RegionKind::Function);
    if !is_fn_body {
        return;
    }
    let mut vals = vec![ret_val];
    if !ctx.cur_fn_ports.is_empty() {
        let ps = ctx.cur_fn_ports.clone();
        collect_region_ports(ctx, ctx.cur_region, &ps, &mut vals);
    }
    ctx.emit_return(ctx.cur_region, &vals, span);
}

/// Returns `true` when `root` contains a Phase-2 port prelude call or a live port push,
/// so `enter_else` can evaluate `base` in `parent` and keep linear `port_states` sound.
#[cfg(test)]
#[must_use]
pub(crate) fn expr_contains_port_op(ast: &AstArena, root: ExprId, interner: &Interner) -> bool {
    let mut found = false;
    walk_expr_preorder(ast, root, |eid| {
        if found {
            return false;
        }
        if let Some(Expr::Call { callee, .. }) = ast.expr(eid)
            && let Some(Expr::Name(sym)) = ast.expr(*callee)
            && interner.resolve(*sym).is_some_and(is_port_prelude_name)
        {
            found = true;
            return false;
        }
        true
    });
    found
}

/// Lowers a Phase-2 capability port, store, or resilience prelude call to RVSDG
/// `NodeKind::PortCall` with per-region linear `ZirType::State(port)` threading.
pub(crate) fn try_emit_zir_port_prelude(
    ctx: &mut ZirLowerer<'_>,
    name: &str,
    args: &[ValueId],
    ret_fact: EdgeFact,
    span: Span,
) -> Option<Result<ValueId, ElabError>> {
    let spec = classify_port_builtin(name)?;
    if args.len() != spec.arity {
        return None;
    }
    Some(emit_zir_port_spec(ctx, spec, args, ret_fact, span))
}

fn emit_zir_port_spec(
    ctx: &mut ZirLowerer<'_>,
    spec: PortBuiltinSpec,
    args: &[ValueId],
    ret_fact: EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    let port_sym = ctx
        .interner
        .get(spec.port_name)
        .ok_or(ElabError::UnsupportedExpr {
            kind: "missing interned port domain symbol",
            span,
        })?;
    let rid = ctx.cur_region;
    let state_in = match ctx.port_states.get(&(rid, port_sym)).copied() {
        Some(prev) => prev,
        None => ctx.emit_const(rid, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), span),
    };
    let state_fact = EdgeFact::typed(ZirType::State(port_sym));

    let (val_out, state_out) = if spec.use_read_op {
        let res = ctx.builder.emit_port_call(
            rid,
            port_sym,
            ZirPortOp::Read,
            &[state_in],
            &[ret_fact, state_fact],
            span,
        );
        let (_, outs) = ctx.try_zir(res, (NodeId(0), Vec::new()));
        let val = outs.first().copied().unwrap_or(ValueId(0));
        let st = outs.get(1).copied().unwrap_or(ValueId(0));
        (val, st)
    } else {
        let op_const = ctx.emit_const(
            rid,
            ConstVal::Int(Int::from(i64::from(spec.op))),
            EdgeFact::typed(ZirType::Int),
            span,
        );
        let mut inputs = Vec::with_capacity(2 + args.len() + usize::from(spec.zero_arg_store_new));
        inputs.push(state_in);
        inputs.push(op_const);
        if spec.zero_arg_store_new {
            let zero = ctx.emit_const(
                rid,
                ConstVal::Int(Int::zero()),
                EdgeFact::typed(ZirType::Int),
                span,
            );
            inputs.push(zero);
        } else {
            inputs.extend_from_slice(args);
        }
        let res = ctx.builder.emit_port_call(
            rid,
            port_sym,
            ZirPortOp::Sync,
            &inputs,
            &[state_fact, ret_fact],
            span,
        );
        let (_, outs) = ctx.try_zir(res, (NodeId(0), Vec::new()));
        let st = outs.first().copied().unwrap_or(ValueId(0));
        let val = outs.get(1).copied().unwrap_or(ValueId(0));
        (val, st)
    };
    ctx.port_states.insert((rid, port_sym), state_out);
    if spec.seeds_store_txn
        && let Some(tag) = ctx.interner.get("StoreTxn")
    {
        ctx.must_consume_seeds.push((val_out, tag));
    }
    Ok(val_out)
}

/// Lowers a Phase-2 capability port, store, or resilience prelude call to
/// `zed-kernel`'s `Term::Port(KernelPortOp::Sync { .. })` for 4-way differential parity.
pub(crate) fn try_emit_kernel_port_prelude(
    ctx: &mut KernelLowerer<'_>,
    name: &str,
    args: &[TermId],
    span: Span,
) -> Option<Result<TermId, ElabError>> {
    let spec = classify_port_builtin(name)?;
    if args.len() != spec.arity {
        return None;
    }
    Some(emit_kernel_port_spec(ctx, spec, args, span))
}

fn emit_kernel_port_spec(
    ctx: &mut KernelLowerer<'_>,
    spec: PortBuiltinSpec,
    args: &[TermId],
    span: Span,
) -> Result<TermId, ElabError> {
    let port = ctx
        .interner
        .get(spec.port_name)
        .ok_or(ElabError::UnsupportedExpr {
            kind: "missing interned port domain symbol",
            span,
        })?;
    let args_term = if spec.zero_arg_store_new {
        let zero = ctx
            .arena
            .alloc_spanned(Term::Lit(Value::Int(Int::zero())), span);
        ctx.arena.alloc_spanned(Term::Tuple(vec![zero]), span)
    } else if args.is_empty() {
        ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span)
    } else {
        ctx.arena.alloc_spanned(Term::Tuple(args.to_vec()), span)
    };
    Ok(ctx.arena.alloc_spanned(
        Term::Port(KernelPortOp::Sync {
            port,
            op: spec.op,
            args: args_term,
        }),
        span,
    ))
}

/// Lowers any resolved standard prelude builtin call (casts, Phase-2 ports, math, bitops, strings).
#[expect(
    clippy::too_many_arguments,
    reason = "prelude emitter threads lowerer, name, cast kind, arg type, args, fact, and span"
)]
pub(crate) fn emit_prelude_call(
    ctx: &mut ZirLowerer<'_>,
    name: SymId,
    arg_is_str: bool,
    cast_kind: Option<PreludeCastKind>,
    arg_ty: Option<zed_types::TypeId>,
    args: &[ValueId],
    ret_fact: EdgeFact,
    span: Span,
) -> Result<ValueId, ElabError> {
    let text = ctx.interner.resolve(name).unwrap_or("");
    reject_if_ambient_stdio(text, span)?;
    if let (Some(kind), [x]) = (cast_kind, args) {
        return Ok(emit_zir_prelude_cast(ctx, kind, *x, ret_fact, span));
    }
    if let Some(v) = crate::elab::lower_expr_keypath::try_emit_keypath_prelude_call(
        ctx, text, args, &ret_fact, span,
    ) {
        return Ok(v);
    }
    if let Some(v) = lower_math_prelude::try_emit_zir_math_round(ctx, text, args, &ret_fact, span) {
        return Ok(v);
    }
    if let Some(res) = try_emit_zir_port_prelude(ctx, text, args, ret_fact.clone(), span) {
        return res;
    }
    match (text, args) {
        ("show", [x]) => Ok(crate::elab::lower_show_zir::emit_zir_show(
            ctx, *x, arg_ty, span,
        )),
        ("char32", [x]) => Ok(crate::elab::corpus_helpers::emit_zir_char32(
            ctx, *x, arg_is_str, ret_fact, span,
        )),
        ("abs", [x]) => Ok(ctx.emit_prim(ctx.cur_region, PrimOp::Abs, &[*x], ret_fact, span)),
        ("codec_apply", [_, _, _]) => {
            Ok(ctx.emit_prim(ctx.cur_region, PrimOp::CodecApply, args, ret_fact, span))
        }
        ("from_codepoint" | "str_from_bytes", [x]) => {
            let op = if text == "from_codepoint" {
                PrimOp::StrFromCodepoint
            } else {
                PrimOp::StrFromBytes
            };
            Ok(ctx.emit_prim(ctx.cur_region, op, &[*x], ret_fact, span))
        }
        ("bitXor" | "bitAnd" | "bitOr" | "shl" | "shr", [a, b]) => {
            let op = match text {
                "bitXor" => PrimOp::BitXor,
                "bitAnd" => PrimOp::BitAnd,
                "bitOr" => PrimOp::BitOr,
                "shl" => PrimOp::Shl,
                _ => PrimOp::Shr,
            };
            Ok(ctx.emit_prim(ctx.cur_region, op, &[*a, *b], ret_fact, span))
        }
        ("len", [x]) if arg_is_str => {
            Ok(ctx.emit_prim(ctx.cur_region, PrimOp::StrLen, &[*x], ret_fact, span))
        }
        ("min" | "max", [a, b]) => Ok(crate::elab::lower_ad::emit_min_max_gamma(
            ctx,
            text == "min",
            *a,
            *b,
            ret_fact,
            span,
        )),
        _ => Err(ElabError::UnsupportedExpr {
            kind: "unsupported prelude function",
            span,
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prelude_seed_ports::PORT_PRELUDE_FUNCS;

    #[test]
    fn classify_and_domain_cover_all_port_builtins() {
        assert!(classify_port_builtin("unknownFn").is_none());
        assert!(port_prelude_domain("unknownFn").is_none());
        for &name in PORT_PRELUDE_FUNCS {
            let spec = classify_port_builtin(name);
            assert!(spec.is_some(), "unclassified port builtin {name}");
            assert_eq!(port_prelude_domain(name), spec.map(|s| s.port_name));
        }
        let (mut ast, mut interner, sp) = (AstArena::new(), Interner::new(), Span::synthetic());
        let (e1, e2) = (
            ast.alloc_expr(Expr::Name(interner.intern("readFile")), sp),
            ast.alloc_expr(Expr::Name(interner.intern("foo")), sp),
        );
        let mk = |a: &mut AstArena, callee| {
            a.alloc_expr(
                Expr::Call {
                    callee,
                    args: vec![],
                },
                sp,
            )
        };
        let (c1, c2) = (mk(&mut ast, e1), mk(&mut ast, e2));
        let pair = ast.alloc_expr(Expr::Tuple(vec![c1, c2]), Span::synthetic());
        assert!(is_port_prelude_name("readFile"));
        assert!(!is_port_prelude_name("unknownFn"));
        assert!(expr_contains_port_op(&ast, c1, &interner));
        assert!(expr_contains_port_op(&ast, pair, &interner));
        assert!(!expr_contains_port_op(&ast, c2, &interner));

        for (name, op, arity) in [
            ("pmu_open", OP_PMU_OPEN, 0usize),
            ("pmu_start", OP_PMU_START, 1),
            ("pmu_stop_read", OP_PMU_STOP_READ, 1),
            ("pmu_close", OP_PMU_CLOSE, 1),
            ("heap_alloc_bytes", OP_HEAP_ALLOC_BYTES, 0),
            ("heap_live_objects", OP_HEAP_LIVE_OBJECTS, 0),
        ] {
            assert_eq!(
                classify_port_builtin(name).map(|s| (s.port_name, s.op, s.arity)),
                Some(("clock", op, arity))
            );
            assert!(is_port_prelude_name(name) && port_prelude_domain(name) == Some("clock"));
        }
    }
}
