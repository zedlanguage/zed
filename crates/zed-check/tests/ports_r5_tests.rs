//! Comprehensive static unit/integration tests for `R5-01a/port-types` in `zed-check`:
//! - `E_UNCONSUMED_RESOURCE` registration in `zed-diag`
//! - `T-Port` purity-region admission aligned 100% with `zed-kernel::port_policy`
//! - `@nonblocking`, 6-row `PortKind` overflow policy, `CommitStrength::Raw` retry/hedge refusal
//! - Unread failing push acknowledgment bubbling vs `with failure(#abortWave)`
//! - AST `with mustConsume(by:, else:)` + `with onAbort(fn)` extraction and `E_UNCONSUMED_RESOURCE`
//!   closed verified `RepairOption` synthesis.

#![forbid(unsafe_code)]

mod t4_zir_vm;

use std::error::Error;

use t4_zir_vm::{V, assert_zir_kernel_parity};
use zed_check::elab::{ElabError, elaborate_module_source};
use zed_check::{
    Commutes, E_PORT_CONTRACT, E_UNCONSUMED_RESOURCE, MustConsumeDecl, PortCommitStrength,
    PortDirection, PortFailureAction, PortKind, PortOverflowPolicy, PortSpec, PureRegionKind,
    PushAckCheck, check_module_source, check_port_descriptor, check_port_purity,
    check_push_ack_bubbling, check_retry_or_hedge_allowed, check_zir_must_consume,
    parse_must_consume_facet,
};
use zed_diag::{RepairSafety, lookup_rule};
use zed_intern::Interner;
use zed_kernel::port::{MemoryPorts, PureRegionCtx, check_port_in_pure_regions};
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{Decl, Stmt};
use zed_syntax::parse_module;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, ZirError, ZirType,
    verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sample_port(interner: &mut Interner, name: &str) -> PortSpec {
    PortSpec {
        name: interner.intern(name),
        direction: PortDirection::OutStream,
        kind: PortKind::Output,
        commit_strength: PortCommitStrength::Transactional,
        commutes: Commutes::Keypath,
        overflow: Some(PortOverflowPolicy::Full),
        bound: Some(32),
        has_coalesce: false,
        has_timeout: true,
        nonblocking: true,
        failure_action: PortFailureAction::Bubble,
        is_log: false,
        span: Span::synthetic(),
    }
}

#[test]
fn diag_catalog_registers_e_unconsumed_resource_cleanly() -> TestRes {
    let rule = lookup_rule(E_UNCONSUMED_RESOURCE).ok_or("missing E_UNCONSUMED_RESOURCE")?;
    assert_eq!(rule.code, "E_UNCONSUMED_RESOURCE");
    assert_eq!(
        rule.spec_ref,
        "design/05-compilation-and-runtime/06-ffi-and-interoperability.md §4.1"
    );
    assert_eq!(rule.typical_safety, RepairSafety::LocalControlOrFallback);
    let plain = rule.render_plain();
    assert!(plain.contains("E_UNCONSUMED_RESOURCE [error]"));
    assert!(plain.contains("onAbort"));
    assert!(
        rule.render_json()
            .contains(r#""code":"E_UNCONSUMED_RESOURCE""#)
    );
    Ok(())
}

#[test]
fn port_purity_matches_kernel_policy_across_full_matrix() {
    let mut interner = Interner::new();
    let regions = [
        PureRegionKind::Fam,
        PureRegionKind::Reindex,
        PureRegionKind::Discard,
        PureRegionKind::Fold,
        PureRegionKind::Fix,
    ];
    let classes = [
        Commutes::All,
        Commutes::Interchangeable,
        Commutes::Keypath,
        Commutes::DistinctKeys,
        Commutes::None,
    ];

    for commutes in classes {
        for is_log in [false, true] {
            let pname = interner.intern(&format!("p_{commutes:?}_{is_log}"));
            let mut kports = MemoryPorts::new();
            if is_log {
                kports.add_log(pname);
            } else {
                kports.add_output(pname, commutes, None);
            }
            let spec = PortSpec {
                name: pname,
                commutes,
                is_log,
                ..sample_port(&mut interner, "tmp")
            };
            // Outside pure regions: always allowed.
            assert!(check_port_purity(&spec, &[], false, Span::synthetic(), &interner).is_ok());
            assert!(check_port_purity(&spec, &[], true, Span::synthetic(), &interner).is_ok());

            for region in regions {
                let kstack = [PureRegionCtx {
                    kind: region,
                    keypath: Vec::new(),
                }];
                for is_push in [false, true] {
                    // Tightened `F-11` (`Law 23` / `T-Fold` / `T-Fix`):
                    // - `Fam`/`Reindex`/`Discard`: `All`/`Interchangeable`/`Keypath` + `is_log`;
                    //   `DistinctKeys` requires an injective key witness (`has_injective_key_witness`).
                    // - `Fold`/`Fix`: strictly `All` (reads & writes) and `is_log` pushes only.
                    let check_no_witness =
                        check_port_purity(&spec, &[region], is_push, Span::synthetic(), &interner);
                    let expected_no_witness = match region {
                        PureRegionKind::Fam | PureRegionKind::Reindex | PureRegionKind::Discard => {
                            (is_log && is_push)
                                || matches!(
                                    commutes,
                                    Commutes::All | Commutes::Interchangeable | Commutes::Keypath
                                )
                        }
                        PureRegionKind::Fold | PureRegionKind::Fix => {
                            (is_log && is_push) || commutes == Commutes::All
                        }
                    };
                    assert_eq!(
                        check_no_witness.is_ok(),
                        expected_no_witness,
                        "mismatch (no witness) commutes={commutes:?} region={region:?} is_push={is_push} is_log={is_log}"
                    );
                    if !is_log
                        && commutes != Commutes::DistinctKeys
                        && !matches!(region, PureRegionKind::Fold | PureRegionKind::Fix)
                    {
                        let kern_res = check_port_in_pure_regions(&kstack, pname, is_push, &kports);
                        assert_eq!(check_no_witness.is_ok(), kern_res.is_ok());
                    }
                    if let Err(doc) = check_no_witness {
                        assert_eq!(doc.code, E_PORT_CONTRACT);
                        assert!(!doc.notes.is_empty());
                    }
                }
            }
        }
    }
}

#[test]
fn port_descriptor_nonblocking_overflow_commit_strength_and_unread_ack_bubbling() -> TestRes {
    let mut interner = Interner::new();
    let valid = sample_port(&mut interner, "metrics");
    assert!(check_port_descriptor(&valid, true, &interner).is_empty());
    assert!(check_retry_or_hedge_allowed(&valid, Span::synthetic(), &interner).is_ok());

    // CommitStrength::Raw refuses retry/hedge with #contractMismatch explanation.
    assert!(PortCommitStrength::Transactional.allows_collision_discharge());
    assert!(!PortCommitStrength::Idempotent.allows_collision_discharge());
    assert!(!PortCommitStrength::Raw.allows_collision_discharge());
    let raw_port = PortSpec {
        commit_strength: PortCommitStrength::Raw,
        ..valid
    };
    let raw_err = check_retry_or_hedge_allowed(&raw_port, Span::synthetic(), &interner)
        .expect_err("Raw port must reject retry/hedge");
    assert!(raw_err.headline.contains("#contractMismatch"));
    assert!(raw_err.headline.contains("#raw"));

    // Invalid descriptor combinations.
    let zero_bound = PortSpec {
        bound: Some(0),
        ..valid
    };
    assert!(
        check_port_descriptor(&zero_bound, false, &interner)
            .iter()
            .any(|d| d.headline.contains("bound(0)"))
    );

    let bad_coalesce = PortSpec {
        has_coalesce: true,
        ..valid
    };
    assert!(
        check_port_descriptor(&bad_coalesce, false, &interner)
            .iter()
            .any(|d| d.headline.contains("coalesce"))
    );

    let bad_signals = PortSpec {
        direction: PortDirection::InStream,
        kind: PortKind::Signals,
        overflow: Some(PortOverflowPolicy::DropOldest),
        nonblocking: false,
        ..valid
    };
    assert!(
        check_port_descriptor(&bad_signals, false, &interner)
            .iter()
            .any(|d| d.headline.contains("#dropOldest"))
    );

    let bad_clock = PortSpec {
        direction: PortDirection::InStream,
        kind: PortKind::NonPausingSource,
        overflow: None,
        has_coalesce: false,
        nonblocking: false,
        ..valid
    };
    assert!(
        check_port_descriptor(&bad_clock, false, &interner)
            .iter()
            .any(|d| d.headline.contains("non-pausing source"))
    );

    let blocking_port = PortSpec {
        overflow: None, // Output defaults to Block
        nonblocking: false,
        ..valid
    };
    assert!(
        check_port_descriptor(&blocking_port, true, &interner)
            .iter()
            .any(|d| d.headline.contains("@nonblocking"))
    );
    let nb_with_block = PortSpec {
        overflow: Some(PortOverflowPolicy::Block),
        nonblocking: true,
        ..valid
    };
    assert!(
        check_port_descriptor(&nb_with_block, false, &interner)
            .iter()
            .any(|d| d.headline.contains("#block"))
    );

    // Verify all 6 PortKind rules for full coverage.
    assert!(PortKind::PausableInput.permits_overflow(PortOverflowPolicy::Block));
    assert!(!PortKind::PausableInput.permits_overflow(PortOverflowPolicy::Full));
    assert!(PortKind::Listen.permits_overflow(PortOverflowPolicy::DropNewest));
    assert!(!PortKind::Listen.permits_overflow(PortOverflowPolicy::DropOldest));
    assert!(PortKind::Call.permits_overflow(PortOverflowPolicy::Full));
    assert!(!PortKind::Call.permits_overflow(PortOverflowPolicy::DropOldest));
    assert!(PortKind::NonPausingSource.permits_overflow(PortOverflowPolicy::DropNewest));
    assert!(!PortKind::NonPausingSource.permits_overflow(PortOverflowPolicy::Block));
    assert!(PortKind::Listen.permits_coalesce());
    assert!(!PortKind::Call.permits_coalesce());
    assert_eq!(PortOverflowPolicy::Block.as_atom(), "#block");
    assert_eq!(PortOverflowPolicy::Full.as_atom(), "#full");
    assert_eq!(PortOverflowPolicy::DropOldest.as_atom(), "#dropOldest");
    assert_eq!(PortOverflowPolicy::DropNewest.as_atom(), "#dropNewest");
    assert_eq!(
        PortKind::PausableInput.default_overflow(),
        Some(PortOverflowPolicy::Block)
    );
    assert_eq!(
        PortKind::Output.default_overflow(),
        Some(PortOverflowPolicy::Block)
    );
    assert_eq!(PortKind::NonPausingSource.default_overflow(), None);
    assert_eq!(PortKind::Signals.default_overflow(), None);
    let default_ov_port = PortSpec {
        overflow: None,
        has_timeout: false,
        nonblocking: false,
        ..valid
    };
    assert_eq!(
        default_ov_port.effective_overflow(),
        Some(PortOverflowPolicy::Block)
    );
    let minimal_ack = check_push_ack_bubbling(
        &PushAckCheck {
            port: default_ov_port,
            ack_is_read: true,
            handled_atoms: Vec::new(),
            declared_return_atoms: Vec::new(),
            push_span: Span::synthetic(),
        },
        &mut interner,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(minimal_ack.len(), 1);

    // Unread failing push acknowledgment bubbling (`#ioError | #timeout | #full`).
    let push_span = Span::new(FileId(0), BytePos(0), BytePos(12));
    let unread = PushAckCheck {
        port: valid,
        ack_is_read: false,
        handled_atoms: Vec::new(),
        declared_return_atoms: Vec::new(),
        push_span,
    };
    let bubble_err =
        check_push_ack_bubbling(&unread, &mut interner).expect_err("unread ack must bubble");
    assert_eq!(bubble_err.code, "E_UNHANDLED_FAILURE");
    assert!(bubble_err.headline.contains("#ioError"));
    assert!(bubble_err.headline.contains("#timeout"));
    assert!(bubble_err.headline.contains("#full"));
    assert_eq!(bubble_err.repairs.len(), 2);

    // Binding the ack returns all 3 failure atoms for caller inspection.
    let read_ok = check_push_ack_bubbling(
        &PushAckCheck {
            ack_is_read: true,
            ..unread.clone()
        },
        &mut interner,
    )
    .map_err(|d| d.headline)?;
    assert_eq!(read_ok.len(), 3);

    // Handling or declaring all 3 atoms satisfies bubbling cleanly.
    let io_sym = interner.intern("ioError");
    let to_sym = interner.intern("timeout");
    let full_sym = interner.intern("full");
    assert!(
        check_push_ack_bubbling(
            &PushAckCheck {
                handled_atoms: vec![io_sym, to_sym],
                declared_return_atoms: vec![full_sym],
                ..unread.clone()
            },
            &mut interner,
        )
        .is_ok()
    );

    // `with failure(#abortWave)` suppresses bubbling on unread failing acks.
    let abort_wave_port = PortSpec {
        failure_action: PortFailureAction::AbortWave,
        ..valid
    };
    assert_eq!(
        check_push_ack_bubbling(
            &PushAckCheck {
                port: abort_wave_port,
                ..unread
            },
            &mut interner,
        )
        .map_err(|d| d.headline)?,
        Vec::new()
    );
    Ok(())
}

#[test]
fn ast_must_consume_facet_extraction_and_e_unconsumed_resource_repairs() -> TestRes {
    let mut interner = Interner::new();
    let tag = interner.intern("StoreTxn");

    // Parse real Zed `with mustConsume(...) with onAbort(...)` syntax!
    let src = "\
f(tx: int) -> int = {
    local x = tx with mustConsume(by: [commit, rollback], else: \"call commit(tx) or rollback(tx)\") with onAbort(rollback);
    x
};
";
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let Decl::Function { body, .. } = parsed
        .arena
        .decl(parsed.top_decls[0])
        .ok_or("missing func")?
    else {
        return Err("expected Func decl".into());
    };
    let zed_syntax::ast::Expr::Block { stmts, .. } =
        parsed.arena.expr(*body).ok_or("missing body")?
    else {
        return Err("expected Block".into());
    };
    let Stmt::Bind {
        value: facet_expr, ..
    } = parsed.arena.stmt(stmts[0]).ok_or("missing bind")?
    else {
        return Err("expected Bind".into());
    };
    let decl = parse_must_consume_facet(&parsed.arena, *facet_expr, tag, &interner)
        .map_err(|d| d.headline)?
        .ok_or("expected Some(MustConsumeDecl)")?;
    assert_eq!(decl.consumers.len(), 2);
    assert_eq!(interner.resolve(decl.consumers[0]), Some("commit"));
    assert_eq!(interner.resolve(decl.consumers[1]), Some("rollback"));
    assert_eq!(decl.else_msg, "call commit(tx) or rollback(tx)");
    assert_eq!(
        decl.on_abort.and_then(|s| interner.resolve(s)),
        Some("rollback")
    );

    // Negative malformed facet extractions.
    for bad_src in [
        "f(x: int) -> int = x with onAbort(rollback);",
        "f(x: int) -> int = x with mustConsume(by: [], else: \"msg\");",
        "f(x: int) -> int = x with mustConsume(by: [commit], else: \"\");",
        "f(x: int) -> int = x with mustConsume(by: commit, else: \"msg\");",
        "f(x: int) -> int = x with mustConsume(by: [1], else: \"msg\");",
        "f(x: int) -> int = x with mustConsume(by: [commit], else: 1);",
        "f(x: int) -> int = x with mustConsume(by: [commit]);",
        "f(x: int) -> int = x with mustConsume(else: \"msg\");",
        "f(x: int) -> int = x with mustConsume(by: [commit], else: \"msg\") with onAbort(a, b);",
        "f(x: int) -> int = x with mustConsume(by: [commit], else: \"msg\") with onAbort(1);",
        "f(x: int) -> int = x with mustConsume(by:, else: \"msg\");",
        "f(x: int) -> int = x with mustConsume(by: [commit], else: \"msg\") with onAbort(else:);",
    ] {
        let p = parse_module(FileId(1), bad_src, &mut interner);
        assert!(
            p.errors.is_empty(),
            "parse failed on {bad_src}: {:?}",
            p.errors
        );
        let Decl::Function { body: b_id, .. } = p.arena.decl(p.top_decls[0]).ok_or("fn")? else {
            return Err("expected fn".into());
        };
        let err = parse_must_consume_facet(&p.arena, *b_id, tag, &interner)
            .expect_err(&format!("expected malformed facet rejection for {bad_src}"));
        assert_eq!(err.code, E_UNCONSUMED_RESOURCE);
    }

    // Unknown extra labeled argument inside `mustConsume` is ignored cleanly alongside valid `by:`/`else:`.
    let extra_p = parse_module(
        FileId(2),
        "f(x: int) -> int = x with mustConsume(extra: 1, by: [commit], else: \"msg\");",
        &mut interner,
    );
    let Decl::Function { body: eb, .. } = extra_p.arena.decl(extra_p.top_decls[0]).ok_or("fn")?
    else {
        return Err("expected fn".into());
    };
    assert!(
        parse_must_consume_facet(&extra_p.arena, *eb, tag, &interner)
            .map_err(|d| d.headline)?
            .is_some()
    );

    // Plain expression without mustConsume returns Ok(None).
    let plain_p = parse_module(
        FileId(2),
        "f(x: int) -> int = x with bound(4);",
        &mut interner,
    );
    let Decl::Function { body: pb, .. } = plain_p.arena.decl(plain_p.top_decls[0]).ok_or("fn")?
    else {
        return Err("expected fn".into());
    };
    assert_eq!(
        parse_must_consume_facet(&plain_p.arena, *pb, tag, &interner).map_err(|d| d.headline)?,
        None
    );

    // End-to-end `check_zir_must_consume` producing `E_UNCONSUMED_RESOURCE` with exact
    // author `else:` text, Step-2 `onAbort` note, and closed verified `RepairOption`s!
    let edit_src = "tx = beginTxn(db); 42";
    let node_span = Span::new(FileId(0), BytePos(0), BytePos(17));
    let mut zb = ModuleBuilder::new();
    let txn_f = EdgeFact::typed(ZirType::State(tag));
    let int_f = EdgeFact::typed(ZirType::Int);
    let (f_begin, r_begin, pb) = zb.begin_function(
        interner.intern("beginTxn"),
        &[ParamSpec::new(txn_f.clone())],
        false,
        node_span,
    )?;
    zb.set_region_results(r_begin, &[pb[0]])?;
    let (f_main, r_main, pm) = zb.begin_function(
        interner.intern("main"),
        &[ParamSpec::new(txn_f.clone())],
        true,
        node_span,
    )?;
    zb.set_entry(f_main);
    let (_, tx_vals) = zb.emit_apply(
        r_main,
        ApplyTarget::Direct(f_begin),
        &[pm[0]],
        &[txn_f],
        node_span,
    )?;
    let (_, c42) = zb.emit_const(r_main, ConstVal::Int(Int::from(42)), int_f, node_span)?;
    zb.set_region_results(r_main, &[c42])?;
    let zm = zb.finish();

    let diags = check_zir_must_consume(
        &zm,
        std::slice::from_ref(&decl),
        &interner,
        Some(edit_src),
        |vid| (vid == tx_vals[0]).then_some("tx"),
    );
    assert_eq!(diags.len(), 1);
    let d = &diags[0];
    assert_eq!(d.code, E_UNCONSUMED_RESOURCE);
    assert!(d.headline.contains("call commit(tx) or rollback(tx)"));
    assert!(
        d.notes
            .iter()
            .any(|n| n.contains("Step-2 stop-release unwinding"))
    );
    assert_eq!(d.repairs.len(), 2);
    assert_eq!(d.repairs[0].safety, RepairSafety::LocalControlOrFallback);
    assert_eq!(d.repairs[1].safety, RepairSafety::LocalControlOrFallback);
    assert_eq!(
        d.repairs[0].apply(edit_src, FileId(0))?,
        "tx = beginTxn(db); commit(tx); 42"
    );
    assert_eq!(
        d.repairs[1].apply(edit_src, FileId(0))?,
        "tx = beginTxn(db); rollback(tx); 42"
    );

    // Also test source == None repair emission, out-of-bounds source span skipping repair,
    // EmptyConsumerSet fallback decl span, and empty-violation Ok path.
    let diags_no_src =
        check_zir_must_consume(&zm, std::slice::from_ref(&decl), &interner, None, |_| {
            Some("tx")
        });
    assert_eq!(diags_no_src[0].repairs.len(), 2);
    let diags_short_src = check_zir_must_consume(
        &zm,
        std::slice::from_ref(&decl),
        &interner,
        Some(""),
        |_| Some("tx"),
    );
    assert!(diags_short_src[0].repairs.is_empty());
    let empty_decl = MustConsumeDecl {
        consumers: Vec::new(),
        else_msg: String::new(),
        ..decl
    };
    let empty_diags = check_zir_must_consume(
        &ModuleBuilder::new().finish(),
        std::slice::from_ref(&empty_decl),
        &interner,
        None,
        |_| None,
    );
    assert_eq!(empty_diags.len(), 1);
    assert_eq!(empty_diags[0].code, E_UNCONSUMED_RESOURCE);
    assert!(check_zir_must_consume(&zm, &[], &interner, None, |_| None).is_empty());

    // Cover every violation headline arm via a compact multi-violation ZIR module.
    let mut zb2 = ModuleBuilder::new();
    let f_abort = {
        let (f, r, _) = zb2.begin_function(
            interner.intern("abort_only"),
            &[ParamSpec::new(EdgeFact::typed(ZirType::State(tag)))],
            false,
            node_span,
        )?;
        let (_, z) = zb2.emit_const(
            r,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int),
            node_span,
        )?;
        zb2.set_region_results(r, &[z])?;
        f
    };
    let f_bad = {
        let (f, r, _) = zb2.begin_function(
            interner.intern("bad_fn"),
            &[ParamSpec::new(EdgeFact::typed(ZirType::State(tag)))],
            false,
            node_span,
        )?;
        let (_, z) = zb2.emit_const(
            r,
            ConstVal::Int(Int::from(0)),
            EdgeFact::typed(ZirType::Int),
            node_span,
        )?;
        zb2.set_region_results(r, &[z])?;
        f
    };
    let f_commit = {
        let (f, r, _) = zb2.begin_function(
            interner.intern("commit"),
            &[ParamSpec::new(EdgeFact::typed(ZirType::State(tag)))],
            false,
            node_span,
        )?;
        let (_, z) = zb2.emit_const(
            r,
            ConstVal::Int(Int::from(1)),
            EdgeFact::typed(ZirType::Int),
            node_span,
        )?;
        zb2.set_region_results(r, &[z])?;
        f
    };
    let (fm, rm, pms) = zb2.begin_function(
        interner.intern("multi_err"),
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::State(tag))),
            ParamSpec::new(EdgeFact::typed(ZirType::State(tag))),
            ParamSpec::new(EdgeFact::typed(ZirType::State(tag))),
            ParamSpec::new(EdgeFact::typed(ZirType::State(tag))),
            ParamSpec::new(EdgeFact::typed(ZirType::State(tag))),
            ParamSpec::new(EdgeFact::typed(ZirType::State(tag))),
            ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
        ],
        true,
        node_span,
    )?;
    zb2.set_entry(fm);
    let _ = zb2.emit_apply(
        rm,
        ApplyTarget::Direct(f_abort),
        &[pms[0]],
        &[EdgeFact::typed(ZirType::Int)],
        node_span,
    )?;
    let _ = zb2.emit_apply(
        rm,
        ApplyTarget::Direct(f_bad),
        &[pms[1]],
        &[EdgeFact::typed(ZirType::Int)],
        node_span,
    )?;
    let _ = zb2.emit_apply(
        rm,
        ApplyTarget::Direct(f_commit),
        &[pms[2], pms[2]],
        &[EdgeFact::typed(ZirType::Int)],
        node_span,
    )?;
    let (lb, lp) = zb2.create_region(
        zed_zir::RegionKind::Lambda,
        &[ParamSpec::new(EdgeFact::typed(ZirType::State(tag)))],
    )?;
    let (_, lo) = zb2.emit_apply(
        lb,
        ApplyTarget::Direct(f_commit),
        &[lp[0]],
        &[EdgeFact::typed(ZirType::Int)],
        node_span,
    )?;
    zb2.set_region_results(lb, &[lo[0]])?;
    let _ = zb2.emit_lambda(rm, lb, 0, 1, &[pms[3]], EdgeFact::unknown(), node_span)?;
    let (tb, _) = zb2.create_region(zed_zir::RegionKind::ThetaBody, &[])?;
    let (_, fcond) = zb2.emit_const(
        tb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        node_span,
    )?;
    let _ = zb2.emit_apply(
        tb,
        ApplyTarget::Direct(f_commit),
        &[pms[4]],
        &[EdgeFact::typed(ZirType::Int)],
        node_span,
    )?;
    zb2.set_region_results(tb, &[fcond])?;
    let _ = zb2.emit_theta(rm, tb, &[], &[], node_span)?;
    let (gb0, _) = zb2.create_region(zed_zir::RegionKind::GammaBranch, &[])?;
    let (_, g0o) = zb2.emit_apply(
        gb0,
        ApplyTarget::Direct(f_commit),
        &[pms[5]],
        &[EdgeFact::typed(ZirType::Int)],
        node_span,
    )?;
    zb2.set_region_results(gb0, &[g0o[0]])?;
    let (gb1, _) = zb2.create_region(zed_zir::RegionKind::GammaBranch, &[])?;
    let (_, g1o) = zb2.emit_const(
        gb1,
        ConstVal::Int(Int::from(0)),
        EdgeFact::typed(ZirType::Int),
        node_span,
    )?;
    zb2.set_region_results(gb1, &[g1o])?;
    let _ = zb2.emit_gamma(
        rm,
        pms[6],
        &[],
        &[gb0, gb1],
        &[EdgeFact::typed(ZirType::Int)],
        node_span,
    )?;
    let (_, pk) = zb2.emit_prim(
        rm,
        zed_zir::PrimOp::TupleMake,
        &[pms[5]],
        EdgeFact::unknown(),
        node_span,
    )?;
    zb2.set_region_results(rm, &[pk])?;
    let zm2 = zb2.finish();

    let decl_full = MustConsumeDecl {
        resource_tag: tag,
        consumers: vec![interner.intern("commit")],
        else_msg: "must commit".to_owned(),
        on_abort: Some(interner.intern("abort_only")),
        decl_span: node_span,
    };
    let decl_empty = MustConsumeDecl {
        resource_tag: interner.intern("EmptyRes"),
        consumers: Vec::new(),
        else_msg: "empty".to_owned(),
        on_abort: None,
        decl_span: node_span,
    };
    let all_diags = check_zir_must_consume(&zm2, &[decl_full, decl_empty], &interner, None, |_| {
        Some("tx")
    });
    let headlines: Vec<&str> = all_diags.iter().map(|x| x.headline.as_str()).collect();
    assert!(
        headlines
            .iter()
            .any(|h| h.contains("lists no authorized consumers"))
    );
    assert!(headlines.iter().any(|h| h.contains("`onAbort` handler")));
    assert!(headlines.iter().any(|h| h.contains("is not an authorized")));
    assert!(
        headlines
            .iter()
            .any(|h| h.contains("consumed more than once"))
    );
    assert!(
        headlines
            .iter()
            .any(|h| h.contains("captured by a closure"))
    );
    assert!(headlines.iter().any(|h| h.contains("inside a loop")));
    assert!(headlines.iter().any(|h| h.contains("branches disagree")));
    assert!(
        headlines
            .iter()
            .any(|h| h.contains("non-consumer primitive"))
    );
    Ok(())
}

#[test]
fn r3_f11_distinct_keys_loop_shadow_outer_param_and_must_consume_parity() -> TestRes {
    // 2a: `loop t` step_var and `initial i` shadow enclosing `for` binders (parallel write races).
    for race_src in [
        r#"f(raw: int) -> int | #ioError { local p = raw with commutes(#distinctKeys); _ = for t in 0..<4 { _ = loop t { while t < 2; p[t] <- 1; }; 0 }; 0 }"#,
        r#"f(raw: int) -> int | #ioError { local p = raw with commutes(#distinctKeys); _ = for i in 0..<4 { _ = loop { initial i = 0; while i < 2; p[i] <- 1; i' = i + 1; }; 0 }; 0 }"#,
    ] {
        let mut i = Interner::new();
        let (parsed, _, typed) = check_module_source(FileId(0), race_src, &mut i);
        assert!(
            parsed.errors.is_empty(),
            "parse failed: {:?}",
            parsed.errors
        );
        let has_law23_err = typed.diags.as_slice().iter().any(|d| {
            d.headline.contains("commutes(DistinctKeys)") && d.headline.contains("is not permitted")
        });
        assert!(
            has_law23_err,
            "loop shadowing outer for-binder must fail DistinctKeys:\n{race_src}\ngot: {:?}",
            typed.diags
        );
    }

    // 2a rollback + 2b: outer param/local `i` and post-loop `for` push must succeed cleanly.
    for ok_src in [
        r#"f(raw: int, i: int) -> int | #ioError { local p = raw with commutes(#distinctKeys); _ = for i in 0..<4 { p[i] <- 1; 0 }; i }"#,
        r#"f(raw: int) -> int | #ioError { local i = 7; local p = raw with commutes(#distinctKeys); _ = for i in 0..<4 { p[i] <- 1; 0 }; i }"#,
        r#"f(raw: int) -> int | #ioError { local p = raw with commutes(#distinctKeys); _ = for i in 0..<4 { _ = loop { initial i = 0; while i < 2; i' = i + 1; }; p[i] <- 1; 0 }; 0 }"#,
    ] {
        let mut i = Interner::new();
        let (parsed, _, typed) = check_module_source(FileId(0), ok_src, &mut i);
        assert!(
            parsed.errors.is_empty(),
            "parse failed: {:?}",
            parsed.errors
        );
        assert!(
            !typed.has_errors(),
            "valid DistinctKeys with outer param/rollback must pass:\n{ok_src}\ngot: {:?}",
            typed.diags
        );
    }

    // 3a: finalized ZirModule retains real EdgeFacts (0 leaked ZirType::State), Perceus RC, and parity.
    let scalar_src = r#"
release_h(x: int) -> int = x + 1;
main() -> int {
    local h = 42 with mustConsume(by: [release_h], else: "close");
    release_h(h)
}
"#;
    let mut isc = Interner::new();
    let (_, _, _, elab_sc) = elaborate_module_source(FileId(0), scalar_src, &mut isc)?;
    assert!(
        elab_sc
            .module
            .edge_facts
            .iter()
            .all(|f| !matches!(f.ty, ZirType::State(_))),
        "finalized scalar mustConsume ZirModule must have 0 leaked State(_) facts"
    );
    verify_rc_balance(&elab_sc.module, &elab_sc.rc_plan)?;
    assert_eq!(assert_zir_kernel_parity(scalar_src)?.0, V::Int(43));

    let heap_src = r#"
release_arr(xs: [int]) -> int = xs.len();
main() -> int {
    local h = [1, 2, 3] with mustConsume(by: [release_arr], else: "close");
    release_arr(h)
}
"#;
    let mut iheap = Interner::new();
    let (_, _, _, elab_heap) = elaborate_module_source(FileId(0), heap_src, &mut iheap)?;
    assert!(
        elab_heap
            .module
            .edge_facts
            .iter()
            .all(|f| !matches!(f.ty, ZirType::State(_))),
        "finalized heap mustConsume ZirModule must have 0 leaked State(_) facts"
    );
    let mut saw_rc_array_out = false;
    for (nid, node) in elab_heap.module.nodes.iter_enumerated() {
        if matches!(node.kind, NodeKind::Prim(PrimOp::TupleGet(0)))
            && let Some(&out_vid) = elab_heap.module.node_outputs(nid).and_then(|o| o.first())
            && let Some(fact) = elab_heap.module.edge_fact(out_vid)
            && matches!(fact.ty, ZirType::Array(_))
            && fact.needs_rc()
        {
            saw_rc_array_out = true;
        }
    }
    assert!(
        saw_rc_array_out,
        "heap mustConsume TupleGet(0) must preserve RC-tracked Array EdgeFact"
    );
    verify_rc_balance(&elab_heap.module, &elab_heap.rc_plan)?;
    assert_eq!(assert_zir_kernel_parity(heap_src)?.0, V::Int(3));

    // 3b: multi-site same-name `h` with disjoint consumers + annotated local `Decl::Bind` leak.
    let multi_ok = r#"
close_a(x: int) -> int = x + 1;
close_b(x: int) -> int = x + 2;
f1() -> int { local h = 40 with mustConsume(by: [close_a], else: "a"); close_a(h) }
f2() -> int { local h = 98 with mustConsume(by: [close_b], else: "b"); close_b(h) }
main() -> int = f1() + f2();
"#;
    assert_eq!(assert_zir_kernel_parity(multi_ok)?.0, V::Int(141));

    let multi_bad = r#"
close_a(x: int) -> int = x + 1;
close_b(x: int) -> int = x + 2;
f1() -> int { local h = 40 with mustConsume(by: [close_a], else: "a"); close_a(h) }
f2() -> int { local h = 98 with mustConsume(by: [close_b], else: "b"); close_a(h) }
main() -> int = f1() + f2();
"#;
    let mut imb = Interner::new();
    match elaborate_module_source(FileId(0), multi_bad, &mut imb) {
        Err(ElabError::Zir(ZirError::PortStateViolation { reason, .. })) => {
            assert!(reason.contains("unauthorized"), "got: {reason}");
        }
        other => {
            return Err(format!("expected multi-site unauthorized error, got {other:?}").into());
        }
    }

    let annot_local_leak = r#"
release_h(x: int) -> int = x;
main() -> int {
    @inline local h = 42 with mustConsume(by: [release_h], else: "close");
    _ = h;
    0
}
"#;
    let mut ial = Interner::new();
    match elaborate_module_source(FileId(0), annot_local_leak, &mut ial) {
        Err(ElabError::Zir(ZirError::PortStateViolation { reason, .. })) => {
            assert!(reason.contains("unconsumed"), "got: {reason}");
        }
        other => return Err(format!("expected annotated local leak error, got {other:?}").into()),
    }
    let mut inon = Interner::new();
    let (p_non, r_non, t_non) = check_module_source(
        FileId(0),
        "main() -> int { _ = 1 with commutes(#none); 0 }\n",
        &mut inon,
    );
    assert!(matches!(
        zed_check::elab::lower_expr::lower_unit_to_zir(
            &p_non.arena,
            &p_non.top_decls,
            &r_non,
            &t_non,
            &inon,
        ),
        Err(ElabError::UnsupportedExpr { .. })
    ));
    Ok(())
}
