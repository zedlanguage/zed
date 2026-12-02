//! Round-2 verification regression tests for `eval_r1` 3-way atom-param
//! bubbling (including omitted defaults and fail-closed aliases) and
//! cumulative `StageLimits::mem_limit_bytes` charging in `ResidualZir`.

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_stage::{
    PeEvalOutcome, PureFnTable, ResidualReason, StageLimits, StageTag,
    build_residual_zir_with_limits, eval_r1_expr,
};
use zed_syntax::ast::{Decl, ExprId};
use zed_syntax::parse_module;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, ZirType};

#[test]
fn eval_r1_atom_bubbling_rejects_mismatched_refined_union_alias_and_defaults() {
    let mut interner = Interner::new();
    let src = "\
type MyInt = int;
accept_ok(x: #ok) -> int = 7;
ignore_range(x: int[0..=10]) -> int = 7;
ignore_union(x: int | bool) -> int = 7;
ignore_ok_or_int(x: int | #ok) -> int = 7;
ignore_alias(x: MyInt) -> int = 7;
def_bubble(a: int = 1, b: int = #bad) -> int = a + b;
def_accept(x: #ok = #ok) -> int = 7;
def_unknown(x: MyInt = #bad) -> int = 7;
r_mismatch = accept_ok(#bad);
r_range = ignore_range(#bad);
r_union = ignore_union(#bad);
r_ok_or_int_bad = ignore_ok_or_int(#bad);
r_ok_or_int_ok = ignore_ok_or_int(#ok);
r_alias = ignore_alias(#bad);
r_def_bub = def_bubble();
r_def_acc = def_accept();
r_def_unk = def_unknown();
";
    let parsed = parse_module(FileId(307), src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut pf = PureFnTable::default();
    for &d in &parsed.top_decls {
        pf.register_decl(&parsed.arena, &resolved, d);
    }
    pf.finalize_transitive_purity(&parsed.arena, &resolved, &interner);

    let bad = ConstVal::Atom(interner.intern("bad"));
    let eval_at = |idx: usize| {
        let eid = match parsed.arena.decl(parsed.top_decls[idx]) {
            Some(Decl::Bind { value, .. }) => *value,
            _ => ExprId(u32::MAX),
        };
        eval_r1_expr(
            &parsed.arena,
            &resolved,
            &interner,
            eid,
            &FastHashMap::default(),
            &pf,
            StageLimits::default(),
        )
    };
    assert_eq!(eval_at(9), PeEvalOutcome::Evaluated(bad.clone()));
    assert_eq!(eval_at(10), PeEvalOutcome::Evaluated(bad.clone()));
    assert_eq!(eval_at(11), PeEvalOutcome::Evaluated(bad.clone()));
    assert_eq!(eval_at(12), PeEvalOutcome::Evaluated(bad.clone()));
    assert_eq!(
        eval_at(13),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(7)))
    );
    assert_eq!(
        eval_at(14),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::NonStaticOperand
        }
    );
    assert_eq!(eval_at(15), PeEvalOutcome::Evaluated(bad));
    assert_eq!(
        eval_at(16),
        PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(7)))
    );
    assert_eq!(
        eval_at(17),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::NonStaticOperand
        }
    );
}

#[test]
fn residual_cumulative_mem_limit_caps_multiple_folded_pows() {
    let mut interner = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (_, body, params) = b
        .begin_function(
            interner.intern("multi_pow"),
            &[ParamSpec::new(int_f.clone())],
            true,
            Span::synthetic(),
        )
        .expect("fn");
    let (_, c2) = b
        .emit_const(
            body,
            ConstVal::Int(Int::from(2)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("2");
    let (_, c512) = b
        .emit_const(
            body,
            ConstVal::Int(Int::from(512)),
            int_f.clone(),
            Span::synthetic(),
        )
        .expect("512");
    let mut pow_vals = Vec::new();
    let mut acc = params[0];
    for _ in 0..4 {
        let (_, pv) = b
            .emit_prim(
                body,
                PrimOp::Pow,
                &[c2, c512],
                int_f.clone(),
                Span::synthetic(),
            )
            .expect("pow");
        pow_vals.push(pv);
        let (_, next) = b
            .emit_prim(
                body,
                PrimOp::Add,
                &[acc, pv],
                int_f.clone(),
                Span::synthetic(),
            )
            .expect("add");
        acc = next;
    }
    b.set_region_results(body, &[acc]).expect("res");
    let module = b.finish();

    // Each 2^512 BigInt is 105 bytes (24B Box + 16B tag + 65B payload); mem_limit = 220 allows 2 folds, not 4.
    let limits = StageLimits {
        work_limit: 1_000,
        mem_limit_bytes: 220,
    };
    let res = build_residual_zir_with_limits(&module, &FastHashMap::default(), &interner, limits)
        .expect("cumulative mem_limit succeeds cleanly");
    assert!(matches!(
        res.side_table.get(pow_vals[0]),
        Some(StageTag::StaticConst(_))
    ));
    assert!(matches!(
        res.side_table.get(pow_vals[1]),
        Some(StageTag::StaticConst(_))
    ));
    assert_eq!(res.side_table.get(pow_vals[2]), Some(&StageTag::Dynamic));
    assert_eq!(res.side_table.get(pow_vals[3]), Some(&StageTag::Dynamic));
    let remaining_pows = res
        .residual_module
        .nodes
        .values()
        .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::Pow)))
        .count();
    assert_eq!(remaining_pows, 2);
}

#[test]
fn eval_r1_strict_cbv_default_and_atom_bubbling_parity() {
    let mut interner = Interner::new();
    let src = "\
diverge(n: int) -> int = diverge(n + 1);
f_div0(a: int = 1 div 0, b: int) -> int = a + b;
f_atom(a: int = #early, b: int) -> int = a + b;
f_div(a: int = diverge(0), b: int) -> int = a + b;
g_atom(a: int, b: int = #later) -> int = a + b;
g_div0(a: int, b: int = 1 div 0) -> int = a + b;
g_div(a: int, b: int = diverge(0)) -> int = a + b;
h_div(a: int = #early, b: int = diverge(0)) -> int = a + b;
r_f_div0 = f_div0(b: #bad);
r_f_atom = f_atom(b: #bad);
r_f_div = f_div(b: #bad);
r_g_atom = g_atom(#bad);
r_g_div0 = g_div0(#bad);
r_g_div = g_div(#bad);
r_h_div = h_div();
";
    let parsed = parse_module(FileId(308), src, &mut interner);
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut pf = PureFnTable::default();
    for &d in &parsed.top_decls {
        pf.register_decl(&parsed.arena, &resolved, d);
    }
    pf.finalize_transitive_purity(&parsed.arena, &resolved, &interner);

    let early = ConstVal::Atom(interner.intern("early"));
    let bad = ConstVal::Atom(interner.intern("bad"));
    let limits = StageLimits {
        work_limit: 256,
        ..StageLimits::default()
    };
    let eval_decl = |idx: usize| {
        let eid = match parsed.arena.decl(parsed.top_decls[idx]) {
            Some(Decl::Bind { value, .. }) => *value,
            _ => ExprId(u32::MAX),
        };
        eval_r1_expr(
            &parsed.arena,
            &resolved,
            &interner,
            eid,
            &FastHashMap::default(),
            &pf,
            limits,
        )
    };

    // 1. Omitted earlier failing default `a = 1 div 0` residualizes instead of bubbling `#bad`.
    assert_eq!(
        eval_decl(8),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::RuntimeFailure
        }
    );
    // 2. Omitted earlier bubbling default `a = #early` evaluates first -> param 0 `#early` bubbles.
    assert_eq!(eval_decl(9), PeEvalOutcome::Evaluated(early));
    // 3. Omitted earlier diverging default `a = diverge(0)` evaluates first -> WorkLimitExceeded.
    assert_eq!(
        eval_decl(10),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::WorkLimitExceeded
        }
    );
    // 4. Explicit earlier `#bad` + terminating later default `b = #later` -> param 0 `#bad` bubbles.
    assert_eq!(eval_decl(11), PeEvalOutcome::Evaluated(bad));
    // 5. Explicit earlier `#bad` + failing later default `b = 1 div 0` -> strict CBV evaluates `b` first.
    assert_eq!(
        eval_decl(12),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::RuntimeFailure
        }
    );
    // 6. Explicit earlier `#bad` + diverging later default `b = diverge(0)` -> WorkLimitExceeded.
    assert_eq!(
        eval_decl(13),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::WorkLimitExceeded
        }
    );
    // 7. Earlier bubbling default `a = #early` + diverging later default `b = diverge(0)` -> WorkLimitExceeded.
    assert_eq!(
        eval_decl(14),
        PeEvalOutcome::Residualized {
            reason: ResidualReason::WorkLimitExceeded
        }
    );

    // Kernel oracle parity on well-typed modules for all strict-CBV cases:
    let eval_kernel_entry = |fid: u32, mod_src: &str| {
        let mut ki = Interner::new();
        let (_, _, _, elab) =
            zed_check::elaborate_module_source(FileId(fid), mod_src, &mut ki).expect("elaborate");
        let entry = elab.kernel.entry.expect("main entry");
        let atoms = zed_kernel::BuiltinAtoms::from_interner(&mut ki);
        let mut env = std::collections::BTreeMap::new();
        let mut ports = zed_kernel::MemoryPorts::new();
        let res = zed_kernel::eval_with_ports(
            &elab.kernel.arena,
            entry,
            &mut env,
            &mut ports,
            atoms,
            zed_kernel::EvalConfig {
                fuel: Some(256),
                ..zed_kernel::EvalConfig::default()
            },
        );
        (res, ki)
    };

    // Earlier diverging default `f_div(b: #bad)` -> OutOfFuel (matches PE WorkLimitExceeded).
    let (res_f, _) = eval_kernel_entry(
        309,
        "diverge(n: int) -> int = diverge(n + 1);\n\
         f(a: int = diverge(0), b: int) -> int = a + b;\n\
         main() -> int | #bad = f(b: #bad);\n",
    );
    assert_eq!(res_f, Err(zed_kernel::KernelError::OutOfFuel));

    // Later diverging default `g_div(#bad)` -> OutOfFuel (matches PE WorkLimitExceeded).
    let (res_g_div, _) = eval_kernel_entry(
        310,
        "diverge(n: int) -> int = diverge(n + 1);\n\
         g(a: int, b: int = diverge(0)) -> int = a + b;\n\
         main() -> int | #bad = g(#bad);\n",
    );
    assert_eq!(res_g_div, Err(zed_kernel::KernelError::OutOfFuel));

    // Later terminating default `g(#bad)` -> `#bad` (matches PE Evaluated(#bad)).
    let (res_g_ok, mut ki_ok) = eval_kernel_entry(
        311,
        "g(a: int, b: int = 10) -> int = a + b;\n\
         main() -> int | #bad = g(#bad);\n",
    );
    assert_eq!(res_g_ok, Ok(zed_kernel::Value::atom(ki_ok.intern("bad"))));

    // Two defaults with later diverging `h()` -> OutOfFuel (matches PE WorkLimitExceeded).
    let (res_h, _) = eval_kernel_entry(
        312,
        "diverge(n: int) -> int = diverge(n + 1);\n\
         h(a: int | #divByZero = 1 div 0, b: int = diverge(0)) -> int | #divByZero = b;\n\
         main() -> int | #divByZero = h();\n",
    );
    assert_eq!(res_h, Err(zed_kernel::KernelError::OutOfFuel));
}

#[test]
fn residual_side_table_bounds_retained_literal_payloads_under_tight_mem_limit() {
    use zed_stage::const_val_mem_bytes;
    use zed_zir::RegionKind;

    let mut interner = Interner::new();
    let bytes_f = EdgeFact::typed(ZirType::Bytes);
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b
        .begin_function(
            interner.intern("many_literals"),
            &[ParamSpec::new(bool_f)],
            true,
            Span::synthetic(),
        )
        .expect("fn");

    let mut byte_vals = Vec::new();
    for i in 0u8..32 {
        let payload = vec![b'A'.wrapping_add(i % 26); 40];
        let (_, bv) = b
            .emit_const(
                body,
                ConstVal::Bytes(payload),
                bytes_f.clone(),
                Span::synthetic(),
            )
            .expect("bytes");
        byte_vals.push(bv);
    }
    let mut str_vals = Vec::new();
    for i in 0u8..16 {
        let payload = std::iter::repeat_n((b'a' + (i % 26)) as char, 40).collect::<String>();
        let (_, sv) = b
            .emit_const(
                body,
                ConstVal::Str(payload),
                str_f.clone(),
                Span::synthetic(),
            )
            .expect("str");
        str_vals.push(sv);
    }
    let (_, c_true) = b
        .emit_const(
            body,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            Span::synthetic(),
        )
        .expect("true");
    let (dead_r, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("dead");
    b.set_region_results(dead_r, &[byte_vals[1]])
        .expect("dead res");
    let (live_r, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("live");
    b.set_region_results(live_r, &[byte_vals[0]])
        .expect("live res");
    let (_, g_outs) = b
        .emit_gamma(
            body,
            c_true,
            &[],
            &[dead_r, live_r],
            std::slice::from_ref(&bytes_f),
            Span::synthetic(),
        )
        .expect("gamma");
    b.set_region_results(body, &g_outs).expect("res");
    let module = b.finish();

    let limits = StageLimits {
        work_limit: 10_000,
        mem_limit_bytes: 64,
    };
    let res = build_residual_zir_with_limits(&module, &FastHashMap::default(), &interner, limits)
        .expect("tight mem residual succeeds");

    let mut retained_payload_bytes = 0usize;
    let mut retained_heap_consts = 0usize;
    for (_, tag) in res.side_table.iter() {
        if let StageTag::StaticConst(val) = tag
            && matches!(val, ConstVal::Bytes(_) | ConstVal::Str(_))
        {
            retained_payload_bytes += const_val_mem_bytes(val);
            retained_heap_consts += 1;
        }
    }
    assert!(
        retained_payload_bytes <= limits.mem_limit_bytes,
        "side_table retained {retained_payload_bytes}B exceeding mem_limit_bytes={}",
        limits.mem_limit_bytes
    );
    assert_eq!(
        retained_heap_consts, 1,
        "only one 40B literal (64B accounted) fits inside mem_limit_bytes=64"
    );
    assert_eq!(res.side_table.get(byte_vals[1]), Some(&StageTag::Dynamic));
    assert_eq!(res.side_table.get(str_vals[0]), Some(&StageTag::Dynamic));
}

#[test]
fn residual_topo_handles_cyclic_keypaths_and_out_of_bounds_consts_without_panicking() {
    use zed_zir::{
        ConstId, KeyPath, KeyStep, LineageTransform, NodeKind, OriginDescriptor, ValueKeyPath,
    };

    let mut interner = Interner::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (_, body, _) = b
        .begin_function(interner.intern("cyc"), &[], true, sp)
        .expect("fn");
    let (n1, v1) = b
        .emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
        .expect("v1");
    let (n2, v2) = b
        .emit_const(body, ConstVal::Int(Int::from(2)), int_f, sp)
        .expect("v2");
    b.attach_keypath(ValueKeyPath::derived(
        v1,
        v2,
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(v2)]),
        OriginDescriptor::synthetic(),
    ))
    .expect("kp1");
    b.attach_keypath(ValueKeyPath::derived(
        v2,
        v1,
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(v1)]),
        OriginDescriptor::synthetic(),
    ))
    .expect("kp2");
    b.set_region_results(body, &[v1]).expect("res");
    let mut cyc_mod = b.finish();
    if let Some(reg) = cyc_mod.regions.get_mut(body) {
        reg.nodes = vec![n2, n1];
    }
    let _ = build_residual_zir_with_limits(
        &cyc_mod,
        &FastHashMap::default(),
        &interner,
        StageLimits::default(),
    );

    let mut bad_const_mod = cyc_mod;
    if let Some(node) = bad_const_mod.nodes.get_mut(n1) {
        node.kind = NodeKind::Const(ConstId(999));
    }
    let res = build_residual_zir_with_limits(
        &bad_const_mod,
        &FastHashMap::default(),
        &interner,
        StageLimits::default(),
    );
    assert!(res.is_err());
}
