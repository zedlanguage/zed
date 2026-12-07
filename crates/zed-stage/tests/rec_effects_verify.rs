#![forbid(unsafe_code)]
//! End-to-end `zed-stage::rec_effects` verification, `CompileDag` `Effects`
//! publication, Euler-tour `.fold`/`.map` wiring, and fail-closed adversarial
//! certificate rejection tests (`design/05-02 §4.1–§4.5`, `R4-02a/term-verify`).

use zed_check::{CallBound, MemoryVerdict, TerminationProofKind};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::FileId;
use zed_stage::{
    CompileDag, CompileNodeKind, PublishedEndingVerdict, PublishedEulerKind, RecEffectsTable,
    compile_and_publish_rec_effects, publish_external_scc_cert,
};
use zed_verify::{
    Grade, LexLevelSpec, TermCallEdge, TermEdgeOrigin, TermSizeEdge, TermSizeRel, TerminationCert,
    TerminationMemberSpec, TerminationProofWitness, TerminationSccCert, TerminationVerifyError,
    decode_termination_cert, verify_termination_cert,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn find_def(resolved: &ResolvedUnit, interner: &Interner, name: &str) -> Result<DefId, String> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("missing sym `{name}`"))?;
    resolved
        .defs
        .iter_enumerated()
        .find_map(|(id, info)| (info.name == sym).then_some(id))
        .ok_or_else(|| format!("missing def `{name}`"))
}

#[test]
fn end_to_end_all_six_catalog_entries_measure_fuel_and_preallocated() -> TestRes {
    let src = r#"
type List = #nil | #cons(int, List);
type Loop = (Loop) -> int;

@total @preallocated add1(x: int) -> int = x + 1;
@total @preallocated chain(x: int) -> int = add1(add1(x));
@total @preallocated len_acc(xs: List, acc: int) -> int = match xs {
    #nil -> acc,
    #cons(_, t) -> len_acc(t, acc + 1),
};
@total sum_nat(n: int[0..]) -> int = if n == 0 { 0 } else { n + sum_nat(n - 1) };
@total @preallocated log2_steps(n: int[0..], acc: int) -> int =
    if n <= 1 { acc } else { log2_steps(n div 2, acc + 1) };
@total inc_map(xs: [int]) = xs.map(x -> x + 1);
@total range_for(n: int[0..]) = for i in 0..<n { i * 2 };
@total gen_countdown(n: int[0..]) { loop { initial k = n; while k > 0; k' = k - 1; } }
@total gen_halving(n: int[0..]) { loop { initial k = n; while k > 0; k' = k div 2; } }
@total fix_lattice(extra: Set(int)) { loop { initial s = Set(); s' = s.union(extra); until s' == s; } }
@total ack(m: int[0..], n: int[0..]) -> int[0..] =
    if m == 0 { n + 1 } else if n == 0 { ack(m - 1, 1) } else { ack(m - 1, ack(m, n - 1)) };
@total even_nat(n: int[0..]) -> bool = if n == 0 { true } else { odd_nat(n - 1) };
@total odd_nat(n: int[0..]) -> bool = if n == 0 { false } else { even_nat(n - 1) };
@total swap_dec(a: int[0..], b: int[0..]) -> int = if a == 0 || b == 0 { 0 } else { swap_dec(b, a - 1) };
@total @decreases(hi - lo) m_diff(lo: int, hi: int) -> int =
    if lo >= hi { 0 } else { 1 + m_diff(lo + 1, hi) };
@total @measure(m + n) m_sum(m: int[0..], n: int[0..]) -> int =
    if m + n <= 0 { 0 } else if m > 0 { 1 + m_sum(m - 1, n) } else if n > 0 { 1 + m_sum(m, n - 1) } else { 0 };
@total @measure(100 - i) m_up(i: int[0..=100]) -> int =
    if i >= 100 { 0 } else { 1 + m_up(i + 1) };
@total @fuel(64) collatz_fueled(n: int) -> int | #fuelExhausted =
    if n <= 1 { 0 } else if n mod 2 == 0 { collatz_fueled(n div 2) } else { collatz_fueled(3 * n + 1) };
"#;
    let mut interner = Interner::new();
    let staged = compile_and_publish_rec_effects(FileId(0), src, &mut interner);
    assert!(
        staged.parsed.errors.is_empty(),
        "{:?}",
        staged.parsed.errors
    );
    assert!(
        !staged.typed.has_errors(),
        "unexpected checker diags: {:?}",
        staged
            .typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    assert_eq!(staged.max_check_executions, 1);
    assert!(!staged.effects.is_empty());
    assert_eq!(staged.effects.len(), staged.typed.termination_table().len());

    // Every published SCC must have a valid Effects node in CompileDag and canonical round-trip cert.
    for scc in &staged.effects.sccs {
        let node = staged.dag.node(scc.dag_node).ok_or("dag effects node")?;
        assert!(matches!(node.kind, CompileNodeKind::Effects(_)));
        assert_eq!(staged.effects.scc(scc.scc_id), Some(scc));
        let bytes = scc.encoded_cert.as_ref().ok_or_else(|| {
            format!(
                "SCC {} ({:?}) failed verification: {:?}",
                scc.scc_id, scc.members, scc.verify_error
            )
        })?;
        let decoded = decode_termination_cert(bytes)?;
        let rep = verify_termination_cert(&decoded)?;
        assert_eq!(Some(&rep), scc.report.as_ref());
    }

    // All AlwaysEnds functions across entries 1..6 + @measure independently verified!
    for name in [
        "add1",
        "chain",
        "len_acc",
        "sum_nat",
        "log2_steps",
        "inc_map",
        "range_for",
        "gen_countdown",
        "gen_halving",
        "fix_lattice",
        "ack",
        "even_nat",
        "odd_nat",
        "swap_dec",
        "m_diff",
        "m_sum",
        "m_up",
    ] {
        let d = find_def(&staged.resolved, &interner, name)?;
        assert!(
            staged.effects.is_verified_always_ends(d),
            "{name} expected verified AlwaysEnds, got {:?}",
            staged.effects.get(d)
        );
    }

    // `@preallocated` static-bytes functions independently verified by zed-verify!
    for name in ["add1", "chain", "len_acc", "log2_steps"] {
        let d = find_def(&staged.resolved, &interner, name)?;
        let bytes = staged
            .effects
            .verified_static_bytes(d)
            .ok_or_else(|| format!("{name} expected verified StaticBytes"))?;
        assert!(bytes >= 32, "{name} static bytes {bytes}");
    }
    let d_add1 = find_def(&staged.resolved, &interner, "add1")?;
    let d_chain = find_def(&staged.resolved, &interner, "chain")?;
    let b_add1 = staged
        .effects
        .verified_static_bytes(d_add1)
        .ok_or("add1 static bytes")?;
    let b_chain = staged
        .effects
        .verified_static_bytes(d_chain)
        .ok_or("chain static bytes")?;
    assert!(b_chain >= b_add1 + 32);

    // `@fuel(64)` published as Grade::Checked FuelBounded (not AlwaysEnds!).
    let d_fuel = find_def(&staged.resolved, &interner, "collatz_fueled")?;
    let e_fuel = staged.effects.get(d_fuel).ok_or("fueled effect")?;
    assert!(matches!(
        e_fuel.ending,
        PublishedEndingVerdict::FuelBounded { fuel: 64, .. }
    ));
    assert_eq!(
        e_fuel.verified_report.as_ref().map(|r| r.grade),
        Some(Grade::Checked)
    );
    assert!(!staged.effects.is_verified_always_ends(d_fuel));
    assert_eq!(e_fuel.call_bound, CallBound::Constant);

    // Mutual SCC members share one SCC id and one CompileDag Effects node.
    let e_even = staged
        .effects
        .get(find_def(&staged.resolved, &interner, "even_nat")?)
        .ok_or("even_nat")?;
    let e_odd = staged
        .effects
        .get(find_def(&staged.resolved, &interner, "odd_nat")?)
        .ok_or("odd_nat")?;
    assert_eq!(e_even.scc_id, e_odd.scc_id);
    assert_eq!(e_even.dag_effects_node, e_odd.dag_effects_node);
    Ok(())
}

#[test]
fn end_to_end_euler_tour_rec_fold_map_and_fusion_publication() -> TestRes {
    let src = r#"
type Tree(A) = #leaf(A) | #branch(Tree(A), Tree(A));

pipeline(t: Tree(int)) -> int {
    local id_tree = t.map(A: (x: int) -> x);
    local mapped1 = id_tree.map(A: (x: int) -> x > 0);
    local mapped2 = mapped1.map(A: (b: bool) -> if b { 1 } else { 0 });
    mapped2.fold((n: #leaf(int) | #branch(int, int)) -> match n {
        #leaf(v) -> v,
        #branch(l, r) -> l + r,
    })
}
"#;
    let mut interner = Interner::new();
    let staged = compile_and_publish_rec_effects(FileId(1), src, &mut interner);
    assert!(staged.parsed.errors.is_empty());
    assert!(!staged.typed.has_errors());

    let d_pipe = find_def(&staged.resolved, &interner, "pipeline")?;
    let eff = staged.effects.get(d_pipe).ok_or("pipeline effect")?;
    assert!(staged.effects.is_verified_always_ends(d_pipe));
    assert_eq!(staged.effects.euler_ops.len(), 4);

    let mut map_count = 0usize;
    let mut fold_fused = 0usize;
    for op in &staged.effects.euler_ops {
        assert_eq!(staged.effects.euler_op(op.expr), Some(op));
        assert_eq!(op.enclosing_scc, Some(eff.scc_id));
        assert_eq!(op.dag_effects_node, Some(eff.dag_effects_node));
        match op.kind {
            PublishedEulerKind::RecMap {
                is_recursive,
                map_fold_fusion_ready,
                ..
            } => {
                assert!(is_recursive);
                assert!(map_fold_fusion_ready);
                map_count += 1;
            }
            PublishedEulerKind::RecFold {
                parallel_independent_children,
                fused_from_map,
                scc_member_count,
                ..
            } => {
                assert_eq!(scc_member_count, 1);
                assert!(parallel_independent_children);
                assert!(fused_from_map.is_some());
                fold_fused += 1;
            }
        }
    }
    assert_eq!(map_count, 3);
    assert_eq!(fold_fused, 1);
    Ok(())
}

#[test]
fn fail_closed_on_unproved_code_and_adversarially_tampered_certs() -> TestRes {
    // 1. Unproved recursion & @preallocated violations fail closed end-to-end.
    let bad_src = r#"
@total bad_diverge(n: int) -> int = bad_diverge(n + 1);
mk(x: int) = [x];
@preallocated bad_alloc_callee(x: int) = mk(x);
"#;
    let mut interner = Interner::new();
    let bad = compile_and_publish_rec_effects(FileId(2), bad_src, &mut interner);
    let d_div = find_def(&bad.resolved, &interner, "bad_diverge")?;
    assert!(!bad.effects.is_verified_always_ends(d_div));
    assert!(matches!(
        bad.effects.get(d_div).map(|e| &e.ending),
        Some(PublishedEndingVerdict::Unproved {
            reason: Some(_),
            verify_error: None
        })
    ));
    let d_pre = find_def(&bad.resolved, &interner, "bad_alloc_callee")?;
    assert_eq!(bad.effects.verified_static_bytes(d_pre), None);
    assert!(matches!(
        bad.effects.get(d_pre).map(|e| &e.ending),
        Some(PublishedEndingVerdict::Unproved {
            verify_error: Some(TerminationVerifyError::PreallocatedUnboundedCallee { .. }),
            ..
        })
    ));

    // 2. Adversarial tampered TerminationCerts injected directly into publish_external_scc_cert
    //    MUST NEVER publish AlwaysEnds or StaticBytes!
    let good_src = "@total @preallocated f(n: int[0..]) -> int = n + 1;";
    let mut g_int = Interner::new();
    let good = compile_and_publish_rec_effects(FileId(3), good_src, &mut g_int);
    let d_f = find_def(&good.resolved, &g_int, "f")?;
    let v_f = good.typed.termination_verdict(d_f).ok_or("verdict f")?;

    let member = TerminationMemberSpec {
        name: "f".to_owned(),
        param_count: 1,
        own_frame_bytes: 32,
        has_heap_alloc: false,
        has_combinator_alloc: false,
        has_negative_mu_call: false,
        has_indirect_call: false,
        external_callees: Vec::new(),
    };

    // Case A: tampered digest
    let mut tampered_digest = TerminationCert::new(TerminationSccCert {
        scc_id: 0,
        members: vec![member.clone()],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    });
    tampered_digest.digest = Digest::ZERO;

    // Case B: forged Acyclic cert hiding a self-loop
    let forged_acyclic = TerminationCert::new(TerminationSccCert {
        scc_id: 1,
        members: vec![member.clone()],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: Vec::new(),
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        }],
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    });

    // Case C: forged LexicographicRank numeric edge missing Farkas witness
    let forged_lex = TerminationCert::new(TerminationSccCert {
        scc_id: 2,
        members: vec![member.clone()],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::NumericDiff,
            }],
            is_tail_call: true,
            numeric_witnesses: Vec::new(),
        }],
        proof: TerminationProofWitness::LexicographicRank {
            levels: vec![LexLevelSpec::ParamTuple {
                slots: vec![Some(0)],
            }],
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    });

    // Case D: forged StaticBytes under-claiming required stack frame (16 < 32)
    let forged_static = TerminationCert::new(TerminationSccCert {
        scc_id: 3,
        members: vec![member.clone()],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: true,
        claimed_static_bytes: Some(16),
    });

    // Case E: grade mismatch (FuelBounded cert supplied for AlwaysEnds checker verdict)
    let forged_fuel_swap = TerminationCert::new(TerminationSccCert {
        scc_id: 4,
        members: vec![member],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::FuelBounded {
            fuel: 10,
            exhaust_atom: "fuelExhausted".to_owned(),
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    });

    for (idx, cert) in [
        tampered_digest,
        forged_acyclic,
        forged_lex,
        forged_static,
        forged_fuel_swap,
    ]
    .into_iter()
    .enumerate()
    {
        let mut table = RecEffectsTable::default();
        let mut dag = CompileDag::new();
        publish_external_scc_cert(&mut table, &mut dag, idx as u32, vec![d_f], &[v_f], cert);
        assert!(
            !table.is_verified_always_ends(d_f),
            "tampered case {idx} falsely published AlwaysEnds"
        );
        assert_eq!(
            table.verified_static_bytes(d_f),
            None,
            "tampered case {idx} falsely published StaticBytes"
        );
        let eff = table.get(d_f).ok_or("published entry")?;
        assert_eq!(eff.call_bound, CallBound::Unbounded);
        assert_eq!(eff.memory, MemoryVerdict::Unbounded);
        assert!(matches!(
            eff.ending,
            PublishedEndingVerdict::Unproved {
                verify_error: Some(_),
                ..
            }
        ));
    }

    // Verify helper checks: `AlwaysEnds` verdict + valid proof kind preserved on non-tampered cert.
    assert!(matches!(
        good.effects.get(d_f).map(|e| &e.ending),
        Some(PublishedEndingVerdict::AlwaysEnds {
            proof_kind: TerminationProofKind::Acyclic,
            ..
        })
    ));
    Ok(())
}

#[test]
fn empty_unit_methods_definedness_fix_mutual_halving_and_ast_allocs() -> TestRes {
    // 1. Empty module exercises zero-SCC / empty RecEffectsTable cleanly.
    let mut e_int = Interner::new();
    let empty = compile_and_publish_rec_effects(FileId(4), "", &mut e_int);
    assert!(empty.effects.is_empty());
    assert_eq!(empty.effects.len(), 0);
    assert_eq!(empty.effects.scc(0), None);

    // 2. Methods, Fix(Definedness), mutual halving, mixed (diff + div) lex descent,
    //    and diverse AST allocation/statement forms (Set, Map, Record, With, StringInterp,
    //    Concat, struct ctor, Atom payload, IndexedDef, Return, local fn).
    let rich_src = r#"
struct Pt { x: int, y: int }
Pt.sum(dx: int) -> int = this.x + this.y + dx;
@total add_pair(a: int, b: int) -> int = a + b;
@total use_infix(a: int, b: int) -> int = a ~add_pair~ b;

@total fix_defined(k: bool, v: int) {
    loop {
        initial m = Map();
        m' = if k in m { m } else { m.set(k, v) };
        until m' == m;
    }
}
@total half_a(n: int[0..]) -> int = if n <= 1 { 0 } else { 1 + half_b(n div 2) };
@total half_b(n: int[0..]) -> int = if n <= 1 { 0 } else { 1 + half_a(n div 2) };
@total mixed_lex(a: int[0..], b: int[0..]) -> int =
    if a == 0 || b <= 1 { 0 } else { 1 + mixed_lex(a - 1, b div 2) };
@total alloc_forms(p: Pt, xs: [int], ys: [int], s: Utf8String) {
    local helper(z: int) -> int = z + 1;
    local st = { 1, 2 };
    local mp = { 1 -> 2 };
    local rc = { a: p.x, b: helper(p.y) };
    local pt2 = Pt(x: p.x, y: p.y);
    local pt3 = p with { x = p.x + 1 };
    local cat = xs ++ ys;
    local txt = "hi=${s}";
    local tag = #ok(1);
    local a[i in 0..<4] = i + 1;
    if p.x < 0 { return (st, mp, rc, pt2, pt3, cat, txt, tag, a); };
    (st, mp, rc, pt2, pt3, cat, txt, tag, a)
}
@total call_method(p: Pt) -> int = p.sum(1);
"#;
    let mut interner = Interner::new();
    let staged = compile_and_publish_rec_effects(FileId(5), rich_src, &mut interner);
    assert!(
        staged.parsed.errors.is_empty(),
        "{:?}",
        staged.parsed.errors
    );
    assert!(
        !staged.typed.has_errors(),
        "unexpected diags: {:?}",
        staged
            .typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    for name in [
        "fix_defined",
        "half_a",
        "half_b",
        "mixed_lex",
        "alloc_forms",
        "call_method",
    ] {
        let d = find_def(&staged.resolved, &interner, name)?;
        assert!(
            staged.effects.is_verified_always_ends(d),
            "{name} expected verified AlwaysEnds, got {:?}",
            staged.effects.get(d)
        );
    }
    // `alloc_forms` performs heap allocations -> must NOT receive StaticBytes.
    let d_alloc = find_def(&staged.resolved, &interner, "alloc_forms")?;
    assert_eq!(staged.effects.verified_static_bytes(d_alloc), None);
    Ok(())
}

#[test]
fn round2_scanner_indirect_for_combinator_tuple_and_mixed_lex_halving() -> TestRes {
    // 1. End-to-end negative tests for Item 2:
    //    - `bad_for`: Expr::For allocates on heap -> @preallocated MUST fail closed.
    //    - `bad_cb`: indirect call `f(x)` under @fuel(16) -> @preallocated MUST fail closed.
    //    - `bad_non_name`: non-Name callee `(y -> y + 1)(x)` -> @preallocated MUST fail closed.
    //    - `bad_cb_arg`: function-param callback `xs.map(f)` & `xs.map(if pick { f } else { f })` -> @preallocated MUST fail closed.
    let neg_src = r#"
@total @preallocated bad_for(n: int[0..]) = for i in 0..<n { i * 2 };
@fuel(16) @preallocated bad_cb(f: (int) -> int, x: int) -> int = f(x);
@fuel(16) @preallocated bad_non_name(x: int) -> int = (y -> y + 1)(x);
@fuel(16) @preallocated bad_cb_arg(xs: [int], f: (int) -> int, pick: bool) =
    xs.map(if pick { f } else { f });
@fuel(16) @preallocated bad_param_cb(xs: [int], f: (int) -> int) = xs.map(f);
@fuel(16) @preallocated bad_unknown_call(x: int) -> int = unknown_callee(x);
"#;
    let mut n_int = Interner::new();
    let neg = compile_and_publish_rec_effects(FileId(6), neg_src, &mut n_int);
    assert!(neg.parsed.errors.is_empty(), "{:?}", neg.parsed.errors);
    for name in [
        "bad_for",
        "bad_cb",
        "bad_non_name",
        "bad_cb_arg",
        "bad_param_cb",
        "bad_unknown_call",
    ] {
        let d = find_def(&neg.resolved, &n_int, name)?;
        assert_eq!(
            neg.effects.verified_static_bytes(d),
            None,
            "{name} MUST NOT verify StaticBytes!"
        );
        let eff = neg.effects.get(d).ok_or("missing effect")?;
        assert!(
            !matches!(
                eff.verified_report
                    .as_ref()
                    .map(|r| r.verified_preallocated),
                Some(true)
            ),
            "{name} MUST NOT verify preallocated: {:?}",
            eff.verified_report
        );
    }

    // 2. End-to-end positive tests for Item 2 (tuple destructuring under @preallocated,
    //    user fn callback, builtin combinator `zipN`/`rangeUnion`) + Item 3 (multi-level
    //    mixed NumericDiff + NumericDiv(2) where NumericDiff precedes NumericDiv in edge order!).
    let pos_src = r#"
@total @preallocated swap_pair(p: (int, int)) -> int {
    local a, b = p;
    @custom local s = a + b;
    s
}
@total inc_one(x: int) -> int = x + 1;
@total ov_fn(x: int) -> int = x + 1;
@total ov_fn(x: bool) -> bool = x;
@total use_user_cb(xs: [int]) = xs.map(inc_one);
@total use_ov_cb(xs: [int]) = xs.map(ov_fn);
@total use_prelude_abs(x: int) -> int = abs(x);
@total use_zip_comb(xs: [int], ys: [int]) = zipN(xs, ys);
@total lex_mix(a: int[0..], b: int[0..], c: int[0..], pick: bool) -> int =
    if a == 0 { 0 }
    else if b <= 1 { 0 }
    else if c == 0 { 0 }
    else if pick { lex_mix(a - 1, b, c, pick) }
    else { lex_mix(a, b div 2, c - 1, pick) };
@total lex_mix_rev(a: int[0..], c: int[0..], b: int[0..], pick: bool) -> int =
    if a == 0 { 0 }
    else if b <= 1 { 0 }
    else if c == 0 { 0 }
    else if pick { lex_mix_rev(a - 1, c, b, pick) }
    else { lex_mix_rev(a, c - 1, b div 2, pick) };
"#;
    let mut p_int = Interner::new();
    let pos = compile_and_publish_rec_effects(FileId(7), pos_src, &mut p_int);
    assert!(pos.parsed.errors.is_empty(), "{:?}", pos.parsed.errors);
    assert!(
        !pos.typed.has_errors(),
        "unexpected diags: {:?}",
        pos.typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    for name in [
        "swap_pair",
        "inc_one",
        "use_user_cb",
        "use_ov_cb",
        "use_prelude_abs",
        "use_zip_comb",
        "lex_mix",
        "lex_mix_rev",
    ] {
        let d = find_def(&pos.resolved, &p_int, name)?;
        assert!(
            pos.effects.is_verified_always_ends(d),
            "{name} expected verified AlwaysEnds, got {:?}",
            pos.effects.get(d)
        );
    }
    let d_swap = find_def(&pos.resolved, &p_int, "swap_pair")?;
    assert_eq!(
        pos.effects.verified_static_bytes(d_swap),
        Some(80),
        "tuple-destructuring @preallocated function must count all destructured locals (1 param + 3 locals + 1 ret = 80 B), got {:?}",
        pos.effects.get(d_swap)
    );
    let d_zip = find_def(&pos.resolved, &p_int, "use_zip_comb")?;
    assert_eq!(pos.effects.verified_static_bytes(d_zip), None);
    Ok(())
}

#[test]
fn round2_publish_external_scc_binding_mismatches_fail_closed() -> TestRes {
    let src = r#"
@total @preallocated f1(x: int) -> int = x + 1;
@total @preallocated f2(x: int) -> int = x + 2;
@total count_down(n: int[0..]) -> int = if n == 0 { 0 } else { 1 + count_down(n - 1) };
@fuel(16) fueled(x: int) -> int = x;
"#;
    let mut interner = Interner::new();
    let staged = compile_and_publish_rec_effects(FileId(8), src, &mut interner);
    assert!(staged.parsed.errors.is_empty());
    assert!(!staged.typed.has_errors());

    let d1 = find_def(&staged.resolved, &interner, "f1")?;
    let d2 = find_def(&staged.resolved, &interner, "f2")?;
    let d_cd = find_def(&staged.resolved, &interner, "count_down")?;
    let d_fuel = find_def(&staged.resolved, &interner, "fueled")?;
    let v1 = staged.typed.termination_verdict(d1).ok_or("v1")?;
    let v2 = staged.typed.termination_verdict(d2).ok_or("v2")?;
    let v_cd = staged.typed.termination_verdict(d_cd).ok_or("v_cd")?;
    let v_fuel = staged.typed.termination_verdict(d_fuel).ok_or("v_fuel")?;

    let m1 = TerminationMemberSpec {
        name: "f1".to_owned(),
        param_count: 1,
        own_frame_bytes: 32,
        has_heap_alloc: false,
        has_combinator_alloc: false,
        has_negative_mu_call: false,
        has_indirect_call: false,
        external_callees: Vec::new(),
    };
    let valid_acyclic_scc0 = TerminationCert::new(TerminationSccCert {
        scc_id: 0,
        members: vec![m1.clone()],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::Acyclic,
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    });
    let valid_fuel_99 = TerminationCert::new(TerminationSccCert {
        scc_id: 0,
        members: vec![m1],
        call_edges: Vec::new(),
        proof: TerminationProofWitness::FuelBounded {
            fuel: 99,
            exhaust_atom: "fuelExhausted".to_owned(),
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    });

    // 1. Mismatched scc_id (cert scc_id=0 injected into target scc_id=7)
    {
        let mut table = RecEffectsTable::default();
        let mut dag = CompileDag::new();
        publish_external_scc_cert(
            &mut table,
            &mut dag,
            7,
            vec![d1],
            &[v1],
            valid_acyclic_scc0.clone(),
        );
        assert!(!table.is_verified_always_ends(d1));
        assert_eq!(table.verified_static_bytes(d1), None);
        assert!(matches!(
            table.scc(7).and_then(|s| s.verify_error.as_ref()),
            Some(TerminationVerifyError::SccBindingMismatch { .. })
        ));
    }

    // 2. Mismatched member_count (1-member cert injected into 2-member SCC)
    {
        let mut table = RecEffectsTable::default();
        let mut dag = CompileDag::new();
        publish_external_scc_cert(
            &mut table,
            &mut dag,
            0,
            vec![d1, d2],
            &[v1, v2],
            valid_acyclic_scc0.clone(),
        );
        assert!(!table.is_verified_always_ends(d1));
        assert!(!table.is_verified_always_ends(d2));
        assert_eq!(table.verified_static_bytes(d1), None);
        assert_eq!(table.verified_static_bytes(d2), None);
        assert!(matches!(
            table.scc(0).and_then(|s| s.verify_error.as_ref()),
            Some(TerminationVerifyError::SccBindingMismatch { .. })
        ));
    }

    // 3. Mismatched members.len() != verdicts.len()
    {
        let mut table = RecEffectsTable::default();
        let mut dag = CompileDag::new();
        publish_external_scc_cert(
            &mut table,
            &mut dag,
            0,
            vec![d1, d2],
            &[v1],
            valid_acyclic_scc0.clone(),
        );
        assert!(!table.is_verified_always_ends(d1));
        assert_eq!(table.verified_static_bytes(d1), None);
        assert!(matches!(
            table.scc(0).and_then(|s| s.verify_error.as_ref()),
            Some(TerminationVerifyError::SccBindingMismatch { .. })
        ));
    }

    // 4. Mismatched proof category (valid Acyclic cert injected for NumericDescent verdict)
    {
        let mut table = RecEffectsTable::default();
        let mut dag = CompileDag::new();
        publish_external_scc_cert(
            &mut table,
            &mut dag,
            0,
            vec![d_cd],
            &[v_cd],
            valid_acyclic_scc0,
        );
        assert!(!table.is_verified_always_ends(d_cd));
        assert_eq!(table.verified_static_bytes(d_cd), None);
        assert!(matches!(
            table.scc(0).and_then(|s| s.verify_error.as_ref()),
            Some(TerminationVerifyError::SccBindingMismatch { .. })
        ));
    }

    // 5. Mismatched FuelBounded cap (cert fuel=99 injected for @fuel(16) verdict)
    {
        let mut table = RecEffectsTable::default();
        let mut dag = CompileDag::new();
        publish_external_scc_cert(
            &mut table,
            &mut dag,
            0,
            vec![d_fuel],
            &[v_fuel],
            valid_fuel_99,
        );
        assert!(matches!(
            table.get(d_fuel).map(|e| &e.ending),
            Some(PublishedEndingVerdict::Unproved {
                verify_error: Some(TerminationVerifyError::SccBindingMismatch { .. }),
                ..
            })
        ));
        assert_eq!(table.verified_static_bytes(d_fuel), None);
    }
    Ok(())
}
