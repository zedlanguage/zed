//! End-to-end `R3-02b2` (`join-codegen`) 4-way differential oracle suite:
//! proves `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF (< 1 MB)`
//! with `max_check_executions <= 1`, `live_objects() == 0`, and zero compiler
//! symbols across ordered `Seq` / `WB(3, 2)` PAM ops, order-pruned sorting,
//! prefix scans (all algebraic combiner families + IEEE `f64` + `lower_scan_plan_to_zir`),
//! 3-region binary joins (all named policies + custom `join3` error priority),
//! structural `diff`, n-way Leapfrog, `MaxEnd` interval overlap, and range algebra.

use std::error::Error;
use std::process::Command;

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule,
    LinkConfig, OptLevel, check_standalone_elf, emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source, format_word_canonical,
    kernel_to_word, verify_differential, word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, AssociativeCombiner, AtomicCombiner, ConstVal, EdgeFact, FuncDef, FuncId, IdSpan,
    Node, NodeKind, PrimOp, Region, RegionKind, ScanAlgebraicProof, ScanCombineSlot, ScanDirection,
    ScanExecutionStrategy, ScanIdentity, ScanMonoidOp, ScanPlan, ScanScalarCarrier, ScanSemiring,
    ValueDef, ValueOrigin, ZirModule, ZirType, blelloch_scan_monoid, lower_scan_plan_to_zir,
    plan_module_rc, sequential_scan_monoid, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag: &str, src: &str, want_canon: Option<&str>) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT binary for `{tag}` was {} bytes (>= 1 MB)",
        rep.aot_size_bytes
    );
    if let Some(want) = want_canon {
        assert_eq!(rep.aot_canonical, want, "canonical mismatch on `{tag}`");
    }
    Ok(())
}

#[test]
fn r3_seq_pam_order_pruning_and_slice_4way_parity() -> TestRes {
    let src = r#"
main() -> int = {
    local s1 = Seq(10, 20, 30);
    local s2 = Seq(40, 50);
    local cat = s1.concat(s2);
    local sl_excl = cat.slice(1..<4);
    local sl_incl = cat.slice(1..=3);
    local sl_pos = cat.slice(1, 4);
    local tk = cat.take(2);
    local dr = cat.drop(3);
    local rsum_i = cat.rangeSummary(1, 4);
    local rsum_r = cat.rangeSummary(1..=3);
    local fsum = Seq(1.5, 2.25, 0.25).rangeSummary(0, 3);
    local f_ok = if fsum == 4.0 { 1 } else { 0 };

    local raw = Seq(30, 10, 20, 10, 30);
    local s_asc = raw.sort();
    local s_pruned = s_asc.sort();
    local s_rev = s_asc.sortByDesc(x -> x);
    local rev_direct = s_asc.reverse;
    local b_rev = Bytes(1, 2, 3).reverse;
    local b_ok = if b_rev == Bytes(3, 2, 1) { 1 } else { 0 };

    local pairs = [(1, 10), (2, 1), (1, 20)];
    local stable = pairs.sortBy(p -> p[0]);
    local st0 = stable[0];
    local st1 = stable[1];

    local chunks = Seq(10, 12, 21, 25, 11).chunkBy(x -> x / 10);
    local m = Map((3, 300), (1, 100), (2, 200));
    local ov = m.orderedValues;

    local flt1 = cat.filter(x -> x >= 30);
    local flt2 = cat.filter((i, x) -> i >= 1 && x <= 40);
    local sflt = Set(1, 2, 3, 4).filter(x -> x > 2);

    local k_asc = s_asc.sliceByKey(10..=20);
    local k_desc = s_rev.sliceByKey(10..=20);
    local k_fn = stable.sliceByKey(p -> p[0], 1, 1);
    local k_map = m.sliceByKey(2, 3);
    local k_set = Set(1, 2, 3, 4, 5).sliceByKey(2..<5);

    local eq_sl = if sl_excl == sl_incl && sl_incl == sl_pos { 1 } else { 0 };
    local eq_pr = if s_pruned == s_asc && s_rev == rev_direct { 1 } else { 0 };
    local eq_tk = if tk == [10, 20] && dr == [40, 50] { 1 } else { 0 };
    rsum_i + rsum_r + f_ok + b_ok + st0[1] + st1[1] + chunks.len + ov.len
        + flt1.len + flt2.len + sflt.len + k_asc.len + k_desc.len + k_fn.len
        + k_map.len + k_set.len + eq_sl + eq_pr + eq_tk
};
"#;
    assert_4way("r3_seq_pam_ops", src, Some("int:242"))?;

    // Verify static sort-pruning ElideNoOp removes redundant SeqSort in ZIR!
    let prune_src = "main() -> [int] = [3, 1, 2].sortBy(x -> x).sortBy(x -> x);\n";
    let compiled = compile_source("<prune>", prune_src, CompileConfig::default())?;
    assert!(!compiled.has_errors(), "{:?}", compiled.diagnostics);
    let elab = compiled
        .elaborated()
        .ok_or("expected elaborated ZIR for sort-pruning test")?;
    let sort_nodes = (0..elab.module.nodes.len())
        .filter(|&i| {
            elab.module
                .nodes
                .get(zed_zir::NodeId(i as u32))
                .is_some_and(|n| matches!(n.kind, NodeKind::Prim(PrimOp::SeqSort)))
        })
        .count();
    assert_eq!(
        sort_nodes, 1,
        "second sortBy on already-sorted seq must be statically elided"
    );
    assert_4way(
        "r3_sort_elide_noop",
        prune_src,
        Some("array:[int:1,int:2,int:3]"),
    )
}

#[test]
fn r3_prefix_scans_all_families_and_ieee_4way_parity() -> TestRes {
    let src = r#"
main() -> int = {
    local xs = [1, 2, 3, 4, 5];
    local s_add = xs.scan(0, (+), #parallel);
    local s_add_tree = xs.scan(0, (+), #canonicalTree);
    local s_add_seq = xs.scan(0, (+), #sequential);
    local s_one_arg = xs.scan((+));
    local s_excl = xs.scanExclusive(0, (+), #parallel);
    local s_excl_seq = xs.scanExclusive(0, (+), #sequential);
    local s_mul = xs.scanInclusive(1, (*), #parallel);
    local s_left = xs.scanLeft(10, (acc, x) -> acc + x);

    // AffineLinear: s_i = 2 * s_{i-1} + x_i
    local aff = [1, 2, 3].scan(0, (a, x) -> 2 * a + x);
    // Tropical max-plus Kadane recurrence: max(a + x, 0)
    local kad = [2, -5, 3, 4, -1].scan(0, (a, x) -> max(a + x, 0));
    // MatrixAffine: 2-state coupled recurrence
    local mat = [1, 1, 1, 1].scan((0, 1), (st, x) -> (st[1], st[0] + st[1] + x));
    // FiniteStateMap: 2-state toggle automaton
    local fsm_init: #a | #b = #a;
    local fsm = [1, 0, 1, 1].scan(fsm_init, (s, c) -> match s {
        #a -> if c == 1 { #b } else { #a },
        #b -> if c == 1 { #a } else { #b }
    });
    // Tupled multi-accumulator
    local tup = [2, 3, 4].scan((0, 1), (p, x) -> (p[0] + x, p[1] * x));

    // Bool and String scans
    local bs = [true, true, false].scan(true, (&&), #parallel);
    local ss = ["a", "b", "c"].scan("", (acc, s) -> acc ++ s);

    // Empty and singleton edge cases
    local empty_xs: [int] = [];
    local e_inc = empty_xs.scan(0, (+));
    local e_exc = empty_xs.scanExclusive(7, (+));
    local one_inc = [42].scan(0, (+), #parallel);
    local one_exc = [42].scanExclusive(7, (+), #parallel);

    // IEEE f64 canonical-tree sum and min/max (-0.0 vs +0.0)
    local fsum = [1.5, 2.25, 0.25].scan(0.0, (+), #canonicalTree);
    local fmin = [0.0, -0.0, 1.0].scan(1.0, (a, b) -> if a < b { a } else { b });
    local fmax = [-0.0, 0.0, -2.0].scan(-1.0, (a, b) -> if a > b { a } else { b });
    local f_ok = if fsum == [1.5, 3.75, 4.0] && fmin == [0.0, -0.0, -0.0] && fmax == [-0.0, 0.0, 0.0] {
        1
    } else {
        0
    };

    local eq_add = if s_add == s_add_tree && s_add == s_add_seq && s_add == s_one_arg { 1 } else { 0 };
    local eq_exc = if s_excl == s_excl_seq && s_excl == [0, 1, 3, 6, 10] { 1 } else { 0 };
    local eq_mul = if s_mul == [1, 2, 6, 24, 120] && s_left == [11, 13, 16, 20, 25] { 1 } else { 0 };
    local eq_alg = if aff == [1, 4, 11] && kad == [2, 0, 3, 7, 6] { 1 } else { 0 };
    local mat_last = mat[3];
    local fsm_last = match fsm[3] { #b -> 1, _ -> 0 };
    local tup_last = tup[2];
    local bs_ok = if bs == [true, true, false] && ss == ["a", "ab", "abc"] { 1 } else { 0 };
    local edge_ok = if e_inc.len == 0 && e_exc.len == 0 && one_inc == [42] && one_exc == [7] { 1 } else { 0 };

    eq_add + eq_exc * 2 + eq_mul * 4 + eq_alg * 8 + fsm_last * 16
        + bs_ok * 32 + edge_ok * 64 + f_ok * 128
        + mat_last[1] * 1000 + tup_last[0] * 100000 + tup_last[1] * 10000000
};
"#;
    // 255 + 12_000 + 900_000 + 240_000_000 = 240_912_255
    assert_4way("r3_scans_all", src, Some("int:240912255"))?;

    // Direct IEEE NaN propagation parity across kernel/JIT/AOT
    assert_4way(
        "r3_scan_f64_nan",
        "main() -> [f64] = [1.0, 0.0 / 0.0, 2.0].scan(0.0, (+), #canonicalTree);\n",
        Some("array:[f64:0x3ff0000000000000,f64:0x7ff8000000000000,f64:0x7ff8000000000000]"),
    )
}

#[test]
fn r3_lower_scan_plan_to_zir_jit_and_aot_parity() -> TestRes {
    let proof = ScanAlgebraicProof {
        associative: true,
        commutative: true,
        idempotent: false,
        has_identity: true,
        monotone_non_decreasing: false,
        strictly_increasing: false,
    };
    let plans = [
        ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
                op: ScanMonoidOp::Add,
                carrier: ScanScalarCarrier::Int,
            }),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::IntZero,
            proof,
        ),
        ScanPlan::new(
            ScanDirection::Exclusive,
            AssociativeCombiner::Single(AtomicCombiner::DirectMonoid {
                op: ScanMonoidOp::Mul,
                carrier: ScanScalarCarrier::Int,
            }),
            ScanExecutionStrategy::CanonicalTreeScan,
            ScanIdentity::IntOne,
            proof,
        ),
        ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::AffineLinear {
                semiring: ScanSemiring::AddMul,
                carrier: ScanScalarCarrier::Int,
            }),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::AffineIdentity(ScanSemiring::AddMul),
            ScanAlgebraicProof {
                commutative: false,
                ..proof
            },
        ),
        ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::MatrixAffine {
                semiring: ScanSemiring::AddMul,
                carrier: ScanScalarCarrier::Int,
                dim: 2,
            }),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::MatrixIdentity {
                dim: 2,
                semiring: ScanSemiring::AddMul,
            },
            ScanAlgebraicProof {
                commutative: false,
                ..proof
            },
        ),
        ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Single(AtomicCombiner::FiniteStateMap { states: 2 }),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::FsmIdentity { states: 2 },
            ScanAlgebraicProof {
                commutative: false,
                ..proof
            },
        ),
        ScanPlan::new(
            ScanDirection::Inclusive,
            AssociativeCombiner::Tupled(vec![
                ScanCombineSlot {
                    slot_index: 0,
                    carrier: ScanScalarCarrier::Int,
                    combiner: AtomicCombiner::DirectMonoid {
                        op: ScanMonoidOp::Add,
                        carrier: ScanScalarCarrier::Int,
                    },
                    identity: ScanIdentity::IntZero,
                    depends_on_slots: Vec::new(),
                },
                ScanCombineSlot {
                    slot_index: 1,
                    carrier: ScanScalarCarrier::Int,
                    combiner: AtomicCombiner::DirectMonoid {
                        op: ScanMonoidOp::Mul,
                        carrier: ScanScalarCarrier::Int,
                    },
                    identity: ScanIdentity::IntOne,
                    depends_on_slots: Vec::new(),
                },
            ]),
            ScanExecutionStrategy::BlellochParallel,
            ScanIdentity::Tuple(vec![ScanIdentity::IntZero, ScanIdentity::IntOne]),
            proof,
        ),
    ];

    for (idx, plan) in plans.iter().enumerate() {
        let mut interner = Interner::new();
        let lowered = lower_scan_plan_to_zir(plan, &mut interner)?;
        assert!(lowered.verify_digest(&interner));
        let (xs_val, seed_val, want_val) = scan_plan_test_case(idx);
        let rc = plan_module_rc(&lowered.module)?;
        let atoms = AtomTable::from_interner(&mut interner);
        let jit = JitModule::compile(
            &lowered.module,
            &rc,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms,
            },
        )?;
        let mut rt = RtContext::new(64);
        let xs = kernel_to_word(&mut rt, &xs_val)?;
        let seed = kernel_to_word(&mut rt, &seed_val)?;
        let out = jit.call_func_owned(lowered.driver_fn, &mut rt, &[&xs, &seed])?;
        let jit_canon = format_word_canonical(&rt, out.as_ref(&rt.heap)?);
        let got = word_to_kernel(&rt, out.as_ref(&rt.heap)?)?;
        rt.heap.release(out)?;
        rt.heap.release(xs)?;
        rt.heap.release(seed)?;
        assert_eq!(rt.heap.live_objects(), 0);
        if idx < 2 {
            let (blelloch, _) = if idx == 0 {
                blelloch_scan_monoid(ScanDirection::Inclusive, &[2i64, 3, 4], 0, |a, b| a + b)
            } else {
                blelloch_scan_monoid(ScanDirection::Exclusive, &[2i64, 3, 4], 1, |a, b| a * b)
            };
            let (seq, _) = if idx == 0 {
                sequential_scan_monoid(ScanDirection::Inclusive, &[2i64, 3, 4], 0, |a, b| a + b)
            } else {
                sequential_scan_monoid(ScanDirection::Exclusive, &[2i64, 3, 4], 1, |a, b| a * b)
            };
            assert_eq!(blelloch, seq);
        }
        assert_eq!(
            got, want_val,
            "lower_scan_plan_to_zir JIT mismatch on plan {idx}"
        );

        // Wrap `driver_fn` in a 0-arg `main()`, emit AOT `.o`, link stripped `< 1 MB` ELF,
        // verify zero compiler symbols, and ACTUALLY EXECUTE the ELF asserting exact stdout
        // and exit code 0 (`live_objects() == 0` in `zed_aot_run`).
        let mut aot_mod = lowered.module.clone();
        append_scan_plan_main(&mut aot_mod, lowered.driver_fn, idx, &mut interner)?;
        validate_module(&aot_mod)?;
        let aot_rc = plan_module_rc(&aot_mod)?;
        let aot_atoms = AtomTable::from_interner(&mut interner);
        let obj = emit_module_object(
            &aot_mod,
            &aot_rc,
            None,
            Some(&interner),
            &AotConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: aot_atoms,
                output_mode: AotOutputMode::PrintResult,
                ..AotConfig::default()
            },
        )?;
        let out_bin =
            std::env::temp_dir().join(format!("zed-scan-plan-aot-{}-{idx}", std::process::id()));
        let linked = link_executable(&obj, &LinkConfig::new(&out_bin))?;
        let elf_bytes = std::fs::read(&linked.path)?;
        check_standalone_elf(&obj.bytes, COMPILER_SYMBOL_DENYLIST, None)?;
        check_standalone_elf(
            &elf_bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES),
        )?;
        assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
        let run = Command::new(&linked.path).output()?;
        let _ = std::fs::remove_file(&out_bin);
        assert_eq!(
            run.status.code(),
            Some(0),
            "executed scan plan {idx} AOT ELF failed (exit {:?}, stderr={})",
            run.status.code(),
            String::from_utf8_lossy(&run.stderr)
        );
        let aot_stdout = String::from_utf8(run.stdout)?;
        assert_eq!(
            aot_stdout.trim_end_matches('\n'),
            jit_canon,
            "executed AOT ELF stdout diverged from JIT on scan plan {idx}"
        );
    }
    Ok(())
}

fn scan_plan_test_case(idx: usize) -> (Value, Value, Value) {
    let iv = |n: i64| Value::Int(Int::from(n));
    let pair = |a: i64, b: i64| Value::Tuple(vec![iv(a), iv(b)]);
    match idx {
        0 => (
            Value::Tuple(vec![iv(2), iv(3), iv(4)]),
            iv(0),
            Value::Tuple(vec![iv(2), iv(5), iv(9)]),
        ),
        1 => (
            Value::Tuple(vec![iv(2), iv(3), iv(4)]),
            iv(1),
            Value::Tuple(vec![iv(1), iv(2), iv(6)]),
        ),
        2 => (
            Value::Tuple(vec![iv(2), iv(3), iv(4)]),
            iv(10),
            Value::Tuple(vec![iv(12), iv(15), iv(19)]),
        ),
        3 => (
            Value::Tuple(vec![pair(1, 2), pair(3, 4), pair(5, 6)]),
            pair(10, 20),
            Value::Tuple(vec![pair(11, 22), pair(14, 26), pair(19, 32)]),
        ),
        4 => (
            Value::Tuple(vec![iv(0), iv(1), iv(0)]),
            iv(1),
            Value::Tuple(vec![iv(1), iv(1), iv(1)]),
        ),
        _ => (
            Value::Tuple(vec![pair(2, 2), pair(3, 3), pair(4, 4)]),
            pair(0, 1),
            Value::Tuple(vec![pair(2, 2), pair(5, 6), pair(9, 24)]),
        ),
    }
}

fn append_scan_plan_main(
    m: &mut ZirModule,
    driver_fn: FuncId,
    idx: usize,
    interner: &mut Interner,
) -> Result<(), Box<dyn Error>> {
    let span = Span::synthetic();
    let body = m.regions.push(Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let emit_i = |m: &mut ZirModule, n: i64| -> zed_zir::ValueId {
        let cid = m.consts.push(ConstVal::Int(Int::from(n)));
        push_node_val(
            m,
            body,
            NodeKind::Const(cid),
            &[],
            EdgeFact::typed(ZirType::Int),
            span,
        )
    };
    let tup_ty = ZirType::Tuple(vec![ZirType::Int, ZirType::Int]);
    let (state_ty, xs_v, seed_v) = match idx {
        0..=2 => {
            let a = emit_i(m, 2);
            let b = emit_i(m, 3);
            let c = emit_i(m, 4);
            let seed = emit_i(
                m,
                if idx == 0 {
                    0
                } else if idx == 1 {
                    1
                } else {
                    10
                },
            );
            let arr = push_node_val(
                m,
                body,
                NodeKind::Prim(PrimOp::ArrayMake),
                &[a, b, c],
                EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
                span,
            );
            (ZirType::Int, arr, seed)
        }
        4 => {
            let a = emit_i(m, 0);
            let b = emit_i(m, 1);
            let c = emit_i(m, 0);
            let seed = emit_i(m, 1);
            let arr = push_node_val(
                m,
                body,
                NodeKind::Prim(PrimOp::ArrayMake),
                &[a, b, c],
                EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int))),
                span,
            );
            (ZirType::Int, arr, seed)
        }
        _ => {
            let pairs = if idx == 3 {
                [(1, 2), (3, 4), (5, 6)]
            } else {
                [(2, 2), (3, 3), (4, 4)]
            };
            let mut items = Vec::with_capacity(3);
            for (x, y) in pairs {
                let vx = emit_i(m, x);
                let vy = emit_i(m, y);
                items.push(push_node_val(
                    m,
                    body,
                    NodeKind::Prim(PrimOp::TupleMake),
                    &[vx, vy],
                    EdgeFact::typed(tup_ty.clone()),
                    span,
                ));
            }
            let (sx, sy) = if idx == 3 { (10, 20) } else { (0, 1) };
            let svx = emit_i(m, sx);
            let svy = emit_i(m, sy);
            let seed = push_node_val(
                m,
                body,
                NodeKind::Prim(PrimOp::TupleMake),
                &[svx, svy],
                EdgeFact::typed(tup_ty.clone()),
                span,
            );
            let arr = push_node_val(
                m,
                body,
                NodeKind::Prim(PrimOp::ArrayMake),
                &items,
                EdgeFact::typed(ZirType::Array(Box::new(tup_ty.clone()))),
                span,
            );
            (tup_ty, arr, seed)
        }
    };
    let out = push_node_val(
        m,
        body,
        NodeKind::Apply {
            target: ApplyTarget::Direct(driver_fn),
        },
        &[xs_v, seed_v],
        EdgeFact::typed(ZirType::Array(Box::new(state_ty))),
        span,
    );
    if let Some(r) = m.regions.get_mut(body) {
        r.results.push(out);
    }
    let main_sym = interner.intern("main");
    let main_fid = m.funcs.push(FuncDef {
        name: main_sym,
        body,
        exported: true,
        span,
    });
    m.entry = Some(main_fid);
    Ok(())
}

fn push_node_val(
    m: &mut ZirModule,
    region: zed_zir::RegionId,
    kind: NodeKind,
    inputs: &[zed_zir::ValueId],
    fact: EdgeFact,
    span: Span,
) -> zed_zir::ValueId {
    let in_start = m.value_pool.len() as u32;
    m.value_pool.extend_from_slice(inputs);
    let in_span = IdSpan::new(in_start, inputs.len() as u32);
    let nid = m.nodes.push(Node {
        region,
        kind,
        inputs: in_span,
        outputs: IdSpan::EMPTY,
    });
    m.node_spans.push(span);
    let vid = m.values.push(ValueDef {
        region,
        origin: ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        },
        name: None,
    });
    m.edge_facts.push(fact);
    let out_start = m.value_pool.len() as u32;
    m.value_pool.push(vid);
    if let Some(n) = m.nodes.get_mut(nid) {
        n.outputs = IdSpan::new(out_start, 1);
    }
    if let Some(r) = m.regions.get_mut(region) {
        r.nodes.push(nid);
    }
    vid
}

#[test]
fn r3_binary_3region_joins_and_custom_join3_4way_parity() -> TestRes {
    let src = r#"
main() -> int = {
    local a = Map((1, 10), (2, 20));
    local b = Map((2, 200), (3, 300));
    local b_same = Map((1, 100), (2, 200));
    local b_sub = Map((2, 200));
    local c_disj = Map((3, 300), (4, 400));

    local j_in = a.join(b);
    local j_in2 = a.innerJoin(b);
    local j_zip = a.zip(b_same) else #assertEmpty -> Map();
    local j_zip_fail = a.zip(b) else #assertEmpty -> Map((99, (0, 0)));
    local j_fk = a.foreignKeyJoin(b_same) else #assertEmpty -> Map();
    local j_fk_fail = a.foreignKeyJoin(b) else #assertEmpty -> Map((99, (0, 0)));
    local j_rfk = b_same.rightForeignKeyJoin(b_sub) else #assertEmpty -> Map();
    local j_left = a.leftJoin(b);
    local j_aleft = b_same.assertedLeftJoin(b_sub) else #assertEmpty -> Map();
    local j_right = a.rightJoin(b);
    local j_aright = b_sub.assertedRightJoin(b_same) else #assertEmpty -> Map();
    local j_outer = a.outerJoin(b);
    local j_lanti = a.leftAntiJoin(b);
    local j_ranti = a.rightAntiJoin(b);
    local j_ldiff = b_same.leftDiffSubset(b_sub) else #assertEmpty -> Map();
    local j_rdiff = b_sub.rightDiffSubset(b_same) else #assertEmpty -> Map();
    local j_sym = a.symmetricDiff(b);
    local j_disj = a.disjointUnion(c_disj);
    local j_disj_fail = a.disjointUnion(b) else #assertEmpty -> Map((99, #left(0)));
    local j_semi = a.leftSemiJoin(b);

    // Absence sentinel discrimination: stored `#none` forces `#notFound` for missing right values
    local m_opt: Map(int, int | #none) = Map((1, 10), (2, #none));
    local m_rhs: Map(int, int | #none) = Map((2, #none));
    local j_opt = m_opt.leftJoin(m_rhs);
    local opt_miss = match j_opt[1] { (_, #notFound) -> 1, _ -> 0 };
    local opt_hit = match j_opt[2] { (#none, #none) -> 1, _ -> 0 };

    // Custom 3-region join3 (both value-only and key-aware)
    local j_c = a.join3(b, #keep, #keep, #keep, va -> va + 1, (k, va, vb) -> k + va + vb, vb -> vb + 2);
    local c1 = j_c[1] else #notFound -> 0;
    local c2 = j_c[2] else #notFound -> 0;
    local c3 = j_c[3] else #notFound -> 0;

    // Error-atom priority: LeftOnly < Both < RightOnly
    local p_lbr_m = a.join3(b, #keep, #keep, #keep, _x -> #eL, (_x, _y) -> #eB, _z -> #eR);
    local p_lbr = match p_lbr_m { #eL -> 10, #eB -> 20, #eR -> 30, _ -> 0 };
    local p_br_m = a.join3(b, #keep, #keep, #keep, va -> va, (_x, _y) -> #eB, _z -> #eR);
    local p_br = match p_br_m { #eB -> 20, #eR -> 30, _ -> 0 };

    local semi_v = j_semi[2] else #notFound -> 0;
    local eq_in = if j_in == j_in2 && j_in.len == 1 && semi_v == 20 { 1 } else { 0 };
    local z_f = match j_zip_fail[99] { (0, 0) -> 1, _ -> 0 };
    local fk_f = match j_fk_fail[99] { (0, 0) -> 1, _ -> 0 };
    local dj_f = match j_disj_fail[99] { #left(0) -> 1, _ -> 0 };

    j_zip.len + j_fk.len + j_rfk.len + j_left.len + j_aleft.len + j_right.len + j_aright.len
        + j_outer.len + j_lanti.len + j_ranti.len + j_ldiff.len + j_rdiff.len + j_sym.len
        + j_disj.len + opt_miss + opt_hit + c1 + c2 + c3 + p_lbr + p_br + eq_in + z_f + fk_f + dj_f
};
"#;
    // 26 + 2 + 535 + 30 + 1 + 3 = 597
    assert_4way("r3_binary_joins", src, Some("int:597"))
}

#[test]
fn r3_diff_nway_interval_range_and_negative_controls_4way_parity() -> TestRes {
    let src = r#"
main() -> int = {
    local m0 = Map((1, 10), (2, 20), (3, 30));
    local m1 = m0.set(2, 25).set(4, 40).remove(1);
    local d_same = m0.diff(m0);
    local d_sym = m0.diff(m1, #symmetric);
    local d_left = m0.diff(m1, #leftOnly);
    local d_right = m0.diff(m1, #rightOnly);
    local d_ac = m0.diff(m1, #addedOrChanged);
    local s_diff = Set(1, 2, 3).diff(Set(2, 4));

    // N-way Leapfrog joinN & zipN
    local n1 = Map((1, 10), (2, 20), (3, 30));
    local n2 = Map((2, 200), (3, 300), (4, 400));
    local n3 = Map((2, 2000), (3, 3000));
    local jn = joinN(n1, n2, n3);
    local zn_ok = zipN(Map((1, 1), (2, 2)), Map((1, 10), (2, 20)), Map((1, 100), (2, 200)))
        else #assertEmpty -> Map();
    local zn_fail = zipN(n1, n2, n3) else #assertEmpty -> Map((99, (0, 0, 0)));

    // Interval overlap join: #closed vs #halfOpen touching endpoint at 3
    local iv_a = [(1, 3, 10), (10, 12, 20)];
    local iv_b = [(3, 5, 100), (11, 15, 200)];
    local ov_closed = intervalJoin(iv_a, iv_b, #closed);
    local ov_half = intervalJoin(iv_a, iv_b, #halfOpen);

    // Canonical range-algebra joins
    local ra = [(1, 5), (10, 15)];
    local rb = [(4, 12), (20, 25)];
    local ru = rangeUnion(ra, rb);
    local ri = rangeIntersect(ra, rb);
    local rd = rangeDiff(ra, rb);

    local sym_ok = match (d_sym[1], d_sym[2], d_sym[4]) {
        (#removed(10), #changed((20, 25)), #added(40)) -> 1,
        _ -> 0
    };
    local r_ok = if ru == [(1, 15), (20, 25)] && ri == [(4, 5), (10, 12)] && rd == [(1, 4), (12, 15)] {
        1
    } else {
        0
    };
    local jn2 = jn[2] else #notFound -> (0, 0, 0);
    local zf_ok = match zn_fail[99] { (0, 0, 0) -> 1, _ -> 0 };
    local z_ok = if zf_ok == 1 && jn2 == (20, 200, 2000) { 1 } else { 0 };
    d_same.len + d_sym.len + d_left.len + d_right.len + d_ac.len + s_diff.len
        + jn.len + zn_ok.len + ov_closed.len + ov_half.len + sym_ok + r_ok + z_ok
};
"#;
    assert_4way("r3_diff_nway_iv_range", src, Some("int:19"))?;

    // Error-atom bubbling across join operands
    assert_4way(
        "r3_join_atom_bubble",
        r#"
maybe_map(ok: bool) -> Map(int, int) | #boom = if ok { Map((1, 2)) } else { #boom };
main() -> int = {
    local j = maybe_map(false).join(Map((1, 3))) else #boom -> Map((7, (0, 0)));
    match j[7] { (0, 0) -> 77, _ -> 0 }
};
"#,
        Some("int:77"),
    )?;

    // Static rejection negative controls
    for bad in [
        "main() -> int = { _ = joinN(Map((1, 2))); 0 };\n",
        "main() -> int = { _ = Map((1, 2)).diff(Map((1, 2)), #bogus); 0 };\n",
        "main() -> int = { _ = intervalJoin([(1, 2)], [(1, 2)]); 0 };\n",
        "main() -> int = { _ = Map((1, 2)).join3(Map((1, 2)), #bogus, #keep, #drop); 0 };\n",
    ] {
        let compiled = compile_source("<bad>", bad, CompileConfig::default())?;
        assert!(
            compiled.has_errors(),
            "expected static rejection diagnostic for:\n{bad}"
        );
    }
    Ok(())
}
