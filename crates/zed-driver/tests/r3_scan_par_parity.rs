//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, zero compiler symbols, `live_objects() == 0`)
//! and ZIR flag verification for parallel Blelloch summary execution of
//! semiring-affine recurrences (`AddMul`, `MaxAdd`, `MinAdd`, `OrAnd`) and
//! finite-state transition tables (`|S| <= 64`, `T2[T1[s]]`).

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source, kernel_to_word,
    verify_differential, word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::{CanonF64, Int};
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, NodeKind, ParamSpec, PrimOp, RegionKind,
    ValueOrigin, ZirType, plan_module_rc, validate_module,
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

fn collect_prefix_scan_flags(src: &str) -> Result<Vec<i64>, Box<dyn Error>> {
    let compiled = compile_source("<scan_flags>", src, CompileConfig::default())?;
    assert!(!compiled.has_errors(), "{:?}", compiled.diagnostics);
    let elab = compiled
        .elaborated()
        .ok_or("expected elaborated ZIR for scan flags test")?;
    let mut out = Vec::new();
    for i in 0..elab.module.nodes.len() {
        let nid = NodeId(i as u32);
        let Some(node) = elab.module.nodes.get(nid) else {
            continue;
        };
        if matches!(node.kind, NodeKind::Prim(PrimOp::PrefixScan))
            && let Some(inputs) = elab.module.node_inputs(nid)
            && let Some(&flag_vid) = inputs.get(1)
            && let Some(vdef) = elab.module.values.get(flag_vid)
            && let ValueOrigin::NodeOutput { node: cn, .. } = vdef.origin
            && let Some(cnode) = elab.module.nodes.get(cn)
            && let NodeKind::Const(cid) = cnode.kind
            && let Some(ConstVal::Int(iv)) = elab.module.consts.get(cid)
            && let Some(raw) = iv.to_i64()
        {
            out.push(raw);
        }
    }
    Ok(out)
}

#[test]
fn scan_flags_encode_parallel_affine_and_fsm_summaries() -> TestRes {
    let src = r#"
main() -> int = {
    local xs = [1, 2, 3, 4];
    local a1 = xs.scan(0, (a, x) -> 2 * a + x, #parallel);
    local a2 = xs.scan(0, (a, x) -> max(a + x, 0), #parallel);
    local a3 = xs.scan(10, (a, x) -> min(a + x, 5), #parallel);
    local a4 = [true, false, true].scan(false, (a, x) -> (a && x) || x, #parallel);
    local fsm_init: #s0 | #s1 = #s0;
    local f1 = xs.scan(fsm_init, (s, x) -> match s {
        #s0 -> if x == 1 { #s1 } else { #s0 },
        #s1 -> if x == 1 { #s0 } else { #s1 }
    }, #parallel);
    local seq_only = xs.scan(0, (a, x) -> 2 * a + x, #sequential);
    local rs: [rat] = [1r, 2r];
    local rat_aff = rs.scan(0r, (a, x) -> 2r * a + x, #parallel);
    a1.len + a2.len + a3.len + a4.len + f1.len + seq_only.len + rat_aff.len
};
"#;
    let flags = collect_prefix_scan_flags(src)?;
    assert_eq!(flags.len(), 7, "expected 7 PrefixScan nodes, got {flags:?}");
    let summaries: Vec<(i64, i64, i64, i64)> = flags
        .iter()
        .map(|&fl| {
            let strat = (fl >> 2) & 3;
            let fast_op = (fl >> 5) & 0x1F;
            let sum_kind = (fl >> 11) & 0xF;
            let fsm_states = (fl >> 15) & 0x7F;
            (strat, fast_op, sum_kind, fsm_states)
        })
        .collect();
    assert_eq!(summaries[0], (2, 0, 1, 0), "AddMul int affine");
    assert_eq!(summaries[1], (2, 0, 2, 0), "MaxAdd int tropical");
    assert_eq!(summaries[2], (2, 0, 3, 0), "MinAdd int tropical");
    assert_eq!(summaries[3], (2, 0, 4, 0), "OrAnd bool affine");
    assert_eq!(summaries[4], (2, 0, 5, 2), "2-state FSM table");
    assert_eq!(
        summaries[5],
        (0, 0, 0, 0),
        "sequential override suppresses summary"
    );
    assert_eq!(
        summaries[6],
        (2, 0, 0, 0),
        "Rat AddMul leaves summary unset"
    );
    Ok(())
}

#[test]
fn parallel_coupled_int_matrix_scans_flags_and_large_4way_parity() -> TestRes {
    // 1. Coupled 2..=4 integer tuple recurrences emit `PAR_SUMMARY_TUPLE_AFFINE` (6)
    //    with `dim` encoded at bits 15..=17 (`(6 << 11) | (dim << 15)`).
    for (dim, init, step, expected) in [
        (
            2i64,
            "(0, 0)",
            "(s[0] + x, s[1] + s[0])",
            "array:[tuple:(int:1,int:0),tuple:(int:3,int:1)]",
        ),
        (
            3i64,
            "(0, 0, 0)",
            "(s[0] + x, s[1] + s[0], s[2] + s[1])",
            "array:[tuple:(int:1,int:0,int:0),tuple:(int:3,int:1,int:0)]",
        ),
        (
            4i64,
            "(0, 0, 0, 0)",
            "(s[0] + x, s[1] + s[0], s[2] + s[1], s[3] + s[2])",
            "array:[tuple:(int:1,int:0,int:0,int:0),tuple:(int:3,int:1,int:0,int:0)]",
        ),
    ] {
        let src = format!("main() = [1, 2].scan({init}, (s, x) -> {step}, #parallel);\n");
        let flags = collect_prefix_scan_flags(&src)?;
        assert_eq!(flags, [24 | (6 << 11) | (dim << 15)]);
        assert_4way(&format!("coupled_int_{dim}"), &src, Some(expected))?;
    }

    // 2. End-to-end > 65-element (`n = 96`) parallel Blelloch tuple-matrix execution
    //    across dims 2, 3, and 4 (both inclusive and exclusive) vs `#sequential` and kernel.
    let elems: String = (0..96i64)
        .map(|i| ((i % 5) - 2).to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let large_src = format!(
        r#"
main() -> (bool, bool, bool, (int, int), (int, int, int), (int, int, int, int)) = {{
    local xs = [{elems}];
    local p2 = xs.scan((1, 2), (s, x) -> (s[0] + x, s[1] + s[0]), #parallel);
    local q2 = xs.scan((1, 2), (s, x) -> (s[0] + x, s[1] + s[0]), #sequential);
    local p2e = xs.scanExclusive((1, 2), (s, x) -> (s[0] + x, s[1] + s[0]), #parallel);
    local p3 = xs.scan((1, 0, 2), (s, x) -> (s[0] + x, s[1] + s[0], s[2] + s[1]), #parallel);
    local q3 = xs.scan((1, 0, 2), (s, x) -> (s[0] + x, s[1] + s[0], s[2] + s[1]), #sequential);
    local p4 = xs.scan((1, 0, 0, 0), (s, x) -> (s[0] + x, s[1] + s[0], s[2] + s[1], s[3] + s[2]), #parallel);
    local q4 = xs.scan((1, 0, 0, 0), (s, x) -> (s[0] + x, s[1] + s[0], s[2] + s[1], s[3] + s[2]), #sequential);
    local ok2 = p2 == q2 && p2e[0] == (1, 2) && p2e[95] == p2[94];
    (ok2, p3 == q3, p4 == q4, p2[95], p3[95], p4[95])
}};
"#
    );
    let large_flags = collect_prefix_scan_flags(&large_src)?;
    let par_dims: Vec<(i64, i64)> = large_flags
        .iter()
        .filter(|&&fl| ((fl >> 11) & 0xF) == 6)
        .map(|&fl| ((fl >> 11) & 0xF, (fl >> 15) & 7))
        .collect();
    assert_eq!(par_dims, [(6, 2), (6, 2), (6, 3), (6, 4)]);
    assert_4way("coupled_int_matrix_96_4way", &large_src, None)?;
    Ok(())
}

#[test]
fn parallel_blelloch_affine_recurrences_4way_parity() -> TestRes {
    // Multi-worker (> 65 elements) AddMul, MaxAdd, MinAdd, and OrAnd scans across
    // both Inclusive and Exclusive modes, plus BigInt overflow and large-magnitude
    // tropical fallback parity against zed-kernel.
    let n = 160usize;
    let alternating_items: String = (0..n)
        .map(|i| ((i as i64 % 7) - 3).to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let bool_items: String = (0..n)
        .map(|i| if i % 5 == 0 { "false" } else { "true" })
        .collect::<Vec<_>>()
        .join(", ");
    let overflow_ones: String = (0..75).map(|_| "1").collect::<Vec<_>>().join(", ");

    let src = format!(
        r#"
main() -> int = {{
    local xs = [{alternating_items}];
    local bs = [{bool_items}];
    local ones = [{overflow_ones}];

    // 1. AddMul affine with element-dependent multiplier (a_i in {{1, -1}}) > 65 elems
    local aff_inc = xs.scan(5, (a, x) -> (if x == 0 {{ 1 }} else {{ 0 - 1 }}) * a + x, #parallel);
    local aff_exc = xs.scanExclusive(5, (a, x) -> (if x == 0 {{ 1 }} else {{ 0 - 1 }}) * a + x, #parallel);
    local aff_seq = xs.scan(5, (a, x) -> (if x == 0 {{ 1 }} else {{ 0 - 1 }}) * a + x, #sequential);

    // 2. MaxAdd tropical Kadane recurrence (> 65 elems, Inclusive & Exclusive)
    local kad_inc = xs.scan(0, (a, x) -> max(a + x, 0), #parallel);
    local kad_exc = xs.scanExclusive(0, (a, x) -> max(a + x, 0), #parallel);
    local kad_seq = xs.scan(0, (a, x) -> max(a + x, 0), #sequential);

    // 3. MinAdd tropical recurrence (> 65 elems, Inclusive & Exclusive)
    local min_inc = xs.scan(10, (a, x) -> min(a + x, 4), #parallel);
    local min_exc = xs.scanExclusive(10, (a, x) -> min(a + x, 4), #parallel);
    local min_seq = xs.scan(10, (a, x) -> min(a + x, 4), #sequential);

    // 4. OrAnd boolean 2-state affine (> 65 elems, Inclusive & Exclusive)
    local or_inc = bs.scan(true, (a, x) -> (a && x) || (!x && false), #parallel);
    local or_exc = bs.scanExclusive(true, (a, x) -> (a && x) || (!x && false), #parallel);
    local or_seq = bs.scan(true, (a, x) -> (a && x) || (!x && false), #sequential);

    // 5. BigInt overflow fallback on AddMul (2^75 - 1 overflows i64 -> exact BigInt parity)
    local big_aff = ones.scan(1, (a, x) -> 2 * a + x, #parallel);
    local big_seq = ones.scan(1, (a, x) -> 2 * a + x, #sequential);

    // 6. Large-magnitude tropical fallback (|x| >= 2^40 falls back cleanly to exact linear)
    local huge = [10000000000000, -5000000000000, 2000000000000];
    local huge_kad = huge.scan(0, (a, x) -> max(a + x, 0), #parallel);
    local huge_seq = huge.scan(0, (a, x) -> max(a + x, 0), #sequential);

    local ok1 = if aff_inc == aff_seq && aff_exc[0] == 5 && aff_exc[159] == aff_inc[158] {{ 1 }} else {{ 0 }};
    local ok2 = if kad_inc == kad_seq && kad_exc[0] == 0 && kad_exc[159] == kad_inc[158] {{ 1 }} else {{ 0 }};
    local ok3 = if min_inc == min_seq && min_exc[0] == 10 && min_exc[159] == min_inc[158] {{ 1 }} else {{ 0 }};
    local ok4 = if or_inc == or_seq && or_exc[0] == true && or_exc[159] == or_inc[158] {{ 1 }} else {{ 0 }};
    local ok5 = if big_aff == big_seq {{ 1 }} else {{ 0 }};
    local ok6 = if huge_kad == huge_seq {{ 1 }} else {{ 0 }};
    ok1 + ok2 * 2 + ok3 * 4 + ok4 * 8 + ok5 * 16 + ok6 * 32
}};
"#
    );
    assert_4way("par_blelloch_affine_4way", &src, Some("int:63"))
}

#[test]
fn parallel_blelloch_fsm_scans_4way_parity() -> TestRes {
    // Multi-worker (> 65 elements) 2-state and 4-state lazy-discovery FSM scans
    // (Inclusive & Exclusive), heap-element string FSM, and non-scalar tuple-state fallback.
    let n = 160usize;
    let cmds: String = (0..n)
        .map(|i| {
            // Delay command `2` until index 80 so states #s2/#s3 are discovered mid-stream
            // and must back-fill previously cached symbols!
            let v = if i < 80 { i % 2 } else { i % 4 };
            v.to_string()
        })
        .collect::<Vec<_>>()
        .join(", ");
    let str_cmds: String = (0..80)
        .map(|i| match i % 3 {
            0 => "\"a\"",
            1 => "\"b\"",
            _ => "\"c\"",
        })
        .collect::<Vec<_>>()
        .join(", ");

    let src = format!(
        r#"
main() -> int = {{
    local cmds = [{cmds}];
    local s_cmds = [{str_cmds}];

    // 1. 4-state FSM with lazy mid-stream state discovery & back-fill (> 65 elems)
    local init4: #s0 | #s1 | #s2 | #s3 = #s0;
    local fsm_inc = cmds.scan(init4, (s, c) -> match s {{
        #s0 -> if c == 0 {{ #s0 }} else {{ if c == 1 {{ #s1 }} else {{ #s2 }} }},
        #s1 -> if c == 0 {{ #s1 }} else {{ if c == 1 {{ #s0 }} else {{ #s3 }} }},
        #s2 -> if c == 3 {{ #s3 }} else {{ #s1 }},
        #s3 -> if c == 0 {{ #s0 }} else {{ #s2 }}
    }}, #parallel);
    local fsm_exc = cmds.scanExclusive(init4, (s, c) -> match s {{
        #s0 -> if c == 0 {{ #s0 }} else {{ if c == 1 {{ #s1 }} else {{ #s2 }} }},
        #s1 -> if c == 0 {{ #s1 }} else {{ if c == 1 {{ #s0 }} else {{ #s3 }} }},
        #s2 -> if c == 3 {{ #s3 }} else {{ #s1 }},
        #s3 -> if c == 0 {{ #s0 }} else {{ #s2 }}
    }}, #parallel);
    local fsm_seq = cmds.scan(init4, (s, c) -> match s {{
        #s0 -> if c == 0 {{ #s0 }} else {{ if c == 1 {{ #s1 }} else {{ #s2 }} }},
        #s1 -> if c == 0 {{ #s1 }} else {{ if c == 1 {{ #s0 }} else {{ #s3 }} }},
        #s2 -> if c == 3 {{ #s3 }} else {{ #s1 }},
        #s3 -> if c == 0 {{ #s0 }} else {{ #s2 }}
    }}, #sequential);

    // 2. Heap-allocated string inputs into a 2-state FSM (> 65 elems)
    local init2: #a | #b = #a;
    local str_fsm = s_cmds.scan(init2, (s, w) -> match s {{
        #a -> if w == "a" {{ #b }} else {{ #a }},
        #b -> if w == "b" {{ #a }} else {{ #b }}
    }}, #parallel);
    local str_seq = s_cmds.scan(init2, (s, w) -> match s {{
        #a -> if w == "a" {{ #b }} else {{ #a }},
        #b -> if w == "b" {{ #a }} else {{ #b }}
    }}, #sequential);

    // 3. Non-scalar tuple FSM state (bool, #a | #b) falls back cleanly with zero leaks
    local tup_init: (bool, #a | #b) = (false, #a);
    local tup_fsm = [1, 0, 1, 1, 0].scan(tup_init, (st, c) -> match st[1] {{
        #a -> (!st[0], if c == 1 {{ #b }} else {{ #a }}),
        #b -> (st[0], if c == 1 {{ #a }} else {{ #b }})
    }}, #parallel);
    local tup_seq = [1, 0, 1, 1, 0].scan(tup_init, (st, c) -> match st[1] {{
        #a -> (!st[0], if c == 1 {{ #b }} else {{ #a }}),
        #b -> (st[0], if c == 1 {{ #a }} else {{ #b }})
    }}, #sequential);

    local ok1_inc = fsm_inc.map(s -> match s {{ #s0 -> 0, #s1 -> 1, #s2 -> 2, #s3 -> 3 }});
    local ok1_exc = fsm_exc.map(s -> match s {{ #s0 -> 0, #s1 -> 1, #s2 -> 2, #s3 -> 3 }});
    local ok1_seq = fsm_seq.map(s -> match s {{ #s0 -> 0, #s1 -> 1, #s2 -> 2, #s3 -> 3 }});
    local ok1 = if ok1_inc == ok1_seq && ok1_exc[0] == 0 && ok1_exc[159] == ok1_inc[158] {{ 1 }} else {{ 0 }};

    local ok2_par = str_fsm.map(s -> match s {{ #a -> 0, #b -> 1 }});
    local ok2_seq = str_seq.map(s -> match s {{ #a -> 0, #b -> 1 }});
    local ok2 = if ok2_par == ok2_seq {{ 1 }} else {{ 0 }};

    local ok3_par = tup_fsm.map(st -> (if st[0] {{ 10 }} else {{ 0 }}) + (match st[1] {{ #a -> 1, #b -> 2 }}));
    local ok3_seq = tup_seq.map(st -> (if st[0] {{ 10 }} else {{ 0 }}) + (match st[1] {{ #a -> 1, #b -> 2 }}));
    local ok3 = if ok3_par == ok3_seq {{ 1 }} else {{ 0 }};
    ok1 + ok2 * 2 + ok3 * 4
}};
"#
    );
    assert_4way("par_blelloch_fsm_4way", &src, Some("int:7"))
}

/// Builds a tiny ZIR module invoking `PrimOp::PrefixScan(coll, flags, step_fn [, init])`
/// where `step_fn(s, x)` returns `s + x` (or `(s, x)` when `heap_step` is true),
/// to verify defensive fallback paths in `try_blelloch_summary_scan` with `live_objects() == 0`.
fn run_direct_summary_scan_zir(
    flags: i64,
    include_init: bool,
    heap_step: bool,
    coll_val: &Value,
    init_val: &Value,
) -> Result<Value, Box<dyn Error>> {
    let mut interner = Interner::new();
    let main_name = interner.intern("main");
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let unk = EdgeFact::typed(ZirType::Unknown);

    let (lam_rid, lam_params) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
    )?;
    let s_op = if heap_step {
        PrimOp::TupleMake
    } else {
        PrimOp::Add
    };
    let (_, s_out) = b.emit_prim(
        lam_rid,
        s_op,
        &[lam_params[0], lam_params[1]],
        unk.clone(),
        sp,
    )?;
    b.set_region_results(lam_rid, &[s_out])?;

    let (main_fid, m_rid, m_params) = b.begin_function(
        main_name,
        &[ParamSpec::new(unk.clone()), ParamSpec::new(unk.clone())],
        true,
        sp,
    )?;
    let (_, fl_v) = b.emit_const(
        m_rid,
        ConstVal::Int(Int::from(flags)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, clo_v) = b.emit_lambda(m_rid, lam_rid, 2, 1, &[], unk.clone(), sp)?;
    let mut scan_args = vec![m_params[0], fl_v, clo_v];
    if include_init {
        scan_args.push(m_params[1]);
    }
    let (_, scan_v) = b.emit_prim(m_rid, PrimOp::PrefixScan, &scan_args, unk, sp)?;
    b.set_region_results(m_rid, &[scan_v])?;
    b.set_entry(main_fid);

    let m = b.finish();
    validate_module(&m)?;
    let rc = plan_module_rc(&m)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: false,
            atoms,
        },
    )?;
    let mut rt = RtContext::new(64);
    let cw = kernel_to_word(&mut rt, coll_val)?;
    let iw = kernel_to_word(&mut rt, init_val)?;
    let out = jit.call_func_owned(main_fid, &mut rt, &[&cw, &iw])?;
    let val = word_to_kernel(&rt, out.as_ref(&rt.heap)?)?;
    rt.heap.release(out)?;
    rt.heap.release(cw)?;
    rt.heap.release(iw)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(val)
}

#[test]
fn blelloch_summary_defensive_fallbacks_preserve_zero_leaks() -> TestRes {
    let xs = Value::Tuple(vec![
        Value::Int(Int::from(1)),
        Value::Int(Int::from(2)),
        Value::Int(Int::from(3)),
    ]);
    let zero = Value::Int(Int::from(0));
    let want_sum = Value::Tuple(vec![
        Value::Int(Int::from(1)),
        Value::Int(Int::from(3)),
        Value::Int(Int::from(6)),
    ]);

    // 1. `has_init = false` with AddMul summary -> falls back cleanly.
    let fl_no_init = (2 << 2) | (1 << 11);
    assert_eq!(
        run_direct_summary_scan_zir(fl_no_init, false, false, &xs, &zero)?,
        want_sum
    );

    // 2. Unknown summary kind (`15`) -> falls back cleanly.
    let fl_unknown = (2 << 2) | 16 | (15 << 11);
    assert_eq!(
        run_direct_summary_scan_zir(fl_unknown, true, false, &xs, &zero)?,
        want_sum
    );

    // 3. FSM with `max_states = 0` and `max_states = 1` (exceeded!) -> falls back cleanly.
    let fl_fsm_zero = (2 << 2) | 16 | 1024 | (5 << 11);
    assert_eq!(
        run_direct_summary_scan_zir(fl_fsm_zero, true, false, &xs, &zero)?,
        want_sum
    );
    let fl_fsm_cap1 = (2 << 2) | 16 | 1024 | (5 << 11) | (1 << 15);
    assert_eq!(
        run_direct_summary_scan_zir(fl_fsm_cap1, true, false, &xs, &zero)?,
        want_sum
    );

    // 4. Heap-returning probe (`TupleMake`) under both AddMul (`int_step`)
    //    and FSM (`scalar_step`) -> releases probe temp and falls back with 0 leaks!
    let fl_add_mul = (2 << 2) | 16 | (1 << 11);
    let heap_res = run_direct_summary_scan_zir(fl_add_mul, true, true, &xs, &zero)?;
    assert!(matches!(heap_res, Value::Tuple(ref v) if v.len() == 3));
    let fl_fsm_4 = (2 << 2) | 16 | 1024 | (5 << 11) | (4 << 15);
    let heap_fsm_res = run_direct_summary_scan_zir(fl_fsm_4, true, true, &xs, &zero)?;
    assert!(matches!(heap_fsm_res, Value::Tuple(ref v) if v.len() == 3));

    // 5. Failure atom element in `elems` with `allow_atom_acc = false` -> falls back cleanly.
    let atom_xs = Value::Tuple(vec![
        Value::Int(Int::from(1)),
        Value::atom(zed_intern::SymId(99)),
    ]);
    let atom_res = run_direct_summary_scan_zir(fl_add_mul, true, false, &atom_xs, &zero)?;
    assert!(matches!(atom_res, Value::Atom { .. }));

    // 6. Mismatched `init` types on AddMul / MaxAdd / OrAnd + i64 apply overflow on AddMul
    //    all fall back cleanly with zero leaks.
    let b_true = Value::Bool(true);
    let fl_max_add = (2 << 2) | 16 | (2 << 11);
    let fl_or_and = (2 << 2) | 16 | (4 << 11);
    assert!(matches!(
        run_direct_summary_scan_zir(fl_add_mul, true, true, &xs, &b_true)?,
        Value::Tuple(ref v) if v.len() == 3
    ));
    assert!(matches!(
        run_direct_summary_scan_zir(fl_max_add, true, true, &xs, &b_true)?,
        Value::Tuple(ref v) if v.len() == 3
    ));
    assert!(matches!(
        run_direct_summary_scan_zir(fl_or_and, true, true, &xs, &zero)?,
        Value::Tuple(ref v) if v.len() == 3
    ));
    let near_max = Value::Int(Int::from(i64::MAX));
    let max_i128 = i128::from(i64::MAX);
    let big_res = run_direct_summary_scan_zir(fl_add_mul, true, false, &xs, &near_max)?;
    assert_eq!(
        big_res,
        Value::Tuple(vec![
            Value::Int(Int::from(max_i128 + 1)),
            Value::Int(Int::from(max_i128 + 3)),
            Value::Int(Int::from(max_i128 + 6)),
        ])
    );

    // 7. OrAnd and non-atom FSM MUST reject failure-atom probe outputs / init and fall back
    //    to bubble the failure atom rather than interning it as an FSM state.
    let bool_xs = Value::Tuple(vec![Value::Bool(true), Value::Bool(false)]);
    let or_atom_res = run_direct_summary_scan_zir(fl_or_and, true, false, &bool_xs, &b_true)?;
    assert!(matches!(or_atom_res, Value::Atom { .. }));
    let fl_fsm_no_atom = (2 << 2) | 16 | (5 << 11) | (4 << 15);
    let fsm_atom_step =
        run_direct_summary_scan_zir(fl_fsm_no_atom, true, false, &bool_xs, &b_true)?;
    assert!(matches!(fsm_atom_step, Value::Atom { .. }));
    let atom_init = Value::atom(zed_intern::SymId(99));
    let fsm_atom_init = run_direct_summary_scan_zir(fl_fsm_no_atom, true, false, &xs, &atom_init)?;
    assert!(matches!(fsm_atom_init, Value::Atom { .. }));
    Ok(())
}

#[test]
fn parallel_blelloch_direct_fast_ops_and_fallbacks_preserve_zero_leaks() -> TestRes {
    let ints = Value::Tuple(vec![
        Value::Int(Int::from(0b1110)),
        Value::Int(Int::from(0b1011)),
        Value::Int(Int::from(0b0111)),
    ]);
    let bools = Value::Tuple(vec![
        Value::Bool(true),
        Value::Bool(false),
        Value::Bool(true),
    ]);
    let floats = Value::Tuple(vec![
        Value::F64(CanonF64::new(3.5)),
        Value::F64(CanonF64::new(1.25)),
        Value::F64(CanonF64::new(4.0)),
    ]);
    let i_init = Value::Int(Int::from(0b1111));
    let b_init = Value::Bool(true);
    let f_init = Value::F64(CanonF64::new(2.0));

    // BitAnd / BitOr / BitXor (Inclusive with init, Inclusive without init, Exclusive with init).
    let par = 2i64 << 2;
    let exc = 1i64;
    let has_init = 16i64;
    let and_res =
        run_direct_summary_scan_zir(par | has_init | (5 << 5), true, false, &ints, &i_init)?;
    assert_eq!(
        and_res,
        Value::Tuple(vec![
            Value::Int(Int::from(0b1110)),
            Value::Int(Int::from(0b1010)),
            Value::Int(Int::from(0b0010)),
        ])
    );
    let or_res = run_direct_summary_scan_zir(par | (6 << 5), false, false, &ints, &i_init)?;
    assert_eq!(
        or_res,
        Value::Tuple(vec![
            Value::Int(Int::from(0b1110)),
            Value::Int(Int::from(0b1111)),
            Value::Int(Int::from(0b1111)),
        ])
    );
    let xor_res =
        run_direct_summary_scan_zir(par | exc | has_init | (7 << 5), true, false, &ints, &i_init)?;
    assert_eq!(
        xor_res,
        Value::Tuple(vec![
            Value::Int(Int::from(0b1111)),
            Value::Int(Int::from(0b0001)),
            Value::Int(Int::from(0b1010)),
        ])
    );

    // Bool And / Or / Xor (with and without init, Inclusive and Exclusive).
    let band =
        run_direct_summary_scan_zir(par | has_init | (8 << 5), true, false, &bools, &b_init)?;
    assert_eq!(
        band,
        Value::Tuple(vec![
            Value::Bool(true),
            Value::Bool(false),
            Value::Bool(false),
        ])
    );
    let bor = run_direct_summary_scan_zir(par | (9 << 5), false, false, &bools, &b_init)?;
    assert_eq!(
        bor,
        Value::Tuple(vec![
            Value::Bool(true),
            Value::Bool(true),
            Value::Bool(true),
        ])
    );
    let bxor = run_direct_summary_scan_zir(
        par | exc | has_init | (10 << 5),
        true,
        false,
        &bools,
        &b_init,
    )?;
    assert_eq!(
        bxor,
        Value::Tuple(vec![
            Value::Bool(true),
            Value::Bool(false),
            Value::Bool(false),
        ])
    );

    // F64 Min / Max (Inclusive with init, Exclusive with init, and Inclusive without init).
    let fmin =
        run_direct_summary_scan_zir(par | has_init | (13 << 5), true, false, &floats, &f_init)?;
    assert_eq!(
        fmin,
        Value::Tuple(vec![
            Value::F64(CanonF64::new(2.0)),
            Value::F64(CanonF64::new(1.25)),
            Value::F64(CanonF64::new(1.25)),
        ])
    );
    let fmin_exc = run_direct_summary_scan_zir(
        par | exc | has_init | (13 << 5),
        true,
        false,
        &floats,
        &f_init,
    )?;
    assert_eq!(
        fmin_exc,
        Value::Tuple(vec![
            Value::F64(CanonF64::new(2.0)),
            Value::F64(CanonF64::new(2.0)),
            Value::F64(CanonF64::new(1.25)),
        ])
    );
    let fmax = run_direct_summary_scan_zir(par | (14 << 5), false, false, &floats, &f_init)?;
    assert_eq!(
        fmax,
        Value::Tuple(vec![
            Value::F64(CanonF64::new(3.5)),
            Value::F64(CanonF64::new(3.5)),
            Value::F64(CanonF64::new(4.0)),
        ])
    );

    // Direct fast_op fallback on user failure atom AND on mismatched elements across i64/bool/f64.
    let atom_xs = Value::Tuple(vec![
        Value::Int(Int::from(1)),
        Value::atom(zed_intern::SymId(99)),
    ]);
    let atom_res = run_direct_summary_scan_zir(par | (1 << 5), false, false, &atom_xs, &i_init)?;
    assert!(matches!(atom_res, Value::Atom { .. }));

    let mixed_bools = Value::Tuple(vec![Value::Bool(true), Value::Bool(false)]);
    let fb_int = run_direct_summary_scan_zir(
        par | has_init | (1 << 5),
        true,
        false,
        &mixed_bools,
        &i_init,
    )?;
    assert!(matches!(fb_int, Value::Atom { .. }));
    let fb_bool =
        run_direct_summary_scan_zir(par | has_init | (8 << 5), true, false, &ints, &b_init)?;
    assert!(matches!(fb_bool, Value::Atom { .. }));
    let fb_f64 =
        run_direct_summary_scan_zir(par | has_init | (13 << 5), true, false, &ints, &f_init)?;
    assert!(matches!(fb_f64, Value::Atom { .. }));

    // Mismatched init and Inclusive/Exclusive init-combine i64 overflow -> exact BigInt fallback.
    let bad_init =
        run_direct_summary_scan_zir(par | has_init | (1 << 5), true, false, &ints, &b_init)?;
    assert!(matches!(bad_init, Value::Atom { .. }));
    let small_ints = Value::Tuple(vec![Value::Int(Int::from(1)), Value::Int(Int::from(2))]);
    let near_max = Value::Int(Int::from(i64::MAX));
    let max_i128 = i128::from(i64::MAX);
    let ovf_inc = run_direct_summary_scan_zir(
        par | has_init | (1 << 5),
        true,
        false,
        &small_ints,
        &near_max,
    )?;
    assert_eq!(
        ovf_inc,
        Value::Tuple(vec![
            Value::Int(Int::from(max_i128 + 1)),
            Value::Int(Int::from(max_i128 + 3)),
        ])
    );
    let ovf_exc = run_direct_summary_scan_zir(
        par | exc | has_init | (1 << 5),
        true,
        false,
        &small_ints,
        &near_max,
    )?;
    assert_eq!(
        ovf_exc,
        Value::Tuple(vec![
            Value::Int(Int::from(i64::MAX)),
            Value::Int(Int::from(max_i128 + 1)),
        ])
    );
    Ok(())
}
