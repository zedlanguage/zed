//! Zero-frame self-tail-call lowering, `dump_module_clif` IR inspection, and
//! dominator contification wiring tests (`R2-04` `tail-codegen`).

use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, CodegenError, JitConfig,
    JitModule, LinkConfig, OptLevel, analyze_func_tail_calls, analyze_module_opts,
    check_standalone_elf, dump_module_clif, emit_module_object, link_executable,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::{FileId, Span};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder,
    ModuleRcPlan, NodeRcOps, ParamSpec, PrimOp, RcOp, RegionKind, ZirModule, ZirType,
    plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn compile_zed_src(
    src: &str,
) -> Result<(Interner, AtomTable, ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (p, r, t) = zed_check::check_module_source(FileId(0), src, &mut interner);
    assert!(p.errors.is_empty(), "parse errors: {:?}", p.errors);
    assert!(!r.has_errors(), "resolve errors: {:?}", r.errors);
    assert!(!t.has_errors(), "type errors: {:?}", t.diags);
    let elab = zed_check::elaborate_unit_checked(&p.arena, &p.top_decls, &r, &t, &interner)?;
    Ok((interner, atoms, elab.module, elab.rc_plan))
}

fn run_aot_under_limit(
    tag: &str,
    module: &ZirModule,
    rc: &ModuleRcPlan,
    atoms: AtomTable,
    stack_limit: u32,
) -> Result<(String, u64, zed_codegen::OptStats), Box<dyn Error>> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed-tail-{tag}-{}-{seq}", std::process::id()));
    fs::create_dir_all(&dir)?;
    let exe = dir.join(tag);
    let obj = emit_module_object(
        module,
        rc,
        None,
        None,
        &AotConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
            emit_dwarf: true,
            emit_main: true,
            stack_limit,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe))?;
    let bytes = fs::read(&linked.path)?;
    check_standalone_elf(&bytes, COMPILER_SYMBOL_DENYLIST, Some(1_000_000))?;
    let out = Command::new(&linked.path).output()?;
    let _ = fs::remove_dir_all(&dir);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout)?
        .trim_end_matches('\n')
        .to_owned();
    Ok((stdout, linked.size_bytes, obj.opt_stats))
}

fn assert_no_self_clif_call(clif: &str, func_idx: u32, want_tail_calls: usize) {
    let prefix = format!("; zed_fn_{func_idx} ");
    let found = clif.find(&prefix);
    assert!(
        found.is_some(),
        "missing CLIF header `{prefix}` in:\n{clif}"
    );
    let start = found.unwrap_or(0);
    let rest = &clif[start..];
    let body = rest[prefix.len()..]
        .find("; zed_fn_")
        .map_or(rest, |end| &rest[..prefix.len() + end]);
    let hdr = body.lines().next().unwrap_or("");
    let want_tc = format!("tail_calls={want_tail_calls}");
    assert!(hdr.contains(&want_tc), "expected `{want_tc}` in `{hdr}`");
    let clif_tok = hdr
        .split_whitespace()
        .find_map(|tok| tok.strip_prefix("clif="))
        .unwrap_or("");
    assert!(!clif_tok.is_empty(), "missing clif token in `{hdr}`");
    let self_decl = format!("= colocated {clif_tok}(");
    let self_ext = format!("= {clif_tok}(");
    assert!(
        !body.contains(&self_decl) && !body.contains(&self_ext),
        "found recursive self-call `{clif_tok}` in:\n{body}"
    );
    assert!(
        body.contains("jump block"),
        "expected loop back-edge jump in:\n{body}"
    );
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn self_tail_call_clif_zero_recursive_calls_and_100k_jit_aot_under_limit_32() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let src = r#"
sum_tail(n: int, acc: int) -> int = if n <= 0 { acc } else { sum_tail(n - 1, acc + n) };
sum_nontail(n: int) -> int = if n <= 0 { 0 } else { n + sum_nontail(n - 1) };
main() -> int = sum_tail(100000, 0);
"#;
        let (mut interner, atoms, module, rc) = compile_zed_src(src)?;
        let clif = dump_module_clif(&module, &rc, atoms, OptLevel::Speed, true)?;
        assert_no_self_clif_call(&clif, 0, 1);

        for (opt_level, enable_proof_opts) in [(OptLevel::Fast, false), (OptLevel::Speed, true)] {
            let jit = JitModule::compile(
                &module,
                &rc,
                JitConfig {
                    opt_level,
                    enable_proof_opts,
                    atoms,
                },
            )?;
            assert_eq!(jit.opt_stats().tail_calls_lowered, 1);
            let mut rt = RtContext::new(32);
            let res = jit.call_entry(&mut rt)?;
            assert_eq!(res, Word::int(5_000_050_000));
            rt.heap.dec_rc(res)?;

            let nt_sym = interner.intern("sum_nontail");
            let ovf = jit.call_by_name(nt_sym, &mut rt, &[Word::int(200)])?;
            assert_eq!(ovf, Word::atom(atoms.stack_overflow));
            rt.heap.dec_rc(ovf)?;
            assert_eq!(rt.heap.live_objects(), 0);
        }

        let (aot_out, size, aot_stats) = run_aot_under_limit("sum_100k", &module, &rc, atoms, 32)?;
        assert_eq!(aot_out, "int:5000050000");
        assert!(size < 1_000_000);
        assert_eq!(aot_stats.tail_calls_lowered, 1);
        Ok(())
    }
}

#[test]
fn tail_calls_in_br_table_match_and_else_arms_and_non_tail_else_body() -> TestRes {
    let src = r#"
step_match(n: int, state: int, acc: int, tag: Utf8String) -> (int, Utf8String) {
    if n <= 0 {
        (acc, tag)
    } else {
        match state {
            0 -> step_match(n - 1, 1, acc + 1, tag),
            1 -> step_match(n - 1, 2, acc + 2, tag),
            2 -> step_match(n - 1, 3, acc + 3, tag),
            3 -> step_match(n - 1, 0, acc + 4, tag),
            _ -> step_match(n - 1, 0, acc + 5, tag),
        }
    }
}

maybe_fail(n: int, acc: int) -> int | #r0(Utf8String) | #r1 | #r2 | #r3 | #stop {
    if n <= 0 {
        acc
    } else if n == 1 && acc == -1 {
        #stop
    } else {
        match n mod 4 {
            0 -> #r0("ab"),
            1 -> #r1,
            2 -> #r2,
            _ -> #r3,
        }
    }
}

retry_loop(n: int, acc: int) -> int {
    maybe_fail(n, acc)
        else #r0(msg) -> retry_loop(n - 1, acc + len(msg))
        else #r1 -> retry_loop(n - 1, acc + 1)
        else #r2 -> retry_loop(n - 1, acc + 3)
        else #stop -> 42
        else _ -> retry_loop(n - 1, acc + 5)
}

else_body_rec(n: int) -> int | #boom {
    if n <= 0 { #boom } else { (else_body_rec(n - 1) else #boom -> n) }
}

main() -> (int, int, int, int) = {
    local m_acc, m_tag = step_match(100000, 0, 0, "ok");
    local r_acc = retry_loop(100000, 0);
    local r_stop = retry_loop(1, -1);
    local e_val = else_body_rec(4) else #boom -> -1;
    (m_acc + len(m_tag), r_acc, r_stop, e_val)
};
"#;
    let (mut interner, atoms, module, rc) = compile_zed_src(src)?;
    let clif = dump_module_clif(&module, &rc, atoms, OptLevel::Speed, true)?;
    assert!(clif.contains("br_table"), "expected br_table in:\n{clif}");
    assert_no_self_clif_call(&clif, 0, 5);
    assert_no_self_clif_call(&clif, 2, 4);

    // `else_body_rec` (func 3) calls itself inside ElseHandle.body -> MUST NOT tail-lower!
    let opt = analyze_module_opts(&module, &rc, true);
    let body3 = module
        .funcs
        .get(FuncId(3))
        .map(|f| f.body)
        .ok_or("missing f3")?;
    assert_eq!(
        analyze_func_tail_calls(&module, &rc, &opt, FuncId(3), body3).tail_call_count(),
        0
    );

    let jit = JitModule::compile(
        &module,
        &rc,
        JitConfig {
            atoms,
            ..JitConfig::default()
        },
    )?;
    assert_eq!(jit.opt_stats().tail_calls_lowered, 9);
    let mut rt = RtContext::new(32);
    let res = jit.call_entry(&mut rt)?;
    #[expect(
        unsafe_code,
        reason = "test inspects raw Words returned by JIT on live heap"
    )]
    // SAFETY: `res` and `ovf` belong to `rt.heap` and are released once.
    unsafe {
        assert_eq!(rt.heap.tuple_get(res, 0)?, Word::int(250_002));
        assert_eq!(rt.heap.tuple_get(res, 1)?, Word::int(275_000));
        assert_eq!(rt.heap.tuple_get(res, 2)?, Word::int(42));
        assert_eq!(rt.heap.tuple_get(res, 3)?, Word::int(1));
        rt.heap.dec_rc(res)?;

        let eb_sym = interner.intern("else_body_rec");
        let ovf = jit.call_by_name(eb_sym, &mut rt, &[Word::int(80)])?;
        assert_eq!(ovf, Word::atom(atoms.stack_overflow));
        rt.heap.dec_rc(ovf)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);

    let (aot_out, size, _) = run_aot_under_limit("match_else_100k", &module, &rc, atoms, 32)?;
    assert_eq!(aot_out, "tuple:(int:250002,int:275000,int:42,int:1)");
    assert!(size < 1_000_000);
    Ok(())
}

#[test]
fn contified_local_tail_lambdas_emit_zero_closures_and_run_100k_in_o1_stack() -> TestRes {
    let zed_src = r#"
dispatch_local(x: int, msg: Utf8String) -> (int, Utf8String) = {
    local join = (v: int) -> (v * 3 + 1, msg);
    if x < 0 { join(-x) } else { join(x + 2) }
};

main() -> ((int, Utf8String), (int, Utf8String)) =
    (dispatch_local(-5, "neg"), dispatch_local(4, "pos"));
"#;
    let (_, atoms_z, mod_z, rc_z) = compile_zed_src(zed_src)?;
    let clif_z = dump_module_clif(&mod_z, &rc_z, atoms_z, OptLevel::Speed, true)?;
    assert!(
        clif_z.contains("lambdas=0"),
        "expected contified lambdas=0:\n{clif_z}"
    );
    assert!(
        !clif_z.contains("call_indirect"),
        "unexpected indirect call:\n{clif_z}"
    );
    let jit_z = JitModule::compile(
        &mod_z,
        &rc_z,
        JitConfig {
            atoms: atoms_z,
            ..JitConfig::default()
        },
    )?;
    assert!(jit_z.opt_stats().contified_lambdas >= 1);
    let mut rt_z = RtContext::new(32);
    let out_z = jit_z.call_entry(&mut rt_z)?;
    #[expect(unsafe_code, reason = "test releases raw Word returned by call_entry")]
    // SAFETY: `out_z` was returned owned in `rt_z.heap`.
    unsafe {
        rt_z.heap.dec_rc(out_z)?;
    }
    assert_eq!(rt_z.heap.live_objects(), 0);
    let (aot_z, size_z, aot_z_stats) =
        run_aot_under_limit("contify_join", &mod_z, &rc_z, atoms_z, 32)?;
    assert_eq!(
        aot_z,
        "tuple:(tuple:(int:16,str:\"neg\"),tuple:(int:19,str:\"pos\"))"
    );
    assert!(size_z < 1_000_000);
    assert!(aot_z_stats.contified_lambdas >= 1);

    // Self-recursive local tail-lambda contified into Theta loop (100k steps, stack_limit=32).
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = bounded(0, 200_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);

    let (fid, root, params) = b.begin_function(
        interner.intern("loop_local"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    // Also add scalar_to_borrowed(n, x: Unknown) passing bounded scalar 7 to Borrowed RC param.
    let (f_sb, r_sb, p_sb) = b.begin_function(
        interner.intern("scalar_to_borrowed"),
        &[
            ParamSpec::new(bounded(0, 100)),
            ParamSpec::new(EdgeFact::unknown()),
        ],
        true,
        sp,
    )?;
    let (_, z_sb) = b.emit_const(r_sb, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, o_sb) = b.emit_const(r_sb, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, done_sb) = b.emit_prim(r_sb, PrimOp::Le, &[p_sb[0], z_sb], bool_f.clone(), sp)?;
    let (sb_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, sb_dec) = b.emit_prim(sb_rec, PrimOp::Sub, &[p_sb[0], o_sb], bounded(-1, 100), sp)?;
    let (_, sb_k) = b.emit_const(sb_rec, ConstVal::Int(Int::from(7)), bounded(7, 7), sp)?;
    let (_, sb_call) = b.emit_apply(
        sb_rec,
        ApplyTarget::Direct(f_sb),
        &[sb_dec, sb_k],
        &[EdgeFact::unknown()],
        sp,
    )?;
    b.set_region_results(sb_rec, &[sb_call[0]])?;
    let (sb_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, sb_add) = b.emit_prim(
        sb_base,
        PrimOp::Add,
        &[p_sb[1], z_sb],
        EdgeFact::unknown(),
        sp,
    )?;
    b.set_region_results(sb_base, &[sb_add])?;
    let (_, g_sb) = b.emit_gamma(
        r_sb,
        done_sb,
        &[],
        &[sb_rec, sb_base],
        &[EdgeFact::unknown()],
        sp,
    )?;
    b.set_region_results(r_sb, &[g_sb[0]])?;
    let (lam_r, lp) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(EdgeFact::unknown()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(str_f),
        ],
    )?;
    let (_, lz) = b.emit_const(lam_r, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, l1) = b.emit_const(lam_r, ConstVal::Int(Int::from(1)), bounded(1, 1), sp)?;
    let (_, ldone) = b.emit_prim(lam_r, PrimOp::Le, &[lp[1], lz], bool_f, sp)?;
    let (l_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, n_dec) = b.emit_prim(l_rec, PrimOp::Sub, &[lp[1], l1], int_f, sp)?;
    let (_, acc_next) = b.emit_prim(
        l_rec,
        PrimOp::Add,
        &[lp[2], lp[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, l_call) = b.emit_apply(
        l_rec,
        ApplyTarget::Indirect,
        &[lp[0], lp[0], n_dec, acc_next, lp[3]],
        &[EdgeFact::unknown()],
        sp,
    )?;
    b.set_region_results(l_rec, &[l_call[0]])?;
    let (l_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, sl) = b.emit_prim(l_base, PrimOp::ArrayLen, &[lp[3]], EdgeFact::unknown(), sp)?;
    let (_, tot) = b.emit_prim(l_base, PrimOp::Add, &[lp[2], sl], EdgeFact::unknown(), sp)?;
    b.set_region_results(l_base, &[tot])?;
    let (_, lg) = b.emit_gamma(
        lam_r,
        ldone,
        &[],
        &[l_rec, l_base],
        &[EdgeFact::unknown()],
        sp,
    )?;
    b.set_region_results(lam_r, &[lg[0]])?;

    let (_, clo) = b.emit_lambda(root, lam_r, 4, 1, &[], EdgeFact::unknown(), sp)?;
    let (_, z0) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded(0, 0), sp)?;
    let (_, out) = b.emit_apply(
        root,
        ApplyTarget::Indirect,
        &[clo, clo, params[0], z0, params[1]],
        &[EdgeFact::unknown()],
        sp,
    )?;
    b.set_region_results(root, &[out[0]])?;

    let mod_rec = b.finish();
    let rc_rec = plan_module_rc(&mod_rec)?;
    let clif_rec = dump_module_clif(&mod_rec, &rc_rec, atoms, OptLevel::Speed, true)?;
    assert!(
        clif_rec.contains("lambdas=0"),
        "expected recursive lambda contified:\n{clif_rec}"
    );
    assert!(
        !clif_rec.contains("call_indirect"),
        "unexpected indirect call:\n{clif_rec}"
    );

    let jit_rec = JitModule::compile(
        &mod_rec,
        &rc_rec,
        JitConfig {
            atoms,
            ..JitConfig::default()
        },
    )?;
    assert_eq!(jit_rec.opt_stats().contified_lambdas, 1);
    let mut rt = RtContext::new(32);
    let s = rt.heap.alloc_rope_str("zed!")?;
    #[expect(unsafe_code, reason = "test calls unsafe raw-Word JIT and dec_rc APIs")]
    // SAFETY: `s` and `res` are live words owned by `rt.heap`.
    unsafe {
        let res = jit_rec.call_func(fid, &mut rt, &[Word::int(100_000), s])?;
        assert_eq!(res, Word::int(5_000_050_004));
        assert_eq!(
            jit_rec.call_func(f_sb, &mut rt, &[Word::int(10), Word::int(3)])?,
            Word::int(7)
        );
        rt.heap.dec_rc(res)?;
        rt.heap.dec_rc(s)?;
    }
    assert_eq!(rt.heap.live_objects(), 0);

    // Invalid RC plan on a contifiable module MUST still fail with InvalidRcPlan.
    let mut bad_rc = rc_rec;
    if let Some((_, first_node)) = bad_rc.node_ops.iter_mut().next() {
        *first_node = NodeRcOps {
            pre: vec![RcOp::Drop(params[1])],
            post: Vec::new(),
            input_modes: Vec::new(),
        };
    }
    assert!(matches!(
        JitModule::compile(
            &mod_rec,
            &bad_rc,
            JitConfig {
                atoms,
                ..JitConfig::default()
            }
        ),
        Err(CodegenError::InvalidRcPlan(_))
    ));
    Ok(())
}
