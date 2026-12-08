//! Conformance and adversarial tests for `R6-00b/callsite-spec`:
//! `O(V + E)` backward `SpecMask` relevance projection, call-site
//! `PeSpecialize` nodes in `CompileDag`, transitive live-call propagation,
//! `@cryptosafe` preservation, recursive knot-tying & loop-invariant-preserving
//! parameter widening, `K_spec` & `StageLimits(W, M)` sound base fallbacks,
//! Wait-SCC cycle refusal on self-referential fact guards, and the
//! zero-overhead dynamic-call invariant (`design/05-02 §2.6, §2.10`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::effects::{DeadBranchReason, ExternalEffects};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_stage::dag::{CompileDag, CompileNodeId, CompileNodeKind, EdgeKind, NodeClass};
use zed_stage::pe_barrier::{CheckOutcome, DagExecutor, PeBarrierScheduler, PeOutcome};
use zed_stage::{
    SpecArg, SpecConfig, SpecFallbackReason, SpecId, SpecMask, StageLimits,
    compile_unit_interleaved, compute_spec_key, compute_spec_masks, specialize_unit,
    specialize_unit_with_config,
};
use zed_syntax::ast::{Decl, DeclId, ExprId};
use zed_zir::ConstVal;

type TestRes = Result<(), Box<dyn Error>>;
type CheckedSpecTuple = (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    zed_stage::SpecializedUnit,
    Interner,
);

fn check_and_specialize_opt(
    src: &str,
    require_ok: bool,
) -> Result<CheckedSpecTuple, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = zed_check::check_module_source(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    if require_ok {
        assert!(!typed.has_errors(), "diags: {:?}", typed.diags);
    }
    let mut pure_fns = zed_stage::PureFnTable::default();
    for &did in &parsed.top_decls {
        pure_fns.register_decl(&parsed.arena, &resolved, did);
    }
    pure_fns.finalize_transitive_purity(&parsed.arena, &resolved, &interner);
    let mut dag = CompileDag::new();
    let spec = specialize_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &zed_hash::FastHashMap::default(),
        &pure_fns,
        &interner,
        &mut dag,
    );
    Ok((parsed, resolved, typed, spec, interner))
}

fn check_and_specialize(src: &str) -> Result<CheckedSpecTuple, Box<dyn Error>> {
    check_and_specialize_opt(src, true)
}

fn stage_src(src: &str) -> Result<(zed_stage::StagedUnit, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    Ok((staged, interner))
}

fn assert_eff_groups(
    parsed: &zed_syntax::ParseOutput,
    resolved: &zed_resolve::ResolvedUnit,
    spec: &zed_stage::SpecializedUnit,
    interner: &Interner,
    groups: &[(ExternalEffects, &str)],
) -> TestRes {
    for &(eff, names) in groups {
        for name in names.split_whitespace() {
            let d = def_by_name(parsed, resolved, interner, name)?;
            assert_eq!(spec.fn_effects(d), eff, "effect mismatch for `{name}`");
        }
    }
    Ok(())
}

fn run_spec_cfg(
    parsed: &zed_syntax::ParseOutput,
    resolved: &zed_resolve::ResolvedUnit,
    typed: &zed_check::TypedUnit,
    const_defs: &zed_hash::FastHashMap<DefId, ConstVal>,
    interner: &Interner,
    cfg: SpecConfig,
) -> zed_stage::SpecializedUnit {
    let mut dag = CompileDag::new();
    specialize_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        resolved,
        typed,
        const_defs,
        &zed_stage::PureFnTable::default(),
        interner,
        &mut dag,
        None,
        cfg,
    )
}

fn def_by_name(
    parsed: &zed_syntax::ParseOutput,
    resolved: &zed_resolve::ResolvedUnit,
    interner: &Interner,
    target: &str,
) -> Result<DefId, Box<dyn Error>> {
    for &raw_id in &parsed.top_decls {
        let mut did = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(did) {
            did = *decl;
        }
        let name = match parsed.arena.decl(did) {
            Some(
                Decl::Function { name, .. }
                | Decl::Method { name, .. }
                | Decl::Signature { name, .. },
            ) => Some(*name),
            _ => None,
        };
        if name.and_then(|s| interner.resolve(s)) == Some(target) {
            return resolved
                .decl_def(did)
                .ok_or_else(|| format!("missing DefId for `{target}`").into());
        }
    }
    Err(format!("definition `{target}` not found").into())
}

fn fn_body(
    parsed: &zed_syntax::ParseOutput,
    interner: &Interner,
    target: &str,
) -> Result<ExprId, Box<dyn Error>> {
    for &raw_id in &parsed.top_decls {
        let mut did = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(did) {
            did = *decl;
        }
        if let Some(Decl::Function { name, body, .. } | Decl::Method { name, body, .. }) =
            parsed.arena.decl(did)
            && interner.resolve(*name) == Some(target)
        {
            return Ok(*body);
        }
    }
    Err(format!("body for `{target}` not found").into())
}

#[test]
fn spec_mask_relevance_projection_ignores_irrelevant_and_propagates_transitively() -> TestRes {
    let src = r#"
struct Boxed { val: int }
add(a: int, b: int) -> int = a + b;
pick(flag: bool, x: int) -> int = if flag { stderr <- Utf8String(x); x } else { x + 1 };
alias_pick(flag: bool, unused: int) -> int { local _, b = (unused, flag); local g = !b; if g { unused + 1 } else { stderr <- Utf8String(unused); unused } }
match_pick(mode: int, x: int) -> int = match mode { m where m > 10 -> { stderr <- Utf8String(x); x }, _ -> x };
short_pick(flag: bool, x: int) -> bool = flag && { stderr <- Utf8String(x); true };
is_pick(v: int | #ok, x: int) -> int = if v is #ok { x } else { stderr <- Utf8String(x); x };
hof_pick(cb: int -> int, x: int) -> int = cb(x);
infix_pick(flag: bool, x: int) -> int = if flag { stderr <- Utf8String(x); x } else { x };
Boxed.meth_pick(flag: bool, x: int) -> int = if flag { stderr <- Utf8String(x); this.val } else { x };
hop3(k: bool, x: int) -> int = pick(k, x); hop2(flag: bool, x: int) -> int = hop3(flag, x + 1);
hop1(flag: bool, x: int) -> int = hop2(flag:, x: x * 2);
use_infix(f: bool, x: int) -> int = f ~infix_pick~ x; use_meth(b: Boxed, f: bool, x: int) -> int = b.meth_pick(f, x);
for_pick(limit: int, x: int) -> int { local _xs = for i in 0..<2 where i < limit { x }; x }
loop_pick(stop: bool, x: int) -> int { local _r = loop t { initial s = stop; s' = s; while t < 1 && !s; }; x }
else_pick(v: int | #err, x: int) -> int = v else #err -> { stderr <- Utf8String(x); x };
call_irrelevant_1() -> int = add(1, 2); call_irrelevant_2() -> int = add(3, 4);
call_pick_a(x: int) -> int = pick(false, 10) + x; call_pick_b(x: int) -> int = pick(false, 20) + x;
"#;
    let (staged, interner) = stage_src(src)?;
    assert!(
        !staged.typed.has_errors(),
        "diags: {:?}",
        staged.typed.diags
    );

    let masks = compute_spec_masks(
        &staged.parsed.arena,
        &staged.parsed.top_decls,
        &staged.resolved,
        &interner,
    );
    let d_add = def_by_name(&staged.parsed, &staged.resolved, &interner, "add")?;
    assert!(masks.get(&d_add).is_some_and(SpecMask::is_empty));

    for (names, expected) in [
        (
            "pick alias_pick match_pick short_pick is_pick hof_pick hop3 hop2 hop1 use_infix for_pick loop_pick else_pick",
            vec![0usize],
        ),
        ("use_meth", vec![1]),
    ] {
        for name in names.split_whitespace() {
            let d = def_by_name(&staged.parsed, &staged.resolved, &interner, name)?;
            let m = staged
                .spec
                .spec_mask(d)
                .ok_or_else(|| format!("missing mask for `{name}`"))?;
            assert_eq!(m.params, expected, "SpecMask mismatch for `{name}`");
        }
    }

    let d_pick = def_by_name(&staged.parsed, &staged.resolved, &interner, "pick")?;
    assert_eq!(
        staged.spec.specs.iter().filter(|s| s.def == d_pick).count(),
        1
    );
    assert!(staged.spec.specs.iter().all(|s| s.def != d_add));
    let big_mask = SpecMask::from_indices(70, vec![66, 2, 66, 99]);
    assert!(big_mask.is_relevant(2) && big_mask.is_relevant(66) && !big_mask.is_relevant(65));
    let mk_key = |v: u64| {
        compute_spec_key(
            DefId(1),
            &[
                SpecArg::Const(ConstVal::Int(Int::from(v))),
                SpecArg::Refined(Digest::from_bytes([1u8; 32])),
                SpecArg::Closure(DefId(9)),
                SpecArg::Dynamic,
            ],
            &interner,
        )
    };
    assert_ne!(mk_key(7), mk_key(8));
    Ok(())
}

#[test]
fn opposite_static_callsites_produce_distinct_pure_and_impure_outcomes_and_facts() -> TestRes {
    let src = r#"
@foreign foreign_io(x: int) -> int = x;
@grants(#net) @taint(#ext) tagged_io(x: int) -> int { print(x); x }
@sanitizer clean_helper(flag: bool, x: int) -> int {
    local _t = x with taint(#dirty);
    if flag { print(x); x } else { x + 1 }
}
is_debug_mode(m: int) -> bool = m == 1;
maybe_log(debug: bool, x: int) -> int {
    if debug { local _t = x with taint(#leak) with capability(#hw) with store("kv"); print(x); x }
    else { x + 1 }
}
helper_via_pure_fn(mode: int, x: int) -> int = if is_debug_mode(mode) { print(x); x } else { x + 2 };
match_guard_helper(mode: int, x: int) -> int = match mode {
    -1 -> { print(x); x }, m where m > 10 -> { print(x); x }, 0 -> x + 1, _ -> { print(x); x },
};
else_helper(v: int | #fail, x: int) -> int = v else #fail -> { print(x); x };
sc_helper(flag: bool, x: int) -> bool = flag && { print(x); true };
apply_cb(cb: int -> int, x: int) -> int = cb(x);
pure_cb(x: int) -> int = x + 1; io_cb(x: int) -> int { print(x); x }
pure_entry(x: int) -> int = maybe_log(false, x); outer_pure(x: int) -> int = pure_entry(x);
io_entry(x: int) -> int = maybe_log(true, x); dyn_entry(b: bool, x: int) -> int = maybe_log(b, x);
pure_via_fn(x: int) -> int = helper_via_pure_fn(0, x); io_via_fn(x: int) -> int = helper_via_pure_fn(1, x);
match_pure(x: int) -> int = match_guard_helper(0, x); match_io(x: int) -> int = match_guard_helper(20, x);
else_pure(x: int) -> int = else_helper(42, x); else_io(x: int) -> int = else_helper(#fail, x);
sc_pure(x: int) -> bool = sc_helper(false, x); sc_io(x: int) -> bool = sc_helper(true, x);
hof_pure(x: int) -> int = apply_cb(pure_cb, x); hof_io(x: int) -> int = apply_cb(io_cb, x);
san_pure(x: int) -> int = clean_helper(false, x); ext_call(x: int) -> int = foreign_io(x) + tagged_io(x);
"#;
    let (parsed, resolved, typed, spec, mut interner) = check_and_specialize(src)?;
    assert!(!typed.has_errors(), "diags: {:?}", typed.diags);

    let sym_leak = interner.intern("leak");
    let sym_hw = interner.intern("hw");
    let sym_print = interner.intern("print");
    let sym_dirty = interner.intern("dirty");

    assert_eff_groups(
        &parsed,
        &resolved,
        &spec,
        &interner,
        &[
            (
                ExternalEffects::PURE,
                "pure_entry outer_pure pure_via_fn match_pure else_pure sc_pure hof_pure san_pure",
            ),
            (
                ExternalEffects::WRITES,
                "io_entry dyn_entry io_via_fn match_io else_io sc_io hof_io",
            ),
            (ExternalEffects::READ_WRITE, "ext_call"),
        ],
    )?;

    let call_of = |name: &str| -> Result<SpecId, Box<dyn Error>> {
        let c = fn_body(&parsed, &interner, name)?;
        spec.callsite_target(None, c)
            .ok_or_else(|| "missing target".into())
    };
    let (pure_sid, io_sid, dyn_sid) = (
        call_of("pure_entry")?,
        call_of("io_entry")?,
        call_of("dyn_entry")?,
    );
    assert!(
        pure_sid != io_sid
            && matches!(pure_sid, SpecId::Clone(_))
            && matches!(io_sid, SpecId::Clone(_))
            && matches!(dyn_sid, SpecId::Base(_))
    );
    let pure_out = spec.spec_outcome(pure_sid).ok_or("missing pure outcome")?;
    let io_out = spec.spec_outcome(io_sid).ok_or("missing io outcome")?;
    assert!(!pure_out.dead_branches.is_empty());
    assert_ne!(pure_out.dead_branches.len(), 0);
    assert!(
        pure_out
            .dead_branches
            .entries()
            .values()
            .any(|e| e.reason == DeadBranchReason::IfConditionPruned)
    );
    assert!(
        !pure_out.facts.has_taint(sym_leak)
            && !pure_out.facts.has_capability_grant(sym_hw)
            && !pure_out.facts.has_capability_grant(sym_print)
            && io_out.facts.has_taint(sym_leak)
            && io_out.facts.has_capability_grant(sym_hw)
            && io_out.facts.has_capability_grant(sym_print)
    );
    assert_eq!(spec.lookup_spec(pure_out.key), Some(pure_sid));
    assert_eq!(spec.spec_effects(pure_sid), ExternalEffects::PURE);
    assert_eq!(spec.spec_effects(io_sid), ExternalEffects::WRITES);
    assert_eq!(spec.spec_effects(dyn_sid), ExternalEffects::WRITES);
    assert!(spec.spec_outcome(dyn_sid).is_none() && spec.spec_facts(dyn_sid).is_some());
    let d_san = def_by_name(&parsed, &resolved, &interner, "san_pure")?;
    assert!(
        spec.fn_facts(d_san)
            .is_some_and(|f| !f.has_taint(sym_dirty))
    );
    Ok(())
}

#[test]
fn transitive_three_hop_specialization_skips_pruned_arms_and_stops_at_dynamic_frontier() -> TestRes
{
    let src = r#"
dead_deep(flag: bool, x: int) -> int = if flag { stderr <- Utf8String(x); x } else { x };
dyn_leaf(n: int) -> int = if n > 0 { n + 1 } else { 0 };
hop3(k: bool, z: int) -> int = if k { dead_deep(true, z) } else { dyn_leaf(z) };
hop2(g: bool, y: int) -> int = hop3(g, y * 2);
hop1(f: bool, x: int) -> int = hop2(f, x + 1);
top_entry(x: int) -> int = hop1(false, x);
"#;
    let (staged, interner) = stage_src(src)?;
    assert!(
        !staged.typed.has_errors(),
        "diags: {:?}",
        staged.typed.diags
    );

    let d_top = def_by_name(&staged.parsed, &staged.resolved, &interner, "top_entry")?;
    let d_h1 = def_by_name(&staged.parsed, &staged.resolved, &interner, "hop1")?;
    let d_h2 = def_by_name(&staged.parsed, &staged.resolved, &interner, "hop2")?;
    let d_h3 = def_by_name(&staged.parsed, &staged.resolved, &interner, "hop3")?;
    let d_dead = def_by_name(&staged.parsed, &staged.resolved, &interner, "dead_deep")?;
    let d_leaf = def_by_name(&staged.parsed, &staged.resolved, &interner, "dyn_leaf")?;

    assert_eq!(staged.spec.fn_effects(d_top), ExternalEffects::PURE);
    assert_eq!(staged.spec.spec_nodes_spawned, 3);
    assert!(staged.spec.specs.iter().any(|s| s.def == d_h1));
    assert!(staged.spec.specs.iter().any(|s| s.def == d_h2));
    assert!(staged.spec.specs.iter().any(|s| s.def == d_h3));
    assert!(
        staged.spec.specs.iter().all(|s| s.def != d_dead),
        "call inside pruned arm must NEVER be specialized"
    );
    assert!(
        staged.spec.specs.iter().all(|s| s.def != d_leaf),
        "dynamic frontier callee must target Base with zero clones"
    );
    let h3_clone = staged
        .spec
        .specs
        .iter()
        .find(|s| s.def == d_h3)
        .ok_or("missing hop3 clone")?;
    assert_eq!(h3_clone.live_callees.len(), 1);
    assert_eq!(h3_clone.live_callees[0].1, SpecId::Base(d_leaf));
    Ok(())
}

#[test]
fn cryptosafe_preserves_secret_conditioned_branches_while_pruning_public_constants() -> TestRes {
    let src = r#"
@secret
top_sec = true;
sig_sec: () -> bool with taint(#secret);
struct Wrap { flag: bool }
secret_sink(x: int) -> int { local _t = x with taint(#leak); print(x); x }
debug_sink(x: int) -> int { local _t = x with taint(#debug); print(x); x }
get_sec() -> bool with taint(#secret) = true;

@cryptosafe
cs_mixed(s: bool with taint(#secret), pub_flag: bool, x: int) -> int {
    local _d = if pub_flag { debug_sink(x) } else { x };
    local _g = get_sec();
    local _ts = top_sec;
    local _m = match (s, Wrap(flag: s)) {
        (t, Wrap(flag:)) -> if t { if flag { 1 } else { 2 } } else { 0 },
    };
    if s { secret_sink(x) } else { x }
}

cs_with_expr(s: bool with taint(#secret), x: int) {
    (if s { secret_sink(x) } else { x }) with cryptosafe()
}

call_cs(x: int) -> int = cs_mixed(false, false, x);
call_cs_expr(x: int) { cs_with_expr(false, x); }
"#;
    let (parsed, resolved, typed, spec, mut interner) = check_and_specialize(src)?;
    assert!(!typed.has_errors(), "diags: {:?}", typed.diags);
    let sym_leak = interner.intern("leak");
    let sym_debug = interner.intern("debug");

    let d_cs = def_by_name(&parsed, &resolved, &interner, "call_cs")?;
    let d_cs_expr = def_by_name(&parsed, &resolved, &interner, "call_cs_expr")?;
    assert_eq!(
        spec.fn_effects(d_cs),
        ExternalEffects::WRITES,
        "secret-conditioned branch inside @cryptosafe must NOT be pruned"
    );
    let facts = spec.fn_facts(d_cs).ok_or("missing cs facts")?;
    assert!(facts.has_taint(sym_leak), "secret branch #leak must stay");
    assert!(
        !facts.has_taint(sym_debug),
        "public constant `pub_flag = false` branch MUST still prune inside @cryptosafe"
    );
    assert_eq!(spec.fn_effects(d_cs_expr), ExternalEffects::WRITES);
    Ok(())
}

#[test]
fn recursive_knot_tying_and_loop_invariant_preserving_parameter_widening() -> TestRes {
    let src = r#"
countdown(flag: bool, n: int) -> int =
    if n <= 0 {
        if flag { stderr <- Utf8String(n); 0 } else { 0 }
    } else {
        countdown(flag, n - 1)
    };

even_rec(flag: bool, n: int) -> int =
    if n <= 0 {
        if flag { stderr <- Utf8String(n); 1 } else { 1 }
    } else {
        odd_rec(flag, n - 1)
    };

odd_rec(flag: bool, n: int) -> int =
    if n <= 0 { 0 } else { even_rec(flag, n - 1) };

vary_all(n: int) -> int =
    if n <= 0 { stderr <- "0"; 0 } else { vary_all(n - 1) };

call_knot(n: int) -> int = countdown(false, n);
call_widen() -> int = countdown(false, 10);
call_widen_io() -> int = countdown(true, 10);
call_mutual() -> int = even_rec(false, 8);
call_vary_all() -> int = vary_all(5);
"#;
    let (staged, interner) = stage_src(src)?;
    assert!(
        !staged.typed.has_errors(),
        "diags: {:?}",
        staged.typed.diags
    );
    let d = |n| def_by_name(&staged.parsed, &staged.resolved, &interner, n);
    let (d_cd, d_vary) = (d("countdown")?, d("vary_all")?);
    assert_eff_groups(
        &staged.parsed,
        &staged.resolved,
        &staged.spec,
        &interner,
        &[
            (ExternalEffects::PURE, "call_knot call_widen call_mutual"),
            (ExternalEffects::WRITES, "call_widen_io call_vary_all"),
        ],
    )?;
    let cd_clones: Vec<_> = staged.spec.specs.iter().filter(|s| s.def == d_cd).collect();
    assert!(cd_clones.iter().any(|s| s.knot_tied));
    assert!(cd_clones.iter().any(|s| s.widened_params == vec![1]));
    assert!(
        staged
            .spec
            .fallbacks
            .contains(&(d_vary, SpecFallbackReason::WidenedToBase))
    );
    let spec_d2 = run_spec_cfg(
        &staged.parsed,
        &staged.resolved,
        &staged.typed,
        &staged.known.const_defs,
        &interner,
        SpecConfig {
            d_spec: 2,
            ..SpecConfig::default()
        },
    );
    assert_eq!(spec_d2.fn_effects(d("call_widen")?), ExternalEffects::PURE);
    Ok(())
}

#[test]
fn k_spec_clone_cap_and_stage_limits_fall_back_soundly_to_base() -> TestRes {
    let src = r#"
dispatch(mode: int, x: int) -> int =
    if mode == 0 { x + 1 }
    else if mode == 1 { x + 2 }
    else if mode == 2 { x + 3 }
    else { stderr <- Utf8String(x); x };

c0(x: int) -> int = dispatch(0, x);
c1(x: int) -> int = dispatch(1, x);
c2(x: int) -> int = dispatch(2, x);
c3(x: int) -> int = dispatch(3, x);
c4(x: int) -> int = dispatch(4, x);
c5(x: int) -> int = dispatch(5, x);
"#;
    let (staged, interner) = stage_src(src)?;
    assert!(
        !staged.typed.has_errors(),
        "diags: {:?}",
        staged.typed.diags
    );
    let d_disp = def_by_name(&staged.parsed, &staged.resolved, &interner, "dispatch")?;
    let d_c0 = def_by_name(&staged.parsed, &staged.resolved, &interner, "c0")?;
    let d_c5 = def_by_name(&staged.parsed, &staged.resolved, &interner, "c5")?;

    let run_cfg = |cfg: SpecConfig| {
        run_spec_cfg(
            &staged.parsed,
            &staged.resolved,
            &staged.typed,
            &staged.known.const_defs,
            &interner,
            cfg,
        )
    };
    let spec_cap = run_cfg(SpecConfig {
        k_spec: 2,
        ..SpecConfig::default()
    });
    assert_eq!(spec_cap.spec_nodes_spawned, 2);
    assert!(
        spec_cap
            .fallbacks
            .iter()
            .filter(|&&(d, r)| d == d_disp && r == SpecFallbackReason::CloneCapReached)
            .count()
            >= 4
    );
    assert_eq!(spec_cap.fn_effects(d_c0), ExternalEffects::PURE);
    assert_eq!(spec_cap.fn_effects(d_c5), ExternalEffects::WRITES);

    for (w, m, reason, expect_zero) in [
        (
            0,
            StageLimits::default().mem_limit_bytes,
            SpecFallbackReason::WorkLimitExceeded,
            true,
        ),
        (
            4,
            StageLimits::default().mem_limit_bytes,
            SpecFallbackReason::WorkLimitExceeded,
            false,
        ),
        (
            StageLimits::default().work_limit,
            16,
            SpecFallbackReason::MemoryLimitExceeded,
            true,
        ),
    ] {
        let s = run_cfg(SpecConfig {
            limits: StageLimits {
                work_limit: w,
                mem_limit_bytes: m,
            },
            ..SpecConfig::default()
        });
        if expect_zero {
            assert_eq!(s.spec_nodes_spawned, 0);
        }
        assert!(s.fallbacks.iter().any(|&(_, r)| r == reason));
        assert_eq!(s.fn_effects(d_c0), ExternalEffects::WRITES);
    }
    Ok(())
}

struct TraceExec {
    log: Vec<(&'static str, CompileNodeId)>,
}

impl DagExecutor for TraceExec {
    fn execute_check(&mut self, _dag: &CompileDag, node: CompileNodeId) -> CheckOutcome {
        self.log.push(("check", node));
        CheckOutcome::SettledDynamic
    }

    fn execute_pe(&mut self, _dag: &CompileDag, node: CompileNodeId) -> PeOutcome {
        self.log.push(("pe", node));
        PeOutcome::Evaluated(ConstVal::Unit)
    }
}

#[test]
fn wait_scc_refuses_self_referential_fact_guards_and_pe_specialize_priority() -> TestRes {
    // 1. Source-level self-referential, mutual, and nested block fact-guard paradoxes.
    for paradox_src in [
        "paradox(x: int) -> int = if paradox::writesExternal { x } else { print(x); x };",
        "fa(x: int) -> int = if fb::writesExternal { x } else { print(x); x };\n\
         fb(x: int) -> int = if fa::writesExternal { print(x); x } else { x };",
        "nested(x: int) -> int { local y = if nested::writesExternal { 0 } else { print(x); 1 }; y }",
    ] {
        let (staged, _) = stage_src(paradox_src)?;
        assert!(
            !staged.metrics.refused_cycles.is_empty(),
            "self-referential fact guard MUST be refused by Wait-SCC: `{paradox_src}`"
        );
        assert_eq!(
            staged.spec.self_ref_cycles, staged.metrics.refused_cycles,
            "StagedUnit::spec must record refused Wait-SCC CycleWitnesses"
        );
    }

    // 2. Direct CompileDag: PeSpecialize & EvalTypeExpr are Once + initial PE and preempt ready_check_q.
    let spec_kind = CompileNodeKind::PeSpecialize {
        def: DefId(1),
        spec_key: Digest::from_bytes([7u8; 32]),
    };
    let ty_kind = CompileNodeKind::EvalTypeExpr {
        decl: DeclId(1),
        def: Some(DefId(2)),
    };
    assert_eq!(spec_kind.class(), NodeClass::Once);
    assert!(
        spec_kind.is_initial_pe() && ty_kind.is_initial_pe() && ty_kind.class() == NodeClass::Once
    );
    let run_dag = |dag: &CompileDag| {
        let mut sched = PeBarrierScheduler::new(dag);
        let mut exec = TraceExec { log: Vec::new() };
        let m = sched.run(dag, &mut exec);
        (m, exec.log)
    };

    let mut dag = CompileDag::new();
    let chk = |i| CompileNodeKind::CheckDecl {
        decl: DeclId(i),
        def: Some(DefId(i)),
    };
    let unrelated_chk = dag.add_node(chk(0), "chk0", Span::synthetic());
    let pe_spec = dag.add_node(spec_kind.clone(), "spec1", Span::synthetic());
    let downstream_chk = dag.add_node(chk(2), "chk2", Span::synthetic());
    dag.add_edge(pe_spec, downstream_chk, EdgeKind::PeOutcome);
    let (metrics, log) = run_dag(&dag);
    assert!(metrics.max_check_executions == 1 && metrics.refused_cycles.is_empty());
    assert_eq!(
        log,
        vec![
            ("pe", pe_spec),
            ("check", unrelated_chk),
            ("check", downstream_chk)
        ]
    );

    // 3. Cycle through PeSpecialize & 4. Purely Iterable vertices with PePrecondition/PeOutcome edges.
    for (n0_kind, label0) in [(spec_kind, "ps"), (CompileNodeKind::Effects(0), "e0")] {
        let mut cd = CompileDag::new();
        let a = cd.add_node(n0_kind, label0, Span::synthetic());
        let b = cd.add_node(CompileNodeKind::Effects(1), "e1", Span::synthetic());
        cd.add_edge(a, b, EdgeKind::PeOutcome);
        cd.add_edge(b, a, EdgeKind::PePrecondition);
        let (cm, _) = run_dag(&cd);
        assert!(cm.refused_cycles.len() == 1 && cm.refused_cycles[0].once_node == a);
    }
    Ok(())
}

#[test]
fn zero_overhead_dynamic_call_invariant_and_direct_api() -> TestRes {
    let src = r#"
add(a: int, b: int) -> int = a + b;
mul(a: int, b: int) -> int = a * b;
maybe_io(flag: bool, x: int) -> int = if flag { stderr <- Utf8String(x); x } else { x + 1 };
caller(b: bool, x: int, y: int) -> int = maybe_io(b, add(x, mul(y, 2)));
top_const = add(10, 20);
"#;
    let (staged, interner) = stage_src(src)?;
    assert!(
        !staged.typed.has_errors(),
        "diags: {:?}",
        staged.typed.diags
    );
    assert!(
        staged.spec.spec_nodes_spawned == 0
            && staged.spec.specs.is_empty()
            && staged.spec.fallbacks.is_empty()
            && staged.metrics.max_check_executions == 1
    );
    let mut dag = CompileDag::new();
    let direct = specialize_unit(
        &staged.parsed.arena,
        &staged.parsed.top_decls,
        &staged.resolved,
        &staged.typed,
        &staged.known.const_defs,
        &zed_stage::PureFnTable::default(),
        &interner,
        &mut dag,
    );
    assert!(
        direct.spec_nodes_spawned == 0
            && dag.is_empty()
            && direct.spec_facts(SpecId::Clone(99)).is_none()
            && direct.spec_effects(SpecId::Clone(99)) == ExternalEffects::PURE
            && direct.spec_effects(SpecId::Base(DefId(9999))) == ExternalEffects::PURE
            && direct.fn_effects(DefId(9999)) == ExternalEffects::PURE
    );
    let empty = zed_stage::SpecDeadBranches::new();
    assert!(
        empty.is_empty()
            && empty.entries().is_empty()
            && !empty.is_branch_dead(ExprId(0))
            && empty.dead_reason(ExprId(0)).is_none()
    );
    assert_eq!(empty.len(), 0);
    Ok(())
}

#[test]
fn comprehensive_patterns_pushes_closures_and_crypto_forms() -> TestRes {
    let src = r#"
struct Box2 { a: int, b: int }
mk_pair(b: bool) -> (bool, int) = (b, 1);
pure_str(flag: bool, s: Utf8String) -> bool = if flag { s == "ok" } else { false };
pure_cb(x: int) -> int = x + 1; io_cb(x: int) -> int = { print(x); x };
inner_cb(cb: int -> int, x: int) -> int = cb(x);
outer_cb(cb: int -> int, x: int) -> int = { local r1 = inner_cb(cb:, x:); local r2 = inner_cb(cb, x); local _ = { local cb = pure_cb; cb(x) }; r1 + r2 };
match_forms(b: bool, tag: #ok | #err, xs: [int], bx: Box2, x: int) -> int = {
    local u, _ = mk_pair(b); local _ = match 1 { k -> k };
    local r1 = match b { true where x > 0 -> 1, true -> 2, false where x < 0 -> { print(x); 3 }, false -> 4 };
    local r2 = match tag { #ok -> 10, #err -> { print(x); 20 } };
    local r3 = match xs { [h, ..rest] -> h + rest.len(), [..all] -> all.len(), _ -> 0 };
    local r4 = match bx { { a: av, b: _ } -> av };
    local r5 = { local b = false; if b { print(x); 0 } else { 1 } };
    local r6 = if u { 1 } else { 2 };
    if b && pure_str(true, "ok") { r1 + r2 + r3 + r4 + r5 + r6 } else { print(x); 0 }
};
push_and_init(flag: bool, x: int) -> int = {
    local sim = loop t { while t < 1; initial k: int = if flag { 0 } else { 1 }; initial sim::frames[-2].k = 0; initial m = Map(); m'[0] <- x; k' = k + 1; };
    local _ = sim; if flag { x } else { out::log <- x; x }
};
@cryptosafe cs_extra(k: int[0..=65535] with taint("secret"), xs: [int], bx: Box2, x: int[0..=65535]) -> int = {
    local s1: int[0..=65535] with secret() = x; local s2 = s1; local s3 = s2;
    local _ = match xs { [h, ..t] -> h + t.len(), [..a] -> a.len(), _ -> 0 };
    local _ = match bx { { a: av, b: _ } -> av };
    local _ = if (x with secret()) is int { 1 } else { 2 }; local _ = if s3 == 0 { 1 } else { 2 };
    local _ = loop t { initial si: int[0..=65536] with secret() = k; while t < 1; si' = k + 1; };
    if k == 0 { 1 } else { 2 }
};
dup_facets(flag: bool, x: int) = if flag { 0 } else { local _ = ((x with taint(#dup)) with taint(#dup)) with taint(1); x };
div_err(flag: bool, x: int) = if flag && (1 / 0 == 0) && (io_cb(x) == 0) { 1 } else { x };
run_all(d_b: bool, d_tag: #ok | #err, xs: [int], bx: Box2, x: int) = {
    local _ = div_err(true, x); local _ = dup_facets(false, x);
    outer_cb(pure_cb, x) + outer_cb(io_cb, x) + match_forms(true, #ok, xs, bx, x)
    + match_forms(false, #err, xs, bx, x) + match_forms(d_b, d_tag, xs, bx, x)
    + push_and_init(true, x) + push_and_init(false, x)
};
"#;
    let (parsed, resolved, _typed, spec, interner) = check_and_specialize(src)?;
    for (name, expect_pure) in [
        ("match_forms", true),
        ("outer_cb", true),
        ("push_and_init", true),
        ("push_and_init", false),
    ] {
        let d = def_by_name(&parsed, &resolved, &interner, name)?;
        assert!(
            spec.specs
                .iter()
                .any(|s| s.def == d && s.effects.is_pure() == expect_pure)
        );
    }
    let cs = def_by_name(&parsed, &resolved, &interner, "cs_extra")?;
    assert!(spec.spec_mask(cs).is_some());

    let lim_src = r#"h_str(s: Utf8String, x: int) -> int = if s == "0123456789abcdef0123456789abcdef" { print(x); x } else { x }; c_str(x: int) -> int = h_str("0123456789abcdef0123456789abcdef", x);"#;
    let mut lim_int = Interner::new();
    let (lp, lr, lt) = zed_check::check_module_source(FileId(0), lim_src, &mut lim_int);
    assert!(
        lp.errors.is_empty() && !lt.has_errors(),
        "diags: {:?}",
        lt.diags
    );
    let tight = run_spec_cfg(
        &lp,
        &lr,
        &lt,
        &zed_hash::FastHashMap::default(),
        &lim_int,
        SpecConfig {
            limits: StageLimits {
                work_limit: 200,
                mem_limit_bytes: 120,
            },
            ..SpecConfig::default()
        },
    );
    assert!(
        tight
            .fallbacks
            .iter()
            .any(|(_, r)| *r == SpecFallbackReason::MemoryLimitExceeded)
    );
    Ok(())
}

#[test]
fn direct_effects_ports_hofs_pushes_and_foreign_pure() -> TestRes {
    let typed_src = r#"
struct MainArgs { stdin: [Utf8String], env: [Utf8String] }
@foreign(pure: true) f_pure_a(x: int) -> int = x; @pure @foreign f_pure_b(x: int) -> int = x;
pure_cb(x: int) -> int = x + 1; io_cb(x: int) -> int = { print(x); x };
p_stdin(flag: bool, m: MainArgs, x: int) -> int = if flag { x } else { local _ = m.stdin; x };
p_facet(flag: bool, m: MainArgs, x: int) -> int | #_ = if flag { x } else { local _ = m::files; x };
p_pull(flag: bool, x: int) -> int | #_ = if flag { x } else { local p = 0 with pull(); local _ = p; x };
h_map_io(flag: bool, xs: [int]) = if flag { xs } else { xs.map(io_cb) };
h_map_lam(flag: bool, xs: [int]) = if flag { xs } else { xs.map((y: int) -> { print(y); y }) };
map_cb(cb: int -> int, xs: [int]) = xs.map(cb); map_pun(cb: int -> int, xs: [int]) = xs.map(cb:); map_wrap(cb: int -> int, xs: [int]) = xs.map((y: int) -> cb(y));
map_loc(xs: [int]) = { local cb = io_cb; xs.map(cb) }; map_pun_loc(xs: [int]) = { local cb = io_cb; xs.map(cb:) };
map_pun_top(xs: [int]) = xs.map(io_cb:); pruned_hof(flag: bool, xs: [int]) = (if flag { xs } else { xs }).map(io_cb);
idx_io(flag: bool, x: int) -> int = if flag { x } else { local a[i in 0..<2] = { print(i); i } with a[-1] = x; a[0] };
push_non_primed(flag: bool, x: int) -> int = if flag { x } else { a.x' <- x; x };
push_grant(flag: bool, x: int) -> int = if flag { x } else { out::log <- x; x };
param_taint(flag: bool, x: int with taint(#pt)) -> int = if flag { 0 } else { x };
c_for_a(x: int) -> int = f_pure_a(x) + f_pure_b(x); c_stdin(m: MainArgs, x: int) -> int = p_stdin(false, m, x);
c_facet(m: MainArgs, x: int) -> int | #_ = p_facet(false, m, x); c_pull(x: int) -> int | #_ = p_pull(false, x);
c_map_io(xs: [int]) = h_map_io(false, xs); c_map_lam(xs: [int]) = h_map_lam(false, xs);
c_map_cb_pure(xs: [int]) = map_cb(pure_cb, xs); c_map_cb_io(xs: [int]) = map_cb(io_cb, xs);
c_map_wrap_io(xs: [int]) = map_wrap((y: int) -> { print(y); y }, xs); c_map_loc(xs: [int]) = map_loc(xs);
c_map_pun_loc(xs: [int]) = map_pun_loc(xs); c_map_pun_top(xs: [int]) = map_pun_top(xs); c_map_pun(xs: [int]) = map_pun(io_cb, xs); c_pruned_hof(xs: [int]) = pruned_hof(false, xs); c_idx_io(x: int) -> int = idx_io(false, x);
c_push_np(x: int) -> int = push_non_primed(false, x); c_push_gr(x: int) -> int = push_grant(false, x);
c_pt_live(x: int with taint(#pt)) -> int = param_taint(false, x); c_pt_dead(x: int with taint(#pt)) -> int = param_taint(true, x);
"#;
    let (p, r, _t, spec, mut interner) = check_and_specialize(typed_src)?;
    assert_eff_groups(
        &p,
        &r,
        &spec,
        &interner,
        &[
            (ExternalEffects::PURE, "c_for_a c_map_cb_pure"),
            (ExternalEffects::READS, "c_stdin c_facet c_pull"),
            (
                ExternalEffects::WRITES,
                "c_map_io c_map_lam c_map_cb_io c_map_wrap_io c_map_loc c_map_pun_loc c_map_pun_top c_map_pun c_pruned_hof c_idx_io c_push_np c_push_gr",
            ),
        ],
    )?;
    let (sym_log, sym_pt) = (interner.intern("log"), interner.intern("pt"));
    let d_gr = def_by_name(&p, &r, &interner, "c_push_gr")?;
    let d_pt_live = def_by_name(&p, &r, &interner, "c_pt_live")?;
    let d_pt_fn = def_by_name(&p, &r, &interner, "param_taint")?;
    assert!(
        spec.fn_facts(d_gr)
            .is_some_and(|f| f.has_capability_grant(sym_log))
    );
    assert!(
        spec.fn_facts(d_pt_live)
            .is_some_and(|f| f.has_taint(sym_pt))
    );
    assert!(
        spec.specs
            .iter()
            .any(|s| s.def == d_pt_fn && !s.facts.has_taint(sym_pt))
    );

    let sink_src = r#"
b_println(flag: bool, x: int) = if flag { x } else { println(x); x }; b_readfile(flag: bool, x: int) = if flag { x } else { readFile("a") };
b_spawn(flag: bool, x: int) = if flag { x } else { spawn("ls") }; p_out(flag: bool, x: int) = if flag { x } else { local p = 0 with outStream(); p.send(x) };
p_store(flag: bool, k: int) = if flag { k } else { store.get(k) }; p_fs_idx(flag: bool, x: int) = if flag { x } else { fs[0] };
p_main_args(flag: bool, x: int) = if flag { x } else { main::args }; pruned_ext(flag: bool, x: int) = println(if flag { readFile("a"); x } else { x });
pruned_rf(flag: bool) = readFile(if flag { "a" } else { "b" }); pruned_sp(flag: bool) = spawn(if flag { "a" } else { "b" });
pruned_st(flag: bool, k: int) = store.get(if flag { k } else { k + 1 }); pruned_ix(flag: bool) = fs[if flag { 0 } else { 1 }];
pruned_fld(flag: bool, m) = (if flag { m } else { m }).stdin; id_m(m) = m; call_fld(flag: bool, m) = if flag { 0 } else { local _ = id_m(m).stdin; 1 };
pruned_chof(flag: bool, xs: [int], cb: int -> int) = map(if flag { xs } else { xs }, cb); pruned_unk(flag: bool, x: int) = unknown_ext(if flag { 1 } else { x });
pruned_ext_inf(x: int) = x ~ext_op~ 1; pruned_lam(flag: bool, x: int) = { local f = (y: int) -> { println(y); y }; f(if flag { readFile("a"); x } else { x }) };
c_println(x: int) = b_println(false, x); c_readfile(x: int) = b_readfile(false, x); c_spawn(x: int) = b_spawn(false, x);
c_out(x: int) = p_out(false, x); c_store(k: int) = p_store(false, k); c_fs_idx(x: int) = p_fs_idx(false, x);
c_main_args(x: int) = p_main_args(false, x); c_pruned_ext(x: int) = pruned_ext(false, x); c_pruned_rf() = pruned_rf(false);
c_pruned_sp() = pruned_sp(false); c_pruned_st(k: int) = pruned_st(false, k); c_pruned_ix() = pruned_ix(false);
c_pruned_fld(m) = pruned_fld(false, m); c_call_fld(m) = call_fld(false, m);
c_pruned_chof(xs: [int], cb: int -> int) = pruned_chof(false, xs, cb); c_pruned_unk(x: int) = pruned_unk(false, x); c_pruned_lam(x: int) = pruned_lam(false, x);
"#;
    let (sp, sr, _st, sspec, sint) = check_and_specialize_opt(sink_src, false)?;
    assert_eff_groups(
        &sp,
        &sr,
        &sspec,
        &sint,
        &[
            (ExternalEffects::WRITES, "c_println c_out c_pruned_ext"),
            (
                ExternalEffects::READS,
                "c_readfile c_store c_fs_idx c_main_args c_pruned_rf c_pruned_st c_pruned_ix c_pruned_fld c_call_fld",
            ),
            (ExternalEffects::READ_WRITE, "c_spawn c_pruned_sp"),
        ],
    )?;
    assert!(
        sspec
            .fn_effects(def_by_name(&sp, &sr, &sint, "c_pruned_lam")?)
            .writes_external
    );
    Ok(())
}

#[test]
fn callbacks_else_arms_cryptosafe_forwarding_and_match_guards() -> TestRes {
    let src = r#"
apply(cb: int -> int, x: int) -> int = cb(x);
wrap_apply(cb: int -> int, x: int) -> int = { local f = cb; apply(f, x) };
mut_cb_a(cb: int -> int, n: int, x: int) -> int = if n <= 0 { cb(x) } else { mut_cb_b(cb, n - 1, x) };
mut_cb_b(cb: int -> int, n: int, x: int) -> int = if n <= 0 { x } else { mut_cb_a(cb, n - 1, x) };
pure_cb(x: int) -> int = x + 1; io_cb(x: int) -> int = { print(x); x };
lam_in_clone(flag: bool, x: int) -> int = if flag { x } else { apply((y: int) -> { print(y); y }, x) };
pruned_arg_cb(flag: bool, x: int) -> int = apply((y: int) -> { print(y); y }, if flag { print(x); x } else { x });
reord_cb(flag: bool, x: int) -> int = apply(x: if flag { 1 } else { 2 }, cb: if x > 0 { io_cb } else { io_cb });
dyn_cb_in_clone(flag: bool, x: int) -> int = if flag { x } else { local cb = if x > 0 { io_cb } else { io_cb }; apply(cb:, x:) };
wrap_in_clone(flag: bool, x: int) -> int = if flag { x } else { wrap_apply((y: int) -> { print(y); y }, x) };
mut_in_clone(flag: bool, n: int, x: int) -> int = if flag { x } else { mut_cb_b((y: int) -> { print(y); y }, n, x) };
comp_callee(flag: bool, c: bool, x: int) -> int = if flag { x } else { (if c { pure_cb } else { io_cb })(x) };
maybe_esc(flag: bool, x: int) -> int = if flag { print(x); x } else { x };
direct_esc_pure(x: int) -> int = maybe_esc(false, x);
lam_esc(y: int) -> (() -> int) = () -> maybe_esc(true, y);
else_or(v: int | #a | #b | #err, x: int) -> int = v else (#a | #b) -> x else #err -> { print(x); x };
else_dyn(flag: bool, v: int | #err, x: int) -> int = { if flag { print(x); }; @taint(#a) local y = x; v else _ -> y };
@cryptosafe cs_else_sec(s: int | #err with taint(#secret), x: int) -> int = s else #err -> { print(x); x };
else_payload(v: int | #ok(int) | #err, x: int) -> int = v else #ok(n) -> n + x else #err -> { print(x); x };
match_payload(v: #ok | #ok(int), x: int) -> int = match v { #ok(n) -> n, #ok -> { print(x); x } };
cs_helper(flag: bool, x: int) -> int = if flag { print(x); x } else { x };
cs_helper_pun(s: bool, x: int) -> int = if s { print(x); x } else { x };
@cryptosafe cs_param_fwd(s: bool with taint(#secret), x: int) -> int = cs_helper(s, x);
@cryptosafe cs_pun_fwd(s: bool with taint(#secret), x: int) -> int = cs_helper_pun(s:, x:);
@cryptosafe cs_local_fwd(x: int) -> int = { local s: bool with secret() = false; cs_helper(s, x) };
guard_chk(n: int) -> bool = if n == 0 { true } else { print(n); false };
guard_match(v: int, x: int) -> int = match v { m where guard_chk(m) -> x + 1, _ -> x };
c_lam_pure(x: int) -> int = lam_in_clone(true, x); c_lam_io(x: int) -> int = lam_in_clone(false, x);
c_pruned_cb(x: int) -> int = pruned_arg_cb(false, x); c_reord_cb(x: int) -> int = reord_cb(false, x); c_dyn_cb(x: int) -> int = dyn_cb_in_clone(false, x);
c_wrap_io(x: int) -> int = wrap_in_clone(false, x); c_mut_io(n: int, x: int) -> int = mut_in_clone(false, n, x);
c_comp_io(c: bool, x: int) -> int = comp_callee(false, c, x);
c_else_or_pure(x: int) -> int = else_or(#a, x); c_else_or_io(x: int) -> int = else_or(#err, x);
c_else_dyn(v: int | #err, x: int) -> int = else_dyn(false, v, x); c_else_dyn_t(x: int) -> int = else_dyn(true, 1, x);
c_cs_else(x: int) -> int = cs_else_sec(#err, x);
c_else_pay_io(x: int) -> int = else_payload(#err, x); c_payload_io(x: int) -> int = match_payload(#ok, x);
c_cs_param(x: int) -> int = cs_param_fwd(false, x); c_cs_pun(x: int) -> int = cs_pun_fwd(false, x);
c_cs_local(x: int) -> int = cs_local_fwd(x); c_guard_pure(x: int) -> int = guard_match(0, x);
"#;
    let (p, r, _t, spec, interner) = check_and_specialize(src)?;
    assert_eff_groups(
        &p,
        &r,
        &spec,
        &interner,
        &[
            (
                ExternalEffects::PURE,
                "c_lam_pure direct_esc_pure c_else_or_pure c_else_dyn c_guard_pure",
            ),
            (
                ExternalEffects::WRITES,
                "c_lam_io c_pruned_cb c_reord_cb c_dyn_cb c_wrap_io c_mut_io c_comp_io maybe_esc c_else_dyn_t c_cs_else \
                 c_else_or_io c_else_pay_io c_payload_io c_cs_param c_cs_pun c_cs_local",
            ),
        ],
    )?;
    let d_cs_h = def_by_name(&p, &r, &interner, "cs_helper")?;
    assert!(spec.specs.iter().all(|s| s.def != d_cs_h));
    Ok(())
}
