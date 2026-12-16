//! Unit & integration tests for `R6-00b/spec-dedup` (`design/05-02 §2.10(4), §3.3(3)`):
//! two-level canonical specialization sharing (`SpecDedupTable` & `CanonicalSpecHash`),
//! α-invariant post-fold merging, dead-parameter elimination, SCC mutual-recursion
//! bisimulation, fact/taint/grant/`@cryptosafe` separation, `O(1)` incremental early
//! cutoff (`spec_changed`), zero-overhead dynamic fast path, and `StageLimits(W, M)`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::effects::{ExternalEffects, FactSummary};
use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_stage::{
    CanonicalSpecId, CompileNodeId, SpecArg, SpecDeadBranches, SpecDedupInput, SpecId, SpecOutcome,
    SpecializedUnit, StageError, StageLimits, build_deduplicated_residual_zir, build_residual_zir,
    canonical_spec_changed, compile_unit_interleaved, compute_canonical_spec_hash,
    compute_spec_key, deduplicate_specializations, hash_canonical_facts, key_spec_changed,
    spec_changed,
};
use zed_syntax::ast::{Decl, Expr};
use zed_zir::hash::alpha_hash_module;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, NodeKind, OriginDescriptor, ParamSpec, PrimOp, RegionKind, ValueKeyPath,
    ZirModule, ZirType, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn compile_ok(src: &str, interner: &mut Interner) -> Result<zed_stage::StagedUnit, Box<dyn Error>> {
    let staged = compile_unit_interleaved(FileId(0), src, interner, StageLimits::default())?;
    assert!(staged.parsed.errors.is_empty() && staged.resolved.errors.is_empty());
    assert!(
        !staged.typed.has_errors(),
        "type errors: {:?}",
        staged.typed.diags
    );
    assert!(staged.metrics.refused_cycles.is_empty() && staged.metrics.max_check_executions == 1);
    Ok(staged)
}

fn mk_outcome(
    idx: u32,
    def: DefId,
    key: zed_stage::SpecKey,
    projected_args: Vec<SpecArg>,
    dead_branches: SpecDeadBranches,
) -> SpecOutcome {
    SpecOutcome {
        id: SpecId::Clone(idx),
        def,
        key,
        dag_node: CompileNodeId(idx),
        projected_args,
        dead_branches,
        live_callees: Vec::new(),
        effects: ExternalEffects::PURE,
        facts: FactSummary::empty(),
        widened_params: Vec::new(),
        knot_tied: false,
    }
}

fn key_i_dyn(def: DefId, n: i64, interner: &Interner) -> zed_stage::SpecKey {
    compute_spec_key(
        def,
        &[
            SpecArg::Const(ConstVal::Int(Int::from(n))),
            SpecArg::Dynamic,
        ],
        interner,
    )
}

fn key_b_dyn(def: DefId, b: bool, interner: &Interner) -> zed_stage::SpecKey {
    compute_spec_key(
        def,
        &[SpecArg::Const(ConstVal::Bool(b)), SpecArg::Dynamic],
        interner,
    )
}

fn def_by_name(
    staged: &zed_stage::StagedUnit,
    interner: &Interner,
    target: &str,
) -> Result<DefId, Box<dyn Error>> {
    for &raw_id in &staged.parsed.top_decls {
        let mut did = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = staged.parsed.arena.decl(did) {
            did = *decl;
        }
        if let Some(Decl::Function { name, .. }) = staged.parsed.arena.decl(did)
            && interner.resolve(*name) == Some(target)
        {
            return staged
                .resolved
                .decl_def(did)
                .ok_or_else(|| format!("missing DefId for `{target}`").into());
        }
    }
    Err(format!("function `{target}` not found").into())
}

fn collect_direct_callees(module: &ZirModule, fid: FuncId) -> Vec<(FuncId, usize)> {
    let mut out = Vec::new();
    let Some(func) = module.funcs.get(fid) else {
        return out;
    };
    let mut rstack = vec![func.body];
    while let Some(rid) = rstack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } => {
                    let arity = module.node_inputs(nid).map_or(0, <[zed_zir::ValueId]>::len);
                    out.push((callee, arity));
                }
                NodeKind::Gamma { branches } => {
                    rstack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => rstack.push(body),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    rstack.push(body);
                    for a in module.else_arms(arms).unwrap_or(&[]) {
                        rstack.push(a.handler);
                    }
                    if let Some(d) = default_arm {
                        rstack.push(d);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

#[test]
fn distinct_spec_keys_folding_identically_merge_onto_one_shared_func() -> TestRes {
    let src = r#"
pick__spec_0(x: int) -> int = x;
pick(mode: int, x: int) -> int =
    if mode > 0 { x + 1 } else { log <- Utf8String(x); x };

call_a(x: int) -> int = pick(1, x);
call_b(x: int) -> int = pick(2, x);
call_neg(x: int) -> int = pick(-1, x);
main() -> int = call_a(10) + call_b(20) + pick__spec_0(0);
"#;
    let mut interner = Interner::new();
    let staged = compile_ok(src, &mut interner)?;
    let pick_def = def_by_name(&staged, &interner, "pick")?;
    let a_def = def_by_name(&staged, &interner, "call_a")?;
    let b_def = def_by_name(&staged, &interner, "call_b")?;
    let neg_def = def_by_name(&staged, &interner, "call_neg")?;

    let dedup = &staged.spec_dedup;
    assert_eq!(dedup.clones_before, 3);
    assert_eq!(dedup.shared_after, 2);
    assert_eq!(dedup.duplicates_eliminated, 1);
    assert_eq!(dedup.dead_params_eliminated, 2);
    assert!(!dedup.table.is_empty());
    assert_eq!(dedup.table.len(), 2);
    assert_eq!(dedup.table.shared_count(), 2);
    assert!(dedup.table.base_count() >= 5);

    let k1 = key_i_dyn(pick_def, 1, &interner);
    let k2 = key_i_dyn(pick_def, 2, &interner);
    let k_neg = key_i_dyn(pick_def, -1, &interner);
    assert_ne!(k1, k2, "Level-1 keys must differ before post-fold dedup");

    let c1 = dedup.table.lookup_key(k1).ok_or("missing k1")?;
    let c2 = dedup.table.lookup_key(k2).ok_or("missing k2")?;
    let c_neg = dedup.table.lookup_key(k_neg).ok_or("missing k_neg")?;
    assert_eq!(
        c1, c2,
        "pick(1, x) and pick(2, x) must share one CanonicalSpecId"
    );
    assert_ne!(c1, c_neg, "pick(-1, x) has distinct residual control flow");

    let e_pos = dedup.table.entry(c1).ok_or("missing pos entry")?;
    assert_eq!(e_pos.merged_keys.len(), 2);
    assert_eq!(e_pos.merged_clones.len(), 2);
    assert_eq!(e_pos.surviving_params, vec![1]);
    assert_eq!(e_pos.effects, ExternalEffects::PURE);
    assert_eq!(dedup.table.lookup_hash(e_pos.hash), Some(c1));
    assert_eq!(e_pos.hash.as_bytes().len(), 32);
    assert!(dedup.table.entry(CanonicalSpecId::Base(pick_def)).is_some());
    assert_eq!(dedup.table.canonical_hash(c1), Some(e_pos.hash));
    assert_eq!(dedup.table.fact_digest(c1), Some(e_pos.fact_digest));
    assert_eq!(
        dedup.table.lookup_spec(SpecId::Base(pick_def)),
        Some(CanonicalSpecId::Base(pick_def))
    );

    let elab = staged.elaborated.as_ref().ok_or("missing elab")?;
    let residual = staged.residual.as_ref().ok_or("missing residual")?;
    assert_eq!(
        residual.pre_spec_hash,
        alpha_hash_module(&elab.module, &interner)?,
        "pre_spec_hash must remain immutable"
    );
    validate_module(&residual.residual_module)?;
    verify_rc_balance(&residual.residual_module, &residual.residual_rc_plan)?;

    let rm = &residual.residual_module;
    let shared_pos_fid = dedup.zir_func(c1).ok_or("shared pos")?;
    let shared_neg_fid = dedup.zir_func(c_neg).ok_or("shared neg")?;
    assert_ne!(shared_pos_fid, shared_neg_fid);
    let shared_body = rm.funcs.get(shared_pos_fid).ok_or("fn")?.body;
    assert_eq!(rm.regions.get(shared_body).ok_or("reg")?.params.len(), 1);
    let a_fid = dedup.zir_func(CanonicalSpecId::Base(a_def)).ok_or("a")?;
    let b_fid = dedup.zir_func(CanonicalSpecId::Base(b_def)).ok_or("b")?;
    let neg_fid = dedup
        .zir_func(CanonicalSpecId::Base(neg_def))
        .ok_or("neg")?;
    assert_eq!(collect_direct_callees(rm, a_fid), vec![(shared_pos_fid, 1)]);
    assert_eq!(collect_direct_callees(rm, b_fid), vec![(shared_pos_fid, 1)]);
    assert_eq!(
        collect_direct_callees(rm, neg_fid),
        vec![(shared_neg_fid, 1)]
    );
    Ok(())
}

#[test]
fn distinct_ops_facts_cryptosafe_sanitizers_fuel_and_callees_never_merge() -> TestRes {
    let src = r#"
add_k(k: int, x: int) -> int = if k > 0 { x + k } else { log <- Utf8String(x); x };

@cryptosafe
cs_pick(pub_flag: bool, s: int[0..=65535] with taint(#secret)) -> int =
    if pub_flag { s + 1 } else { log <- Utf8String(0); s };
@sanitizer
san_pick(pub_flag: bool, x: int with taint(#sql)) -> int =
    if pub_flag { x + 1 } else { log <- Utf8String(x); x };
plain_pick(pub_flag: bool, x: int) -> int =
    if pub_flag { x + 1 } else { log <- Utf8String(x); x };

@grants(#net)
net_leaf(x: int) -> int = x + 1;
pure_leaf(x: int) -> int = x + 1;

wrap_net(flag: bool, x: int) -> int = if flag { net_leaf(x) } else { log <- Utf8String(x); x };
wrap_pure(flag: bool, x: int) -> int = if flag { pure_leaf(x) } else { log <- Utf8String(x); x };

@fuel(10)
f10(flag: bool, n: int) -> int | #fuelExhausted = if flag { n + 1 } else { f10(flag, n) };
@fuel(20)
f20(flag: bool, n: int) -> int | #fuelExhausted = if flag { n + 1 } else { f20(flag, n) };

u1(x: int) -> int = add_k(1, x);
u2(x: int) -> int = add_k(2, x);
u3(s: int[0..=65535] with taint(#secret)) -> int = cs_pick(true, s);
u3b(x: int with taint(#sql)) -> int = san_pick(true, x);
u4(x: int) -> int = plain_pick(true, x);
u5(x: int) -> int = wrap_net(true, x);
u6(x: int) -> int = wrap_pure(true, x);
u7(n: int) -> int = f10(true, n) else #fuelExhausted -> 0;
u8(n: int) -> int = f20(true, n) else #fuelExhausted -> 0;
main() -> int = u1(5) + u2(5) + u4(5) + u6(5) + u7(5) + u8(5);
"#;
    let mut interner = Interner::new();
    let staged = compile_ok(src, &mut interner)?;
    let dedup = &staged.spec_dedup;

    let add_def = def_by_name(&staged, &interner, "add_k")?;
    assert_ne!(
        dedup.table.lookup_key(key_i_dyn(add_def, 1, &interner)),
        dedup.table.lookup_key(key_i_dyn(add_def, 2, &interner)),
    );
    let cs_def = def_by_name(&staged, &interner, "cs_pick")?;
    let pl_def = def_by_name(&staged, &interner, "plain_pick")?;
    let c_cs = dedup
        .table
        .lookup_key(key_b_dyn(cs_def, true, &interner))
        .ok_or("cs")?;
    let c_pl = dedup
        .table
        .lookup_key(key_b_dyn(pl_def, true, &interner))
        .ok_or("pl")?;
    assert_ne!(c_cs, c_pl);
    assert!(dedup.table.entry(c_cs).ok_or("e")?.is_cryptosafe);
    assert!(!dedup.table.entry(c_pl).ok_or("e")?.is_cryptosafe);
    // Negative control (`design/04-04 §7.3`): pushing a `#secret` value to a port inside
    // `@cryptosafe` must be rejected with `E_CRYPTOSAFE_SECRET_PORT`.
    let bad_cs_src = r#"
@cryptosafe
bad_cs(pub_flag: bool, s: int[0..=65535] with taint(#secret)) -> int =
    if pub_flag { s + 1 } else { log <- Utf8String(s); s };
"#;
    let mut bad_interner = Interner::new();
    let bad_staged = compile_unit_interleaved(
        FileId(0),
        bad_cs_src,
        &mut bad_interner,
        StageLimits::default(),
    )?;
    assert!(
        bad_staged
            .typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code.0 == "E_CRYPTOSAFE_SECRET_PORT"),
        "expected E_CRYPTOSAFE_SECRET_PORT, got: {:?}",
        bad_staged.typed.diags
    );
    let wn_def = def_by_name(&staged, &interner, "wrap_net")?;
    let wp_def = def_by_name(&staged, &interner, "wrap_pure")?;
    assert_ne!(
        dedup.table.lookup_key(key_b_dyn(wn_def, true, &interner)),
        dedup.table.lookup_key(key_b_dyn(wp_def, true, &interner)),
    );
    let f10_def = def_by_name(&staged, &interner, "f10")?;
    let f20_def = def_by_name(&staged, &interner, "f20")?;
    assert_ne!(
        dedup.table.lookup_key(key_b_dyn(f10_def, true, &interner)),
        dedup.table.lookup_key(key_b_dyn(f20_def, true, &interner)),
    );

    let mut i_fwd = Interner::new();
    let (t_a1, t_b1, g_1, f_1) = (
        i_fwd.intern("alpha"),
        i_fwd.intern("beta"),
        i_fwd.intern("net"),
        i_fwd.intern("noalloc"),
    );
    let mut i_rev = Interner::new();
    let (f_2, g_2, t_b2, t_a2) = (
        i_rev.intern("noalloc"),
        i_rev.intern("net"),
        i_rev.intern("beta"),
        i_rev.intern("alpha"),
    );
    let fs1 = FactSummary {
        effects: ExternalEffects::READS,
        taints: vec![t_a1, t_b1],
        capability_grants: vec![g_1],
        facets: vec![f_1],
        ..FactSummary::default()
    };
    let fs2 = FactSummary {
        effects: ExternalEffects::READS,
        taints: vec![t_b2, t_a2],
        capability_grants: vec![g_2],
        facets: vec![f_2],
        ..FactSummary::default()
    };
    let d1 = hash_canonical_facts(ExternalEffects::READS, &fs1, false, false, Some(7), &i_fwd);
    let d2 = hash_canonical_facts(ExternalEffects::READS, &fs2, false, false, Some(7), &i_rev);
    assert_eq!(d1, d2);
    let mut fs_ord = fs1.clone();
    fs_ord.reads_order_dependent_external = true;
    let mut fs_non_kp = fs1.clone();
    fs_non_kp.writes_non_keypath_external = true;
    assert_ne!(
        d1,
        hash_canonical_facts(
            ExternalEffects::READS,
            &fs_ord,
            false,
            false,
            Some(7),
            &i_fwd
        )
    );
    assert_ne!(
        d1,
        hash_canonical_facts(
            ExternalEffects::READS,
            &fs_non_kp,
            false,
            false,
            Some(7),
            &i_fwd
        )
    );
    let d_san = hash_canonical_facts(ExternalEffects::READS, &fs1, false, true, Some(7), &i_fwd);
    let mut fs_unk = fs1.clone();
    fs_unk.taints.push(zed_intern::SymId(999_999));
    for other in [
        d_san,
        hash_canonical_facts(ExternalEffects::READS, &fs1, true, false, Some(7), &i_fwd),
        hash_canonical_facts(ExternalEffects::WRITES, &fs1, false, false, Some(7), &i_fwd),
        hash_canonical_facts(ExternalEffects::READS, &fs1, false, false, Some(8), &i_fwd),
        hash_canonical_facts(
            ExternalEffects::READS,
            &fs_unk,
            false,
            false,
            Some(7),
            &i_fwd,
        ),
    ] {
        assert_ne!(d1, other);
    }
    assert_ne!(
        compute_canonical_spec_hash(d1, d1),
        compute_canonical_spec_hash(d1, d_san)
    );
    Ok(())
}

#[test]
fn recursive_mutual_scc_dedup_and_asymmetric_four_cycle_separation() -> TestRes {
    let src = r#"
inc_one(x: int) -> int = x + 1;
countdown(mode: int, n: int) -> int = if n <= 0 { if mode > 0 { 0 } else { log <- Utf8String(n); 0 } } else { inc_one(n) + countdown(mode, n - 1) };
type Nat = #z | #s(Nat);
depth(mode: int, t: Nat) -> int = match t { #z -> if mode > 0 { 0 } else { log <- "0"; 0 }, #s(p) -> 1 + depth(mode, p) };
da(t: Nat) -> int = depth(1, t); db(t: Nat) -> int = depth(2, t);
even_m(mode: int, n: int) -> bool = if n <= 0 { if mode > 0 { true } else { log <- Utf8String(n); true } } else { odd_m(mode, n - 1) };
odd_m(mode: int, n: int) -> bool = if n <= 0 { if mode > 0 { false } else { log <- Utf8String(n); false } } else { even_m(mode, n - 1) };
cd_a(n: int) -> int = countdown(1, n); cd_b(n: int) -> int = countdown(2, n);
ev_a(n: int) -> bool = even_m(1, n); ev_b(n: int) -> bool = even_m(2, n);
@cryptosafe
c0(flag: bool, n: int) -> int = if n <= 0 { if flag { 0 } else { log <- Utf8String(n); 0 } } else { c1(flag, n - 1) };
c1(flag: bool, n: int) -> int = if n <= 0 { if flag { 0 } else { log <- Utf8String(n); 0 } } else { c2(flag, n - 1) };
c2(flag: bool, n: int) -> int = if n <= 0 { if flag { 0 } else { log <- Utf8String(n); 0 } } else { c3(flag, n - 1) };
c3(flag: bool, n: int) -> int = if n <= 0 { if flag { 0 } else { log <- Utf8String(n); 0 } } else { c0(flag, n - 1) };
run_cycle(n: int) -> int = c0(true, n);
main() -> int = cd_a(5) + cd_b(4) + run_cycle(4) + da(#s(#z)) + db(#s(#z));
"#;
    let mut interner = Interner::new();
    let staged = compile_ok(src, &mut interner)?;
    let dedup = &staged.spec_dedup;

    let cd_def = def_by_name(&staged, &interner, "countdown")?;
    let ev_def = def_by_name(&staged, &interner, "even_m")?;
    let od_def = def_by_name(&staged, &interner, "odd_m")?;

    let cd1 = dedup
        .table
        .lookup_key(key_i_dyn(cd_def, 1, &interner))
        .ok_or("cd1")?;
    let cd2 = dedup
        .table
        .lookup_key(key_i_dyn(cd_def, 2, &interner))
        .ok_or("cd2")?;
    assert_eq!(cd1, cd2);
    assert!(
        staged
            .rec_effects
            .sccs
            .iter()
            .any(|s| s.members.is_empty() && s.report.is_some())
    );

    let ev1 = dedup
        .table
        .lookup_key(key_i_dyn(ev_def, 1, &interner))
        .ok_or("ev1")?;
    let ev2 = dedup
        .table
        .lookup_key(key_i_dyn(ev_def, 2, &interner))
        .ok_or("ev2")?;
    let od1 = dedup
        .table
        .lookup_key(key_i_dyn(od_def, 1, &interner))
        .ok_or("od1")?;
    let od2 = dedup
        .table
        .lookup_key(key_i_dyn(od_def, 2, &interner))
        .ok_or("od2")?;
    assert!(ev1 == ev2 && od1 == od2 && ev1 != od1);

    let mut cycle_ids = Vec::new();
    for name in ["c0", "c1", "c2", "c3"] {
        let d = def_by_name(&staged, &interner, name)?;
        cycle_ids.push(
            dedup
                .table
                .lookup_key(key_b_dyn(d, true, &interner))
                .ok_or("cyc")?,
        );
    }
    for i in 0..cycle_ids.len() {
        for j in (i + 1)..cycle_ids.len() {
            assert_ne!(cycle_ids[i], cycle_ids[j]);
        }
    }
    Ok(())
}

#[test]
fn transitive_else_theta_lambda_callback_and_impure_args_deduplicate_soundly() -> TestRes {
    let src = r#"
leaf(mode: int, x: int) -> int = if mode > 0 { x + 2 } else { log <- Utf8String(x); x };
hop(mode: int, x: int) -> int = leaf(mode, x * 2);
else_pick(v: int | #a | #b | #err, x: int) -> int = v else #a -> x + 1, #b -> x + 1, #err -> { log <- Utf8String(x); x + 9 };
else_dyn(flag: bool, v: int | #a | #err, x: int) -> int = if flag { v else #a -> x + 1, #err -> x + 2 } else { log <- Utf8String(x); x };
loop_pick(mode: int, n: int) -> int { if mode > 0 { s = loop { initial a = n; initial .acc = 0; while a > 0; a' = a - 1; acc' = acc + a; }; s.acc } else { log <- Utf8String(n); 0 } }
lam_pick(mode: int, x: int) -> int { if mode > 0 { f = (y: int) -> y + x; f(3) } else { log <- Utf8String(x); x } }
apply_cb(cb: int -> int, x: int) -> int = cb(x);
cb_one(x: int) -> int = x + 5;
cb_two(x: int) -> int = x + 5;
tag_pick(tag: Utf8String, x: int) -> int = if tag == "io" { log <- Utf8String(x); x } else { x + 4 };
h1(x: int) -> int = hop(1, x); h2(x: int) -> int = hop(2, x);
ea(x: int) -> int = else_pick(#a, x); eb(x: int) -> int = else_pick(#b, x); en(x: int) -> int = else_pick(7, x);
ed(v: int | #a | #err, x: int) -> int = else_dyn(true, v, x);
l1(n: int) -> int = loop_pick(1, n); l2(n: int) -> int = loop_pick(2, n);
m1(x: int) -> int = lam_pick(1, x); m2(x: int) -> int = lam_pick(2, x);
c1(x: int) -> int = apply_cb(cb_one, x); c2(x: int) -> int = apply_cb(cb_two, x);
s1(x: int) -> int = tag_pick("alpha", x); s2(x: int) -> int = tag_pick("beta", x);
impure_arg(x: int) -> int = leaf({ log <- Utf8String(x); 1 }, x);
main() -> int = h1(3) + h2(4) + ea(2) + eb(3) + en(5) + ed(#a, 1) + loop_pick(1, 4) + loop_pick(2, 4) + lam_pick(1, 2) + lam_pick(2, 2) + c1(1) + c2(1) + s1(2) + s2(3);
"#;
    let mut interner = Interner::new();
    let staged = compile_ok(src, &mut interner)?;
    let dedup = &staged.spec_dedup;

    let a_sym = interner.intern("a");
    let b_sym = interner.intern("b");
    let check_merged = |fn_name: &str, a1: SpecArg, a2: SpecArg| -> TestRes {
        let d = def_by_name(&staged, &interner, fn_name)?;
        let c1 = dedup
            .table
            .lookup_key(compute_spec_key(d, &[a1, SpecArg::Dynamic], &interner))
            .ok_or_else(|| format!("missing first clone for {fn_name}"))?;
        let c2 = dedup
            .table
            .lookup_key(compute_spec_key(d, &[a2, SpecArg::Dynamic], &interner))
            .ok_or_else(|| format!("missing second clone for {fn_name}"))?;
        assert_eq!(c1, c2, "{fn_name} clones must deduplicate");
        Ok(())
    };
    let i1 = SpecArg::Const(ConstVal::Int(Int::from(1)));
    let i2 = SpecArg::Const(ConstVal::Int(Int::from(2)));
    for name in ["hop", "leaf", "loop_pick", "lam_pick"] {
        check_merged(name, i1.clone(), i2.clone())?;
    }
    check_merged(
        "else_pick",
        SpecArg::Const(ConstVal::Atom(a_sym)),
        SpecArg::Const(ConstVal::Atom(b_sym)),
    )?;
    let cb1_def = def_by_name(&staged, &interner, "cb_one")?;
    let cb2_def = def_by_name(&staged, &interner, "cb_two")?;
    check_merged(
        "apply_cb",
        SpecArg::Closure(cb1_def),
        SpecArg::Closure(cb2_def),
    )?;
    check_merged(
        "tag_pick",
        SpecArg::Const(ConstVal::Str("alpha".into())),
        SpecArg::Const(ConstVal::Str("beta".into())),
    )?;

    let residual = staged.residual.as_ref().ok_or("missing residual")?;
    validate_module(&residual.residual_module)?;
    verify_rc_balance(&residual.residual_module, &residual.residual_rc_plan)?;
    assert!(!dedup.table.shared_entries().is_empty());
    Ok(())
}

#[test]
fn incremental_early_cutoff_and_zero_overhead_dynamic_unit() -> TestRes {
    let src_v1 = "pick(mode: int, x: int) -> int = if mode > 0 { x + 1 } else { log <- Utf8String(x); x + 99 };\na(x: int) -> int = pick(1, x); b(x: int) -> int = pick(-1, x); main() -> int = a(5);";
    let src_v2 = "pick(m: int, y: int) -> int = if m > 0 { y + 1 } else { log <- Utf8String(y); y + 100 };\na(x: int) -> int = pick(1, x); b(x: int) -> int = pick(-1, x); main() -> int = a(5);";
    let src_v3 = "pick(m: int, y: int) -> int = if m > 0 { y + 2 } else { log <- Utf8String(y); y + 100 };\na(x: int) -> int = pick(1, x); b(x: int) -> int = pick(-1, x); main() -> int = a(5);";

    let mut interner = Interner::new();
    let s1 = compile_ok(src_v1, &mut interner)?;
    let s2 = compile_ok(src_v2, &mut interner)?;
    let s3 = compile_ok(src_v3, &mut interner)?;

    let d1 = def_by_name(&s1, &interner, "pick")?;
    let d2 = def_by_name(&s2, &interner, "pick")?;
    let d3 = def_by_name(&s3, &interner, "pick")?;

    let pos_k1 = key_i_dyn(d1, 1, &interner);
    let pos_k2 = key_i_dyn(d2, 1, &interner);
    let pos_k3 = key_i_dyn(d3, 1, &interner);
    let neg_k1 = key_i_dyn(d1, -1, &interner);
    let neg_k2 = key_i_dyn(d2, -1, &interner);

    let (t1, t2, t3) = (
        &s1.spec_dedup.table,
        &s2.spec_dedup.table,
        &s3.spec_dedup.table,
    );
    let (c1_p, c2_p, c3_p) = (
        t1.lookup_key(pos_k1).ok_or("c1p")?,
        t2.lookup_key(pos_k2).ok_or("c2p")?,
        t3.lookup_key(pos_k3).ok_or("c3p")?,
    );
    let (c1_n, c2_n) = (
        t1.lookup_key(neg_k1).ok_or("c1n")?,
        t2.lookup_key(neg_k2).ok_or("c2n")?,
    );
    assert!(!spec_changed(t1.entry(c1_p), t2.entry(c2_p)));
    assert!(!canonical_spec_changed(t1, t2, c1_p, c2_p));
    assert!(!key_spec_changed(t1, t2, pos_k1));
    assert!(spec_changed(t1.entry(c1_n), t2.entry(c2_n)));
    assert!(spec_changed(t2.entry(c2_p), t3.entry(c3_p)));
    assert!(!spec_changed(None, None) && spec_changed(t1.entry(c1_p), None));

    let sd = compile_ok(
        "add(x: int, y: int) -> int = x + y;\nmain() -> int = add(3, 4);",
        &mut interner,
    )?;
    assert_eq!(
        (
            sd.spec.spec_nodes_spawned,
            sd.spec_dedup.clones_before,
            sd.spec_dedup.shared_after,
            sd.spec_dedup.duplicates_eliminated
        ),
        (0, 0, 0, 0)
    );
    assert!(sd.spec_dedup.table.is_empty());
    assert_eq!(
        sd.residual
            .as_ref()
            .ok_or("res")?
            .residual_module
            .funcs
            .len(),
        sd.elaborated.as_ref().ok_or("elab")?.module.funcs.len()
    );
    Ok(())
}

#[test]
fn stage_limits_and_direct_zir_load_param_remap_keypath_and_base_identity() -> TestRes {
    let src = r#"
pick(mode: int, x: int) -> int = if mode > 0 { x + 1 } else { log <- Utf8String(x); x };
a(x: int) -> int = pick(1, x);
main() -> int = a(9);
"#;
    let mut interner = Interner::new();
    let staged = compile_ok(src, &mut interner)?;
    let elab = staged.elaborated.as_ref().ok_or("elab")?;
    let base_res = build_residual_zir(&elab.module, &FastHashMap::default(), &interner)?;
    let empty_consts = FastHashMap::default();
    let input = SpecDedupInput {
        pre_spec: &elab.module,
        func_ids: &elab.func_ids,
        base_residual: &base_res,
        spec: &staged.spec,
        ast: &staged.parsed.arena,
        top_decls: &staged.parsed.top_decls,
        resolved: &staged.resolved,
        typed: &staged.typed,
        settled_fn_consts: &empty_consts,
        extra_impure: &[],
    };

    assert!(matches!(
        deduplicate_specializations(
            &input,
            StageLimits {
                work_limit: 2,
                ..StageLimits::default()
            },
            &mut interner
        ),
        Err(StageError::WorkLimitExceeded { limit: 2 })
    ));
    assert!(matches!(
        deduplicate_specializations(
            &input,
            StageLimits {
                mem_limit_bytes: 32,
                ..StageLimits::default()
            },
            &mut interner
        ),
        Err(StageError::MemoryLimitExceeded { limit: 32 })
    ));

    let mut b = ModuleBuilder::new();
    let (int_f, bool_f, sp) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
        Span::synthetic(),
    );
    let (one_int, fn_sym) = (std::slice::from_ref(&int_f), interner.intern("kp_fn"));
    let (fid, body, params) = b.begin_function(
        fn_sym,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        sp,
    )?;
    let (_, lp0) = b.emit_load_param(body, 0, bool_f, sp)?;
    let (_, lp1) = b.emit_load_param(body, 1, int_f.clone(), sp)?;
    let (br_f, br_f_ps) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, lp_f) = b.emit_load_param(br_f, 0, int_f.clone(), sp)?;
    let atom_a = interner.intern("a");
    let atom_f = EdgeFact::typed(ZirType::Atom(Some(atom_a)));
    let (eb_dyn, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb_dyn, &[lp_f])?;
    let (ed_dyn, _) =
        b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_f.clone())])?;
    let (_, c0_d) = b.emit_const(ed_dyn, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(ed_dyn, &[c0_d])?;
    let (_, dyn_e_out) = b.emit_else_handle(br_f, eb_dyn, &[], Some(ed_dyn), &[], one_int, sp)?;
    b.set_region_results(br_f, &dyn_e_out)?;
    let (br_t, br_t_ps) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, lp_t) = b.emit_load_param(br_t, 0, int_f.clone(), sp)?;
    let (_, c1) = b.emit_const(br_t, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (n_add, sum) = b.emit_prim(br_t, PrimOp::Add, &[lp_t, c1], int_f.clone(), sp)?;
    let p_sym = interner.intern("stdout");
    let (_, u_st) = b.emit_const(br_t, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, p_outs) = b.emit_port_call(
        br_t,
        p_sym,
        zed_zir::PortOp::Sync,
        &[u_st, sum],
        &[EdgeFact::typed(ZirType::State(p_sym)), int_f.clone()],
        sp,
    )?;
    let (_n_disc, disc_out) = b.emit_discard(
        br_t,
        p_outs[1],
        lp_t,
        false,
        EmptyLevelPolicy::PreserveEmpty,
        None,
        int_f.clone(),
        sp,
    )?;
    let (_, c_atom) = b.emit_const(br_t, ConstVal::Atom(atom_a), atom_f.clone(), sp)?;
    let (eb, eb_ps) = b.create_region(
        RegionKind::ElseBody,
        &[
            ParamSpec::new(atom_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    b.set_region_results(eb, &[eb_ps[0]])?;
    let (eb2, _) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(atom_f.clone())])?;
    let (_, eb2_lp) = b.emit_load_param(eb2, 0, atom_f.clone(), sp)?;
    b.set_region_results(eb2, &[eb2_lp])?;
    let _ = b.emit_else_handle(br_t, eb2, &[], None, &[c_atom], one_int, sp)?;
    let h_specs = [
        ParamSpec::new(atom_f.clone()),
        ParamSpec::new(atom_f),
        ParamSpec::new(int_f.clone()),
    ];
    let (eh, eh_ps) = b.create_region(RegionKind::ElseHandler, &h_specs)?;
    b.set_region_results(eh, &[eh_ps[2]])?;
    let (ed, ed_ps) = b.create_region(RegionKind::ElseHandler, &h_specs)?;
    let (_, c0) = b.emit_const(ed, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(ed, &[c0])?;
    let (_, e_out) = b.emit_else_handle(
        br_t,
        eb,
        &[zed_zir::ElseArm {
            atom: atom_a,
            handler: eh,
        }],
        Some(ed),
        &[c_atom, disc_out],
        one_int,
        sp,
    )?;
    b.attach_keypath(ValueKeyPath::derived(
        sum,
        br_t_ps[0],
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::Field(fn_sym), KeyStep::DynamicKey(lp_t)]),
        OriginDescriptor::synthetic(),
    ))?;
    b.attach_keypath(ValueKeyPath::derived(
        lp_t,
        br_t_ps[0],
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::Field(fn_sym)]),
        OriginDescriptor::synthetic(),
    ))?;
    let _ = (n_add, br_f_ps, params, ed_ps);
    b.set_region_results(br_t, &e_out)?;
    let (_, g_outs) = b.emit_gamma(body, lp0, &[lp1], &[br_f, br_t], one_int, sp)?;
    b.set_region_results(body, &g_outs)?;
    b.emit_return(body, &g_outs, sp)?;
    let (z_fid, z_body, _) = b.begin_function(interner.intern("zconst"), &[], false, sp)?;
    let (_, z7) = b.emit_const(z_body, ConstVal::Int(Int::from(7)), int_f.clone(), sp)?;
    b.set_region_results(z_body, &[z7])?;
    b.emit_return(z_body, &[z7], sp)?;
    b.set_entry(fid);
    let custom_mod = b.finish();
    validate_module(&custom_mod)?;
    let mut custom_consts = FastHashMap::default();
    custom_consts.insert(z_fid, ConstVal::Int(Int::from(7)));
    custom_consts.insert(fid, ConstVal::Int(Int::from(0)));
    let custom_res = build_residual_zir(&custom_mod, &custom_consts, &interner)?;

    let mut fids = DenseMap::new();
    let d0 = DefId(0);
    fids.insert(d0, fid);
    let mut custom_spec = SpecializedUnit::default();
    let k_true = key_b_dyn(d0, true, &interner);
    let k_dyn = compute_spec_key(d0, &[SpecArg::Dynamic, SpecArg::Dynamic], &interner);
    let dead_sample = staged.spec.specs[0].dead_branches.clone();
    custom_spec.specs.push(mk_outcome(
        0,
        d0,
        k_true,
        vec![SpecArg::Const(ConstVal::Bool(true)), SpecArg::Dynamic],
        SpecDeadBranches::default(),
    ));
    custom_spec.specs.push(mk_outcome(
        1,
        d0,
        k_dyn,
        vec![SpecArg::Dynamic, SpecArg::Dynamic],
        dead_sample,
    ));
    custom_spec.specs.push(mk_outcome(
        2,
        DefId(999),
        compute_spec_key(DefId(999), &[], &interner),
        Vec::new(),
        SpecDeadBranches::default(),
    ));
    let call_exprs: Vec<zed_syntax::ast::ExprId> = (0..staged.parsed.arena.expr_count())
        .map(|i| zed_syntax::ast::ExprId(i as u32))
        .filter(|&eid| matches!(staged.parsed.arena.expr(eid), Some(Expr::Call { .. })))
        .collect();
    let call_expr_id = *call_exprs.first().ok_or("missing call expr")?;
    custom_spec
        .callsite_targets
        .insert((None, call_expr_id), SpecId::Clone(0));
    // Also exercise `build_callsite_index` span-collision guard via duplicate call expr with same span.
    let mut dup_ast = staged.parsed.arena.clone();
    let dup_span = staged.parsed.arena.expr_span(call_expr_id).unwrap_or(sp);
    let dup_call = dup_ast.alloc_expr(Expr::Bool(true), dup_span);
    let base_call = dup_ast.alloc_expr(Expr::Bool(false), dup_span);
    custom_spec
        .callsite_targets
        .insert((None, dup_call), SpecId::Clone(1));
    custom_spec
        .callsite_targets
        .insert((None, base_call), SpecId::Base(d0));

    let custom_in = SpecDedupInput {
        pre_spec: &custom_mod,
        func_ids: &fids,
        base_residual: &custom_res,
        spec: &custom_spec,
        ast: &dup_ast,
        top_decls: &[],
        resolved: &staged.resolved,
        typed: &staged.typed,
        settled_fn_consts: &custom_consts,
        extra_impure: &[],
    };
    let (res_out, dedup_out) =
        build_deduplicated_residual_zir(&custom_in, StageLimits::default(), &mut interner)?;
    validate_module(&res_out.residual_module)?;
    verify_rc_balance(&res_out.residual_module, &res_out.residual_rc_plan)?;
    assert_eq!(
        (dedup_out.shared_after, dedup_out.duplicates_eliminated),
        (1, 2)
    );
    assert_eq!(
        dedup_out.table.lookup_key(k_dyn),
        Some(CanonicalSpecId::Base(d0))
    );
    assert_eq!(
        dedup_out.callsite_target(None, call_expr_id),
        Some(CanonicalSpecId::Shared(0))
    );

    let mut bad_mod = custom_mod.clone();
    if let Some(r) = bad_mod.regions.get_mut(body) {
        r.nodes.push(zed_zir::NodeId(999));
    }
    let mut bad_c = custom_mod.clone();
    if let Some(id) = (0..bad_c.nodes.len())
        .map(|i| zed_zir::NodeId(i as u32))
        .find(|&id| {
            bad_c
                .nodes
                .get(id)
                .is_some_and(|n| matches!(n.kind, NodeKind::Const(_)))
        })
        && let Some(n) = bad_c.nodes.get_mut(id)
    {
        n.kind = NodeKind::Const(zed_zir::ConstId(999));
    }
    let mut bad_v = custom_mod.clone();
    if let Some(r) = bad_v.regions.get_mut(body) {
        r.results = vec![zed_zir::ValueId(999)];
    }
    for m in [&bad_mod, &bad_c, &bad_v] {
        let inp = SpecDedupInput {
            pre_spec: m,
            ..custom_in
        };
        assert!(matches!(
            deduplicate_specializations(&inp, StageLimits::default(), &mut interner),
            Err(StageError::InvalidZir(_))
        ));
    }
    let mut ad_mod = custom_mod.clone();
    ad_mod.ad_sites.push(zed_zir::ZirAdSite {
        func: zed_zir::FuncId(0),
        primal_func: zed_zir::FuncId(0),
        kind: zed_zir::ZirAdKind::Jvp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: false,
    });
    let ad_in = SpecDedupInput {
        pre_spec: &ad_mod,
        ..custom_in
    };
    let (_, ad_dedup) = deduplicate_specializations(&ad_in, StageLimits::default(), &mut interner)?;
    assert_eq!(ad_dedup.shared_after, 0);

    let empty_spec = SpecializedUnit::default();
    let empty_in = SpecDedupInput {
        spec: &empty_spec,
        ..custom_in
    };
    assert!(
        deduplicate_specializations(&empty_in, StageLimits::default(), &mut interner)?
            .1
            .table
            .is_empty()
    );

    let mut ci = Interner::new();
    let unsimp = compile_ok(
        "up(a: Vec(int), v: int) -> int = a[v] else #outOfBounds -> v;\nwalk(a: Vec(int), v: int) -> int = { p = up(a, v); if p == v { v } else { walk(a, p) } };\nmain() -> int = walk([0, 0, 1], 2);",
        &mut ci,
    )?;
    assert_eq!(unsimp.spec_dedup.shared_after, 0);
    // Mutually recursive unsimplified clone cycle must NOT self-certify via call edges.
    let unsimp_cycle = compile_ok(
        "ping(a: Vec(int), n: int) -> int = if n <= 0 { a[0] else #outOfBounds -> 0 } else { pong(a, n - 1) };\npong(a: Vec(int), n: int) -> int = if n <= 0 { a[1] else #outOfBounds -> 1 } else { ping(a, n - 1) };\ndyn_i() -> int = { s = loop { initial .i = 0; while i < 1; i' = i + 1; }; s.i };\nmain() -> int = ping([10, 20], dyn_i() + 3);",
        &mut ci,
    )?;
    assert_eq!(unsimp_cycle.spec_dedup.shared_after, 0);
    // Caller delegating to an intrinsically simplified clone MUST stay specialized.
    let trans_simp = compile_ok(
        "leaf(flag: bool, x: int) -> int = if flag { x + 1 } else { log <- Utf8String(x); x + 2 };\nwrap(flag: bool, x: int) -> int = leaf(flag, x);\ndyn_i() -> int = { s = loop { initial .i = 0; while i < 1; i' = i + 1; }; s.i };\nmain() -> int = wrap(true, dyn_i());",
        &mut ci,
    )?;
    assert!(trans_simp.spec_dedup.shared_after >= 2);
    let as_unit = compile_ok(
        "vlen(mode: int, xs: Vec(int)) -> int = if mode > 0 { xs.len } else { log <- Utf8String(xs.len); 0 };\nmain() -> int = { a = [1, 2, 3]; vlen(1, a) + vlen(2, a) };",
        &mut ci,
    )?;
    assert_eq!(as_unit.spec_dedup.shared_after, 1);

    let lk_u = |u: &zed_stage::StagedUnit,
                ci: &Interner,
                nm: &str,
                a: &[SpecArg]|
     -> Result<Option<CanonicalSpecId>, Box<dyn Error>> {
        Ok(u.spec_dedup
            .table
            .lookup_key(compute_spec_key(def_by_name(u, ci, nm)?, a, ci)))
    };
    let cert_src = "@fuel(5) floop(flag: bool, n: int) -> int | #fuelExhausted = if flag { n + 1 } else { (floop(flag, n) else #fuelExhausted -> 0) + 1 };\n@total @measure(r + c) grid(r: int, c: int) -> int = if r <= 0 { 1 } else if c <= 0 { 1 } else { grid(r - 1, c) + grid(r, c - 1) };\nrun_leaf(n: int) -> int = floop(true, n) else #fuelExhausted -> 0;\nrun_rec(n: int) -> int = floop(false, n) else #fuelExhausted -> 0;\nmain() -> int = run_leaf(3) + run_rec(3) + grid(3, 3);";
    let cs = compile_ok(cert_src, &mut ci)?;
    let (fl_def, gr_def) = (
        def_by_name(&cs, &ci, "floop")?,
        def_by_name(&cs, &ci, "grid")?,
    );
    let c3 = SpecArg::Const(ConstVal::Int(Int::from(3)));
    let ct = SpecArg::Const(ConstVal::Bool(true));
    let cf = SpecArg::Const(ConstVal::Bool(false));
    assert!(matches!(
        lk_u(&cs, &ci, "floop", &[ct.clone(), c3.clone()])?,
        Some(CanonicalSpecId::Shared(_))
    ));
    assert_eq!(
        lk_u(&cs, &ci, "floop", &[cf, c3.clone()])?,
        Some(CanonicalSpecId::Base(fl_def))
    );
    assert_eq!(
        lk_u(&cs, &ci, "grid", &[SpecArg::Dynamic, c3])?,
        Some(CanonicalSpecId::Base(gr_def))
    );

    // P0-1: colliding-alpha `@fuel(1)`/`@fuel(100)` callees with swapped dataflow + Gamma/Lambda/Theta/ElseHandle.
    let p01_src = "@fuel(1) fa(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { fa(n - 1) };\n@fuel(100) fb(n: int) -> int | #fuelExhausted = if n <= 0 { 0 } else { fb(n - 1) };\npa(flag: bool, n: int) -> int = if flag { r1 = fa(n) else #fuelExhausted -> 1; r2 = fb(n) else #fuelExhausted -> 1; f = (k: int) -> k + r1; s = loop { initial a = 1; initial .acc = 0; while a > 0; a' = a - 1; acc' = acc + f(r2); }; r1 * 100 + r2 + s.acc } else { log <- Utf8String(n); 0 };\npb(flag: bool, n: int) -> int = if flag { r1 = fa(n) else #fuelExhausted -> 1; r2 = fb(n) else #fuelExhausted -> 1; f = (k: int) -> k + r2; s = loop { initial a = 1; initial .acc = 0; while a > 0; a' = a - 1; acc' = acc + f(r1); }; r2 * 100 + r1 + s.acc } else { log <- Utf8String(n); 0 };\npa2(flag: bool, m: int) -> int = if flag { r1 = fa(m) else #fuelExhausted -> 1; r2 = fb(m) else #fuelExhausted -> 1; f = (k: int) -> k + r1; s = loop { initial a = 1; initial .acc = 0; while a > 0; a' = a - 1; acc' = acc + f(r2); }; r1 * 100 + r2 + s.acc } else { log <- Utf8String(m); 0 };\nca(n: int) -> int = pa(true, n); cb(n: int) -> int = pb(true, n); ca2(n: int) -> int = pa2(true, n);\nmain() -> int = ca(2) + cb(2) + ca2(2);";
    let p01 = compile_ok(p01_src, &mut ci)?;
    let args2 = [ct.clone(), SpecArg::Const(ConstVal::Int(Int::from(2)))];
    assert_ne!(
        lk_u(&p01, &ci, "pa", &args2)?,
        lk_u(&p01, &ci, "pb", &args2)?
    );
    assert_eq!(
        lk_u(&p01, &ci, "pa", &args2)?,
        lk_u(&p01, &ci, "pa2", &args2)?
    );

    // P0-1B: cross-SCC and intra-SCC colliding callees + newly-split colliding peers.
    let p01b_src = "@fuel(1) fa(n: int) -> int | #fuelExhausted = if n <= 0 { 2 } else { fa(n - 1) };\n@fuel(100) fb(n: int) -> int | #fuelExhausted = if n <= 0 { 2 } else { fb(n - 1) };\nu1(f: bool, n: int) -> int = if f { if n <= 0 { a = fa(2) else #fuelExhausted -> 1; b = fb(2) else #fuelExhausted -> 1; a * 10 + b } else { v1(f, n - 1) } } else { log <- Utf8String(n); 0 };\nv1(f: bool, n: int) -> int = if f { if n <= 0 { 7 } else { u1(f, n - 1) } } else { log <- Utf8String(n); 0 };\nu2(f: bool, n: int) -> int = if f { if n <= 0 { a = fa(2) else #fuelExhausted -> 1; b = fb(2) else #fuelExhausted -> 1; b * 10 + a } else { v2(f, n - 1) } } else { log <- Utf8String(n); 0 };\nv2(f: bool, n: int) -> int = if f { if n <= 0 { 7 } else { u2(f, n - 1) } } else { log <- Utf8String(n); 0 };\nw1(f: bool, n: int) -> int = if f { if n <= 0 { a = fa(2) else #fuelExhausted -> 1; b = fb(2) else #fuelExhausted -> 1; a * 10 + b } else if n == 1 { x1(f, n - 1) } else if n == 2 { x2(f, n - 1) } else if n == 3 { y1(f, n - 1) } else { y2(f, n - 1) } } else { log <- Utf8String(n); 0 };\nw2(f: bool, n: int) -> int = if f { if n <= 0 { a = fa(2) else #fuelExhausted -> 1; b = fb(2) else #fuelExhausted -> 1; b * 10 + a } else if n == 1 { x1(f, n - 1) } else if n == 2 { x2(f, n - 1) } else if n == 3 { y1(f, n - 1) } else { y2(f, n - 1) } } else { log <- Utf8String(n); 0 };\nx1(f: bool, n: int) -> int = if f { if n <= 0 { 7 } else { w1(f, n - 1) } } else { log <- Utf8String(n); 0 };\nx2(f: bool, n: int) -> int = if f { if n <= 0 { 7 } else { w2(f, n - 1) } } else { log <- Utf8String(n); 0 };\ny1(f: bool, n: int) -> int = if f { if n <= 0 { 9 } else { a = w1(f, n - 1); b = w2(f, n - 1); a * 100 + b } } else { log <- Utf8String(n); 0 };\ny2(f: bool, n: int) -> int = if f { if n <= 0 { 9 } else { a = w1(f, n - 1); b = w2(f, n - 1); b * 100 + a } } else { log <- Utf8String(n); 0 };\ndyn_one() -> int = { s = loop { initial .i = 0; while i < 1; i' = i + 1; }; s.i };\nrun(n: int) -> int = v1(true, n) + v2(true, n) + x1(true, n) + x2(true, n) + y1(true, n) + y2(true, n);\nmain() -> int = run(dyn_one());";
    let p01b = compile_ok(p01b_src, &mut ci)?;
    let td = [ct, SpecArg::Dynamic];
    assert_ne!(lk_u(&p01b, &ci, "v1", &td)?, lk_u(&p01b, &ci, "v2", &td)?);
    assert_ne!(lk_u(&p01b, &ci, "x1", &td)?, lk_u(&p01b, &ci, "x2", &td)?);
    assert_ne!(lk_u(&p01b, &ci, "y1", &td)?, lk_u(&p01b, &ci, "y2", &td)?);

    // P0-2A/P0-3: indirect fuel re-entry + `taint("secret")` + `Decl::Method` secret param + non-`@cryptosafe` secret param.
    let p03_src = r#"
struct BoxS { v: int }
BoxS.mix(s: bool with secret(), x: int) -> int = if s { this.v + x } else { this.v - x };
@cryptosafe cs_s(s: bool with taint("secret"), x: int) -> int = if s { x + 1 } else { x + 2 };
cs_p(s: bool with secret(), x: int) -> int = if s { x + 3 } else { x + 4 };
@fuel(1) fr(flag: bool, n: int) -> int | #fuelExhausted = if flag { n + 1 } else { ap((k: int) -> fr(true, k) + fr(true, k), n) };
ap(h: (int) -> int | #fuelExhausted, n: int) -> int | #fuelExhausted = h(n);
main() -> int = { b = BoxS(v: 10); b.mix(true, 3) + cs_s(false, 4) + cs_p(true, 5) + (fr(false, 1) else #fuelExhausted -> 9) };
"#;
    let p03 = compile_ok(p03_src, &mut ci)?;
    for e in p03.spec_dedup.table.shared_entries() {
        if e.source_def == def_by_name(&p03, &ci, "cs_s")? {
            assert!(e.is_cryptosafe && e.surviving_params.contains(&0));
        }
        if e.source_def == def_by_name(&p03, &ci, "cs_p")? {
            assert!(e.surviving_params.contains(&0));
        }
    }
    Ok(())
}
