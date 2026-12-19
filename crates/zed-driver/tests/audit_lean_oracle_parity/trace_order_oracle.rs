//! Executable 1-to-1 Rust translation of `verify/lean/ZedVerify.lean`'s
//! computable Algebraic DDG `verifyTraceOrderCert` (lines 753-1457) across
//! Tier 1 static ranks, Tier 2 versioned reads & grounded disjoint writes,
//! and Tier 3 hyperplane schedules, cross-checked against
//! `zed_verify::verify_trace_order_cert`.

#![forbid(unsafe_code)]

use std::collections::{HashMap, HashSet};
use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    DisjointWriteWitness, HyperplaneWitness, TraceOrderCert, check_version_rank_order,
    compute_trace_order_cert_digest, decode_trace_order_cert, encode_trace_order_cert,
    verify_trace_order_cert,
};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueDdgRank, ValueId, VersionRank, ZirModule, ZirType, alpha_hash_module,
};

fn dot_i128(normal: &[i64], dep: &[i64]) -> i128 {
    let mut acc = 0i128;
    for (&n, &d) in normal.iter().zip(dep.iter()) {
        acc += i128::from(n) * i128::from(d);
    }
    acc
}

fn verify_hyperplane_lean(w: &HyperplaneWitness) -> bool {
    if w.normal.is_empty() || w.deps.is_empty() {
        return false;
    }
    for dep in &w.deps {
        if dep.len() != w.normal.len() || dot_i128(&w.normal, dep) <= 0 {
            return false;
        }
    }
    true
}

fn collect_map_set_chain_keys(
    module: &ZirModule,
    target: ValueId,
    region: RegionId,
) -> Option<Vec<u64>> {
    let mut def_node = HashMap::new();
    let mut const_ints = HashMap::new();
    for (_, node) in module.nodes.iter_enumerated() {
        let out_s = node.outputs.start as usize;
        for &out in &module.value_pool[out_s..out_s + node.outputs.len as usize] {
            def_node.insert(out, node);
            if let NodeKind::Const(cid) = node.kind
                && let Some(ConstVal::Int(iv)) = module.consts.get(cid)
                && let Some(v) = iv.to_i128().and_then(|x| u64::try_from(x).ok())
            {
                const_ints.insert(out, v);
            }
        }
    }
    let mut keys = Vec::new();
    let mut cur = target;
    let mut seen = HashSet::new();
    while seen.insert(cur) {
        let Some(node) = def_node.get(&cur) else {
            break;
        };
        if node.region != region {
            break;
        }
        let in_s = node.inputs.start as usize;
        let ins = &module.value_pool[in_s..in_s + node.inputs.len as usize];
        if let NodeKind::Prim(PrimOp::MapSet) = node.kind
            && ins.len() == 3
            && let Some(&k) = const_ints.get(&ins[1])
        {
            keys.push(k);
            cur = ins[0];
            continue;
        }
        break;
    }
    if keys.is_empty() {
        None
    } else {
        keys.reverse();
        Some(keys)
    }
}

fn verify_disjoint_write_lean(module: &ZirModule, w: &DisjointWriteWitness) -> bool {
    if w.partition_keys.len() < 2 {
        return false;
    }
    let mut uniq = HashSet::with_capacity(w.partition_keys.len());
    for &k in &w.partition_keys {
        if !uniq.insert(k) {
            return false;
        }
    }
    let Some(grounded) = collect_map_set_chain_keys(module, w.target_value, w.region) else {
        return false;
    };
    let mut grounded_set = HashSet::with_capacity(grounded.len());
    for k in grounded {
        if !grounded_set.insert(k) {
            return false;
        }
    }
    uniq == grounded_set
}

fn verify_ddg_edges(
    module: &ZirModule,
    rank_by_val: &HashMap<ValueId, VersionRank>,
    dw_by_id: &HashMap<u32, &DisjointWriteWitness>,
    hp_by_id: &HashMap<u32, &HyperplaneWitness>,
) -> bool {
    for entry in &module.ddg_ranks {
        if let Some(src) = entry.source {
            let Some(&src_rank) = rank_by_val.get(&src) else {
                return false;
            };
            if !check_version_rank_order(src_rank, entry.version_rank) {
                return false;
            }
            if let DdgEdgeRank::Tier2VersionedRead { ver_epoch } = entry.edge_rank
                && (src_rank.epoch != ver_epoch || entry.version_rank.epoch < ver_epoch)
            {
                return false;
            }
        }
        match entry.edge_rank {
            DdgEdgeRank::Tier2DisjointWrite { witness_id } => {
                if dw_by_id
                    .get(&witness_id)
                    .is_none_or(|w| w.target_value != entry.value)
                {
                    return false;
                }
            }
            DdgEdgeRank::Tier3Hyperplane { schedule_id } => {
                if hp_by_id
                    .get(&schedule_id)
                    .is_none_or(|w| w.target_value != entry.value)
                {
                    return false;
                }
            }
            DdgEdgeRank::Tier1Static
            | DdgEdgeRank::Tier2BranchInduced
            | DdgEdgeRank::Tier2VersionedRead { .. } => {}
            _ => return false,
        }
    }
    true
}

/// Computable Lean 4 oracle matching `ZedVerify.lean:verifyTraceOrderCert`
/// over the Tier 1-3 DDG rank, disjoint-write, and hyperplane invariants.
pub fn lean_verify_trace_order_cert(
    module: &ZirModule,
    interner: &Interner,
    cert: &TraceOrderCert,
) -> bool {
    let Ok(alpha) = alpha_hash_module(module, interner) else {
        return false;
    };
    if cert.module_alpha_hash != alpha || module.ddg_ranks.is_empty() {
        return false;
    }
    let expected_digest = compute_trace_order_cert_digest(cert);
    if cert.cert_digest != expected_digest {
        return false;
    }
    let mut rank_by_val = HashMap::with_capacity(module.ddg_ranks.len());
    for entry in &module.ddg_ranks {
        if rank_by_val
            .insert(entry.value, entry.version_rank)
            .is_some()
        {
            return false;
        }
    }
    let mut dw_by_id = HashMap::with_capacity(cert.disjoint_witnesses.len());
    for w in &cert.disjoint_witnesses {
        if dw_by_id.insert(w.witness_id, w).is_some() || !verify_disjoint_write_lean(module, w) {
            return false;
        }
    }
    let mut hp_by_id = HashMap::with_capacity(cert.hyperplane_witnesses.len());
    for w in &cert.hyperplane_witnesses {
        if hp_by_id.insert(w.schedule_id, w).is_some() || !verify_hyperplane_lean(w) {
            return false;
        }
    }
    verify_ddg_edges(module, &rank_by_val, &dw_by_id, &hp_by_id)
}

struct TraceFixture {
    module: ZirModule,
    interner: Interner,
    cert: TraceOrderCert,
}

impl TraceFixture {
    fn check(&self, label: &str, m: &ZirModule, cert: &TraceOrderCert, exp: bool) {
        let lean_ok = lean_verify_trace_order_cert(m, &self.interner, cert);
        let rust_res = verify_trace_order_cert(m, cert, &self.interner);
        let rust_ok = rust_res.is_ok();
        assert_eq!(
            lean_ok, rust_ok,
            "[{label}] Lean/Rust TraceOrder divergence: lean={lean_ok}, rust={rust_res:?}"
        );
        assert_eq!(
            lean_ok, exp,
            "[{label}] expected={exp}, got lean={lean_ok}, rust={rust_res:?}"
        );
        if rust_ok {
            let bytes = encode_trace_order_cert(cert);
            let decoded = decode_trace_order_cert(&bytes);
            assert!(
                decoded.is_ok(),
                "decode_trace_order_cert failed: {decoded:?}"
            );
            let Ok(decoded) = decoded else {
                return;
            };
            assert_eq!(
                lean_verify_trace_order_cert(m, &self.interner, &decoded),
                verify_trace_order_cert(m, &decoded, &self.interner).is_ok(),
                "[{label}] post-codec parity mismatch"
            );
        }
    }

    fn check_cert(&self, label: &str, cert: &TraceOrderCert, exp: bool) {
        self.check(label, &self.module, cert, exp);
    }
}

fn rk(val: ValueId, src: Option<ValueId>, rank: DdgEdgeRank, e: u64, s: u64) -> ValueDdgRank {
    ValueDdgRank::new(val, src, rank, VersionRank::new(e, s))
}

fn build_valid_trace_fixture() -> Result<TraceFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let any_f = EdgeFact::typed(ZirType::Unknown);

    let (_, body, p) = b.begin_function(
        interner.intern("trace_oracle_fn"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (_, k0) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, k4) = b.emit_const(body, ConstVal::Int(Int::from(4)), int_f.clone(), sp)?;
    let (_, k9) = b.emit_const(body, ConstVal::Int(Int::from(9)), int_f.clone(), sp)?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, t1) = b.emit_const(tb, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, tnext) = b.emit_prim(tb, PrimOp::Add, &[tp[0], t1], int_f.clone(), sp)?;
    let (_, tcont) = b.emit_prim(tb, PrimOp::Lt, &[tp[0], tp[1]], bool_f, sp)?;
    b.set_region_results(tb, &[tcont, tnext, tp[1]])?;
    let (_, tout) = b.emit_theta(body, tb, &[k0, k9], &[int_f.clone(), int_f.clone()], sp)?;
    let v_loop = tout[0];
    let (_, v_add) = b.emit_prim(body, PrimOp::Add, &[p[0], k4], int_f.clone(), sp)?;
    let (_, m0) = b.emit_prim(body, PrimOp::MapMake, &[], any_f.clone(), sp)?;
    let (_, m1) = b.emit_prim(body, PrimOp::MapSet, &[m0, k0, v_add], any_f.clone(), sp)?;
    let (_, m2) = b.emit_prim(body, PrimOp::MapSet, &[m1, k4, v_add], any_f.clone(), sp)?;
    let (_, m3) = b.emit_prim(body, PrimOp::MapSet, &[m2, k9, v_add], any_f, sp)?;
    let (_, v_mul) = b.emit_prim(body, PrimOp::Mul, &[v_loop, k9], int_f, sp)?;
    b.set_region_results(body, &[v_mul])?;

    let mut module = b.finish();
    module.ddg_ranks = vec![
        rk(p[0], None, DdgEdgeRank::Tier1Static, 0, 0),
        rk(k0, None, DdgEdgeRank::Tier1Static, 0, 1),
        rk(k4, None, DdgEdgeRank::Tier1Static, 0, 2),
        rk(k9, None, DdgEdgeRank::Tier1Static, 0, 3),
        rk(
            v_add,
            Some(k4),
            DdgEdgeRank::Tier2VersionedRead { ver_epoch: 0 },
            1,
            0,
        ),
        rk(m0, None, DdgEdgeRank::Tier1Static, 1, 1),
        rk(m1, Some(v_add), DdgEdgeRank::Tier1Static, 1, 2),
        rk(m2, Some(m1), DdgEdgeRank::Tier1Static, 1, 3),
        rk(
            m3,
            Some(m2),
            DdgEdgeRank::Tier2DisjointWrite { witness_id: 7 },
            1,
            4,
        ),
        rk(v_loop, Some(m3), DdgEdgeRank::Tier1Static, 2, 0),
        rk(
            v_mul,
            Some(v_loop),
            DdgEdgeRank::Tier3Hyperplane { schedule_id: 11 },
            2,
            1,
        ),
        rk(tp[0], Some(k0), DdgEdgeRank::Tier1Static, 1, 5),
        rk(tp[1], Some(k9), DdgEdgeRank::Tier1Static, 1, 6),
        rk(t1, None, DdgEdgeRank::Tier1Static, 1, 7),
        rk(tnext, Some(tp[0]), DdgEdgeRank::Tier1Static, 1, 8),
        rk(tcont, Some(tp[1]), DdgEdgeRank::Tier1Static, 1, 9),
    ];

    let alpha = alpha_hash_module(&module, &interner)?;
    let cert = TraceOrderCert::new_with_bindings(
        alpha,
        vec![DisjointWriteWitness {
            witness_id: 7,
            target_value: m3,
            region: body,
            partition_keys: vec![0, 4, 9],
        }],
        vec![HyperplaneWitness {
            schedule_id: 11,
            target_value: v_mul,
            region: body,
            normal: vec![1, 2],
            deps: vec![vec![1, 0], vec![0, 1], vec![-1, 1]],
        }],
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    Ok(TraceFixture {
        module,
        interner,
        cert,
    })
}

fn resign(cert: &mut TraceOrderCert) {
    cert.cert_digest = compute_trace_order_cert_digest(cert);
}

fn run_module_mutations(base: &TraceFixture) -> Result<usize, Box<dyn Error>> {
    let mut m_rank = base.module.clone();
    m_rank.ddg_ranks[10].version_rank = VersionRank::new(1, 0);
    let mut c_rank = base.cert.clone();
    c_rank.module_alpha_hash = alpha_hash_module(&m_rank, &base.interner)?;
    resign(&mut c_rank);
    base.check("t_mut_bad_rank", &m_rank, &c_rank, false);

    let mut m_vr = base.module.clone();
    m_vr.ddg_ranks[4].edge_rank = DdgEdgeRank::Tier2VersionedRead { ver_epoch: 5 };
    let mut c_vr = base.cert.clone();
    c_vr.module_alpha_hash = alpha_hash_module(&m_vr, &base.interner)?;
    resign(&mut c_vr);
    base.check("t_mut_versioned_read_epoch", &m_vr, &c_vr, false);

    let mut m_empty = base.module.clone();
    m_empty.ddg_ranks.clear();
    let mut c_empty = base.cert.clone();
    c_empty.module_alpha_hash = alpha_hash_module(&m_empty, &base.interner)?;
    resign(&mut c_empty);
    base.check("t_mut_empty_ddg_ranks", &m_empty, &c_empty, false);

    Ok(3)
}

fn run_cert_mutations(base: &TraceFixture) -> usize {
    let mut c_dup = base.cert.clone();
    c_dup.disjoint_witnesses[0].partition_keys = vec![0, 4, 4];
    resign(&mut c_dup);
    base.check_cert("t_mut_dw_duplicate_key", &c_dup, false);

    let mut c_fake = base.cert.clone();
    c_fake.disjoint_witnesses[0].partition_keys = vec![0, 4, 99];
    resign(&mut c_fake);
    base.check_cert("t_mut_dw_ungrounded_key", &c_fake, false);

    let mut c_miss = base.cert.clone();
    c_miss.disjoint_witnesses.clear();
    resign(&mut c_miss);
    base.check_cert("t_mut_dw_missing", &c_miss, false);

    let mut c_zero = base.cert.clone();
    c_zero.hyperplane_witnesses[0].deps.push(vec![-2, 1]);
    resign(&mut c_zero);
    base.check_cert("t_mut_hp_zero_dot", &c_zero, false);

    let mut c_empty = base.cert.clone();
    c_empty.hyperplane_witnesses[0].normal.clear();
    resign(&mut c_empty);
    base.check_cert("t_mut_hp_empty_normal", &c_empty, false);

    let mut c_dim = base.cert.clone();
    c_dim.hyperplane_witnesses[0].deps[0] = vec![1, 0, 1];
    resign(&mut c_dim);
    base.check_cert("t_mut_hp_dim_mismatch", &c_dim, false);

    let mut c_dig = base.cert.clone();
    let mut bytes = *c_dig.cert_digest.as_bytes();
    bytes[0] ^= 0xFF;
    c_dig.cert_digest = zed_hash::Digest::from_bytes(bytes);
    base.check_cert("t_mut_bad_digest", &c_dig, false);

    let mut c_alpha = base.cert.clone();
    let mut abytes = *c_alpha.module_alpha_hash.as_bytes();
    abytes[0] ^= 0x55;
    c_alpha.module_alpha_hash = zed_hash::Digest::from_bytes(abytes);
    resign(&mut c_alpha);
    base.check_cert("t_mut_bad_alpha_hash", &c_alpha, false);

    let mut c_min = base.cert.clone();
    c_min.hyperplane_witnesses[0].normal = vec![i64::MIN];
    c_min.hyperplane_witnesses[0].deps = vec![vec![-1]];
    resign(&mut c_min);
    base.check_cert("t_valid_i64_min_dot", &c_min, true);

    9
}

/// Runs the valid Tier 1-3 TraceOrder fixture plus 12 adversarial tamper
/// mutations and overflow-safe boundary checks.
pub fn run_trace_order_differential_suite() -> Result<usize, Box<dyn Error>> {
    let base = build_valid_trace_fixture()?;
    base.check_cert("t_valid_baseline", &base.cert, true);
    let m_cnt = run_module_mutations(&base)?;
    let c_cnt = run_cert_mutations(&base);
    Ok(1 + m_cnt + c_cnt)
}
