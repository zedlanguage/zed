//! Independent tiny-TCB certificate verifier for Mutual Tail-Call SCC
//! Contification (`Wave O2-A`, `zed-opt::contify_scc`).
//!
//! Strictly TCB-isolated: depends ONLY on Layer-0/1 primitives (`zed-ds`,
//! `zed-hash`, `zed-intern`, `zed-zir`) and NEVER on `zed-opt` or `zed-codegen`.
//! Re-validates structural ZIR invariants, α-invariant BLAKE3 digests, SCC
//! strong connectivity in `before`, preservation of function signatures,
//! presence of the fused `Theta` loop, and absence of remaining intra-SCC tail
//! `Apply` edges in `after`.

#![forbid(unsafe_code)]

use crate::contify_scc_preserve::{RegionEquivScratch, verify_region_equiv};
use thiserror::Error;
use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{Digest, Domain, FastHashSet, Hasher};
use zed_intern::Interner;
use zed_zir::{
    ApplyTarget, FuncId, NodeId, NodeKind, Region, RegionId, ValueId, ZirError, ZirModule,
    alpha_hash_module, validate_module,
};

use crate::Grade;

/// Domain-separation version tag for [`ContifySccCert`] BLAKE3 commitments.
pub const CONTIFY_SCC_CERT_HASH_TAG: &str = "zed.opt.contify_scc_cert.v1";

/// Lowering strategy applied to a mutually tail-recursive SCC.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ContifySccKind {
    /// Unconditional cycle `m_0 -> m_1 -> ... -> m_{k-1} -> m_0` fused into one
    /// straight-line `Theta` loop with zero `state_id` dispatch branch.
    DeterministicChain,
    /// General branching mutual-SCC fused into one `Theta` with `Gamma` state dispatch.
    StateMachine,
}

impl ContifySccKind {
    /// Stable single-byte discriminant for framed BLAKE3 hashing.
    #[must_use]
    pub const fn tag_byte(self) -> u8 {
        match self {
            Self::DeterministicChain => 1,
            Self::StateMachine => 2,
        }
    }
}

/// Per-SCC witness recorded inside [`ContifySccCert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContifySccGroupCert {
    /// Lowering strategy used for this SCC.
    pub kind: ContifySccKind,
    /// Primary entry function hosting (or directly invoking) the fused `Theta` loop.
    pub entry_func: FuncId,
    /// Function ID hosting the fused `Theta` loop (`entry_func` or a dedicated fused helper).
    pub fused_func: FuncId,
    /// Ordered SCC member functions (`members.len() >= 2`).
    pub members: Vec<FuncId>,
    /// Number of shared parameter slots carried by the fused `Theta` loop.
    pub shared_slot_count: u32,
    /// Result arity shared by every member of the SCC.
    pub result_count: u32,
}

/// Self-contained verifiable certificate binding `before_digest -> after_digest`
/// to every contified mutual tail-call SCC.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContifySccCert {
    /// α-invariant BLAKE3 digest of the input [`ZirModule`].
    pub before_digest: Digest,
    /// α-invariant BLAKE3 digest of the contified [`ZirModule`].
    pub after_digest: Digest,
    /// Certified SCC groups lowered in `(before -> after)`.
    pub groups: Vec<ContifySccGroupCert>,
    /// Framed `Domain::Zir` BLAKE3 commitment over `(before, after, groups)`.
    pub cert_digest: Digest,
}

/// Verified audit report returned by [`verify_contify_scc_cert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ContifySccAuditReport {
    /// Total mutual tail-call SCCs verified.
    pub groups_verified: usize,
    /// Total member functions fused across all verified SCCs.
    pub funcs_fused: usize,
    /// Deterministic-chain cycles verified.
    pub chain_cycles_verified: usize,
    /// General state-machine SCCs verified.
    pub state_machines_verified: usize,
    /// Proof grade (`Grade::Proved` on successful verification).
    pub grade: Grade,
}

/// Fail-closed error taxonomy for independent tiny-TCB [`ContifySccCert`] verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ContifySccCheckError {
    /// Input or output ZIR failed structural validation.
    #[error("invalid ZIR module during contify-scc certificate check: {0}")]
    InvalidZir(#[from] ZirError),
    /// Certificate digest or metadata commitment mismatch.
    #[error("contify-scc certificate mismatch: {reason}")]
    CertMismatch {
        /// Specific integrity check that failed.
        reason: &'static str,
    },
    /// Structural verification of `(before -> after)` failed.
    #[error("contify-scc transition mismatch: {reason}")]
    TransitionMismatch {
        /// Specific structural invariant that failed.
        reason: &'static str,
    },
}

/// Computes the framed `Domain::Zir` BLAKE3 commitment over `(before, after, groups)`.
#[must_use]
pub fn compute_contify_scc_cert_digest(
    before_digest: Digest,
    after_digest: Digest,
    groups: &[ContifySccGroupCert],
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(CONTIFY_SCC_CERT_HASH_TAG);
    h.write_bytes(before_digest.as_bytes());
    h.write_bytes(after_digest.as_bytes());
    h.write_u64(groups.len() as u64);
    for g in groups {
        h.write_bytes(&[g.kind.tag_byte()]);
        h.write_u32(g.entry_func.0);
        h.write_u32(g.fused_func.0);
        h.write_u32(g.shared_slot_count);
        h.write_u32(g.result_count);
        h.write_u64(g.members.len() as u64);
        for &m in &g.members {
            h.write_u32(m.0);
        }
    }
    h.finish()
}

/// Independently verifies `cert` against `(before -> after)` using only Layer-0/1 primitives.
///
/// # Errors
/// Returns [`ContifySccCheckError`] fail-closed if ZIR is invalid, any digest disagrees,
/// any group is not a valid mutual tail-call SCC in `before`, or any intra-SCC tail `Apply`
/// remains inside the fused `Theta` loop in `after`.
pub fn verify_contify_scc_cert(
    before: &ZirModule,
    after: &ZirModule,
    cert: &ContifySccCert,
    interner: &Interner,
) -> Result<ContifySccAuditReport, ContifySccCheckError> {
    validate_module(before)?;
    validate_module(after)?;

    let actual_before = alpha_hash_module(before, interner)?;
    if cert.before_digest != actual_before {
        return Err(cert_err("before_digest does not match input module"));
    }
    let actual_after = alpha_hash_module(after, interner)?;
    if cert.after_digest != actual_after {
        return Err(cert_err("after_digest does not match contified module"));
    }
    let expected_digest =
        compute_contify_scc_cert_digest(cert.before_digest, cert.after_digest, &cert.groups);
    if cert.cert_digest != expected_digest {
        return Err(cert_err("cert_digest commitment mismatch"));
    }

    if cert.groups.is_empty() {
        if actual_before != actual_after {
            return Err(trans_err(
                "empty contify-scc cert but module digest changed",
            ));
        }
        return Ok(ContifySccAuditReport {
            groups_verified: 0,
            funcs_fused: 0,
            chain_cycles_verified: 0,
            state_machines_verified: 0,
            grade: Grade::Proved,
        });
    }

    let mut seen_global = FastHashSet::default();
    let mut seen_fused = FastHashSet::default();
    let (mut funcs_fused, mut chain_cycles, mut state_machines) = (0usize, 0usize, 0usize);

    for group in &cert.groups {
        verify_group(before, after, group, &mut seen_global, &mut seen_fused)?;
        funcs_fused += group.members.len();
        match group.kind {
            ContifySccKind::DeterministicChain => chain_cycles += 1,
            ContifySccKind::StateMachine => state_machines += 1,
        }
    }
    verify_module_preservation(before, after, &seen_global)?;

    Ok(ContifySccAuditReport {
        groups_verified: cert.groups.len(),
        funcs_fused,
        chain_cycles_verified: chain_cycles,
        state_machines_verified: state_machines,
        grade: Grade::Proved,
    })
}

fn verify_group(
    before: &ZirModule,
    after: &ZirModule,
    group: &ContifySccGroupCert,
    seen_global: &mut FastHashSet<FuncId>,
    seen_fused: &mut FastHashSet<FuncId>,
) -> Result<(), ContifySccCheckError> {
    if group.members.len() < 2 {
        return Err(cert_err("SCC group must contain at least 2 functions"));
    }
    if !group.members.contains(&group.entry_func) {
        return Err(cert_err("entry_func is not a member of the SCC group"));
    }
    let mut member_set = FastHashSet::default();
    for &fid in &group.members {
        if !member_set.insert(fid) || !seen_global.insert(fid) {
            return Err(cert_err("duplicate FuncId in contify-scc certificate"));
        }
        if before.funcs.get(fid).is_none() || after.funcs.get(fid).is_none() {
            return Err(trans_err(
                "SCC member FuncId missing in before or after module",
            ));
        }
        if before.is_cryptosafe_func(fid) || before.is_memoized_func(fid) {
            return Err(trans_err(
                "cryptosafe or memoized function must not be contified",
            ));
        }
    }

    verify_before_scc_connectivity(before, group, &member_set)?;
    verify_after_fused_structure(before, after, group, &member_set, seen_fused)
}

fn func_body_region<'a>(
    module: &'a ZirModule,
    fid: FuncId,
    reason: &'static str,
) -> Result<(RegionId, &'a Region), ContifySccCheckError> {
    module
        .funcs
        .get(fid)
        .and_then(|f| module.regions.get(f.body).map(|r| (f.body, r)))
        .ok_or(ContifySccCheckError::TransitionMismatch { reason })
}

fn func_body_pair<'a>(
    before: &'a ZirModule,
    after: &'a ZirModule,
    fid: FuncId,
    reason: &'static str,
) -> Result<(&'a Region, &'a Region), ContifySccCheckError> {
    let b = before
        .funcs
        .get(fid)
        .and_then(|f| before.regions.get(f.body));
    let a = after.funcs.get(fid).and_then(|f| after.regions.get(f.body));
    b.zip(a)
        .ok_or(ContifySccCheckError::TransitionMismatch { reason })
}

fn verify_before_scc_connectivity(
    before: &ZirModule,
    group: &ContifySccGroupCert,
    member_set: &FastHashSet<FuncId>,
) -> Result<(), ContifySccCheckError> {
    let k = group.members.len();
    let mut gb = DiGraphBuilder::with_nodes(k);
    for (i, &fid) in group.members.iter().enumerate() {
        let (body_id, reg) =
            func_body_region(before, fid, "missing function body region in before module")?;
        if reg.results.len() != group.result_count as usize {
            return Err(cert_err(
                "SCC member result arity disagrees with cert.result_count",
            ));
        }
        let callees = collect_tail_direct_callees(before, body_id);
        for callee in callees {
            if member_set.contains(&callee)
                && let Some(j) = group.members.iter().position(|&m| m == callee)
            {
                gb.add_edge(
                    DsNodeId(u32::try_from(i).unwrap_or(u32::MAX)),
                    DsNodeId(u32::try_from(j).unwrap_or(u32::MAX)),
                );
            }
        }
    }
    let sccs = tarjan_scc(&gb.build());
    if sccs.components.len() != 1 || sccs.components[0].len() != k {
        return Err(trans_err(
            "certified group is not a strongly connected tail-call SCC in before",
        ));
    }
    Ok(())
}

fn verify_after_fused_structure(
    before: &ZirModule,
    after: &ZirModule,
    group: &ContifySccGroupCert,
    member_set: &FastHashSet<FuncId>,
    seen_fused: &mut FastHashSet<FuncId>,
) -> Result<(), ContifySccCheckError> {
    if !seen_fused.insert(group.fused_func) {
        return Err(cert_err("duplicate fused_func across contify-scc groups"));
    }
    if !member_set.contains(&group.fused_func) && before.funcs.get(group.fused_func).is_some() {
        return Err(trans_err(
            "fused_func points to an unrelated pre-existing function",
        ));
    }
    let mut non_fused = member_set.clone();
    non_fused.remove(&group.fused_func);
    for &fid in &group.members {
        let (br, ar) = func_body_pair(before, after, fid, "missing body region")?;
        if let (Some(bf), Some(af)) = (before.funcs.get(fid), after.funcs.get(fid)) {
            if bf.name != af.name
                || bf.exported != af.exported
                || br.params.len() != ar.params.len()
                || br.results.len() != ar.results.len()
            {
                return Err(trans_err("SCC member signature or export changed"));
            }
            if scan_region_tree(after, af.body, &non_fused).1 > 0 {
                return Err(trans_err("intra-SCC Apply remains in SCC member"));
            }
        }
    }
    let Some(fused_def) = after.funcs.get(group.fused_func) else {
        return Err(trans_err("fused_func missing in after module"));
    };
    let (theta_count, intra_scc_applies) = scan_region_tree(after, fused_def.body, member_set);
    if theta_count == 0 {
        return Err(trans_err(
            "fused_func does not contain a synthesized Theta loop",
        ));
    }
    if intra_scc_applies > 0 {
        return Err(trans_err("intra-SCC Apply nodes remain inside fused_func"));
    }
    Ok(())
}

fn collect_tail_direct_callees(module: &ZirModule, root: RegionId) -> Vec<FuncId> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        if let Some(tail_nid) = find_tail_producer(module, rid, &reg.results)
            && let Some(node) = module.nodes.get(tail_nid)
        {
            match node.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } => out.push(callee),
                NodeKind::Gamma { branches } => {
                    for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                        stack.push(br);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

fn find_tail_producer(module: &ZirModule, rid: RegionId, results: &[ValueId]) -> Option<NodeId> {
    let first = *results.first()?;
    let def = module.values.get(first)?;
    if def.region != rid {
        return None;
    }
    let zed_zir::ValueOrigin::NodeOutput { node, .. } = def.origin else {
        return None;
    };
    let outs = module.node_outputs(node)?;
    if outs == results { Some(node) } else { None }
}

fn scan_region_tree(
    module: &ZirModule,
    root: RegionId,
    member_set: &FastHashSet<FuncId>,
) -> (usize, usize) {
    let mut thetas = 0usize;
    let mut intra_applies = 0usize;
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Theta { body } => {
                    thetas += 1;
                    stack.push(body);
                }
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::DagSchedule {
                    chunks: branches, ..
                } => {
                    for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                        stack.push(br);
                    }
                }
                NodeKind::Lambda { body, .. } => stack.push(body),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for arm in module.else_arms(arms).unwrap_or(&[]) {
                        stack.push(arm.handler);
                    }
                    if let Some(d) = default_arm {
                        stack.push(d);
                    }
                }
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } if member_set.contains(&callee) => {
                    intra_applies += 1;
                }
                _ => {}
            }
        }
    }
    (thetas, intra_applies)
}

fn verify_module_preservation(
    before: &ZirModule,
    after: &ZirModule,
    seen_global: &FastHashSet<FuncId>,
) -> Result<(), ContifySccCheckError> {
    if before.entry != after.entry
        || before.cryptosafe_funcs != after.cryptosafe_funcs
        || before.memoized_funcs != after.memoized_funcs
    {
        return Err(trans_err(
            "module entry or security/memo metadata changed during contify-scc",
        ));
    }
    if after.funcs.len() < before.funcs.len() {
        return Err(trans_err("functions dropped during contify-scc"));
    }
    let mut scratch = RegionEquivScratch::new(before.values.len());
    for ((fid, bf), (_, af)) in before
        .funcs
        .iter_enumerated()
        .zip(after.funcs.iter_enumerated())
    {
        if seen_global.contains(&fid) {
            continue;
        }
        let (breg, areg) = func_body_pair(before, after, fid, "non-SCC function body missing")?;
        if bf.name != af.name
            || bf.exported != af.exported
            || breg.params.len() != areg.params.len()
            || breg.results.len() != areg.results.len()
        {
            return Err(trans_err(
                "non-SCC function signature or export changed during contify-scc",
            ));
        }
        verify_region_equiv(before, after, bf.body, af.body, &mut scratch)?;
    }
    Ok(())
}

fn trans_err(reason: &'static str) -> ContifySccCheckError {
    ContifySccCheckError::TransitionMismatch { reason }
}

fn cert_err(reason: &'static str) -> ContifySccCheckError {
    ContifySccCheckError::CertMismatch { reason }
}
