//! Real Zed source compilation, ZIR validation, α-invariant signature hashing,
//! and static callee/external-effect extraction (`design/05-08 §2.2`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_hash::{Digest, Hasher};
use zed_intern::Interner;
use zed_rt::PortCaps;
use zed_stage::extract_staged_bta_seeds;
use zed_stage::rt_compile::InputTaint;
use zed_syntax::SyntaxMode;
use zed_zir::hash::hash_type;
use zed_zir::{
    ApplyTarget, FuncId, NodeKind, PortOp, RegionId, ValueId, ZirModule, validate_module,
};

use crate::live_eval::VerifiedZirArtifact;
use crate::live_eval::verify::build_artifact_from_compiled_unit;
use crate::live_patch::code_table::FnPatchSpec;
use crate::live_patch::types::{CodeTier, LivePatchCap, LivePatchError, compute_sig_hash};
use crate::live_patch::wx_bridge::map_eval_err;
use crate::live_patch::zir_hash::compute_local_func_alpha_hash;
use crate::prelude::PRELUDE_MANGLE_PREFIX;
use crate::{CompileConfig, CompiledUnit, DiagFormat, compile_source_with_mode};

/// One extracted function entry from a real compiled Zed source unit.
pub(crate) struct ExtractedFnEntry {
    pub(crate) spec: FnPatchSpec,
    pub(crate) callee_names: Vec<String>,
    pub(crate) func_id: FuncId,
}

/// Real compiled Zed source unit with extracted per-function reactive specs and
/// lazy [`VerifiedZirArtifact`] construction (only for functions that actually change).
pub(crate) struct ExtractedSourceModule {
    pub(crate) unit_name: String,
    pub(crate) unit: CompiledUnit,
    pub(crate) entries: Vec<ExtractedFnEntry>,
}

impl ExtractedSourceModule {
    /// Compiles `source` under `mode` (`Legacy` or `DotAssign`), validates ZIR and
    /// `#secret`/`@cryptosafe`/`#untrusted` security boundaries, and extracts per-function specs.
    pub(crate) fn extract_with_mode(
        cap: &LivePatchCap,
        unit_name: &str,
        source: &str,
        mode: SyntaxMode,
    ) -> Result<Self, LivePatchError> {
        let unit = match compile_source_with_mode(unit_name, source, CompileConfig::default(), mode)
        {
            Ok(unit) => unit,
            Err(e) => return Err(LivePatchError::CompileError(e.to_string())),
        };
        if unit.has_errors() {
            return Err(LivePatchError::CompileError(
                unit.render_diagnostics(DiagFormat::Plain),
            ));
        }
        let seeds = extract_staged_bta_seeds(&unit.staged, &unit.interner);
        let uses_secret = !seeds.cryptosafe_funcs.is_empty()
            || !seeds.secret_params.is_empty()
            || !seeds.secret_values.is_empty();
        let inferred_taint =
            if !seeds.untrusted_params.is_empty() || !seeds.untrusted_values.is_empty() {
                InputTaint::Untrusted
            } else {
                InputTaint::Clean
            };
        let effective_taint = cap.source_taint.max(inferred_taint);
        if effective_taint == InputTaint::Untrusted && uses_secret {
            return Err(LivePatchError::CapabilityDenied {
                reason: "#untrusted live patch forbidden from accessing #secret or @cryptosafe"
                    .to_owned(),
            });
        }
        if uses_secret && !cap.allow_secret_access {
            return Err(LivePatchError::CapabilityDenied {
                reason: "LivePatchCap does not authorize #secret or @cryptosafe functions"
                    .to_owned(),
            });
        }
        let Some(elab) = unit.elaborated() else {
            return Err(LivePatchError::CompileError("missing ZIR".to_owned()));
        };
        let pairs = extract_validated_zir_specs(unit_name, &elab.module, &unit.interner)?;
        let entries = pairs
            .into_iter()
            .zip(elab.module.funcs.iter_enumerated())
            .filter(|((spec, _), _)| !spec.name.starts_with(PRELUDE_MANGLE_PREFIX))
            .map(|((spec, callee_names), (func_id, _))| ExtractedFnEntry {
                spec,
                callee_names,
                func_id,
            })
            .collect();
        Ok(Self {
            unit_name: unit_name.to_owned(),
            unit,
            entries,
        })
    }

    /// Lazily verifies & materializes a [`VerifiedZirArtifact`] for one changed `func_id`.
    pub(crate) fn build_verified_artifact(
        &self,
        cap: &LivePatchCap,
        func_id: FuncId,
        name: &str,
    ) -> Result<VerifiedZirArtifact, LivePatchError> {
        let eval_cap = cap.to_eval_patch_cap();
        build_artifact_from_compiled_unit(eval_cap.eval_cap(), &self.unit, func_id)
            .map_err(|e| map_eval_err(name, e))
    }
}

/// Compiles real Zed source (`SyntaxMode::DotAssign`) through `zed-driver`, validates ZIR,
/// and extracts canonical per-function [`FnPatchSpec`]s.
pub fn extract_zed_module_fn_specs(
    unit_name: &str,
    source: &str,
) -> Result<Vec<FnPatchSpec>, LivePatchError> {
    extract_zed_module_fn_specs_with_mode(unit_name, source, SyntaxMode::DotAssign)
}

/// Compiles real Zed source under explicit [`SyntaxMode`] (`Legacy` or `DotAssign`),
/// validates ZIR, and extracts canonical per-function [`FnPatchSpec`]s.
pub fn extract_zed_module_fn_specs_with_mode(
    unit_name: &str,
    source: &str,
    mode: SyntaxMode,
) -> Result<Vec<FnPatchSpec>, LivePatchError> {
    let unit = match compile_source_with_mode(unit_name, source, CompileConfig::default(), mode) {
        Ok(unit) => unit,
        Err(e) => return Err(LivePatchError::CompileError(e.to_string())),
    };
    if unit.has_errors() {
        return Err(LivePatchError::CompileError(
            unit.render_diagnostics(DiagFormat::Plain),
        ));
    }
    let Some(elab) = unit.elaborated() else {
        return Err(LivePatchError::CompileError("missing ZIR".to_owned()));
    };
    let pairs = extract_validated_zir_specs(unit_name, &elab.module, &unit.interner)?;
    Ok(pairs
        .into_iter()
        .map(|(spec, _)| spec)
        .filter(|spec| !spec.name.starts_with(PRELUDE_MANGLE_PREFIX))
        .collect())
}

pub(crate) fn extract_validated_zir_specs(
    unit_name: &str,
    module: &ZirModule,
    interner: &Interner,
) -> Result<Vec<(FnPatchSpec, Vec<String>)>, LivePatchError> {
    if let Err(e) = validate_module(module) {
        return Err(LivePatchError::InvalidZir {
            name: unit_name.to_owned(),
            reason: e.to_string(),
        });
    }
    let func_names: Vec<String> = module
        .funcs
        .iter_enumerated()
        .map(|(_, f)| interner.resolve(f.name).unwrap_or("<anon>").to_owned())
        .collect();
    let mut func_sig_hashes = Vec::with_capacity(func_names.len());
    let mut meta = Vec::with_capacity(func_names.len());
    for (idx, (_, func)) in module.funcs.iter_enumerated().enumerate() {
        let name = &func_names[idx];
        let Some(region) = module.regions.get(func.body) else {
            continue;
        };
        let (reads_ext, writes_ext, required_caps, callees) =
            scan_func_effects_and_callees(module, func.body, &func_names, interner)?;
        let sig_hash = compute_zir_sig_hash(
            name,
            region,
            &module.edge_facts,
            interner,
            reads_ext,
            writes_ext,
            &required_caps,
        );
        func_sig_hashes.push(sig_hash);
        meta.push((reads_ext, writes_ext, required_caps, callees));
    }
    build_fn_specs(module, interner, &func_names, &func_sig_hashes, meta)
}

fn build_fn_specs(
    module: &ZirModule,
    interner: &Interner,
    func_names: &[String],
    func_sig_hashes: &[Digest],
    meta: Vec<(bool, bool, PortCaps, Vec<String>)>,
) -> Result<Vec<(FnPatchSpec, Vec<String>)>, LivePatchError> {
    let mut out = Vec::with_capacity(module.funcs.len());
    for ((idx, (_, func)), (reads_external, writes_external, required_caps, callee_names)) in
        module.funcs.iter_enumerated().enumerate().zip(meta)
    {
        let name = func_names[idx].clone();
        let sig_hash = func_sig_hashes[idx];
        let alpha_hash = compute_local_func_alpha_hash(
            module,
            interner,
            func.body,
            func_names,
            func_sig_hashes,
        )?;
        let region_nodes = module.regions.get(func.body).map_or(0, |r| r.nodes.len());
        let mut zh = Hasher::with_domain("zed.live_patch.verified_zir.v1");
        zh.write_bytes(sig_hash.as_bytes());
        zh.write_bytes(alpha_hash.as_bytes());
        let spec = FnPatchSpec {
            name,
            sig_hash,
            alpha_hash,
            verified_zir_digest: zh.finish(),
            tier: CodeTier::NativeCodePage,
            required_caps,
            reads_external,
            writes_external,
            code_bytes: region_nodes * 16 + 64,
            callees: Vec::new(),
        };
        out.push((spec, callee_names));
    }
    Ok(out)
}

pub(crate) fn scan_func_effects_and_callees(
    module: &ZirModule,
    body: RegionId,
    func_names: &[String],
    interner: &Interner,
) -> Result<(bool, bool, PortCaps, Vec<String>), LivePatchError> {
    let (mut reads, mut writes) = (false, false);
    let mut caps = PortCaps::deny_all();
    let mut callees = BTreeSet::new();
    let mut work = vec![body];
    while let Some(rid) = work.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(fid),
                } => {
                    if let Some(cname) = func_names.get(fid.0 as usize) {
                        callees.insert(cname.clone());
                    }
                }
                NodeKind::PortCall { op, port } => {
                    match op {
                        PortOp::Read => reads = true,
                        PortOp::Push => writes = true,
                        PortOp::Sync => {
                            reads = true;
                            writes = true;
                        }
                    }
                    let port_name = interner.resolve(port).unwrap_or("<unknown>");
                    match port_name {
                        "stdin" => caps.stdin = true,
                        "stdout" => caps.stdout = true,
                        "stderr" => caps.stderr = true,
                        "clock" => caps.clock = true,
                        "log" => caps.log = true,
                        other => {
                            return Err(LivePatchError::CapabilityDenied {
                                reason: format!("unmapped port `{other}`"),
                            });
                        }
                    }
                }
                kind => push_node_child_regions(module, kind, &mut work),
            }
        }
    }
    Ok((reads, writes, caps, callees.into_iter().collect()))
}

pub(super) fn classify_module_port_effects(module: &ZirModule) -> (bool, bool) {
    let (mut reads, mut writes) = (false, false);
    for node in module.nodes.as_slice() {
        if let NodeKind::PortCall { op, .. } = node.kind {
            reads |= matches!(op, PortOp::Read | PortOp::Sync);
            writes |= matches!(op, PortOp::Push | PortOp::Sync);
        }
    }
    (reads, writes)
}

fn push_node_child_regions(module: &ZirModule, kind: NodeKind, work: &mut Vec<RegionId>) {
    let span = match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => {
            work.push(body);
            return;
        }
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => branches,
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            work.push(body);
            if let Some(r) = arms.checked_range(module.else_arm_pool.len()) {
                for arm in &module.else_arm_pool[r] {
                    work.push(arm.handler);
                }
            }
            if let Some(d) = default_arm {
                work.push(d);
            }
            return;
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => return,
    };
    if let Some(r) = span.checked_range(module.region_pool.len()) {
        work.extend_from_slice(&module.region_pool[r]);
    }
}

fn compute_zir_sig_hash(
    name: &str,
    region: &zed_zir::Region,
    edge_facts: &[zed_zir::EdgeFact],
    interner: &Interner,
    reads_external: bool,
    writes_external: bool,
    caps: &PortCaps,
) -> Digest {
    let mut sh = Hasher::with_domain("zed.live_patch.zir_sig_types.v1");
    sh.write_str(name);
    hash_value_type_list(&mut sh, &region.params, edge_facts, interner);
    hash_value_type_list(&mut sh, &region.results, edge_facts, interner);
    let canon_sig = format!("{name}:{}", sh.finish());
    compute_sig_hash(&canon_sig, reads_external, writes_external, caps)
}

fn hash_value_type_list(
    h: &mut Hasher,
    vals: &[ValueId],
    edge_facts: &[zed_zir::EdgeFact],
    interner: &Interner,
) {
    h.write_u64(vals.len() as u64);
    for &vid in vals {
        if let Some(fact) = edge_facts.get(vid.0 as usize) {
            hash_type(h, &fact.ty, interner);
        }
    }
}

pub(super) fn port_caps_from_names<'a>(
    ports: impl IntoIterator<Item = &'a String>,
) -> Result<zed_rt::PortCaps, LivePatchError> {
    let mut required_caps = zed_rt::PortCaps::deny_all();
    for port in ports {
        match port.as_str() {
            "stdin" => required_caps.stdin = true,
            "stdout" => required_caps.stdout = true,
            "stderr" => required_caps.stderr = true,
            "clock" => required_caps.clock = true,
            "log" => required_caps.log = true,
            other => {
                return Err(LivePatchError::CapabilityDenied {
                    reason: format!("unmapped port `{other}`"),
                });
            }
        }
    }
    Ok(required_caps)
}
