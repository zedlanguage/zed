//! Host-target validation, argument projection/splicing, and zero-leak native
//! JIT invocation helpers for [`crate::rt_compile_jit`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_codegen::{CodegenError, JitModule, OptLevel};
use zed_intern::{Interner, SymId};
use zed_kernel::Value as KernelValue;
use zed_rt::{OwnedWord, RtContext};
use zed_stage::rt_compile::{CompileTargetSpec, RtOptLevel, StaticInput};
use zed_stage::{SpecArg, const_to_kernel_value};
use zed_zir::{FuncId, ZirModule, ZirType};

use crate::pipeline::{RunConfig, RunOutput};
use crate::rt_compile_jit::RtJitError;
use crate::value_codec::{format_word_canonical, format_word_surface, kernel_to_word};
use crate::{DriverError, check_zero_leaks, rt_err};

pub(super) fn extract_module_param_types(module: &ZirModule) -> Vec<Vec<ZirType>> {
    module
        .funcs
        .iter_enumerated()
        .map(|(_, fdef)| {
            module.regions.get(fdef.body).map_or_else(Vec::new, |r| {
                r.params
                    .iter()
                    .map(|&pv| {
                        module
                            .edge_fact(pv)
                            .map_or(ZirType::Unknown, |f| f.ty.clone())
                    })
                    .collect()
            })
        })
        .collect()
}

pub(super) fn verify_host_target(target: &CompileTargetSpec) -> Result<(), RtJitError> {
    let host = CompileTargetSpec::host_default();
    if target.arch != host.arch || target.os != host.os {
        return Err(RtJitError::TargetArchitectureMismatch {
            target_id: target.target_id.clone(),
            host_id: host.target_id,
        });
    }
    Ok(())
}

pub(super) const fn map_opt_level(level: RtOptLevel) -> OptLevel {
    match level {
        RtOptLevel::Fast => OptLevel::Fast,
        RtOptLevel::Speed => OptLevel::Speed,
    }
}

fn splice_slot_args(
    static_inputs: &[StaticInput],
    dynamic_args: &[KernelValue],
) -> (Vec<Option<KernelValue>>, Vec<KernelValue>) {
    let mut slots = Vec::with_capacity(static_inputs.len());
    let mut dyn_iter = dynamic_args.iter();
    for si in static_inputs {
        match &si.arg {
            SpecArg::Const(c) => slots.push(Some(const_to_kernel_value(c))),
            SpecArg::Dynamic | SpecArg::Refined(_) | SpecArg::Closure(_) => {
                slots.push(dyn_iter.next().cloned());
            }
        }
    }
    (slots, dyn_iter.cloned().collect())
}

pub(super) fn splice_unspecialized_args(
    static_inputs: &[StaticInput],
    dynamic_args: &[KernelValue],
) -> Vec<KernelValue> {
    let (slots, trailing) = splice_slot_args(static_inputs, dynamic_args);
    slots.into_iter().flatten().chain(trailing).collect()
}

pub(super) fn project_surviving_args(
    static_inputs: &[StaticInput],
    dynamic_args: &[KernelValue],
    surviving_params: &[usize],
) -> Vec<KernelValue> {
    let (slots, trailing) = splice_slot_args(static_inputs, dynamic_args);
    let mut projected = Vec::with_capacity(surviving_params.len());
    for &idx in surviving_params {
        let val = if idx < slots.len() {
            slots[idx].as_ref()
        } else {
            trailing.get(idx - slots.len())
        };
        if let Some(v) = val {
            projected.push(v.clone());
        }
    }
    let declared_end = static_inputs
        .len()
        .max(surviving_params.iter().copied().max().map_or(0, |m| m + 1));
    let trailing_skip = declared_end.saturating_sub(static_inputs.len());
    if let Some(extra) = trailing.get(trailing_skip..) {
        projected.extend(extra.iter().cloned());
    }
    projected
}

/// Invokes either a targeted function or the module entry inside `jit`,
/// failing closed on non-empty arguments to zero-arg entry calls and enforcing
/// `live_objects() == 0` on both success and failure paths.
pub(super) fn invoke_jit_module_inner(
    jit: &JitModule,
    func: Option<FuncId>,
    args: &[KernelValue],
    param_types: Option<&[ZirType]>,
    interner: &Interner,
    run_cfg: &RunConfig,
) -> Result<RunOutput, DriverError> {
    if func.is_none() && !args.is_empty() {
        return Err(DriverError::Codegen(CodegenError::ArityMismatch {
            func: FuncId(0),
            expected: 0,
            got: args.len(),
        }));
    }
    let mut rt = RtContext::new(run_cfg.stack_limit);
    let mut owned_args = Vec::with_capacity(args.len());
    let mut pending_err: Option<DriverError> = None;
    for (idx, arg) in args.iter().enumerate() {
        let pty = param_types.and_then(|ts| ts.get(idx));
        match kernel_to_word_for_zir_type(&mut rt, arg, pty) {
            Ok(w) => owned_args.push(w),
            Err(err) => {
                pending_err = Some(err);
                break;
            }
        }
    }
    let formatted = if let Some(err) = pending_err {
        Err(err)
    } else {
        let call_res = match func {
            Some(fid) => {
                let refs: Vec<&_> = owned_args.iter().collect();
                jit.call_func_owned(fid, &mut rt, &refs)
            }
            None => jit.call_entry_owned(&mut rt),
        };
        match call_res {
            Ok(word) => {
                let out = match word.as_ref(&rt.heap) {
                    Ok(wref) => Ok((
                        format_word_canonical(&rt, wref),
                        format_word_surface(&rt, wref, interner),
                    )),
                    Err(e) => Err(rt_err(e)),
                };
                owned_args.push(word);
                out
            }
            Err(err) => Err(DriverError::Codegen(err)),
        }
    };
    let live_objects = release_all_and_check_leaks(&mut rt, owned_args)?;
    let (canonical, surface) = formatted?;
    Ok(RunOutput {
        canonical,
        surface,
        opt_stats: jit.opt_stats(),
        live_objects,
    })
}

fn release_all_and_check_leaks(
    rt: &mut RtContext,
    words: Vec<OwnedWord>,
) -> Result<u64, DriverError> {
    for w in words {
        rt.heap.release(w).map_err(rt_err)?;
    }
    check_zero_leaks(rt)
}

fn kernel_to_word_for_zir_type(
    ctx: &mut RtContext,
    val: &KernelValue,
    ty: Option<&ZirType>,
) -> Result<OwnedWord, DriverError> {
    match val {
        KernelValue::Tuple(xs) => convert_zir_seq(ctx, xs, ty),
        KernelValue::Family(entries) => convert_zir_family(ctx, entries, ty),
        KernelValue::Record(fields) => convert_zir_record(ctx, fields, ty),
        _ => kernel_to_word(ctx, val),
    }
}

enum ZirSeqKind<'a> {
    Array(Option<&'a ZirType>),
    Tuple(Vec<Option<&'a ZirType>>),
    Ambiguous,
}

fn merge_unique_ty<'a>(slot: &mut Option<Option<&'a ZirType>>, next: &'a ZirType) {
    *slot = match *slot {
        None => Some(Some(next)),
        Some(Some(prev)) if prev == next => Some(Some(prev)),
        Some(_) => Some(None),
    };
}

fn classify_zir_seq_type(ty: Option<&ZirType>, len: usize) -> ZirSeqKind<'_> {
    let Some(root) = ty else {
        return ZirSeqKind::Ambiguous;
    };
    let (mut has_arr, mut arr_elem) = (false, None);
    let (mut has_tup, mut slots): (bool, Vec<Option<Option<&ZirType>>>) = (false, Vec::new());
    let mut saw_unknown = false;
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Union(alts) => stack.extend(alts.iter()),
            ZirType::Unknown => saw_unknown = true,
            ZirType::Array(elem) => {
                has_arr = true;
                merge_unique_ty(&mut arr_elem, elem.as_ref());
            }
            ZirType::Tuple(elems) if elems.len() == len => {
                has_tup = true;
                if slots.len() < elems.len() {
                    slots.resize(elems.len(), None);
                }
                for (slot, et) in slots.iter_mut().zip(elems.iter()) {
                    merge_unique_ty(slot, et);
                }
            }
            _ => {}
        }
    }
    if saw_unknown || (has_arr && has_tup) || (!has_arr && !has_tup) {
        ZirSeqKind::Ambiguous
    } else if has_arr {
        ZirSeqKind::Array(arr_elem.flatten())
    } else {
        ZirSeqKind::Tuple(slots.into_iter().map(Option::flatten).collect())
    }
}

fn convert_owned_items(
    ctx: &mut RtContext,
    pairs: &[(&KernelValue, Option<&ZirType>)],
) -> Result<Vec<OwnedWord>, DriverError> {
    let mut items = Vec::with_capacity(pairs.len());
    for &(v, ty) in pairs {
        match kernel_to_word_for_zir_type(ctx, v, ty) {
            Ok(w) => items.push(w),
            Err(err) => {
                release_words(ctx, items);
                return Err(err);
            }
        }
    }
    Ok(items)
}

fn convert_zir_seq(
    ctx: &mut RtContext,
    xs: &[KernelValue],
    ty: Option<&ZirType>,
) -> Result<OwnedWord, DriverError> {
    let (is_array, elem_tys) = match classify_zir_seq_type(ty, xs.len()) {
        ZirSeqKind::Array(e) => (true, vec![e; xs.len()]),
        ZirSeqKind::Tuple(es) => (false, es),
        ZirSeqKind::Ambiguous => (false, vec![None; xs.len()]),
    };
    let pairs: Vec<_> = xs.iter().zip(elem_tys).collect();
    let items = convert_owned_items(ctx, &pairs)?;
    let refs: Vec<&OwnedWord> = items.iter().collect();
    let out = if is_array {
        ctx.heap.alloc_pvec_owned(&refs)
    } else {
        ctx.heap.alloc_tuple_owned(&refs)
    };
    release_words(ctx, items);
    out.map_err(rt_err)
}

enum ZirFamilyKind<'a> {
    Set(Option<&'a ZirType>),
    Map(Option<&'a ZirType>, Option<&'a ZirType>),
    Ambiguous,
}

fn classify_zir_family_type(ty: Option<&ZirType>) -> ZirFamilyKind<'_> {
    let Some(root) = ty else {
        return ZirFamilyKind::Ambiguous;
    };
    let (mut has_set, mut set_elem) = (false, None);
    let (mut has_map, mut mk, mut mv) = (false, None, None);
    let mut saw_unknown = false;
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Union(alts) => stack.extend(alts.iter()),
            ZirType::Unknown => saw_unknown = true,
            ZirType::Set(elem) => {
                has_set = true;
                merge_unique_ty(&mut set_elem, elem.as_ref());
            }
            ZirType::Map(k, v) => {
                has_map = true;
                merge_unique_ty(&mut mk, k.as_ref());
                merge_unique_ty(&mut mv, v.as_ref());
            }
            _ => {}
        }
    }
    if saw_unknown || (has_set && has_map) || (!has_set && !has_map) {
        ZirFamilyKind::Ambiguous
    } else if has_set {
        ZirFamilyKind::Set(set_elem.flatten())
    } else {
        ZirFamilyKind::Map(mk.flatten(), mv.flatten())
    }
}

fn convert_zir_family(
    ctx: &mut RtContext,
    entries: &BTreeMap<KernelValue, KernelValue>,
    ty: Option<&ZirType>,
) -> Result<OwnedWord, DriverError> {
    match classify_zir_family_type(ty) {
        ZirFamilyKind::Set(elem_ty) => {
            let pairs: Vec<_> = entries.keys().map(|k| (k, elem_ty)).collect();
            let items = convert_owned_items(ctx, &pairs)?;
            let refs: Vec<&OwnedWord> = items.iter().collect();
            let out = ctx.heap.alloc_pset_owned(&refs);
            release_words(ctx, items);
            out.map_err(rt_err)
        }
        ZirFamilyKind::Map(k_ty, v_ty) => convert_zir_map(ctx, entries, k_ty, v_ty),
        ZirFamilyKind::Ambiguous => convert_zir_map(ctx, entries, None, None),
    }
}

fn convert_zir_map(
    ctx: &mut RtContext,
    entries: &BTreeMap<KernelValue, KernelValue>,
    k_ty: Option<&ZirType>,
    v_ty: Option<&ZirType>,
) -> Result<OwnedWord, DriverError> {
    let mut flat = Vec::with_capacity(entries.len() * 2);
    for (k, v) in entries {
        flat.push((k, k_ty));
        flat.push((v, v_ty));
    }
    let words = convert_owned_items(ctx, &flat)?;
    let refs: Vec<(&OwnedWord, &OwnedWord)> = words
        .as_chunks::<2>()
        .0
        .iter()
        .map(|[k, v]| (k, v))
        .collect();
    let out = ctx.heap.alloc_pmap_owned(&refs);
    release_words(ctx, words);
    out.map_err(rt_err)
}

fn convert_zir_record(
    ctx: &mut RtContext,
    fields: &BTreeMap<SymId, KernelValue>,
    ty: Option<&ZirType>,
) -> Result<OwnedWord, DriverError> {
    let pairs: Vec<_> = fields
        .iter()
        .map(|(&k, v)| (v, lookup_zir_record_field(ty, k)))
        .collect();
    let vals = convert_owned_items(ctx, &pairs)?;
    let refs: Vec<(u32, &OwnedWord)> = fields.keys().map(|k| k.0).zip(vals.iter()).collect();
    let out = ctx.heap.alloc_record_owned(&refs);
    release_words(ctx, vals);
    out.map_err(rt_err)
}

fn lookup_zir_record_field(ty: Option<&ZirType>, field: SymId) -> Option<&ZirType> {
    let root = ty?;
    let mut found: Option<Option<&ZirType>> = None;
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Union(alts) => stack.extend(alts.iter()),
            ZirType::Record(fs) => {
                if let Some((_, ft)) = fs.iter().find(|(s, _)| *s == field) {
                    merge_unique_ty(&mut found, ft);
                }
            }
            ZirType::Unknown => return None,
            _ => {}
        }
    }
    found.flatten()
}

fn release_words(ctx: &mut RtContext, words: Vec<OwnedWord>) {
    for w in words {
        let _ = ctx.heap.release(w);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_kernel::{Closure, TermId};
    use zed_num::Int;
    use zed_rt::DEFAULT_STACK_LIMIT;

    #[test]
    fn typed_seq_family_and_record_marshaling_cover_unions_conflicts_and_rollbacks() {
        let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
        let ai = ZirType::Array(Box::new(ZirType::Int));
        let u_same = ZirType::Union(vec![ai.clone(), ai.clone()]);
        let u_diff = ZirType::Union(vec![ai.clone(), ZirType::Array(Box::new(ZirType::Str))]);
        let u_seq = ZirType::Union(vec![ai, ZirType::Tuple(vec![ZirType::Int])]);
        let set_i = ZirType::Set(Box::new(ZirType::Int));
        let u_fam = ZirType::Union(vec![
            set_i.clone(),
            ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)),
        ]);
        let s0 = SymId(1);
        let u_rec = ZirType::Union(vec![
            ZirType::Record(vec![(s0, ZirType::Int)]),
            ZirType::Record(vec![(s0, ZirType::Bool)]),
            ZirType::Int,
        ]);
        let seq_tag = |ty| match classify_zir_seq_type(ty, 1) {
            ZirSeqKind::Array(Some(_)) => 1u8,
            ZirSeqKind::Array(None) => 2,
            ZirSeqKind::Tuple(_) => 3,
            ZirSeqKind::Ambiguous => 0,
        };
        let fam_tag = |ty| match classify_zir_family_type(ty) {
            ZirFamilyKind::Set(_) => 1u8,
            ZirFamilyKind::Map(_, _) => 2,
            ZirFamilyKind::Ambiguous => 0,
        };
        let mut ok = seq_tag(None) == 0
            && seq_tag(Some(&ZirType::Unknown)) == 0
            && seq_tag(Some(&u_seq)) == 0
            && seq_tag(Some(&u_same)) == 1
            && seq_tag(Some(&u_diff)) == 2
            && seq_tag(Some(&ZirType::Tuple(vec![ZirType::Int]))) == 3
            && fam_tag(None) == 0
            && fam_tag(Some(&ZirType::Unknown)) == 0
            && fam_tag(Some(&u_fam)) == 0
            && fam_tag(Some(&set_i)) == 1
            && fam_tag(Some(&ZirType::Map(
                Box::new(ZirType::Int),
                Box::new(ZirType::Int),
            ))) == 2
            && lookup_zir_record_field(None, s0).is_none()
            && lookup_zir_record_field(Some(&u_rec), s0).is_none()
            && lookup_zir_record_field(Some(&ZirType::Unknown), s0).is_none();
        let bad_k = KernelValue::Closure(Closure {
            params: Vec::new(),
            body: TermId(0),
            captures: BTreeMap::new(),
        });
        let bad_map = BTreeMap::from([
            (KernelValue::Int(Int::from(1)), KernelValue::Unit),
            (bad_k, KernelValue::Unit),
        ]);
        let mut errs = 0usize;
        for kv in [
            KernelValue::Tuple(vec![KernelValue::Int(Int::from(1))]),
            KernelValue::Family(BTreeMap::new()),
            KernelValue::Family(bad_map),
        ] {
            match kernel_to_word_for_zir_type(&mut rt, &kv, None) {
                Ok(ow) => _ = rt.heap.release(ow),
                Err(_) => errs += 1,
            }
        }
        let k = |n: i64| KernelValue::Int(Int::from(n));
        let proj = project_surviving_args(
            &[StaticInput::clean(SpecArg::Dynamic)],
            &[k(1), k(2), k(3)],
            &[0, 1],
        );
        ok &= errs == 1 && proj.len() == 3 && rt.heap.live_objects() == 0;
        assert!(ok);
    }
}
