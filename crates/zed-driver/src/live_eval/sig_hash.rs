//! Canonical BLAKE3 signature hashing over an entry function's parameter types,
//! result types, purity, port effects, and security scope (`design/05-08 §2.1`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_zir::{FuncId, Purity, ValueId, ZirModule, ZirType};

const DOM_LIVE_EVAL_SIG: &[u8] = b"zed.driver.live_eval.sig.v1";

/// Computes a deterministic, interning-order-independent BLAKE3 signature hash
/// for `entry` in `module` (invariant under body-only edits, sensitive to ABI,
/// type, effect, port, and `@cryptosafe` changes).
pub(crate) fn compute_entry_sig_hash(
    module: &ZirModule,
    entry: FuncId,
    used_ports: &BTreeSet<String>,
    uses_secret: bool,
    interner: &Interner,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_bytes(DOM_LIVE_EVAL_SIG);
    h.write_u8(u8::from(uses_secret));
    h.write_u64(used_ports.len() as u64);
    for port in used_ports {
        write_str(&mut h, port);
    }
    if let Some(reg) = module
        .funcs
        .get(entry)
        .and_then(|f| module.regions.get(f.body))
    {
        h.write_u64(reg.params.len() as u64);
        for &vid in &reg.params {
            hash_edge_sig(&mut h, module, vid, interner);
        }
        h.write_u64(reg.results.len() as u64);
        for &vid in &reg.results {
            hash_edge_sig(&mut h, module, vid, interner);
        }
    }
    h.finish()
}

fn hash_edge_sig(h: &mut Hasher, module: &ZirModule, vid: ValueId, interner: &Interner) {
    let Some(fact) = module.edge_fact(vid) else {
        h.write_u8(255);
        return;
    };
    let p_tag = match fact.purity {
        Purity::Pure => 0u8,
        Purity::ReadOnly => 1,
        Purity::Impure => 2,
    };
    h.write_u8(p_tag);
    hash_zir_type_iter(h, &fact.ty, interner);
}

fn hash_zir_type_iter(h: &mut Hasher, root: &ZirType, interner: &Interner) {
    let mut stack = vec![root];
    while let Some(ty) = stack.pop() {
        h.write_u8(zir_type_discriminant(ty));
        match ty {
            ZirType::Atom(Some(sym)) | ZirType::State(sym) => {
                write_str(h, interner.resolve(*sym).unwrap_or(""));
            }
            ZirType::Tuple(xs) | ZirType::Union(xs) => {
                h.write_u64(xs.len() as u64);
                for sub in xs.iter().rev() {
                    stack.push(sub);
                }
            }
            ZirType::Record(fields) => {
                h.write_u64(fields.len() as u64);
                for (sym, sub) in fields.iter().rev() {
                    write_str(h, interner.resolve(*sym).unwrap_or(""));
                    stack.push(sub);
                }
            }
            ZirType::Array(inner) | ZirType::Set(inner) | ZirType::Range(inner) => {
                stack.push(inner);
            }
            ZirType::Map(k, v) => {
                stack.push(v);
                stack.push(k);
            }
            ZirType::Function { params, results } => {
                h.write_u64(params.len() as u64);
                h.write_u64(results.len() as u64);
                for r in results.iter().rev() {
                    stack.push(r);
                }
                for p in params.iter().rev() {
                    stack.push(p);
                }
            }
            _ => {}
        }
    }
}

const fn zir_type_discriminant(ty: &ZirType) -> u8 {
    match ty {
        ZirType::Unknown => 0,
        ZirType::Unit => 1,
        ZirType::Bool => 2,
        ZirType::Int => 3,
        ZirType::Rat => 4,
        ZirType::F64 => 5,
        ZirType::F32 => 6,
        ZirType::Str => 7,
        ZirType::Bytes => 8,
        ZirType::Atom(_) => 9,
        ZirType::State(_) => 10,
        ZirType::Tuple(_) => 11,
        ZirType::Record(_) => 12,
        ZirType::Array(_) => 13,
        ZirType::Map(_, _) => 14,
        ZirType::Set(_) => 15,
        ZirType::Range(_) => 16,
        ZirType::Function { .. } => 17,
        ZirType::Union(_) => 18,
    }
}

fn write_str(h: &mut Hasher, s: &str) {
    h.write_u64(s.len() as u64);
    h.write_bytes(s.as_bytes());
}
