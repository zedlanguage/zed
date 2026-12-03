//! Content-addressed BLAKE3 PE memo table (`PeCache`), canonical constant
//! hashing, and transitive-dependency staged evaluation lookup.

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_syntax::ast::ExprId;
use zed_zir::ConstVal;

use crate::StageLimits;
use crate::eval_r1::PeEvalOutcome;

/// Content-addressed BLAKE3 memo table preventing duplicate PE executions.
#[derive(Clone, Debug, Default)]
pub struct PeCache {
    entries: FastHashMap<Digest, PeEvalOutcome>,
    /// Number of cache lookups satisfied without re-evaluating.
    pub hits: usize,
    /// Number of cache misses that executed evaluation.
    pub misses: usize,
}

impl PeCache {
    /// Creates an empty memo table.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Computes a deterministic domain-separated BLAKE3 content key for `(expr, deps)`.
    #[must_use]
    pub fn key_for_expr(expr: ExprId, deps: &[(DefId, &ConstVal)]) -> Digest {
        let mut h = Hasher::new(Domain::Value);
        h.write_u32(expr.0);
        for (def, val) in deps {
            h.write_u32(def.0);
            hash_const_val(&mut h, val, None);
        }
        h.finish()
    }

    /// Computes a deterministic domain-separated BLAKE3 content key for a pure
    /// function call `(callee, args)` independent of call-site `ExprId`.
    #[must_use]
    pub fn key_for_call(callee: DefId, args: &[ConstVal], interner: Option<&Interner>) -> Digest {
        let mut h = Hasher::new(Domain::Value);
        h.write_tag(0x43);
        h.write_u32(callee.0);
        h.write_u64(args.len() as u64);
        for arg in args {
            hash_const_val(&mut h, arg, interner);
        }
        h.finish()
    }

    /// Computes a canonical BLAKE3 content key for a staged pure call
    /// `(callee, args)` across distinct call-site `ExprId`s, incorporating
    /// callee transitive dependency state and configured [`StageLimits`].
    #[must_use]
    pub(crate) fn key_for_staged_call(
        callee: DefId,
        callee_name: Option<&str>,
        args: &[ConstVal],
        env_digest: Digest,
        limits: StageLimits,
        interner: &Interner,
    ) -> Digest {
        let mut h = Hasher::new(Domain::Value);
        h.write_tag(0x44);
        hash_def_identity(&mut h, callee, callee_name);
        h.write_bytes(env_digest.as_bytes());
        h.write_u64(limits.work_limit);
        h.write_u64(limits.mem_limit_bytes as u64);
        h.write_u64(args.len() as u64);
        for arg in args {
            hash_const_val(&mut h, arg, Some(interner));
        }
        h.finish()
    }

    /// Computes a canonical BLAKE3 content key for staged evaluation incorporating
    /// direct and transitive constant dependencies, active pure callee state,
    /// configured [`StageLimits`], and canonical interned symbol spellings.
    #[must_use]
    pub(crate) fn key_for_staged_eval(
        expr: ExprId,
        deps: &[(DefId, Option<&str>, Option<&ConstVal>)],
        callees: &[(DefId, Option<&str>, bool, Option<&ConstVal>)],
        limits: StageLimits,
        interner: &Interner,
    ) -> Digest {
        let mut h = Hasher::new(Domain::Value);
        h.write_tag(0x53);
        h.write_u32(expr.0);
        h.write_u64(limits.work_limit);
        h.write_u64(limits.mem_limit_bytes as u64);
        h.write_u64(deps.len() as u64);
        for &(def, name, val) in deps {
            hash_def_identity(&mut h, def, name);
            hash_opt_const(&mut h, val, interner);
        }
        h.write_u64(callees.len() as u64);
        for &(def, name, is_active, zval) in callees {
            hash_def_identity(&mut h, def, name);
            h.write_bool(is_active);
            hash_opt_const(&mut h, zval, interner);
        }
        h.finish()
    }

    /// Looks up a cached PE outcome by content digest.
    pub fn get(&mut self, key: &Digest) -> Option<PeEvalOutcome> {
        if let Some(v) = self.entries.get(key) {
            self.hits += 1;
            Some(v.clone())
        } else {
            self.misses += 1;
            None
        }
    }

    /// Inserts a settled PE outcome into the cache.
    pub fn insert(&mut self, key: Digest, outcome: PeEvalOutcome) {
        self.entries.insert(key, outcome);
    }
}

pub(crate) fn hash_def_identity(h: &mut Hasher, def: DefId, name: Option<&str>) {
    h.write_u32(def.0);
    if let Some(s) = name {
        h.write_tag(1);
        h.write_str(s);
    } else {
        h.write_tag(0);
    }
}

pub(crate) fn hash_opt_const(h: &mut Hasher, val: Option<&ConstVal>, interner: &Interner) {
    if let Some(v) = val {
        h.write_tag(1);
        hash_const_val(h, v, Some(interner));
    } else {
        h.write_tag(0);
    }
}

pub(crate) fn hash_const_val(h: &mut Hasher, val: &ConstVal, interner: Option<&Interner>) {
    match val {
        ConstVal::Unit => h.write_tag(0),
        ConstVal::Bool(b) => {
            h.write_tag(1);
            h.write_bool(*b);
        }
        ConstVal::Int(n) => {
            h.write_tag(2);
            hash_int_canonical(h, n);
        }
        ConstVal::Rat(r) => {
            h.write_tag(3);
            hash_int_canonical(h, &r.num());
            hash_int_canonical(h, &r.den());
        }
        ConstVal::F64(f) => {
            h.write_tag(4);
            h.write_u64(f.to_bits());
        }
        ConstVal::F32(f) => {
            h.write_tag(5);
            h.write_u32(f.to_bits());
        }
        ConstVal::Str(s) => {
            h.write_tag(6);
            h.write_str(s);
        }
        ConstVal::Bytes(b) => {
            h.write_tag(7);
            h.write_bytes(b);
        }
        ConstVal::Atom(sym) => {
            h.write_tag(8);
            if let Some(text) = interner.and_then(|i| i.resolve(*sym)) {
                h.write_tag(1);
                h.write_str(text);
            } else {
                h.write_tag(0);
                h.write_u32(sym.0);
            }
        }
    }
}

fn hash_int_canonical(h: &mut Hasher, n: &Int) {
    if let Some(small) = n.as_small() {
        h.write_tag(0);
        h.write_i64(small);
    } else {
        h.write_tag(1);
        let bytes = n.to_bigint().to_signed_bytes_le();
        h.write_bytes(&bytes);
    }
}

#[cfg(test)]
mod tests {
    use zed_check::cone::KnownFacts;
    use zed_check::{CheckInputs, standard_prelude_with_collections};
    use zed_resolve::resolve_unit;
    use zed_span::FileId;
    use zed_syntax::ast::Decl;
    use zed_syntax::parse_module;

    use super::*;
    use crate::eval_memo::eval_cached_expr;
    use crate::eval_r1::{PureFnTable, ResidualReason};

    #[test]
    fn staged_pe_cache_isolates_transitive_deps_active_callees_limits_and_symbol_ids() {
        let mut interner = Interner::new();
        let src = "\
k = 40;
g() -> int = k + 2;
use_g = g();
";
        let parsed = parse_module(FileId(400), src, &mut interner);
        let prelude = standard_prelude_with_collections(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
        let inputs = CheckInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            source: Some(src),
        };
        let k_def = resolved.decl_def(parsed.top_decls[0]).expect("k def");
        let use_expr = match parsed.arena.decl(parsed.top_decls[2]) {
            Some(Decl::Bind { value, .. }) => Some(*value),
            _ => None,
        }
        .expect("use_g bind");

        let mut cache = PeCache::new();
        let mut known = KnownFacts::new();
        let mut active = PureFnTable::default();
        let default_lim = StageLimits::default();

        // 1. Before `g` is active: Impure
        assert_eq!(
            eval_cached_expr(&inputs, &known, &active, default_lim, &mut cache, use_expr),
            PeEvalOutcome::Residualized {
                reason: ResidualReason::Impure
            }
        );

        // 2. Activate `g` while transitive `k` is still unsettled: NonStaticOperand (no stale hit)
        active.register_decl(&parsed.arena, &resolved, parsed.top_decls[1]);
        assert_eq!(
            eval_cached_expr(&inputs, &known, &active, default_lim, &mut cache, use_expr),
            PeEvalOutcome::Residualized {
                reason: ResidualReason::NonStaticOperand
            }
        );

        // 3. Settle `k = 40` under tight work_limit = 2 -> WorkLimitExceeded (no stale hit)
        known.const_defs.insert(k_def, ConstVal::Int(Int::from(40)));
        let tight = StageLimits {
            work_limit: 2,
            ..default_lim
        };
        assert_eq!(
            eval_cached_expr(&inputs, &known, &active, tight, &mut cache, use_expr),
            PeEvalOutcome::Residualized {
                reason: ResidualReason::WorkLimitExceeded
            }
        );

        // 4. Same expr with relaxed limits -> Evaluated(42) (tight failure must not poison!)
        assert_eq!(
            eval_cached_expr(&inputs, &known, &active, default_lim, &mut cache, use_expr),
            PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(42)))
        );
        // 5. Repeat identical query -> genuine cache hit
        let hits_before = cache.hits;
        assert_eq!(
            eval_cached_expr(&inputs, &known, &active, default_lim, &mut cache, use_expr),
            PeEvalOutcome::Evaluated(ConstVal::Int(Int::from(42)))
        );
        assert_eq!(cache.hits, hits_before + 1);

        // 6. Canonical atom symbol hashing across shifted interners
        let mut i1 = Interner::new();
        let ok1 = ConstVal::Atom(i1.intern("ok"));
        let err1 = ConstVal::Atom(i1.intern("err"));
        let mut i2 = Interner::new();
        let _ = i2.intern("unrelated_shift_0");
        let _ = i2.intern("unrelated_shift_1");
        let ok2 = ConstVal::Atom(i2.intern("ok"));
        assert_eq!(
            PeCache::key_for_staged_eval(
                ExprId(7),
                &[(DefId(1), Some("a"), Some(&ok1))],
                &[],
                default_lim,
                &i1,
            ),
            PeCache::key_for_staged_eval(
                ExprId(7),
                &[(DefId(1), Some("a"), Some(&ok2))],
                &[],
                default_lim,
                &i2,
            )
        );
        assert_ne!(
            PeCache::key_for_staged_eval(
                ExprId(7),
                &[(DefId(1), Some("a"), Some(&ok1))],
                &[],
                default_lim,
                &i1,
            ),
            PeCache::key_for_staged_eval(
                ExprId(7),
                &[(DefId(1), Some("a"), Some(&err1))],
                &[],
                default_lim,
                &i1,
            )
        );
    }
}
