//! Persistent, content-addressed pass records. A rename publishes a complete record.
#![forbid(unsafe_code)]
use anyhow::{Context, Result};
use clap::Args;
use std::{
    fs,
    path::{Path, PathBuf},
};
use zed_driver::{CompiledUnit, SyntaxMode};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::SymId;

#[derive(Default, Debug, Args)]
pub(crate) struct CacheOptions {
    /// Re-execute pure cases and refresh their saved verdicts.
    #[arg(long)]
    pub no_cache: bool,
    /// Directory containing verified verdicts (overrides ZED_VERDICT_CACHE_DIR).
    #[arg(long)]
    pub(crate) cache_dir: Option<PathBuf>,
}

pub(crate) struct Cache {
    dir: PathBuf,
    bypass: bool,
}

impl CacheOptions {
    pub fn open(&self, file: &Path) -> Cache {
        let dir = self
            .cache_dir
            .clone()
            .or_else(|| std::env::var_os("ZED_VERDICT_CACHE_DIR").map(PathBuf::from))
            .unwrap_or_else(|| {
                let root = zed_driver::discover_package_root(file).unwrap_or_else(|| {
                    if file.is_dir() {
                        file.to_path_buf()
                    } else {
                        file.parent().unwrap_or(file).to_path_buf()
                    }
                });
                root.join(".zed-cache/verdicts")
            });
        Cache {
            dir,
            bypass: self.no_cache,
        }
    }
}

impl Cache {
    pub fn read(&self, key: Digest) -> Option<(String, String)> {
        if self.bypass {
            return None;
        }
        let key = key.to_hex();
        let bytes = fs::read(self.dir.join(&key)).ok()?;
        let (saved, a, b, checksum): (String, String, String, String) =
            serde_json::from_slice(&bytes).ok()?;
        (saved == key && checksum == checksum_for(&key, &a, &b)).then_some((a, b))
    }
    pub fn write(&self, key: Digest, actual: &str, expected: &str) -> Result<()> {
        let key = key.to_hex();
        let payload =
            serde_json::to_vec(&(&key, actual, expected, checksum_for(&key, actual, expected)))?;
        Ok(zed_driver::atomic_write_file(
            &self.dir.join(key),
            &payload,
        )?)
    }

    pub fn read_mutant(
        &self,
        key: Digest,
        mem: &mut FastHashMap<Digest, MutantVerdict>,
    ) -> Option<MutantVerdict> {
        if self.bypass {
            return None;
        }
        if let Some(&verdict) = mem.get(&key) {
            return Some(verdict);
        }
        let (tag, _) = self.read(key)?;
        let verdict = MutantVerdict::from_tag(&tag)?;
        mem.insert(key, verdict);
        Some(verdict)
    }

    pub fn write_mutant(
        &self,
        key: Digest,
        verdict: MutantVerdict,
        detail: &str,
        mem: &mut FastHashMap<Digest, MutantVerdict>,
    ) -> Result<()> {
        self.write(key, verdict.as_tag(), detail)?;
        mem.insert(key, verdict);
        Ok(())
    }
}

/// Persisted outcome of evaluating one boundary mutant against a pure test suite.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum MutantVerdict {
    /// At least one selected test row or property failed on the mutant.
    Killed,
    /// All selected test rows and properties passed on the mutant.
    Survived,
    /// Caught statically by Zed's type, refinement, totality, or effect checker.
    CompileRejected,
    /// Skipped for non-compile reasons (e.g., harness build unavailable).
    Skipped,
}

impl MutantVerdict {
    pub(crate) const fn as_tag(self) -> &'static str {
        match self {
            Self::Killed => "killed",
            Self::Survived => "survived",
            Self::CompileRejected => "compile_rejected",
            Self::Skipped => "skipped",
        }
    }

    pub(crate) fn from_tag(raw: &str) -> Option<Self> {
        match raw {
            "killed" => Some(Self::Killed),
            "survived" => Some(Self::Survived),
            "compile_rejected" => Some(Self::CompileRejected),
            "skipped" => Some(Self::Skipped),
            _ => None,
        }
    }
}

/// Summary counters produced by cached mutation testing (`zedc test --mutate`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct MutantSummary {
    pub total: usize,
    pub discovered_total: usize,
    pub truncated: bool,
    pub killed: usize,
    pub survived: usize,
    pub compile_rejected: usize,
    pub skipped: usize,
    pub cached_hits: usize,
    pub jit_compiles: usize,
    pub surviving_sites: Vec<(&'static str, usize, String)>,
    pub compile_rejected_sites: Vec<(&'static str, usize, String)>,
}

impl MutantSummary {
    pub(crate) fn record(&mut self, verdict: MutantVerdict) {
        match verdict {
            MutantVerdict::Killed => self.killed += 1,
            MutantVerdict::Survived => self.survived += 1,
            MutantVerdict::CompileRejected => self.compile_rejected += 1,
            MutantVerdict::Skipped => self.skipped += 1,
        }
    }

    /// Standard runnable mutation score: `killed / (killed + survived)` (`1.0` when 0 runnable).
    pub(crate) fn mutation_score(&self) -> f64 {
        let runnable = self.killed + self.survived;
        if runnable == 0 {
            1.0
        } else {
            self.killed as f64 / runnable as f64
        }
    }

    /// Combined static + dynamic defense score: `(killed + compile_rejected) / (killed + survived + compile_rejected)`.
    pub(crate) fn effective_catch_rate(&self) -> f64 {
        let denom = self.killed + self.survived + self.compile_rejected;
        if denom == 0 {
            1.0
        } else {
            (self.killed + self.compile_rejected) as f64 / denom as f64
        }
    }
}

/// Computes the domain-separated α-invariant cache key for one compiled mutant.
pub(crate) fn mutant_verdict_key(
    mutant_zir_alpha_hash: Digest,
    test_suite_alpha_hash: Digest,
    mode: SyntaxMode,
    stack_limit: u32,
    seed: u64,
    trials: usize,
) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zedc.mutate.verdict.v1");
    h.write_str(env!("CARGO_PKG_VERSION"));
    h.write_digest(mutant_zir_alpha_hash);
    h.write_digest(test_suite_alpha_hash);
    h.write_bool(mode == SyntaxMode::DotAssign);
    h.write_u32(stack_limit);
    h.write_u64(seed);
    h.write_u64(trials as u64);
    h.finish()
}

fn checksum_for(key: &str, a: &str, b: &str) -> String {
    let mut h = Hasher::new(Domain::Cert);
    for part in [key, a, b] {
        h.write_str(part);
    }
    h.finish().to_hex()
}

pub(crate) struct UnitKeys {
    module: Digest,
    pure: FastHashMap<SymId, Digest>,
}
impl UnitKeys {
    pub fn new(unit: &CompiledUnit, mode: SyntaxMode, limit: u32) -> Result<Self> {
        let elab = unit.elaborated().context("missing checked test module")?;
        let hashes = zed_zir::hash::alpha_hash_funcs(&elab.module, &unit.interner)?;
        let mut h = Hasher::new(Domain::Cert);
        h.write_str("zedc.verdict.v1");
        h.write_str(env!("CARGO_PKG_VERSION"));
        // The checked module already contains every linked prelude declaration.
        h.write_digest(zed_zir::alpha_hash_module(&elab.module, &unit.interner)?);
        h.write_bool(mode == SyntaxMode::DotAssign);
        h.write_u32(limit);
        let mut pure = FastHashMap::default();
        for &(name, def, _) in &elab.kernel.functions {
            if let Some(e) = unit.staged.typed.effects.def_effects.get(def)
                && e.is_pure()
                && let Some(id) = elab.func_ids.get(def)
                && let Some(hash) = hashes.get(*id)
            {
                pure.insert(name, *hash);
            }
        }
        Ok(Self {
            module: h.finish(),
            pure,
        })
    }
    pub fn key(&self, tag: &str, names: &[SymId], salt: &[u64]) -> Option<Digest> {
        let mut h = Hasher::new(Domain::Cert);
        h.write_digest(self.module);
        h.write_str(tag);
        for name in names {
            h.write_digest(*self.pure.get(name)?);
        }
        for &n in salt {
            h.write_u64(n);
        }
        Some(h.finish())
    }

    /// Computes a deterministic α-invariant digest over the selected pure test
    /// functions, returning `None` if any selected test is impure or missing.
    pub fn suite_alpha_hash(&self, names: &[SymId]) -> Option<Digest> {
        let mut digests = Vec::with_capacity(names.len());
        for name in names {
            digests.push(*self.pure.get(name)?);
        }
        digests.sort_unstable();
        let mut h = Hasher::new(Domain::Cert);
        h.write_str("zedc.mutate.suite.v1");
        h.write_u64(digests.len() as u64);
        for d in digests {
            h.write_digest(d);
        }
        Some(h.finish())
    }
}

/// Build the production alpha-ZIR test verdict index for a checked unit.
pub fn bench_verdict_index(unit: &CompiledUnit) -> anyhow::Result<impl Sized + use<>> {
    UnitKeys::new(unit, SyntaxMode::DotAssign, zed_driver::DEFAULT_STACK_LIMIT)
}

/// Prepare real on-disk pass records and return the lookup for the last case.
pub fn bench_verdict_lookup(
    dir: PathBuf,
    count: usize,
) -> anyhow::Result<impl Fn() -> Option<(String, String)>> {
    let cache = Cache { dir, bypass: false };
    let mut h = Hasher::new(Domain::Cert);
    let mut key = h.clone().finish();
    for i in 0..count {
        h.write_u64(i as u64);
        key = h.clone().finish();
        cache.write(key, "true", "true")?;
    }
    Ok(move || cache.read(key))
}
