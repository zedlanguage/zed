//! Persistent, content-addressed pass records. A rename publishes a complete record.
#![forbid(unsafe_code)]
use anyhow::{Context, Result};
use clap::Args;
use std::{
    fs,
    path::{Path, PathBuf},
    time::UNIX_EPOCH,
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
    exe_salt: Digest,
}

fn current_exe_fingerprint() -> Digest {
    let Ok(exe) = std::env::current_exe() else {
        return Digest::ZERO;
    };
    let Ok(meta) = fs::metadata(exe) else {
        return Digest::ZERO;
    };
    let mtime_ns = meta
        .modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map_or(0u128, |d| d.as_nanos());
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zedc.verdict.exe_meta.v1");
    h.write_u64(meta.len());
    h.write_u64((mtime_ns >> 64) as u64);
    h.write_u64(mtime_ns as u64);
    h.finish()
}

/// Backend, target architecture/OS, ISA feature mask, optimization flags, and
/// `zed-rt` `Word`/atom ABI fingerprint folded into cached verdict keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct VerdictEnvFingerprint {
    pub backend: &'static str,
    pub target_arch: &'static str,
    pub target_os: &'static str,
    pub host_isa_mask: u64,
    pub opt_level: u8,
    pub enable_proof_opts: bool,
    pub debug_assertions: bool,
    pub rt_abi_hash: Digest,
}

impl VerdictEnvFingerprint {
    pub(crate) fn host_jit() -> Self {
        let mut h = Hasher::new(Domain::Cert);
        h.write_str("zed-rt.abi.v1");
        h.write_u64(std::mem::size_of::<zed_rt::Word>() as u64);
        h.write_u64(std::mem::align_of::<zed_rt::Word>() as u64);
        h.write_u64(std::mem::size_of::<usize>() as u64);
        h.write_bool(cfg!(target_endian = "little"));
        h.write_u64(zed_rt::SMALL_INLINE_CAP as u64);
        h.write_u64(zed_rt::CANON_NAN_BITS);
        for t in [
            zed_rt::tag::UNIT,
            zed_rt::tag::BOOL,
            zed_rt::tag::INT,
            zed_rt::tag::F64,
            zed_rt::tag::HEAP_PTR,
            zed_rt::tag::ATOM,
            zed_rt::tag::SMALL_STR,
            zed_rt::tag::SMALL_BYTES,
        ] {
            h.write_u64(t);
        }
        for a in [
            zed_rt::builtin_atom::DIV_BY_ZERO,
            zed_rt::builtin_atom::INT_OVERFLOW,
            zed_rt::builtin_atom::OUT_OF_BOUNDS,
            zed_rt::builtin_atom::NOT_FOUND,
            zed_rt::builtin_atom::STACK_OVERFLOW,
            zed_rt::builtin_atom::TYPE_MISMATCH,
            zed_rt::builtin_atom::ALLOC_FAILED,
            zed_rt::builtin_atom::INVALID_UTF8,
            zed_rt::builtin_atom::ARITY_MISMATCH,
            zed_rt::builtin_atom::TIMEOUT,
            zed_rt::builtin_atom::PERMISSION_DENIED,
            zed_rt::builtin_atom::IO_ERROR,
            zed_rt::builtin_atom::REPLAY_MISMATCH,
            zed_rt::builtin_atom::INVALID_LIMIT,
            zed_rt::builtin_atom::OK,
            zed_rt::builtin_atom::FULL,
            zed_rt::builtin_atom::BREAKER_OPEN,
            zed_rt::builtin_atom::CONTRACT_MISMATCH,
            zed_rt::builtin_atom::COLLISION,
        ] {
            h.write_u32(a);
        }
        Self {
            backend: "cranelift-jit",
            target_arch: std::env::consts::ARCH,
            target_os: std::env::consts::OS,
            host_isa_mask: zed_rt::host_cpu_feature_mask(),
            opt_level: 2,
            enable_proof_opts: true,
            debug_assertions: cfg!(debug_assertions),
            rt_abi_hash: h.finish(),
        }
    }

    fn write_into(&self, h: &mut Hasher) {
        h.write_str(self.backend);
        h.write_str(self.target_arch);
        h.write_str(self.target_os);
        h.write_u64(self.host_isa_mask);
        h.write_u8(self.opt_level);
        h.write_bool(self.enable_proof_opts);
        h.write_bool(self.debug_assertions);
        h.write_digest(self.rt_abi_hash);
    }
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
            exe_salt: current_exe_fingerprint(),
        }
    }
}

impl Cache {
    fn storage_key(&self, key: Digest) -> String {
        if self.exe_salt == Digest::ZERO {
            return key.to_hex();
        }
        let mut h = Hasher::new(Domain::Cert);
        h.write_str("zedc.verdict.exe_key.v1");
        h.write_digest(key);
        h.write_digest(self.exe_salt);
        h.finish().to_hex()
    }

    #[cfg(test)]
    pub(crate) fn set_exe_salt_for_test(&mut self, salt: Digest) {
        self.exe_salt = salt;
    }

    pub fn read(&self, key: Digest) -> Option<(String, String)> {
        if self.bypass {
            return None;
        }
        let key = self.storage_key(key);
        let bytes = fs::read(self.dir.join(&key)).ok()?;
        let (saved, a, b, checksum): (String, String, String, String) =
            serde_json::from_slice(&bytes).ok()?;
        (saved == key && checksum == checksum_for(&key, &a, &b)).then_some((a, b))
    }
    pub fn write(&self, key: Digest, actual: &str, expected: &str) -> Result<()> {
        let key = self.storage_key(key);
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

    /// Combined static + dynamic defense score:
    /// `(killed + compile_rejected) / (killed + survived + compile_rejected)`.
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
    mutant_verdict_key_with_env(
        mutant_zir_alpha_hash,
        test_suite_alpha_hash,
        mode,
        stack_limit,
        seed,
        trials,
        &VerdictEnvFingerprint::host_jit(),
    )
}

pub(crate) fn mutant_verdict_key_with_env(
    mutant_zir_alpha_hash: Digest,
    test_suite_alpha_hash: Digest,
    mode: SyntaxMode,
    stack_limit: u32,
    seed: u64,
    trials: usize,
    env: &VerdictEnvFingerprint,
) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zedc.mutate.verdict.v2");
    h.write_str(env!("CARGO_PKG_VERSION"));
    env.write_into(&mut h);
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
        Self::new_with_env(unit, mode, limit, &VerdictEnvFingerprint::host_jit())
    }

    pub(crate) fn new_with_env(
        unit: &CompiledUnit,
        mode: SyntaxMode,
        limit: u32,
        env: &VerdictEnvFingerprint,
    ) -> Result<Self> {
        let elab = unit.elaborated().context("missing checked test module")?;
        let hashes = zed_zir::hash::alpha_hash_funcs(&elab.module, &unit.interner)?;
        let mut h = Hasher::new(Domain::Cert);
        h.write_str("zedc.verdict.v2");
        h.write_str(env!("CARGO_PKG_VERSION"));
        env.write_into(&mut h);
        // The checked module already contains every linked prelude declaration.
        h.write_digest(zed_zir::alpha_hash_module(&elab.module, &unit.interner)?);
        if let Some(res) = unit.residual() {
            h.write_bool(true);
            h.write_digest(zed_zir::alpha_hash_module(
                &res.residual_module,
                &unit.interner,
            )?);
        } else {
            h.write_bool(false);
        }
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
    let cache = Cache {
        dir,
        bypass: false,
        exe_salt: Digest::ZERO,
    };
    let mut h = Hasher::new(Domain::Cert);
    let mut key = h.clone().finish();
    for i in 0..count {
        h.write_u64(i as u64);
        key = h.clone().finish();
        cache.write(key, "true", "true")?;
    }
    Ok(move || cache.read(key))
}
