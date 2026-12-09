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
    cache_dir: Option<PathBuf>,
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
}

/// Build the production alpha-ZIR test verdict index for a checked unit.
pub fn bench_verdict_index(unit: &CompiledUnit) -> anyhow::Result<impl Sized + use<>> {
    UnitKeys::new(unit, SyntaxMode::Legacy, zed_driver::DEFAULT_STACK_LIMIT)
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
