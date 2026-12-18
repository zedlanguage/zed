//! Parser and data model for `zed.manifest` package descriptions, explicit
//! capability grants, build options, and foreign library tables.
//!
//! A `zed.manifest` file uses Zed unit syntax holding only top-level string
//! literal bindings (`key = "value";`). Allowed keys are `prelude`, `grants`,
//! `compiler`, `options`, `cprefix`, `version`, and `libraries`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use thiserror::Error;
use zed_intern::StringInterner;
use zed_span::{FileId, Span};
use zed_syntax::ast::{BindTarget, Decl, Expr};
use zed_syntax::parse_module;

use crate::manifest_parse::{
    apply_manifest_field, is_valid_zed_name, suggest_manifest_key, unescape_zed_string,
};

/// Allowed manifest binding keys in canonical order.
pub const MANIFEST_KEYS: &[&str] = &[
    "compiler",
    "cprefix",
    "grants",
    "libraries",
    "options",
    "prelude",
    "version",
];

/// Structured error returned when parsing a [`Capability`] token fails.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CapabilityParseError {
    /// Capability token was empty or whitespace-only.
    #[error("empty capability token")]
    Empty,
    /// Parameterized capability (`foreign(...)`, `store(...)`, `port(...)`) had an invalid argument.
    #[error("invalid `{kind}(...)` argument `{arg}`")]
    InvalidArg {
        /// Capability kind (`"foreign"`, `"store"`, or `"port"`).
        kind: &'static str,
        /// Rejected argument text.
        arg: String,
    },
    /// Token did not match a valid Zed identifier or parameterized capability form.
    #[error(
        "invalid capability `{0}`; expected `stdio`, `fs`, `clock`, or \
         `foreign(lib)` / `store(backend)` / `port(Kind)`"
    )]
    Invalid(String),
}

/// Explicit capability granted to a unit or package in `zed.manifest`.
///
/// Legacy short names (`clock`, `rand`, `proc`, `net`, `fs`) are accepted in
/// manifests and treated as equivalent to their canonical specification port
/// forms (`port(Clock)`, `port(Random)`, `port(Process)`, `port(Socket)`,
/// `port(Files)`) via [`Capability::canonical`] during grant authorization.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Capability {
    /// Named host/runtime capability (`stdio`, `fs`, `clock`, `net`, `env`, `rand`, `proc`).
    Named(String),
    /// Foreign library capability (`foreign(c)`, `foreign(sqlite)`).
    Foreign(String),
    /// Persistent store backend capability (`store(postgres)`, `store(file)`).
    Store(String),
    /// Declared port kind capability (`port(Socket)`, `port(Files)`, `port(MainArgs)`).
    Port(String),
}

impl Capability {
    /// Parses a single capability token from a `grants` manifest entry.
    pub fn parse(raw: &str) -> Result<Self, CapabilityParseError> {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err(CapabilityParseError::Empty);
        }
        if let Some(arg) = strip_call_arg(trimmed, "foreign") {
            validate_cap_arg("foreign", arg)?;
            return Ok(Self::Foreign(arg.to_owned()));
        }
        if let Some(arg) = strip_call_arg(trimmed, "store") {
            validate_cap_arg("store", arg)?;
            return Ok(Self::Store(arg.to_owned()));
        }
        if let Some(arg) = strip_call_arg(trimmed, "port") {
            validate_cap_arg("port", arg)?;
            return Ok(Self::Port(arg.to_owned()));
        }
        if is_valid_zed_name(trimmed) {
            return Ok(Self::Named(trimmed.to_owned()));
        }
        Err(CapabilityParseError::Invalid(trimmed.to_owned()))
    }

    /// Maps legacy short capability aliases (`clock`, `rand`, `proc`, `net`, `fs`)
    /// to their canonical specification [`Capability::Port`] forms for grant matching.
    #[must_use]
    pub fn canonical(&self) -> Self {
        match self {
            Self::Named(name) => match name.as_str() {
                "clock" => Self::Port("Clock".to_owned()),
                "rand" => Self::Port("Random".to_owned()),
                "proc" => Self::Port("Process".to_owned()),
                "net" => Self::Port("Socket".to_owned()),
                "fs" => Self::Port("Files".to_owned()),
                "pmu" | "bench" => Self::Port("Pmu".to_owned()),
                _ => self.clone(),
            },
            _ => self.clone(),
        }
    }
}

impl fmt::Display for Capability {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Named(name) => f.write_str(name),
            Self::Foreign(lib) => write!(f, "foreign({lib})"),
            Self::Store(backend) => write!(f, "store({backend})"),
            Self::Port(kind) => write!(f, "port({kind})"),
        }
    }
}

/// Single capability grant rule (`target.path: cap1, cap2;`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GrantEntry {
    /// Dotted unit or package target path (`["vendor", "geo"]`).
    pub target: Vec<String>,
    /// Explicitly granted capabilities for `target` and units under it.
    pub capabilities: BTreeSet<Capability>,
    /// Span of the `grants` binding in `zed.manifest`.
    pub span: Span,
}

impl GrantEntry {
    /// Formats the target path with `.` separators.
    #[must_use]
    pub fn target_dotted(&self) -> String {
        self.target.join(".")
    }

    /// Returns `true` when this grant applies to `unit_path` (exact match or package prefix).
    #[must_use]
    pub fn matches_unit(&self, unit_path: &[String]) -> bool {
        !self.target.is_empty()
            && self.target.len() <= unit_path.len()
            && unit_path[..self.target.len()] == self.target[..]
    }
}

/// Foreign library target mapping (`lib: x86_64-linux = libc.so.6;`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibraryEntry {
    /// Logical library name used in `@foreign("lib", ...)`.
    pub name: String,
    /// Per-target library filenames (`<arch>-<os>` -> soname or path).
    pub targets: BTreeMap<String, String>,
    /// Span of the `libraries` binding in `zed.manifest`.
    pub span: Span,
}

/// Parsed, validated contents of a `zed.manifest` file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PackageManifest {
    /// Optional prelude unit path (`prelude = "std.prelude";`).
    pub prelude: Option<Vec<String>>,
    /// Explicit capability grant rules (`grants = "...";`).
    pub grants: Vec<GrantEntry>,
    /// Optional compiler version requirement (`compiler = "0.1.0";`).
    pub compiler: Option<String>,
    /// Declared build option names (`options = "fast, counting";`).
    pub options: Vec<String>,
    /// Optional C library symbol prefix (`cprefix = "geo";`).
    pub cprefix: Option<String>,
    /// Optional package release version (`version = "1.0.0";`).
    pub version: Option<String>,
    /// Foreign library target table (`libraries = "...";`).
    pub libraries: Vec<LibraryEntry>,
    /// Source span of each bound manifest key.
    pub key_spans: BTreeMap<String, Span>,
}

impl PackageManifest {
    /// Returns the union of all capabilities granted by this manifest to `unit_path`.
    #[must_use]
    pub fn granted_for_unit(&self, unit_path: &[String]) -> BTreeSet<Capability> {
        let mut caps = BTreeSet::new();
        for entry in &self.grants {
            if entry.matches_unit(unit_path) {
                caps.extend(entry.capabilities.iter().cloned());
            }
        }
        caps
    }

    /// Formats a canonical `grants = "...";` manifest line adding `cap` for `target`.
    #[must_use]
    pub fn format_grant_addition(&self, target: &str, cap: &Capability) -> String {
        let mut merged: BTreeMap<String, BTreeSet<Capability>> = BTreeMap::new();
        for entry in &self.grants {
            merged
                .entry(entry.target_dotted())
                .or_default()
                .extend(entry.capabilities.iter().cloned());
        }
        merged
            .entry(target.to_owned())
            .or_default()
            .insert(cap.clone());
        let body = merged
            .iter()
            .map(|(tgt, caps)| {
                let list = caps
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{tgt}: {list};")
            })
            .collect::<Vec<_>>()
            .join(" ");
        format!("grants = \"{body}\";")
    }
}

/// Structured validation error emitted while parsing `zed.manifest`.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ManifestError {
    /// Underlying syntax error in `zed.manifest`.
    #[error("manifest syntax error: {message}")]
    Syntax {
        /// Diagnostic message from parser.
        message: String,
        /// Source span in `zed.manifest`.
        span: Span,
    },
    /// Non-binding declaration appeared in `zed.manifest`.
    #[error("`zed.manifest` may contain only string literal bindings (`key = \"value\";`)")]
    NonBindDecl {
        /// Span of the invalid declaration.
        span: Span,
    },
    /// Unknown manifest binding key.
    #[error("unknown manifest key `{key}`")]
    UnknownKey {
        /// Unrecognized key name.
        key: String,
        /// Source span of the binding.
        span: Span,
        /// Optional nearest valid key name.
        suggestion: Option<String>,
    },
    /// Manifest key bound more than once.
    #[error("duplicate manifest key `{key}`")]
    DuplicateKey {
        /// Repeated key name.
        key: String,
        /// Span of the first binding.
        first: Span,
        /// Span of the duplicate binding.
        second: Span,
    },
    /// Manifest key bound to a non-string value.
    #[error("manifest key `{key}` must be bound to a string literal")]
    NonStringLiteral {
        /// Key whose initializer was not a string literal.
        key: String,
        /// Span of the initializer expression.
        span: Span,
    },
    /// Malformed `grants` specification.
    #[error("invalid manifest `grants` entry: {detail}")]
    InvalidGrant {
        /// Specific syntax or validation failure.
        detail: String,
        /// Span of the `grants` binding.
        span: Span,
    },
    /// Malformed `prelude` unit path.
    #[error("invalid manifest `prelude` unit path `{value}`")]
    InvalidPrelude {
        /// Rejected path string.
        value: String,
        /// Span of the `prelude` binding.
        span: Span,
    },
    /// Malformed or duplicated build option name.
    #[error("invalid manifest `options` entry: {detail}")]
    InvalidOption {
        /// Specific option error.
        detail: String,
        /// Span of the `options` binding.
        span: Span,
    },
    /// Invalid C symbol prefix (`[a-z][a-z0-9]*`).
    #[error("invalid manifest `cprefix` `{value}`; expected lowercase `[a-z][a-z0-9]*`")]
    InvalidCprefix {
        /// Rejected prefix string.
        value: String,
        /// Span of the `cprefix` binding.
        span: Span,
    },
    /// Malformed `libraries` specification or forbidden `c` override.
    #[error("invalid manifest `libraries` entry: {detail}")]
    InvalidLibrary {
        /// Specific library table error.
        detail: String,
        /// Span of the `libraries` binding.
        span: Span,
    },
}

impl ManifestError {
    /// Returns the primary source span of this manifest error.
    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::Syntax { span, .. }
            | Self::NonBindDecl { span }
            | Self::UnknownKey { span, .. }
            | Self::NonStringLiteral { span, .. }
            | Self::InvalidGrant { span, .. }
            | Self::InvalidPrelude { span, .. }
            | Self::InvalidOption { span, .. }
            | Self::InvalidCprefix { span, .. }
            | Self::InvalidLibrary { span, .. } => *span,
            Self::DuplicateKey { second, .. } => *second,
        }
    }
}

/// Parses and validates a `zed.manifest` source file.
pub fn parse_manifest(
    file_id: FileId,
    source: &str,
) -> Result<PackageManifest, Vec<ManifestError>> {
    let mut interner = StringInterner::new();
    let parsed = parse_module(file_id, source, &mut interner);
    let mut errors: Vec<ManifestError> = parsed
        .errors
        .iter()
        .map(|err| ManifestError::Syntax {
            message: err.to_string(),
            span: err.span(),
        })
        .collect();
    if !errors.is_empty() {
        return Err(errors);
    }

    let mut manifest = PackageManifest::default();
    for &decl_id in &parsed.top_decls {
        let decl_span = parsed
            .arena
            .decl_span(decl_id)
            .unwrap_or_else(Span::synthetic);
        let Some((key, val_expr)) = extract_bind_entry(&parsed.arena, &interner, decl_id) else {
            errors.push(ManifestError::NonBindDecl { span: decl_span });
            continue;
        };
        if let Some(&first) = manifest.key_spans.get(&key) {
            errors.push(ManifestError::DuplicateKey {
                key,
                first,
                second: decl_span,
            });
            continue;
        }
        if !MANIFEST_KEYS.contains(&key.as_str()) {
            errors.push(ManifestError::UnknownKey {
                suggestion: suggest_manifest_key(&key),
                key,
                span: decl_span,
            });
            continue;
        }
        manifest.key_spans.insert(key.clone(), decl_span);
        let val_span = parsed.arena.expr_span(val_expr).unwrap_or(decl_span);
        let Some(Expr::String(raw_sym)) = parsed.arena.expr(val_expr) else {
            errors.push(ManifestError::NonStringLiteral {
                key,
                span: val_span,
            });
            continue;
        };
        match unescape_zed_string(interner.resolve_or_empty(*raw_sym)) {
            Ok(text) => apply_manifest_field(&mut manifest, &key, &text, decl_span, &mut errors),
            Err(message) => errors.push(ManifestError::Syntax {
                message,
                span: val_span,
            }),
        }
    }

    if errors.is_empty() {
        Ok(manifest)
    } else {
        Err(errors)
    }
}

fn extract_bind_entry(
    arena: &zed_syntax::ast::AstArena,
    interner: &StringInterner,
    decl_id: zed_syntax::ast::DeclId,
) -> Option<(String, zed_syntax::ast::ExprId)> {
    let Decl::Bind {
        local,
        targets,
        ty,
        value,
    } = arena.decl(decl_id)?
    else {
        return None;
    };
    if *local || ty.is_some() || targets.len() != 1 {
        return None;
    }
    let BindTarget::Name(key_sym) = targets[0] else {
        return None;
    };
    Some((interner.resolve_or_empty(key_sym).to_owned(), *value))
}

fn strip_call_arg<'a>(text: &'a str, prefix: &str) -> Option<&'a str> {
    text.strip_prefix(prefix)?
        .strip_prefix('(')?
        .strip_suffix(')')
        .map(str::trim)
}

fn validate_cap_arg(kind: &'static str, arg: &str) -> Result<(), CapabilityParseError> {
    if is_valid_zed_name(arg) {
        Ok(())
    } else {
        Err(CapabilityParseError::InvalidArg {
            kind,
            arg: arg.to_owned(),
        })
    }
}
