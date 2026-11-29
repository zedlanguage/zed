//! Typed domain separation tags for structured BLAKE3 content addressing.

/// Compiler artifact domain tag used to separate BLAKE3 hash spaces.
///
/// Every domain maps to a unique, versioned BLAKE3 key-derivation context so
/// identical payloads hashed under different domains cannot collide.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Domain {
    /// Raw or normalized source text.
    Source = 1,
    /// Parsed abstract syntax trees.
    Ast = 2,
    /// Canonical semantic types.
    Type = 3,
    /// Concrete compile-time or runtime values.
    Value = 4,
    /// Core kernel terms.
    KernelTerm = 5,
    /// Zed intermediate representation graphs.
    Zir = 6,
    /// Compiled module units and manifests.
    Module = 7,
    /// Proof and rewrite certificates.
    Cert = 8,
}

impl Domain {
    /// Every defined domain tag in declaration order.
    pub const ALL: [Self; 8] = [
        Self::Source,
        Self::Ast,
        Self::Type,
        Self::Value,
        Self::KernelTerm,
        Self::Zir,
        Self::Module,
        Self::Cert,
    ];

    /// Returns the stable numeric tag for this domain.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Source => 1,
            Self::Ast => 2,
            Self::Type => 3,
            Self::Value => 4,
            Self::KernelTerm => 5,
            Self::Zir => 6,
            Self::Module => 7,
            Self::Cert => 8,
        }
    }

    /// Returns the versioned BLAKE3 key-derivation context string for this domain.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Source => "zed.domain.source.v1",
            Self::Ast => "zed.domain.ast.v1",
            Self::Type => "zed.domain.type.v1",
            Self::Value => "zed.domain.value.v1",
            Self::KernelTerm => "zed.domain.kernel_term.v1",
            Self::Zir => "zed.domain.zir.v1",
            Self::Module => "zed.domain.module.v1",
            Self::Cert => "zed.domain.cert.v1",
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    #[test]
    fn domains_have_unique_tags_and_context_strings() {
        let mut tags = BTreeSet::new();
        let mut names = BTreeSet::new();
        for domain in Domain::ALL {
            assert!(tags.insert(domain.tag()));
            assert!(names.insert(domain.as_str()));
            assert_eq!(domain.tag(), domain as u8);
            assert!(domain.as_str().starts_with("zed.domain."));
        }
        assert_eq!(tags.len(), Domain::ALL.len());
        assert_eq!(names.len(), Domain::ALL.len());
    }
}
