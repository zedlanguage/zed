//! Corpus manifest loader and fixture verifier for `zed/corpus/`.
//!
//! Indexes all 31 reference Zed programs (25 single-file `.zed` programs and 6
//! multi-unit package directories), verifies UTF-8 readability, `// layer Lk`
//! headers, paired `.in` / `.out` fixtures, package manifests, and provides
//! lexer / parser smoke tests over the corpus.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use thiserror::Error;
use zed_intern::Interner;
use zed_span::FileId;

use crate::lexer::lex;
use crate::parser::{ParseOutput, parse_module};
use crate::token::SyntaxError;

/// Expected number of primary reference programs in `zed/corpus/`.
pub const EXPECTED_CORPUS_COUNT: usize = 31;

/// Physical file layout of a corpus program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProgramLayout {
    /// Standalone single-file program `NN-slug.zed`.
    SingleFile(PathBuf),
    /// Multi-unit package directory `NN-slug/` containing `zed.manifest`,
    /// `main.zed`, and companion `.zed` units.
    Package {
        /// Package root directory `NN-slug/`.
        dir: PathBuf,
        /// Path to `zed.manifest`.
        manifest: PathBuf,
        /// Path to entry unit `main.zed`.
        main: PathBuf,
        /// Sorted companion `.zed` unit files (excluding `main.zed`).
        units: Vec<PathBuf>,
    },
}

impl ProgramLayout {
    /// Returns the entry `.zed` file path (`NN-slug.zed` or `NN-slug/main.zed`).
    #[must_use]
    pub fn main_file(&self) -> &Path {
        match self {
            Self::SingleFile(path) => path.as_path(),
            Self::Package { main, .. } => main.as_path(),
        }
    }

    /// Returns all `.zed` source files belonging to this program in deterministic order.
    #[must_use]
    pub fn all_source_files(&self) -> Vec<&Path> {
        match self {
            Self::SingleFile(path) => vec![path.as_path()],
            Self::Package { main, units, .. } => {
                let mut out = Vec::with_capacity(1 + units.len());
                out.push(main.as_path());
                out.extend(units.iter().map(PathBuf::as_path));
                out
            }
        }
    }

    /// Returns true if this entry is a multi-unit package.
    #[must_use]
    pub fn is_package(&self) -> bool {
        matches!(self, Self::Package { .. })
    }
}

/// Verified metadata for a single reference program in `zed/corpus/`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CorpusEntry {
    /// Program number (`1..=31`).
    pub number: u8,
    /// Kebab-case slug (`word-count`, `json-parser`, ...).
    pub slug: String,
    /// Minimum layer declared on line 1 (`// layer L<k>`).
    pub layer: u8,
    /// Second-line summary comment, if present.
    pub summary: String,
    /// Single-file or multi-unit package layout.
    pub layout: ProgramLayout,
    /// Path to paired `NN-slug.in` input fixture.
    pub input_path: PathBuf,
    /// Path to paired `NN-slug.out` expected output fixture.
    pub expected_output_path: PathBuf,
}

/// Verified index of all programs in `zed/corpus/`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CorpusManifest {
    /// Entries sorted ascending by program number (`1..=31`).
    pub entries: Vec<CorpusEntry>,
    /// Deterministic index from layer `k` to positions in [`Self::entries`].
    pub by_layer: BTreeMap<u8, Vec<usize>>,
    /// Deterministic index from slug to position in [`Self::entries`].
    pub by_slug: BTreeMap<String, usize>,
}

/// Outcome of smoke-lexing every `.zed` file in the corpus.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CorpusLexSummary {
    /// Total number of `.zed` files scanned (main files + companion units).
    pub file_count: usize,
    /// Total tokens produced across all files (excluding trailing `Eof`).
    pub token_count: usize,
}

/// Errors reported while loading or verifying `zed/corpus/`.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CorpusError {
    /// Filesystem read error (or invalid UTF-8) on a corpus path.
    #[error("failed to read corpus path `{path}`: {detail}")]
    Io {
        /// Path that failed.
        path: PathBuf,
        /// Error message.
        detail: String,
    },
    /// Required paired fixture (`.in`, `.out`, `zed.manifest`, or `main.zed`) is missing.
    #[error("missing required corpus file `{path}` for program {number:02}-{slug}")]
    MissingFile {
        /// Program number.
        number: u8,
        /// Program slug.
        slug: String,
        /// Expected path.
        path: PathBuf,
    },
    /// First line of a program did not match `// layer L<k>`.
    #[error("invalid or missing `// layer L<k>` header in `{path}`")]
    InvalidLayerHeader {
        /// Program file with bad header.
        path: PathBuf,
    },
    /// A numbered program slot appeared twice (e.g. both file and directory).
    #[error("duplicate corpus program number {number:02}")]
    DuplicateNumber {
        /// Duplicated program number.
        number: u8,
    },
    /// Expected `1..=31` programs were not all present.
    #[error("expected {expected} corpus programs (01..=31), found {found}")]
    IncompleteCorpus {
        /// Expected count.
        expected: usize,
        /// Actual count.
        found: usize,
    },
    /// Lexing failed while running a corpus smoke check.
    #[error("lex error in `{path}`: {error}")]
    LexFailed {
        /// Failing `.zed` file.
        path: PathBuf,
        /// Underlying syntax error.
        error: SyntaxError,
    },
}

/// Loads and verifies all 31 reference programs under `corpus_dir`.
pub fn load_corpus(corpus_dir: &Path) -> Result<CorpusManifest, CorpusError> {
    let discovered = discover_corpus_entries(corpus_dir)?;
    if discovered.len() != EXPECTED_CORPUS_COUNT {
        return Err(CorpusError::IncompleteCorpus {
            expected: EXPECTED_CORPUS_COUNT,
            found: discovered.len(),
        });
    }
    build_corpus_manifest(corpus_dir, discovered)
}

fn read_dir_paths(dir: &Path) -> Result<Vec<PathBuf>, CorpusError> {
    let read_dir = match fs::read_dir(dir) {
        Ok(rd) => rd,
        Err(err) => return Err(io_err(dir, err)),
    };
    let mut paths = Vec::new();
    for entry in read_dir {
        match entry {
            Ok(e) => paths.push(e.path()),
            Err(err) => return Err(io_err(dir, err)),
        }
    }
    paths.sort();
    Ok(paths)
}

fn discover_corpus_entries(
    corpus_dir: &Path,
) -> Result<BTreeMap<u8, (String, ProgramLayout)>, CorpusError> {
    let raw_entries = read_dir_paths(corpus_dir)?;

    let mut discovered: BTreeMap<u8, (String, ProgramLayout)> = BTreeMap::new();
    for path in raw_entries {
        let Some(file_name) = path.file_name().and_then(|s| s.to_str()) else {
            continue;
        };
        if path.is_dir() {
            if let Some((num, slug)) = parse_numbered_stem(file_name) {
                let layout = verify_package_dir(num, slug, &path)?;
                if discovered.insert(num, (slug.to_owned(), layout)).is_some() {
                    return Err(CorpusError::DuplicateNumber { number: num });
                }
            }
        } else if let Some(stem) = file_name.strip_suffix(".zed")
            && let Some((num, slug)) = parse_numbered_stem(stem)
            && discovered
                .insert(num, (slug.to_owned(), ProgramLayout::SingleFile(path)))
                .is_some()
        {
            return Err(CorpusError::DuplicateNumber { number: num });
        }
    }
    Ok(discovered)
}

fn build_corpus_manifest(
    corpus_dir: &Path,
    discovered: BTreeMap<u8, (String, ProgramLayout)>,
) -> Result<CorpusManifest, CorpusError> {
    let mut entries = Vec::with_capacity(EXPECTED_CORPUS_COUNT);
    let mut by_layer: BTreeMap<u8, Vec<usize>> = BTreeMap::new();
    let mut by_slug: BTreeMap<String, usize> = BTreeMap::new();

    for (number, (slug, layout)) in discovered {
        let prefix = format!("{number:02}-{slug}");
        let input_path = corpus_dir.join(format!("{prefix}.in"));
        let expected_output_path = corpus_dir.join(format!("{prefix}.out"));
        verify_utf8_fixture(number, &slug, &input_path)?;
        verify_utf8_fixture(number, &slug, &expected_output_path)?;

        let main_text = read_utf8(layout.main_file())?;
        let (layer, summary) = parse_header(&main_text, layout.main_file())?;

        for src in layout.all_source_files().into_iter().skip(1) {
            let _ = read_utf8(src)?;
        }

        let idx = entries.len();
        by_layer.entry(layer).or_default().push(idx);
        by_slug.insert(slug.clone(), idx);
        entries.push(CorpusEntry {
            number,
            slug,
            layer,
            summary,
            layout,
            input_path,
            expected_output_path,
        });
    }

    Ok(CorpusManifest {
        entries,
        by_layer,
        by_slug,
    })
}

impl CorpusManifest {
    /// Looks up a corpus entry by its 1-based program number (`1..=31`).
    #[must_use]
    pub fn by_number(&self, number: u8) -> Option<&CorpusEntry> {
        self.entries.iter().find(|entry| entry.number == number)
    }

    /// Looks up a corpus entry by its kebab-case slug.
    #[must_use]
    pub fn get_slug(&self, slug: &str) -> Option<&CorpusEntry> {
        self.by_slug.get(slug).map(|&idx| &self.entries[idx])
    }

    /// Returns all entries declared at `layer`.
    #[must_use]
    pub fn entries_at_layer(&self, layer: u8) -> Vec<&CorpusEntry> {
        self.by_layer
            .get(&layer)
            .map(|indices| indices.iter().map(|&i| &self.entries[i]).collect())
            .unwrap_or_default()
    }

    /// Lexes every `.zed` source file across all 31 corpus programs.
    pub fn smoke_lex_all(&self) -> Result<CorpusLexSummary, CorpusError> {
        let mut file_count = 0usize;
        let mut token_count = 0usize;
        let mut interner = Interner::new();
        for entry in &self.entries {
            for path in entry.layout.all_source_files() {
                let src = read_utf8(path)?;
                let tokens =
                    lex(FileId(file_count as u32), &src, &mut interner).map_err(|error| {
                        CorpusError::LexFailed {
                            path: path.to_path_buf(),
                            error,
                        }
                    })?;
                file_count += 1;
                token_count += tokens.len().saturating_sub(1);
            }
        }
        Ok(CorpusLexSummary {
            file_count,
            token_count,
        })
    }

    /// Parses the main `.zed` file of program `number` with error recovery.
    pub fn smoke_parse_entry(
        &self,
        number: u8,
        interner: &mut Interner,
    ) -> Result<ParseOutput, CorpusError> {
        let entry = self
            .by_number(number)
            .ok_or(CorpusError::IncompleteCorpus {
                expected: EXPECTED_CORPUS_COUNT,
                found: self.entries.len(),
            })?;
        let src = read_utf8(entry.layout.main_file())?;
        Ok(parse_module(FileId(u32::from(number)), &src, interner))
    }
}

fn parse_numbered_stem(stem: &str) -> Option<(u8, &str)> {
    let (num_str, slug) = stem.split_once('-')?;
    if num_str.len() != 2 || !num_str.bytes().all(|b| b.is_ascii_digit()) || slug.is_empty() {
        return None;
    }
    let num = num_str.parse::<u8>().ok()?;
    (1..=EXPECTED_CORPUS_COUNT as u8)
        .contains(&num)
        .then_some((num, slug))
}

fn verify_package_dir(number: u8, slug: &str, dir: &Path) -> Result<ProgramLayout, CorpusError> {
    let manifest = dir.join("zed.manifest");
    verify_utf8_fixture(number, slug, &manifest)?;
    let main = dir.join("main.zed");
    if !main.is_file() {
        return Err(CorpusError::MissingFile {
            number,
            slug: slug.to_owned(),
            path: main,
        });
    }

    let mut units = Vec::new();
    for path in read_dir_paths(dir)? {
        if path.is_file()
            && path.extension().and_then(|s| s.to_str()) == Some("zed")
            && path.file_name().and_then(|s| s.to_str()) != Some("main.zed")
        {
            units.push(path);
        }
    }
    Ok(ProgramLayout::Package {
        dir: dir.to_path_buf(),
        manifest,
        main,
        units,
    })
}

fn verify_utf8_fixture(number: u8, slug: &str, path: &Path) -> Result<(), CorpusError> {
    if !path.is_file() {
        return Err(CorpusError::MissingFile {
            number,
            slug: slug.to_owned(),
            path: path.to_path_buf(),
        });
    }
    let _ = read_utf8(path)?;
    Ok(())
}

fn io_err(path: &Path, err: std::io::Error) -> CorpusError {
    CorpusError::Io {
        path: path.to_path_buf(),
        detail: err.to_string(),
    }
}

fn read_utf8(path: &Path) -> Result<String, CorpusError> {
    fs::read_to_string(path).map_err(|err| io_err(path, err))
}

fn parse_header(text: &str, path: &Path) -> Result<(u8, String), CorpusError> {
    let mut lines = text.lines();
    let first = lines.next().unwrap_or_default().trim();
    let layer_str =
        first
            .strip_prefix("// layer L")
            .ok_or_else(|| CorpusError::InvalidLayerHeader {
                path: path.to_path_buf(),
            })?;
    let layer = layer_str
        .trim()
        .parse::<u8>()
        .map_err(|_| CorpusError::InvalidLayerHeader {
            path: path.to_path_buf(),
        })?;
    let summary = lines
        .next()
        .unwrap_or_default()
        .trim()
        .strip_prefix("//")
        .unwrap_or_default()
        .trim()
        .to_owned();
    Ok((layer, summary))
}
