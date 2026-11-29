//! A document of the spec, read whole: a Markdown file such as `EXAMPLES.md`, or the design,
//! which the spec keeps as the directory `design/` of modules. The design's `README.md` holds
//! the design's first lines, then the line [`INDEX`], then a table of the modules in the
//! design's order. Each module starts with a header whose first line says how many lines it has
//! (`<!-- Zed design module. Header: 4 lines; ... -->`); the text after the header is the
//! design itself. So the design is the README's lines above [`INDEX`] followed by each module
//! without its header, in the order of the table, and the tools read it as one text, as they read
//! the single file the design once was. A line of that text is printed as the module and the
//! line in it ([`Document::at`]), so a message names a line a reader can open.

use crate::text::{base_name, read_text};

/// The line of the design's `README.md` that ends the design's own text and starts the index.
pub const INDEX: &str = "<!-- design index -->";

/// The design of the spec checkout at `root`: the directory `design`, or the file `DESIGN.md`
/// of a checkout from before the spec split it (plan row SPEC-design-dir-fallback removes this).
pub fn design_path(root: &str) -> String {
    let dir = format!("{root}/design");
    if std::path::Path::new(&dir).is_dir()
        || !std::path::Path::new(&format!("{root}/DESIGN.md")).is_file()
    {
        dir
    } else {
        format!("{root}/DESIGN.md")
    }
}

/// One file of a document: its path as printed, its text, and where its part of the document
/// starts.
#[derive(Clone, Debug)]
pub struct Part {
    /// The path as messages print it: the document's base name, then the path inside it
    /// (`design/b-semantics/03-ports.md`), or the file's base name (`EXAMPLES.md`).
    pub path: String,
    /// The file's whole text, its header included.
    pub file: String,
    /// The line of the document where this part's text starts, from 1.
    start: usize,
    /// The number of lines of the file before that text: its header.
    skip: usize,
}

/// A document: its name, its text, and the files it is made of.
#[derive(Clone, Debug)]
pub struct Document {
    /// The base name of its path: `design`, `EXAMPLES.md`.
    pub name: String,
    /// Its text: for the design, the files' parts joined in order.
    pub text: String,
    /// Its files, in order; a Markdown file is the one part of its document.
    pub parts: Vec<Part>,
}

impl Document {
    /// The document at `path`: the design where `path` is a directory, and otherwise the file.
    /// O(size of the files).
    pub fn read(path: &str) -> Result<Document, String> {
        let mut name = base_name(path).to_string();
        if !std::path::Path::new(path).is_dir() {
            // The single file the design was before the spec split it, read while a spec
            // checkout of that time is in use (plan row SPEC-design-dir-fallback removes this).
            if name == "DESIGN.md" {
                name = "design".into();
            }
            let text = read_text(path)?;
            let part = Part {
                path: base_name(path).to_string(),
                file: text.clone(),
                start: 1,
                skip: 0,
            };
            return Ok(Document {
                name,
                text,
                parts: vec![part],
            });
        }
        let readme = read_text(&format!("{path}/README.md"))?;
        let Some(at) = readme.find(&format!("\n{INDEX}\n")) else {
            return Err(format!("{path}/README.md: no line {INDEX}"));
        };
        let mut text = readme[..at + 1].to_string();
        let mut parts = vec![Part {
            path: format!("{name}/README.md"),
            file: readme.clone(),
            start: 1,
            skip: 0,
        }];
        for module in modules(&readme[at..]) {
            let file = read_text(&format!("{path}/{module}"))?;
            let skip = header_lines(&file).ok_or_else(|| {
                format!("{path}/{module}:1: the first line does not say `Header: N lines`")
            })?;
            let body = nth_line_start(&file, skip).ok_or_else(|| {
                format!("{path}/{module}: shorter than its header of {skip} lines")
            })?;
            parts.push(Part {
                path: format!("{name}/{module}"),
                start: text.matches('\n').count() + 1,
                skip,
                file: file.clone(),
            });
            text.push_str(&file[body..]);
        }
        Ok(Document { name, text, parts })
    }

    /// The file and line of line `line` (from 1) of the document, as messages print it:
    /// `design/b-semantics/03-ports.md:12`, `EXAMPLES.md:40`. O(log parts).
    pub fn at(&self, line: usize) -> String {
        let k = self.parts.partition_point(|p| p.start <= line).max(1) - 1;
        let p = &self.parts[k];
        format!("{}:{}", p.path, line - p.start + 1 + p.skip)
    }
}

/// The modules the index `index` lists, in order: the link of each table row that starts with
/// one, `| [a/b.md](a/b.md) | ...` or `| **[a/README.md](a/README.md)** | ...`. The anchor table
/// after it links modules too, so the rows are read only up to its heading `## Anchors`.
fn modules(index: &str) -> Vec<&str> {
    let mut out = Vec::new();
    for line in index.lines() {
        if line.starts_with("## Anchors") {
            break;
        }
        let row = line.strip_prefix("| ").map(|r| r.trim_start_matches("**"));
        let link = row.and_then(|r| r.strip_prefix('['));
        if let Some((module, _)) = link.and_then(|l| l.split_once("](")) {
            out.push(module);
        }
    }
    out
}

/// The number of header lines the first line of `file` states: `Header: 4 lines` gives 4.
fn header_lines(file: &str) -> Option<usize> {
    let first = file.lines().next()?;
    let (_, rest) = first.split_once("Header: ")?;
    let (n, _) = rest.split_once(" lines")?;
    n.parse().ok()
}

/// The byte offset where line `n` (from 0) of `text` starts, if it has that many lines.
fn nth_line_start(text: &str, n: usize) -> Option<usize> {
    if n == 0 {
        return Some(0);
    }
    text.match_indices('\n').nth(n - 1).map(|(i, _)| i + 1)
}

#[cfg(test)]
mod tests {
    use super::{Document, INDEX};

    /// A design directory under a fresh scratch directory: a README with `before` above the
    /// index, and the modules `(path, header, body)` in that order.
    fn design(before: &str, modules: &[(&str, usize, &str)]) -> String {
        // One directory per call: the tests run in parallel threads of one process.
        static CALLS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let call = CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let root =
            std::env::temp_dir().join(format!("zed-tools-document-{}-{call}", std::process::id()));
        let dir = root.join("design");
        std::fs::create_dir_all(dir.join("a")).expect("making a test directory");
        let mut readme = format!("{before}{INDEX}\n\n## Index of modules\n\n| Module |\n|---|\n");
        for (path, header, body) in modules {
            readme.push_str(&format!("| [{path}]({path}) |\n"));
            let mut file = format!("<!-- Header: {header} lines. -->\n");
            for _ in 1..*header {
                file.push_str("h\n");
            }
            std::fs::write(dir.join(path), file + body).expect("writing a test file");
        }
        // A label the design defines: `cite` reads this file's text, and a made-up label here
        // fails m0_03 `the_citations_of_this_repository_pass_on_the_spec`.
        readme.push_str("\n## Anchors\n\n| sec:grammar | [a/z.md](a/z.md) |\n");
        std::fs::write(dir.join("README.md"), readme).expect("writing a test file");
        dir.display().to_string()
    }

    #[test]
    fn the_design_is_the_readme_text_and_the_modules_without_their_headers() {
        let dir = design(
            "# Zed\n\nIntro.\n",
            &[
                ("a/one.md", 4, "## One\n\nx\n"),
                ("two.md", 6, "## Two\ny\n"),
            ],
        );
        let d = Document::read(&dir).expect("reading the design");
        assert_eq!(d.name, "design");
        assert_eq!(d.text, "# Zed\n\nIntro.\n## One\n\nx\n## Two\ny\n");
        let at: Vec<String> = (1..=8).map(|l| d.at(l)).collect();
        assert_eq!(
            at,
            [
                "design/README.md:1",
                "design/README.md:2",
                "design/README.md:3",
                "design/a/one.md:5",
                "design/a/one.md:6",
                "design/a/one.md:7",
                "design/two.md:7",
                "design/two.md:8",
            ]
        );
    }

    #[test]
    fn a_markdown_file_is_its_own_document() {
        let dir = design("x\n", &[("a/one.md", 4, "y\n")]);
        let path = format!("{dir}/a/one.md");
        let d = Document::read(&path).expect("reading the file");
        assert_eq!(
            (d.name.as_str(), d.at(2)),
            ("one.md", "one.md:2".to_string())
        );
        assert!(d.text.starts_with("<!-- Header: 4 lines. -->\n"));
    }

    #[test]
    fn a_module_without_a_header_count_or_shorter_than_its_header_is_refused() {
        let dir = design("x\n", &[("a/one.md", 4, "")]);
        std::fs::write(format!("{dir}/a/one.md"), "no header\n").expect("writing a test file");
        let e = Document::read(&dir).unwrap_err();
        assert!(
            e.ends_with("a/one.md:1: the first line does not say `Header: N lines`"),
            "{e}"
        );
        std::fs::write(format!("{dir}/a/one.md"), "<!-- Header: 9 lines. -->\n").expect("write");
        let e = Document::read(&dir).unwrap_err();
        assert!(
            e.ends_with("a/one.md: shorter than its header of 9 lines"),
            "{e}"
        );
    }

    #[test]
    fn a_missing_module_or_index_line_is_refused() {
        let dir = design("x\n", &[("a/one.md", 4, "y\n")]);
        std::fs::remove_file(format!("{dir}/a/one.md")).expect("removing a test file");
        assert!(Document::read(&dir).unwrap_err().contains("a/one.md"));
        std::fs::write(format!("{dir}/README.md"), "# Zed\n").expect("writing a test file");
        assert!(
            Document::read(&dir)
                .unwrap_err()
                .ends_with("README.md: no line <!-- design index -->")
        );
    }
}
