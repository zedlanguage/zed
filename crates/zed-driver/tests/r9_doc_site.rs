//! Comprehensive functional, cross-link, CommonMark, LaTeX-to-MathML,
//! static site determinism, and 4-way differential parity tests for the
//! structured `ZedDoc` documentation compiler (`R9-04c`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_driver::{
    DocIssueKind, DocSiteConfig, DocWorkspace, LinkContext, MAX_STANDALONE_AOT_BYTES, MdBlock,
    MdInline, ResolvedLink, SyntaxMode, TableAlign, build_doc_site, build_doc_site_from_workspace,
    collect_runnable_zed_fences, extract_doc_module_source, extract_doc_workspace,
    format_doc_issue, format_zed_fence_code, highlight_zed_code, inlines_plain_text,
    parse_commonmark, parse_inlines, parse_zed_doc, render_latex_to_mathml,
    validate_workspace_links_and_sections, verify_doc_fence_four_way_parity, verify_doc_workspace,
};

type TestRes = Result<(), Box<dyn Error>>;

static SEQ: AtomicU64 = AtomicU64::new(0);

fn tmp_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!("zed-docsite-{tag}-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    let _ = fs::create_dir_all(&d);
    d
}

#[test]
fn t01_commonmark_blocks_inlines_tables_lists_quotes_escapes() -> TestRes {
    let md = "# Top Heading\n\n\
        Lead *emph* **strong** ~~strike~~ `code` `` `tick` `` [web](https://example.org) \\[esc\\].\n\
        Line two  \nHard break\\\nNext.\n\n\
        > Quoted **text**\n\n\
        - First item\n  - Nested bullet\n- Second item\n\n\
        3. Ordered A\n4. Ordered B\n\n\
        | ColA | ColB | ColC | ColD |\n\
        | :--- | :---: | ---: | --- |\n\
        | a | b | c | d |\n\n\
        ---\n\n\
        ```\n\
        f(x: int) -> int = x + 1;\n\
        ```\n\n\
        ~~~rust\n\
        fn main() {}\n\
        ~~~\n";
    let blocks = parse_commonmark(md);
    assert!(
        matches!(blocks.first(), Some(MdBlock::Heading { level: 1, plain, .. }) if plain == "Top Heading")
    );
    assert!(blocks.iter().any(|b| matches!(b, MdBlock::BlockQuote(_))));
    assert!(blocks.iter().any(|b| matches!(b, MdBlock::ThematicBreak)));
    assert!(blocks.iter().any(|b| matches!(
        b,
        MdBlock::List { ordered: false, items, .. } if items.len() == 2
    )));
    assert!(blocks.iter().any(|b| matches!(
        b,
        MdBlock::List { ordered: true, start: 3, items } if items.len() == 2
    )));
    assert!(blocks.iter().any(|b| matches!(
        b,
        MdBlock::Table { alignments, rows, .. }
            if alignments == &[TableAlign::Left, TableAlign::Center, TableAlign::Right, TableAlign::None]
            && rows.len() == 1
    )));
    // Bare ``` fence defaults to "zed", while ~~~rust stays "rust".
    assert!(blocks.iter().any(|b| matches!(
        b,
        MdBlock::CodeBlock { lang, .. } if lang == "zed"
    )));
    assert!(blocks.iter().any(|b| matches!(
        b,
        MdBlock::CodeBlock { lang, code, .. } if lang == "rust" && code == "fn main() {}"
    )));
    let inl = parse_inlines("*a* _b_ foo_bar_baz **c** __d__ ~~e~~");
    assert!(inl.iter().any(|n| matches!(n, MdInline::Emph(_))));
    assert!(inl.iter().any(|n| matches!(n, MdInline::Strong(_))));
    assert!(inl.iter().any(|n| matches!(n, MdInline::Strike(_))));
    assert!(inlines_plain_text(&inl).contains("foo_bar_baz"));
    Ok(())
}

#[test]
fn t02_latex_mathml_core_frac_sqrt_binom_scripts_delims() -> TestRes {
    let inline = render_latex_to_mathml(r"\frac{a^2 + b_i^2}{\sqrt[3]{x} + \sqrt{y}}", false);
    assert!(
        inline
            .starts_with("<math xmlns=\"http://www.w3.org/1998/Math/MathML\" display=\"inline\">")
    );
    assert!(inline.contains("<mfrac>") && inline.contains("<mroot>") && inline.contains("<msqrt>"));
    assert!(inline.contains("<msup>") && inline.contains("<msubsup>"));

    let sum = render_latex_to_mathml(
        r"\sum_{i=0}^{n} \binom{n}{i} \left( \frac{1}{2} \right)^n",
        true,
    );
    assert!(sum.contains("display=\"block\"") && sum.contains("<munderover>"));
    assert!(sum.contains("linethickness=\"0\"") && sum.contains("stretchy=\"true\""));

    let big_ops = render_latex_to_mathml(
        r"\prod_{k=1}^{m} \int_0^\infty \lim_{x \to 0} \bigcup_{j} \bigcap_{j} \left\lfloor x \right\rfloor \left\lceil y \right\rceil \left\langle u, v \right\rangle \left\| w \right\|",
        true,
    );
    for expected in ["∏", "∫", "lim", "⋃", "⋂", "⌊", "⌋", "⌈", "⌉", "⟨", "⟩", "‖"]
    {
        assert!(
            big_ops.contains(expected),
            "missing `{expected}` in {big_ops}"
        );
    }
    Ok(())
}

#[test]
fn t03_latex_mathml_environments_greek_fonts_accents_ops() -> TestRes {
    let cases = render_latex_to_mathml(
        r"|x| = \begin{cases} x & \text{if } x \ge 0 \\ -x & \text{otherwise} \end{cases}",
        true,
    );
    assert!(cases.contains("<mtable>") && cases.contains("<mtr>") && cases.contains("<mtd>"));
    assert!(cases.contains("<mtext>if</mtext>") || cases.contains("<mtext>if </mtext>"));
    assert!(cases.contains("≥") && cases.contains("{"));

    let mats = render_latex_to_mathml(
        r"\begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix} \begin{bmatrix} a \\ b \end{bmatrix} \begin{vmatrix} c & d \\ e & f \end{vmatrix} \begin{matrix} x \end{matrix} \begin{aligned} y &= 1 \end{aligned}",
        true,
    );
    assert!(mats.contains("(") && mats.contains("[") && mats.contains("|"));

    let rich = render_latex_to_mathml(
        r"\alpha \beta \gamma \delta \varepsilon \varphi \omega \Gamma \Delta \Omega \ell \mathbb{R} \mathbf{v} \mathrm{d} \mathit{x} \mathcal{O} \mathtt{id} \operatorname{clamp} \hat{x} \bar{y} \tilde{z} \vec{u} \dot{q} \overline{AB} \underline{n} \le \ge \ne \approx \equiv \sim \in \notin \subset \subseteq \cup \cap \setminus \to \rightarrow \leftarrow \Rightarrow \Leftarrow \iff \mapsto \forall \exists \neg \land \lor \cdot \times \div \pm \mp \infty \partial \nabla \dots \cdots \ldots \quad \, \; \sin",
        false,
    );
    for expected in [
        "α",
        "ε",
        "φ",
        "Ω",
        "ℓ",
        "ℝ",
        "clamp",
        "≤",
        "≠",
        "≈",
        "≡",
        "∈",
        "∉",
        "⊆",
        "∪",
        "∩",
        "∖",
        "→",
        "⇒",
        "⇔",
        "↦",
        "∀",
        "∃",
        "¬",
        "∧",
        "∨",
        "⋅",
        "×",
        "÷",
        "±",
        "∞",
        "∂",
        "∇",
        "…",
        "⋯",
        "<mspace",
        "<mover",
        "<munder",
        "double-struck",
        "script",
        "monospace",
    ] {
        assert!(rich.contains(expected), "missing `{expected}` in {rich}");
    }
    Ok(())
}

#[test]
fn t04_latex_mathml_currency_guards_escapes_and_adversarial_malformed() -> TestRes {
    // Currency `$5 and $10`, escaped `\$x\$`, and code span `` `$x$` `` MUST NOT trigger math!
    let currency = parse_inlines(r"Costs $5 and $10, escaped \$x\$, code `$y$`, math $x + 1$.");
    let math_nodes: Vec<&str> = currency
        .iter()
        .filter_map(|n| match n {
            MdInline::MathInline(m) => Some(m.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(math_nodes, vec!["x + 1"]);

    // Display math block single-line and multi-line.
    let dm = parse_commonmark("$$E = mc^2$$\n\n$$\na + b\n$$\n");
    assert_eq!(dm.len(), 2);
    assert!(matches!(&dm[0], MdBlock::MathBlock(s) if s == "E = mc^2"));
    assert!(matches!(&dm[1], MdBlock::MathBlock(s) if s == "a + b"));

    // Adversarial / malformed / unknown commands / deep nesting MUST NEVER panic.
    let deep = "{".repeat(80) + "x" + &"}".repeat(80);
    for bad in [
        r"\unknownCmd{1} \left( x + 1",
        r"\begin{cases} a & b \\",
        r"\frac{1}",
        r"\sqrt[3",
        r"x^^^___\\&{}",
        &deep,
    ] {
        let out = render_latex_to_mathml(bad, false);
        assert!(out.starts_with("<math") && out.ends_with("</math>"));
    }
    assert!(render_latex_to_mathml(r"\unknownFoo", false).contains(r"\unknownFoo"));
    Ok(())
}

#[test]
fn t05_zed_default_fence_auto_formatting_highlighting_and_non_zed_verbatim() -> TestRes {
    let messy = "add(x:int,y:int)->int=x+y;\n";
    let formatted = format_zed_fence_code(messy, SyntaxMode::Legacy);
    assert_eq!(formatted, "add(x: int, y: int) -> int = x + y;");

    // Bare expression snippet fallback formatting.
    let expr_fmt = format_zed_fence_code("1+2*3", SyntaxMode::Legacy);
    assert_eq!(expr_fmt, "1 + 2 * 3");

    // Partial unparseable snippet falls back safely verbatim.
    let partial = "x -> -> ???";
    assert_eq!(format_zed_fence_code(partial, SyntaxMode::Legacy), partial);

    let hl = highlight_zed_code(
        "// note\nstruct Pt { x: int = 1 }\nf() -> Pt | #err = \"hi\";",
        SyntaxMode::Legacy,
    );
    for cls in [
        "zed-cmt", "zed-kw", "zed-ty", "zed-num", "zed-atom", "zed-str",
    ] {
        assert!(hl.contains(cls), "missing highlight class `{cls}` in {hl}");
    }

    // In rendered HTML: bare ``` and ```zed auto-format, while ```rust stays verbatim!
    let src = "/// Example:\n\
        /// ```\n\
        /// f(x:int)->int=x+1;\n\
        /// ```\n\
        /// ```rust\n\
        ///   fn  raw(  ) {  }\n\
        /// ```\n\
        demo() -> int = 1;\n";
    let m = extract_doc_module_source("pkg", "demo", "demo.zed", src, DocSiteConfig::default())?;
    let ws = DocWorkspace::from_modules(vec![m]);
    let out_dir = tmp_dir("fence_fmt");
    let _ = build_doc_site_from_workspace(&ws, &out_dir, DocSiteConfig::default())?;
    let html = fs::read_to_string(out_dir.join("modules/pkg/demo.html"))?;
    assert!(html.contains("lang-zed") && html.contains("zed-ty"));
    assert!(html.contains("  fn  raw(  ) {  }"));
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn t06_checked_cross_links_lexical_order_and_suggestions() -> TestRes {
    let geom_src = "//! Geometry primitives.\n\n\
        /// 2D point.\n\
        struct Point {\n\
            /// Horizontal coordinate.\n\
            x: int,\n\
            /// Vertical coordinate.\n\
            y: int,\n\
        }\n\
        /// Distance helper.\n\
        Point.dist() -> int = this.x + this.y;\n";
    let app_src = "import geom.{Point};\n\
        import geom as g;\n\
        /// Uses [x], [Point], [Point.dist], [Point::x], [g.Point], [geom.Point], [demo.geom.Point], [#badArg], [custom][Point].\n\
        ///\n\
        /// ## Params\n\
        /// - [x]: input value.\n\
        ///\n\
        /// ## Fails\n\
        /// - [#badArg]: when negative.\n\
        compute(x: int) -> int | #badArg = if x < 0 { #badArg } else { x };\n";
    let m1 = extract_doc_module_source(
        "demo",
        "geom",
        "geom.zed",
        geom_src,
        DocSiteConfig::default(),
    )?;
    let m2 =
        extract_doc_module_source("demo", "app", "app.zed", app_src, DocSiteConfig::default())?;
    let ws = DocWorkspace::from_modules(vec![m1, m2]);
    let (checked, issues) = validate_workspace_links_and_sections(&ws);
    assert!(checked >= 9);
    assert!(issues.is_empty(), "unexpected link issues: {issues:?}");

    let app_mod = ws
        .modules
        .iter()
        .find(|m| m.mod_path == "app")
        .ok_or("app missing")?;
    let item = app_mod.items.first().ok_or("compute missing")?;
    let ctx = LinkContext {
        module: app_mod,
        item: Some(item),
    };
    assert!(matches!(
        ws.index.resolve_link(&ctx, "x"),
        ResolvedLink::Param { .. }
    ));
    assert!(matches!(
        ws.index.resolve_link(&ctx, "#badArg"),
        ResolvedLink::Atom { .. }
    ));
    assert!(matches!(
        ws.index.resolve_link(&ctx, "Point"),
        ResolvedLink::Item { .. }
    ));
    assert!(matches!(
        ws.index.resolve_link(&ctx, "g.Point"),
        ResolvedLink::Item { .. }
    ));
    assert!(matches!(
        ws.index.resolve_link(&ctx, "geom"),
        ResolvedLink::Module { .. }
    ));
    // Typo suggestion test.
    assert_eq!(
        ws.index.resolve_link(&ctx, "Poin"),
        ResolvedLink::Unresolved {
            suggestion: Some("Point".to_owned()),
        }
    );
    Ok(())
}

#[test]
fn t07_structured_sections_validation_bogus_params_tparams_fields() -> TestRes {
    let bad_src = "/// Mentions [compue] typo.\n\
        ///\n\
        /// ## Params\n\
        /// - [bogus_p]: does not exist.\n\
        compute(val: int) -> int = val;\n\
        /// Generic box.\n\
        ///\n\
        /// ## Type Params\n\
        /// - [U]: wrong type param.\n\
        ///\n\
        /// ## Fields\n\
        /// - [missing_f]: wrong field.\n\
        struct Boxed(positional T) { inner: T }\n";
    let m = extract_doc_module_source("p", "bad", "bad.zed", bad_src, DocSiteConfig::default())?;
    let ws = DocWorkspace::from_modules(vec![m]);
    let (_checked, issues) = validate_workspace_links_and_sections(&ws);
    assert!(
        issues.iter().any(|i| i.kind == DocIssueKind::UnresolvedLink
            && i.suggestion.as_deref() == Some("compute"))
    );
    assert!(issues.iter().any(|i| i.kind == DocIssueKind::UnknownParam));
    assert!(
        issues
            .iter()
            .any(|i| i.kind == DocIssueKind::UnknownTypeParam)
    );
    assert!(issues.iter().any(|i| i.kind == DocIssueKind::UnknownField));
    let formatted = format_doc_issue(&issues[0]);
    assert!(formatted.contains("did you mean"));

    // `--strict-links` fails site generation cleanly.
    let out_dir = tmp_dir("strict_fail");
    let cfg = DocSiteConfig {
        strict_links: true,
        ..DocSiteConfig::default()
    };
    assert!(build_doc_site_from_workspace(&ws, &out_dir, cfg).is_err());
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn t08_whole_codebase_multi_package_site_build_and_byte_determinism() -> TestRes {
    let root = tmp_dir("multi_pkg_src");
    let pkg_a = root.join("math");
    let pkg_b = root.join("app");
    fs::create_dir_all(pkg_a.join("src"))?;
    fs::create_dir_all(pkg_b.join("src"))?;
    fs::create_dir_all(root.join("target"))?;
    fs::write(
        root.join("target/ignored.zed"),
        "should_skip() -> int = 0;\n",
    )?;
    fs::write(
        pkg_a.join("zed.manifest"),
        "package = \"math\"\nversion = \"0.1.0\"\n",
    )?;
    fs::write(
        pkg_b.join("zed.manifest"),
        "package = \"app\"\nversion = \"0.1.0\"\n",
    )?;
    fs::write(
        pkg_a.join("src/vec.zed"),
        "//! Vector algebra with $a \\cdot b = \\sum_{i=1}^n a_i b_i$.\n\n\
         /// 2D vector.\n\
         struct Vec2 {\n\
             /// X component.\n\
             x: int,\n\
             /// Y component.\n\
             y: int,\n\
         }\n\
         /// Dot product with [other].\n\
         /// ## Params\n\
         /// - [other]: right-hand [Vec2].\n\
         /// ## Returns\n\
         /// Scalar dot product $x_1 x_2 + y_1 y_2$.\n\
         Vec2.dot(other: Vec2) -> int = this.x * other.x + this.y * other.y;\n",
    )?;
    fs::write(
        pkg_b.join("src/main.zed"),
        "/// Top module doc separated by blank line.\n\n\
         /// Calls [math.vec.Vec2.dot] and {@sig run_app} and {@eval 20 + 22}.\n\
         run_app() -> int = 42;\n",
    )?;

    let out1 = tmp_dir("site_run1");
    let out2 = tmp_dir("site_run2");
    let cfg = DocSiteConfig {
        strict_links: true,
        ..DocSiteConfig::default()
    };
    let rep1 = build_doc_site(&root, &out1, cfg)?;
    let rep2 = build_doc_site(&root, &out2, cfg)?;
    assert_eq!(rep1.modules, 2);
    assert_eq!(rep1.items, 3);
    assert_eq!(rep1.files_written.len(), rep2.files_written.len());
    for (p1, p2) in rep1.files_written.iter().zip(rep2.files_written.iter()) {
        assert_eq!(
            fs::read(p1)?,
            fs::read(p2)?,
            "non-deterministic output at {}",
            p1.display()
        );
    }
    let idx = fs::read_to_string(out1.join("index.html"))?;
    assert!(
        idx.contains("Package math") && idx.contains("Package app") && !idx.contains("should_skip")
    );
    let vec_html = fs::read_to_string(out1.join("modules/math/vec.html"))?;
    assert!(
        vec_html.contains("<math ")
            && vec_html.contains("Vec2.dot")
            && vec_html.contains("param-chip")
    );
    let search = fs::read_to_string(out1.join("assets/search_index.json"))?;
    assert!(search.contains("\"Vec2.dot\"") && search.contains("\"run_app\""));
    let _ = fs::remove_dir_all(&root);
    let _ = fs::remove_dir_all(&out1);
    let _ = fs::remove_dir_all(&out2);
    Ok(())
}

#[test]
fn t09_visibility_doc_hidden_private_interfaces_laws_and_inline_fields() -> TestRes {
    let src = "/// Public algebraic interface.\n\
        interface Monoid(positional T) {\n\
            /// Identity element.\n\
            empty: T,\n\
            /// Associativity law.\n\
            law assoc(a: int, b: int) = a + b == b + a,\n\
        }\n\
        /// Public alias.\n\
        /// ## Variants\n\
        /// - [#none]: empty state.\n\
        /// ## Invariants\n\
        /// Always valid.\n\
        /// ## Laws\n\
        /// Reflexive.\n\
        /// ## Examples\n\
        /// ```zed,no-run\n\
        /// f(x: int) -> int = x;\n\
        /// ```\n\
        /// ## Notes\n\
        /// Pure type.\n\
        type MaybeInt = int | #none;\n\
        @docHidden\n\
        hidden_fn() -> int = 0;\n\
        local helper_fn() -> int = 1;\n";
    let pub_mod = extract_doc_module_source("p", "vis", "vis.zed", src, DocSiteConfig::default())?;
    assert_eq!(pub_mod.items.len(), 2);
    assert_eq!(pub_mod.items[0].laws.len(), 1);
    assert!(pub_mod.items[1].failure_atoms.contains(&"#none".to_owned()));

    let priv_cfg = DocSiteConfig {
        document_private: true,
        ..DocSiteConfig::default()
    };
    let priv_mod = extract_doc_module_source("p", "vis", "vis.zed", src, priv_cfg)?;
    assert_eq!(priv_mod.items.len(), 3);
    assert!(
        priv_mod
            .items
            .iter()
            .any(|i| i.name == "helper_fn" && i.is_local)
    );
    assert!(!priv_mod.items.iter().any(|i| i.name == "hidden_fn"));

    let ws = DocWorkspace::from_modules(vec![priv_mod]);
    let rep = verify_doc_workspace(&ws, SyntaxMode::Legacy)?;
    assert!(rep.errors.is_empty(), "errors: {:?}", rep.errors);
    assert_eq!(rep.fences_ok, 1);

    let out_dir = tmp_dir("vis_site");
    let _ = build_doc_site_from_workspace(&ws, &out_dir, priv_cfg)?;
    let html = fs::read_to_string(out_dir.join("modules/p/vis.html"))?;
    assert!(
        html.contains("Interface Laws")
            && html.contains("helper_fn")
            && !html.contains("hidden_fn")
    );
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn t10_executable_doc_fences_four_way_differential_parity_under_1mb() -> TestRes {
    let dir = tmp_dir("parity_doc");
    let path = dir.join("parity_doc.zed");
    fs::write(
        &path,
        "/// Computes a sum of squares.\n\
         ///\n\
         /// ## Examples\n\
         /// ```\n\
         /// sq(n: int) -> int = n * n;\n\
         /// main() -> int = sq(3) + sq(4);\n\
         /// ```\n\
         /// ```zed\n\
         /// main() -> Utf8String = \"zed\" ++ \"-doc\";\n\
         /// ```\n\
         sum_sq(a: int, b: int) -> int = a * a + b * b;\n",
    )?;
    let ws = extract_doc_workspace(&path, DocSiteConfig::default())?;
    let rep = verify_doc_workspace(&ws, SyntaxMode::Legacy)?;
    assert!(rep.errors.is_empty(), "doc --test errors: {:?}", rep.errors);
    assert_eq!(rep.fences_ok, 2);

    let fences = collect_runnable_zed_fences(&ws.modules[0]);
    assert_eq!(fences.len(), 2);
    for (idx, code) in fences.iter().enumerate() {
        let tag = format!("r9_doc_fence_{idx}");
        let oracle = verify_doc_fence_four_way_parity(&tag, code, SyntaxMode::Legacy)?;
        assert!(
            oracle.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "stripped AOT ELF {} B >= 1 MB",
            oracle.aot_size_bytes
        );
        assert_eq!(oracle.kernel_canonical, oracle.jit_pre_pe_canonical);
        assert_eq!(oracle.kernel_canonical, oracle.jit_post_pe_canonical);
        assert_eq!(oracle.kernel_canonical, oracle.aot_canonical);
    }
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

const KITCHEN_SINK_SRC: &str = "//! Kitchen-sink module.\n\
    //! ### Overview\n\
    //! $$\n\
    //! \\sum_{i=1}^{n} i\n\
    //! $$\n\
    //! 1. first\n\
    //! 3. third\n\
    //! - bullet\n\
    //! > quoted note\n\
    //! | A | B | C | D |\n\
    //! | --- | :--- | :---: | ---: |\n\
    //! | 1 | 2 | 3 | 4 |\n\
    //! ---\n\
    //! Inline `code` *em* **strong** ~~strike~~ [web](https://example.org) and hard\\\n\
    //! break.\n\
    //! Directives: {@link Box}, {@sig Box}, {@sig ks.Box}, {@type imported_fn}, {@source Box}, {@eval 2 + 3}, {@eval unbound_var}.\n\
    //! Broken [no_such_sym].\n\n\
    import dep.{imported_fn};\n\
    /// Boxed container for [T] with [val] and [fn_opt].\n\
    /// ## Type Params\n\
    /// - [T]: payload type.\n\
    /// - [U]: extra type.\n\
    /// ## Fields\n\
    /// - [val]: stored count.\n\
    /// ## Fails\n\
    /// - [#bad]: failure case.\n\
    /// ## Invariants\n\
    /// - non-negative\n\
    /// ## Laws\n\
    /// - reflexive\n\
    /// ## Notes\n\
    /// ```json\n\
    /// {\"k\": 1}\n\
    /// ```\n\
    /// ```no-run\n\
    /// // trailing comment\n\
    /// 1 + 2\n\
    /// ```\n\
    local struct Box(positional T, U) {\n\
        /// Primary field.\n\
        val: int = 7,\n\
        local hidden: int = 1,\n\
    }\n\
    /// Local fn with [a].\n\
    local fn_opt(positional a: int = 1, b: int = 2) -> int | #bad = a + b;\n\
    /// Interface with import.\n\
    interface Ord {\n\
        import Eq,\n\
        x: int,\n\
    }\n";

#[test]
fn t11_kitchen_sink_html_render_and_sig_edges() -> TestRes {
    let cfg = DocSiteConfig {
        document_private: true,
        ..DocSiteConfig::default()
    };
    let m1 = extract_doc_module_source("pkg/a", "ks", "b.zed", KITCHEN_SINK_SRC, cfg)?;
    let m2 =
        extract_doc_module_source("pkg/a", "ks", "a.zed", "/// Other.\nz() -> int = 0;\n", cfg)?;
    let m3 = extract_doc_module_source(
        "pkg2",
        "dep",
        "c.zed",
        "/// Dep.\nimported_fn() -> int = 1;\n",
        cfg,
    )?;
    let ws = DocWorkspace::from_modules(vec![m1, m2, m3]);
    assert!(ws.index.lookup_exact("ks.Box").is_some());
    assert_eq!(format_zed_fence_code("   ", SyntaxMode::Legacy), "");
    assert!(highlight_zed_code("x // c\n  ", SyntaxMode::Legacy).contains("zed-cmt"));

    let out = tmp_dir("kitchen_sink");
    let rep = build_doc_site_from_workspace(&ws, &out, cfg)?;
    assert!(!rep.link_warnings.is_empty());
    let html = fs::read_to_string(out.join("modules/pkg-a/ks.html"))?;
    assert!(html.contains("<table>") && html.contains("text-align:center"));
    assert!(html.contains("<ol start=\"3\">") || html.contains("<ol>"));
    assert!(html.contains("<blockquote>") && html.contains("<hr/>") && html.contains("<em>"));
    assert!(html.contains("<strong>") && html.contains("<del>") && html.contains("tparam-chip"));
    assert!(
        html.contains("field-chip")
            && html.contains("atom-pill")
            && html.contains("= <code>7</code>")
    );
    let _ = fs::remove_dir_all(&out);
    Ok(())
}

#[test]
fn t12_discover_manifests_symlinks_and_errors() -> TestRes {
    let root = tmp_dir("disc_edges");
    let def_cfg = DocSiteConfig::default();
    assert!(extract_doc_workspace(&root.join("missing.zed"), def_cfg).is_err());
    assert!(build_doc_site(&root.join("missing.zed"), &root.join("o"), def_cfg).is_err());
    let bad_zed = root.join("bad_syntax.zed");
    fs::write(&bad_zed, "f( = ;\n")?;
    assert!(extract_doc_workspace(&bad_zed, def_cfg).is_err());
    let _ = fs::remove_file(&bad_zed);

    let p_name = root.join("p_name");
    let p_cprefix = root.join("p_cprefix");
    let p_empty = root.join("p_empty");
    let p_nomani = root.join("p_nomani");
    for d in [&p_name, &p_cprefix, &p_empty, &p_nomani] {
        fs::create_dir_all(d)?;
    }
    fs::create_dir_all(root.join(".hidden"))?;
    fs::create_dir_all(root.join("build"))?;
    fs::create_dir_all(root.join("target"))?;
    fs::write(root.join(".hidden/skip.zed"), "a() -> int = 1;\n")?;
    fs::write(root.join("build/skip.zed"), "b() -> int = 1;\n")?;
    fs::write(root.join("target/skip.zed"), "c() -> int = 1;\n")?;
    fs::write(root.join("README.txt"), "ignored\n")?;
    fs::write(p_name.join("zed.manifest"), "name = \"named_pkg\"\n")?;
    fs::write(p_name.join("a@b.zed"), "/// A.\nf() -> int = 1;\n")?;
    fs::write(p_cprefix.join("zed.manifest"), "cprefix = \"cppkg\";\n")?;
    fs::write(p_cprefix.join("u.zed"), "/// U.\ng() -> int = 2;\n")?;
    fs::write(p_empty.join("zed.manifest"), "# empty manifest\n")?;
    fs::write(p_empty.join("v.zed"), "/// V.\nh() -> int = 3;\n")?;
    fs::write(p_nomani.join("w.zed"), "/// W.\nk() -> int = 4;\n")?;
    #[cfg(unix)]
    let _ = std::os::unix::fs::symlink(p_name.join("a@b.zed"), root.join("link.zed"));

    let ws = extract_doc_workspace(&root, DocSiteConfig::default())?;
    assert_eq!(ws.modules.len(), 4);
    assert!(
        ws.modules
            .iter()
            .any(|m| m.pkg == "named_pkg" && m.mod_path == "a_b")
    );
    assert!(ws.modules.iter().any(|m| m.pkg == "cppkg"));
    assert!(ws.modules.iter().any(|m| m.pkg == "p_empty"));
    let _ = fs::remove_dir_all(&root);
    Ok(())
}

#[test]
fn t13_latex_parser_and_table_edges() -> TestRes {
    let deep = "{".repeat(40) + "x" + &"}".repeat(40);
    let m_deep = render_latex_to_mathml(&deep, false);
    assert!(m_deep.starts_with("<math "));

    let rich = r"\text x + \text{a{b}c^d_e&f[g] \alpha} + [a] + \left[x\right] + \left. y \right. + \left\| z \right\| + \langle u \rangle + \operatorname{gcd} + \sin + \mathbb{RCNZQHP} + \mathbf{v} + \mathcal{F} + \mathtt{t} + \widehat{x} + \overline{y} + \underline{z} + \vec{w} + \ddot{q} + \, \: \; \quad \qquad \! + \unknowncmd + \begin{aligned} a &= 1 \\ \end{aligned}";
    let out = render_latex_to_mathml(rich, true);
    assert!(out.contains("<mo>[</mo>") && out.contains("<mo>]</mo>"));
    assert!(out.contains('⟨') && out.contains('⟩') && out.contains('ℝ'));
    assert!(out.contains("mspace") && out.contains("mtable"));

    let envs = r"\begin{pmatrix}1&2\\3&4\end{pmatrix}\begin{bmatrix}a\end{bmatrix}\begin{vmatrix}b\end{vmatrix}\begin{cases}1&x>0\end{cases}";
    let out_env = render_latex_to_mathml(envs, true);
    assert!(out_env.contains("mtable") && out_env.contains('('));

    let extra = render_latex_to_mathml(r"a < b' + \text{v123\\ \le \foo} + \text } + \", false);
    assert!(
        extra.contains("&lt;")
            && extra.contains("&#39;")
            && extra.contains("v123")
            && extra.contains('≤')
    );
    Ok(())
}

#[test]
fn t14_markdown_inline_and_parse_doc_edges() -> TestRes {
    let deep_bq = "> ".repeat(20) + "leaf\n";
    assert!(!parse_commonmark(&deep_bq).is_empty());

    let md = "$$\n a + b\nc $$\n\n$$ inline_start\nend $$\n\n| H1 | H2 |\n| --- | --- |\n| only_one |\n\n| not a table\njust prose\n\n- item 1\n\n  continuation\n  - nested\n";
    let blocks = parse_commonmark(md);
    assert!(blocks.iter().any(|b| matches!(b, MdBlock::MathBlock(_))));
    assert!(blocks.iter().any(|b| matches!(b, MdBlock::Table { .. })));

    for case in [
        "unclosed `tick",
        "unclosed [br",
        "unclosed (p",
        r"plain \a backslash",
        "{@} {@a\nb} {@x {@y",
        "[] [a][b\nc] [123] [#] [a.] [a::] [a$b] [a](u",
        "$$ $ x$ $x $$ $5$10 $10, or $x $5 and $x $5 or $x $5 to $x $unclosed",
        "~t~ foo_bar_baz _foo_bar_ * sp *a `b*` c* *a \\* b* *un1 *un2 *un3",
    ] {
        assert!(!parse_inlines(case).is_empty());
    }
    let plain = inlines_plain_text(&parse_inlines("[lnk](u) {@tag} {@t a}\nline2  \nline3"));
    assert!(plain.contains("lnk") && plain.contains("{@tag}") && plain.contains("{@t a}"));

    let deep_em = "*a ".repeat(15) + "x" + &" a*".repeat(15);
    assert!(!parse_inlines(&deep_em).is_empty());

    let doc_lines: Vec<String> = vec![
        "Summary with > quote and *em* and [l](https://x.y).".to_owned(),
        "> quoted [sym1]".to_owned(),
        "| [sym2] |".to_owned(),
        "| --- |".to_owned(),
        "| [sym3] |".to_owned(),
        "## Params".to_owned(),
        "- `code_p`: via code".to_owned(),
        "- plain_p: via plain".to_owned(),
        "- [dash_p] - via dash".to_owned(),
        "- ".to_owned(),
    ];
    let pdoc = parse_zed_doc(&doc_lines);
    assert_eq!(pdoc.sections.params.len(), 3);
    assert!(pdoc.cross_links.iter().any(|l| l == "sym1"));
    assert!(pdoc.cross_links.iter().any(|l| l == "sym2"));
    assert!(pdoc.cross_links.iter().any(|l| l == "sym3"));
    Ok(())
}

#[test]
fn t15_verify_errors_fences_and_levenshtein_tiebreak() -> TestRes {
    let src = "//! Module with broken [nope] link.\n\
        //! ```\n\
        //! main() -> int = 7;\n\
        //! ```\n\
        /// Docs with bad evals {@eval unbound_var} and {@eval @@@}.\n\
        /// ## Params\n\
        /// - [aa]: bogus param testing tie-break.\n\
        /// ## Examples\n\
        /// ```\n\
        /// broken_fn( = ;\n\
        /// ```\n\
        /// ```\n\
        /// main() -> int = 1 / 0;\n\
        /// ```\n\
        ab(ac: int, ab: int) -> int = ac + ab;\n\
        /// Sibling [aa] tie-break.\n\
        ac() -> int = 2;\n";
    let m = extract_doc_module_source("p", "v", "v.zed", src, DocSiteConfig::default())?;
    assert_eq!(collect_runnable_zed_fences(&m).len(), 3);
    let ws = DocWorkspace::from_modules(vec![m]);
    let rep = verify_doc_workspace(&ws, SyntaxMode::Legacy)?;
    assert!(
        rep.errors
            .iter()
            .any(|e| e.item == "<module>" && e.kind == DocIssueKind::UnresolvedLink)
    );
    assert!(
        rep.errors
            .iter()
            .any(|e| e.kind == DocIssueKind::UnknownParam && e.suggestion.as_deref() == Some("ab"))
    );
    assert!(
        rep.errors
            .iter()
            .any(|e| e.kind == DocIssueKind::DirectiveError)
    );
    assert!(
        rep.errors
            .iter()
            .any(|e| e.kind == DocIssueKind::FenceError)
    );
    let tie = rep
        .errors
        .iter()
        .find(|e| e.item == "ac" && e.kind == DocIssueKind::UnresolvedLink)
        .ok_or("missing tie-break issue")?;
    assert_eq!(tie.suggestion.as_deref(), Some("ab"));
    assert!(format_doc_issue(tie).contains("did you mean `ab`"));
    Ok(())
}

#[test]
fn t16_security_xss_path_traversal_law_links_and_local_fields() -> TestRes {
    // P0-1: XSS URL scheme sanitization + safe URL allowlist.
    let xss_src = "//! Links: [bad1](javascript:alert(1)) [bad2](  JaVaScRiPt:alert(1)) \
        [bad3](java\tscript:alert(1)) [bad4](vbscript:msgbox(1)) \
        [bad5](data:text/html,<script>1</script>) [bad6](//evil.example/x) [bad7]( ) \
        [ok1](https://example.org) [ok2](http://example.org/p) [ok3](mailto:a@b.org) \
        [ok4](#sec) [ok5](/docs/a.html) [ok6](./other.html#sec) [ok7](page.html#x).\n\n\
        /// Struct with public and local fields.\n\
        struct Vault {\n\
            pub_val: int,\n\
            local secret_val: int,\n\
        }\n\
        /// Interface with unresolved cross-link inside a law doc comment.\n\
        interface LawCheck {\n\
            /// Broken law ref [missing_in_law].\n\
            law id(x: int) = x == x,\n\
        }\n";
    let pub_cfg = DocSiteConfig::default();
    let m_pub = extract_doc_module_source("..", "index", "evil.zed", xss_src, pub_cfg)?;
    let m_dot =
        extract_doc_module_source("a..b.", "m", "m.zed", "/// M.\nf() -> int = 1;\n", pub_cfg)?;
    assert_eq!(m_pub.items[0].fields.len(), 1);
    assert_eq!(m_pub.items[0].fields[0].name, "pub_val");

    let ws_trav = DocWorkspace::from_modules(vec![m_pub, m_dot]);
    let test_rep = verify_doc_workspace(&ws_trav, SyntaxMode::Legacy)?;
    assert!(test_rep.errors.iter().any(|e| {
        e.item == "LawCheck.id"
            && e.kind == DocIssueKind::UnresolvedLink
            && e.message.contains("missing_in_law")
    }));
    let out = tmp_dir("p0_security");
    let strict_cfg = DocSiteConfig {
        strict_links: true,
        ..pub_cfg
    };
    assert!(build_doc_site_from_workspace(&ws_trav, &out, strict_cfg).is_err());

    let rep = build_doc_site_from_workspace(&ws_trav, &out, pub_cfg)?;
    assert!(fs::read_to_string(out.join("index.html"))?.contains("<h1>Zed Documentation</h1>"));
    assert!(out.join("modules/item/index.html").is_file());
    assert!(out.join("modules/a.b/m.html").is_file());
    assert!(rep.files_written.iter().all(|p| p.starts_with(&out)));

    let mod_html = fs::read_to_string(out.join("modules/item/index.html"))?;
    let low = mod_html.to_ascii_lowercase();
    assert!(
        !low.contains("javascript:")
            && !low.contains("vbscript:")
            && !low.contains("data:text/html")
    );
    assert!(!mod_html.contains("href=\"//evil.example"));
    for safe in [
        "href=\"#\"",
        "href=\"https://example.org\"",
        "href=\"http://example.org/p\"",
        "href=\"mailto:a@b.org\"",
        "href=\"#sec\"",
        "href=\"./other.html#sec\"",
        "href=\"page.html#x\"",
    ] {
        assert!(mod_html.contains(safe), "missing safe href {safe}");
    }
    assert!(!parse_inlines(&format!("{}}}", "{@x\n".repeat(32))).is_empty());
    assert!(!parse_inlines(&format!("{}\n}}", "{@x ".repeat(32))).is_empty());
    let _ = fs::remove_dir_all(&out);
    Ok(())
}
