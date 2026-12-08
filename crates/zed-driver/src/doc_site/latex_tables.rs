//! Data-driven lookup tables and linear tokenizer for pure-Rust offline
//! LaTeX-to-MathML rendering (`R9-04c` `ZedDoc`).

#![forbid(unsafe_code)]

const GREEK: &[(&str, &str)] = &[
    ("Delta", "Δ"),
    ("Gamma", "Γ"),
    ("Lambda", "Λ"),
    ("Omega", "Ω"),
    ("Phi", "Φ"),
    ("Pi", "Π"),
    ("Psi", "Ψ"),
    ("Sigma", "Σ"),
    ("Theta", "Θ"),
    ("Upsilon", "Υ"),
    ("Xi", "Ξ"),
    ("alpha", "α"),
    ("beta", "β"),
    ("chi", "χ"),
    ("delta", "δ"),
    ("ell", "ℓ"),
    ("epsilon", "ϵ"),
    ("eta", "η"),
    ("gamma", "γ"),
    ("iota", "ι"),
    ("kappa", "κ"),
    ("lambda", "λ"),
    ("mu", "μ"),
    ("nu", "ν"),
    ("omega", "ω"),
    ("phi", "ϕ"),
    ("pi", "π"),
    ("psi", "ψ"),
    ("rho", "ρ"),
    ("sigma", "σ"),
    ("tau", "τ"),
    ("theta", "θ"),
    ("upsilon", "υ"),
    ("varepsilon", "ε"),
    ("varphi", "φ"),
    ("varpi", "ϖ"),
    ("varrho", "ϱ"),
    ("varsigma", "ς"),
    ("vartheta", "ϑ"),
    ("xi", "ξ"),
    ("zeta", "ζ"),
];

const BIG_OPS: &[(&str, (&str, bool))] = &[
    ("bigcap", ("⋂", true)),
    ("bigcup", ("⋃", true)),
    ("inf", ("inf", true)),
    ("int", ("∫", false)),
    ("lim", ("lim", true)),
    ("max", ("max", true)),
    ("min", ("min", true)),
    ("oint", ("∮", false)),
    ("prod", ("∏", true)),
    ("sum", ("∑", true)),
    ("sup", ("sup", true)),
];

const NAMED_FUNCS: &[&str] = &[
    "Pr", "arccos", "arcsin", "arctan", "arg", "cos", "cosh", "cot", "csc", "deg", "det", "dim",
    "exp", "gcd", "ker", "ln", "log", "sec", "sin", "sinh", "tan", "tanh",
];

const OPERATORS: &[(&str, &str)] = &[
    ("#", "#"),
    ("$", "$"),
    ("%", "%"),
    ("&", "&"),
    ("Leftarrow", "⇐"),
    ("Leftrightarrow", "⇔"),
    ("Rightarrow", "⇒"),
    ("_", "_"),
    ("angle", "∠"),
    ("approx", "≈"),
    ("bot", "⊥"),
    ("cap", "∩"),
    ("cdot", "⋅"),
    ("cdots", "⋯"),
    ("circ", "∘"),
    ("cong", "≅"),
    ("cup", "∪"),
    ("ddots", "⋱"),
    ("div", "÷"),
    ("dots", "…"),
    ("emptyset", "∅"),
    ("equiv", "≡"),
    ("exists", "∃"),
    ("forall", "∀"),
    ("ge", "≥"),
    ("geq", "≥"),
    ("gets", "←"),
    ("iff", "⇔"),
    ("in", "∈"),
    ("infty", "∞"),
    ("land", "∧"),
    ("ldots", "…"),
    ("le", "≤"),
    ("leftarrow", "←"),
    ("leftrightarrow", "↔"),
    ("leq", "≤"),
    ("lnot", "¬"),
    ("lor", "∨"),
    ("mapsto", "↦"),
    ("mid", "∣"),
    ("mp", "∓"),
    ("nabla", "∇"),
    ("ne", "≠"),
    ("neg", "¬"),
    ("neq", "≠"),
    ("ni", "∋"),
    ("notin", "∉"),
    ("oplus", "⊕"),
    ("otimes", "⊗"),
    ("parallel", "∥"),
    ("partial", "∂"),
    ("perp", "⊥"),
    ("pm", "±"),
    ("propto", "∝"),
    ("rightarrow", "→"),
    ("setminus", "∖"),
    ("sim", "∼"),
    ("simeq", "≃"),
    ("subset", "⊂"),
    ("subseteq", "⊆"),
    ("supset", "⊃"),
    ("supseteq", "⊇"),
    ("times", "×"),
    ("to", "→"),
    ("top", "⊤"),
    ("varnothing", "∅"),
    ("vdots", "⋮"),
    ("vee", "∨"),
    ("wedge", "∧"),
    ("{", "{"),
    ("|", "‖"),
    ("}", "}"),
];

const DELIMITERS: &[(&str, &str)] = &[
    ("Vert", "‖"),
    ("backslash", "\\"),
    ("langle", "⟨"),
    ("lbrace", "{"),
    ("lceil", "⌈"),
    ("lfloor", "⌊"),
    ("rangle", "⟩"),
    ("rbrace", "}"),
    ("rceil", "⌉"),
    ("rfloor", "⌋"),
    ("vert", "|"),
    ("{", "{"),
    ("|", "‖"),
    ("}", "}"),
];

const ACCENTS: &[(&str, (&str, bool, bool))] = &[
    ("bar", ("¯", false, false)),
    ("ddot", ("¨", false, false)),
    ("dot", ("˙", false, false)),
    ("hat", ("^", false, false)),
    ("overline", ("¯", false, true)),
    ("tilde", ("~", false, false)),
    ("underline", ("_", true, true)),
    ("vec", ("→", false, false)),
    ("widehat", ("^", false, true)),
    ("widetilde", ("~", false, true)),
];

const MATHVARIANTS: &[(&str, &str)] = &[
    ("mathbb", "double-struck"),
    ("mathbf", "bold"),
    ("mathcal", "script"),
    ("mathit", "italic"),
    ("mathrm", "normal"),
    ("mathtt", "monospace"),
];

const BLACKBOARD: &[(char, char)] = &[
    ('C', 'ℂ'),
    ('H', 'ℍ'),
    ('N', 'ℕ'),
    ('P', 'ℙ'),
    ('Q', 'ℚ'),
    ('R', 'ℝ'),
    ('Z', 'ℤ'),
];

const SPACES: &[(&str, &str)] = &[
    (" ", "0.25em"),
    ("!", "-0.167em"),
    (",", "0.167em"),
    (":", "0.222em"),
    (";", "0.278em"),
    ("qquad", "2em"),
    ("quad", "1em"),
];

const ENVS: &[(&str, (&str, &str))] = &[
    ("Bmatrix", ("{", "}")),
    ("Vmatrix", ("‖", "‖")),
    ("align", ("", "")),
    ("align*", ("", "")),
    ("aligned", ("", "")),
    ("bmatrix", ("[", "]")),
    ("cases", ("{", "")),
    ("gathered", ("", "")),
    ("matrix", ("", "")),
    ("pmatrix", ("(", ")")),
    ("vmatrix", ("|", "|")),
];

fn bsearch<T: Copy>(table: &[(&str, T)], cmd: &str) -> Option<T> {
    table
        .binary_search_by_key(&cmd, |&(k, _)| k)
        .ok()
        .map(|i| table[i].1)
}

/// Maps standard LaTeX Greek letter commands (without leading `\`) to Unicode glyphs.
#[must_use]
pub(super) fn lookup_greek(cmd: &str) -> Option<&'static str> {
    bsearch(GREEK, cmd)
}

/// Maps LaTeX big operators supporting `\munderover` limits to their Unicode glyphs.
#[must_use]
pub(super) fn lookup_big_operator(cmd: &str) -> Option<(&'static str, bool)> {
    bsearch(BIG_OPS, cmd)
}

/// Returns `true` for standard named function operators (`\sin`, `\log`, ...).
#[must_use]
pub(super) fn is_named_func(cmd: &str) -> bool {
    NAMED_FUNCS.binary_search(&cmd).is_ok()
}

/// Maps LaTeX operators, relations, arrows, logic symbols, and punctuation to Unicode.
#[must_use]
pub(super) fn lookup_operator(cmd: &str) -> Option<&'static str> {
    bsearch(OPERATORS, cmd)
}

/// Maps LaTeX delimiter commands (without leading `\`) to Unicode delimiter glyphs.
#[must_use]
pub(super) fn lookup_delimiter(cmd: &str) -> Option<&'static str> {
    bsearch(DELIMITERS, cmd)
}

/// Maps LaTeX accent commands (without leading `\`) to `(glyph, is_under, stretchy)`.
#[must_use]
pub(super) fn lookup_accent(cmd: &str) -> Option<(&'static str, bool, bool)> {
    bsearch(ACCENTS, cmd)
}

/// Maps LaTeX font commands (without leading `\`) to MathML `mathvariant` values.
#[must_use]
pub(super) fn lookup_mathvariant(cmd: &str) -> Option<&'static str> {
    bsearch(MATHVARIANTS, cmd)
}

/// Maps ASCII uppercase letters under `\mathbb` to Unicode blackboard-bold glyphs.
#[must_use]
pub(super) fn blackboard_char(ch: char) -> Option<char> {
    BLACKBOARD
        .binary_search_by_key(&ch, |&(k, _)| k)
        .ok()
        .map(|i| BLACKBOARD[i].1)
}

/// Maps LaTeX spacing commands to MathML `<mspace width="..."/>` widths.
#[must_use]
pub(super) fn lookup_space(cmd: &str) -> Option<&'static str> {
    bsearch(SPACES, cmd)
}

/// Maps supported `\begin{env}...\end{env}` matrix/cases environments to `(open, close)`.
#[must_use]
pub(super) fn env_delimiters(env: &str) -> Option<(&'static str, &'static str)> {
    bsearch(ENVS, env)
}

/// Escapes HTML/XML special characters (`&`, `<`, `>`, `"`, `'`) into `out`.
pub(super) fn push_xml_escaped(out: &mut String, s: &str) {
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            c => out.push(c),
        }
    }
}

/// Token emitted by [`tokenize_latex`].
pub(super) enum Tok<'a> {
    Cmd(&'a str),
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Caret,
    Under,
    Amp,
    RowBreak,
    Number(&'a str),
    Letter(char),
    Sym(char),
}

/// Tokenizes a LaTeX math string in strictly `O(N)` single-pass linear time.
pub(super) fn tokenize_latex(src: &str) -> Vec<Tok<'_>> {
    let bytes = src.as_bytes();
    let mut out = Vec::with_capacity(src.len() / 2 + 8);
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        match b {
            b'\\' => i = scan_latex_command(src, bytes, i, &mut out),
            b'{' => {
                out.push(Tok::LBrace);
                i += 1;
            }
            b'}' => {
                out.push(Tok::RBrace);
                i += 1;
            }
            b'[' => {
                out.push(Tok::LBracket);
                i += 1;
            }
            b']' => {
                out.push(Tok::RBracket);
                i += 1;
            }
            b'^' => {
                out.push(Tok::Caret);
                i += 1;
            }
            b'_' => {
                out.push(Tok::Under);
                i += 1;
            }
            b'&' => {
                out.push(Tok::Amp);
                i += 1;
            }
            b'0'..=b'9' => {
                let start = i;
                while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'.') {
                    i += 1;
                }
                out.push(Tok::Number(&src[start..i]));
            }
            _ => {
                let ch = src[i..].chars().next().unwrap_or(' ');
                i += ch.len_utf8();
                if ch.is_alphabetic() {
                    out.push(Tok::Letter(ch));
                } else {
                    out.push(Tok::Sym(ch));
                }
            }
        }
    }
    out
}

fn scan_latex_command<'a>(src: &'a str, bytes: &[u8], i: usize, out: &mut Vec<Tok<'a>>) -> usize {
    let next = i + 1;
    if next >= bytes.len() {
        return next;
    }
    if bytes[next] == b'\\' {
        out.push(Tok::RowBreak);
        return next + 1;
    }
    if bytes[next].is_ascii_alphabetic() {
        let mut end = next;
        while end < bytes.len() && bytes[end].is_ascii_alphabetic() {
            end += 1;
        }
        out.push(Tok::Cmd(&src[next..end]));
        return end;
    }
    let ch_len = src[next..].chars().next().map_or(1, char::len_utf8);
    out.push(Tok::Cmd(&src[next..next + ch_len]));
    next + ch_len
}

/// Appends plain text representation of a raw token inside `\text{...}` or font macros.
pub(super) fn push_tok_text(out: &mut String, tok: &Tok<'_>) {
    match tok {
        Tok::Cmd(c) => {
            let s = lookup_greek(c).or_else(|| lookup_operator(c)).unwrap_or(c);
            out.push_str(s);
        }
        Tok::Number(n) => out.push_str(n),
        Tok::Letter(c) | Tok::Sym(c) => out.push(*c),
        Tok::LBracket => out.push('['),
        Tok::RBracket => out.push(']'),
        Tok::Caret => out.push('^'),
        Tok::Under => out.push('_'),
        Tok::Amp => out.push('&'),
        Tok::RowBreak => out.push_str("\\\\"),
        Tok::LBrace | Tok::RBrace => {}
    }
}
