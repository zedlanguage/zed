//! Lexically hardened multi-line REPL input accumulator (`MultiLineBuffer`)
//! aligned with `zed/grammar/lexical.peg` (`//` line comments, nested `/* /* */ */`
//! block comments, `"..."` and `"""..."""` strings with `\` escapes and `${...}`
//! interpolation holes, identifier primes `x'`, and depth-0-only `:` meta-commands).

#![forbid(unsafe_code)]

/// Outcome of pushing one input line into [`MultiLineBuffer`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MultiLineStatus {
    /// Unclosed delimiters, block comment, or triple-quoted string remain open.
    Incomplete,
    /// Complete balanced statement, expression, declaration, or meta-command ready to run.
    Complete(String),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LexCtx {
    SingleStr,
    TripleStr,
    Hole { brace_depth: usize },
}

/// Lexical-aware multi-line accumulator for interactive and scripted `zedc repl` input.
#[derive(Clone, Debug, Default)]
pub struct MultiLineBuffer {
    buf: String,
    paren_depth: usize,
    bracket_depth: usize,
    brace_depth: usize,
    block_comment_depth: usize,
    ctx_stack: Vec<LexCtx>,
}

impl MultiLineBuffer {
    /// Creates an empty balanced multi-line accumulator.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns `true` when one or more preceding lines are waiting for closing delimiters.
    #[inline]
    #[must_use]
    pub fn is_pending(&self) -> bool {
        !self.buf.is_empty()
    }

    /// Feeds one line (without trailing newline) and returns [`MultiLineStatus::Complete`]
    /// as soon as all delimiters, nested block comments, and triple-quoted strings balance.
    ///
    /// Meta-commands starting with `:` are recognized strictly at depth 0 (when no prior
    /// multi-line construct is pending).
    pub fn push_line(&mut self, raw_line: &str) -> MultiLineStatus {
        let trimmed = raw_line.trim();
        if self.buf.is_empty() {
            if trimmed.is_empty() {
                return MultiLineStatus::Complete(String::new());
            }
            if trimmed.starts_with(':') {
                return MultiLineStatus::Complete(trimmed.to_owned());
            }
        }
        if !self.buf.is_empty() {
            self.buf.push('\n');
        }
        self.buf.push_str(raw_line);
        let ends_with_code_semi = self.scan_line_delimiters(raw_line.as_bytes()) == Some(b';');
        let complete = self.brace_depth == 0
            && self.bracket_depth == 0
            && self.block_comment_depth == 0
            && self.ctx_stack.is_empty()
            && (self.paren_depth == 0 || ends_with_code_semi);
        if complete {
            let completed = std::mem::take(&mut self.buf);
            *self = Self::default();
            MultiLineStatus::Complete(completed.trim().to_owned())
        } else {
            MultiLineStatus::Incomplete
        }
    }

    /// Flushes any trailing incomplete buffer upon EOF so syntax errors surface cleanly,
    /// resetting all lexical state back to depth 0.
    pub fn flush_eof(&mut self) -> Option<String> {
        let buf = std::mem::take(&mut self.buf);
        *self = Self::default();
        let trimmed = buf.trim();
        (!trimmed.is_empty()).then(|| trimmed.to_owned())
    }

    fn scan_line_delimiters(&mut self, bytes: &[u8]) -> Option<u8> {
        let mut i = 0usize;
        let mut last_code_byte: Option<u8> = None;
        while i < bytes.len() {
            if self.block_comment_depth > 0 {
                i = self.step_block_comment(bytes, i);
                continue;
            }
            match self.ctx_stack.last().copied() {
                Some(LexCtx::TripleStr) => {
                    i = self.step_triple_str(bytes, i);
                }
                Some(LexCtx::SingleStr) => {
                    i = self.step_single_str(bytes, i);
                }
                Some(LexCtx::Hole { .. }) => {
                    if let Some(next) = self.step_hole(bytes, i) {
                        i = next;
                    } else {
                        break;
                    }
                }
                None => {
                    let b = bytes[i];
                    if let Some(next) = self.step_code(bytes, i) {
                        if !b.is_ascii_whitespace() && !(self.block_comment_depth > 0 && b == b'/')
                        {
                            last_code_byte = Some(b);
                        }
                        i = next;
                    } else {
                        break;
                    }
                }
            }
        }
        self.close_unterminated_single_line_strings();
        last_code_byte
    }

    fn step_block_comment(&mut self, bytes: &[u8], i: usize) -> usize {
        if has_prefix(bytes, i, b"/*") {
            self.block_comment_depth = self.block_comment_depth.saturating_add(1);
            i.saturating_add(2)
        } else if has_prefix(bytes, i, b"*/") {
            self.block_comment_depth -= 1;
            i.saturating_add(2)
        } else {
            i.saturating_add(1)
        }
    }

    fn step_triple_str(&mut self, bytes: &[u8], i: usize) -> usize {
        if bytes[i] == b'\\' {
            i.saturating_add(2).min(bytes.len())
        } else if has_prefix(bytes, i, b"${") {
            self.ctx_stack.push(LexCtx::Hole { brace_depth: 1 });
            i.saturating_add(2)
        } else if has_prefix(bytes, i, b"\"\"\"") {
            let _ = self.ctx_stack.pop();
            i.saturating_add(3)
        } else {
            i.saturating_add(1)
        }
    }

    fn step_single_str(&mut self, bytes: &[u8], i: usize) -> usize {
        if bytes[i] == b'\\' {
            i.saturating_add(2).min(bytes.len())
        } else if has_prefix(bytes, i, b"${") {
            self.ctx_stack.push(LexCtx::Hole { brace_depth: 1 });
            i.saturating_add(2)
        } else if bytes[i] == b'"' {
            let _ = self.ctx_stack.pop();
            i.saturating_add(1)
        } else {
            i.saturating_add(1)
        }
    }

    fn step_hole(&mut self, bytes: &[u8], i: usize) -> Option<usize> {
        if has_prefix(bytes, i, b"//") {
            return None;
        }
        if has_prefix(bytes, i, b"/*") {
            self.block_comment_depth = self.block_comment_depth.saturating_add(1);
            return Some(i.saturating_add(2));
        }
        if has_prefix(bytes, i, b"\"\"\"") {
            self.ctx_stack.push(LexCtx::TripleStr);
            return Some(i.saturating_add(3));
        }
        if bytes[i] == b'"' {
            self.ctx_stack.push(LexCtx::SingleStr);
            return Some(i.saturating_add(1));
        }
        match bytes[i] {
            b'{' => {
                if let Some(LexCtx::Hole { brace_depth }) = self.ctx_stack.last_mut() {
                    *brace_depth = brace_depth.saturating_add(1);
                }
            }
            b'}' => {
                let done = if let Some(LexCtx::Hole { brace_depth }) = self.ctx_stack.last_mut() {
                    *brace_depth = brace_depth.saturating_sub(1);
                    *brace_depth == 0
                } else {
                    false
                };
                if done {
                    let _ = self.ctx_stack.pop();
                }
            }
            _ => {}
        }
        Some(i.saturating_add(1))
    }

    fn step_code(&mut self, bytes: &[u8], i: usize) -> Option<usize> {
        if has_prefix(bytes, i, b"//") {
            return None;
        }
        if has_prefix(bytes, i, b"/*") {
            self.block_comment_depth = self.block_comment_depth.saturating_add(1);
            return Some(i.saturating_add(2));
        }
        if has_prefix(bytes, i, b"\"\"\"") {
            self.ctx_stack.push(LexCtx::TripleStr);
            return Some(i.saturating_add(3));
        }
        if bytes[i] == b'"' {
            self.ctx_stack.push(LexCtx::SingleStr);
            return Some(i.saturating_add(1));
        }
        // Note: Zed uses `'` strictly as an identifier prime suffix (`x' = x + 1`),
        // never as a character-literal delimiter (`zed/grammar/lexical.peg`).
        match bytes[i] {
            b'(' => self.paren_depth = self.paren_depth.saturating_add(1),
            b')' => self.paren_depth = self.paren_depth.saturating_sub(1),
            b'[' => self.bracket_depth = self.bracket_depth.saturating_add(1),
            b']' => self.bracket_depth = self.bracket_depth.saturating_sub(1),
            b'{' => self.brace_depth = self.brace_depth.saturating_add(1),
            b'}' => self.brace_depth = self.brace_depth.saturating_sub(1),
            _ => {}
        }
        Some(i.saturating_add(1))
    }

    /// Single-line `"..."` strings cannot span newlines in Zed (`lexical.peg`), so
    /// any unterminated `SingleStr` (and any nested hole inside it) closes at EOL
    /// rather than poisoning subsequent lines.
    fn close_unterminated_single_line_strings(&mut self) {
        if let Some(pos) = self
            .ctx_stack
            .iter()
            .position(|c| matches!(c, LexCtx::SingleStr))
        {
            self.ctx_stack.truncate(pos);
        }
    }
}

#[inline]
fn has_prefix(bytes: &[u8], offset: usize, pat: &[u8]) -> bool {
    bytes
        .get(offset..)
        .is_some_and(|rest| rest.starts_with(pat))
}

#[cfg(test)]
mod tests {
    use super::{MultiLineBuffer, MultiLineStatus};

    #[test]
    fn escaped_quotes_at_eol_and_triple_strings_never_panic_or_desync() {
        let mut buf = MultiLineBuffer::new();
        // Trailing backslash at EOL inside single-line string does not panic or poison next line.
        assert_eq!(
            buf.push_line("s = \"abc\\"),
            MultiLineStatus::Complete("s = \"abc\\".to_owned())
        );
        // Escaped quote at EOL inside single-line string inside open block.
        assert_eq!(buf.push_line("{"), MultiLineStatus::Incomplete);
        assert_eq!(buf.push_line("  a = \"x\\\""), MultiLineStatus::Incomplete);
        assert_eq!(
            buf.push_line("}"),
            MultiLineStatus::Complete("{\n  a = \"x\\\"\n}".to_owned())
        );

        // Trailing backslash at EOL inside triple-quoted string does NOT swallow closing `"""` on next line.
        assert_eq!(
            buf.push_line("t = \"\"\"line1\\"),
            MultiLineStatus::Incomplete
        );
        assert_eq!(buf.push_line("line2\\\"\"\""), MultiLineStatus::Incomplete);
        assert_eq!(
            buf.push_line("line3\\\\\"\"\";"),
            MultiLineStatus::Complete(
                "t = \"\"\"line1\\\nline2\\\"\"\"\nline3\\\\\"\"\";".to_owned()
            )
        );

        // Unclosed triple-quoted string stays incomplete until flush_eof resets cleanly.
        assert_eq!(buf.push_line("u = \"\"\"open"), MultiLineStatus::Incomplete);
        assert_eq!(buf.flush_eof().as_deref(), Some("u = \"\"\"open"));
        assert!(!buf.is_pending());
        assert_eq!(
            buf.push_line("1 + 1"),
            MultiLineStatus::Complete("1 + 1".to_owned())
        );
    }

    #[test]
    fn nested_block_comments_primes_interpolations_and_meta_depth_zero() {
        let mut buf = MultiLineBuffer::new();
        // Nested /* /* */ */ across lines; // inside block comment does not swallow */.
        assert_eq!(
            buf.push_line("/* outer /* inner */ still // open"),
            MultiLineStatus::Incomplete
        );
        assert_eq!(buf.push_line(":stats"), MultiLineStatus::Incomplete);
        assert_eq!(
            buf.push_line("*/ 42"),
            MultiLineStatus::Complete(
                "/* outer /* inner */ still // open\n:stats\n*/ 42".to_owned()
            )
        );

        // `:` meta-commands trigger ONLY at depth 0, NEVER inside triple strings or open blocks.
        assert_eq!(
            buf.push_line(":mode jit"),
            MultiLineStatus::Complete(":mode jit".to_owned())
        );
        assert_eq!(buf.push_line("s = \"\"\""), MultiLineStatus::Incomplete);
        assert_eq!(buf.push_line(":quit"), MultiLineStatus::Incomplete);
        assert_eq!(
            buf.push_line("\"\"\""),
            MultiLineStatus::Complete("s = \"\"\"\n:quit\n\"\"\"".to_owned())
        );

        // Zed prime identifiers (`x'`) are NOT char quotes and stay balanced inside loops.
        assert_eq!(buf.push_line("loop i {"), MultiLineStatus::Incomplete);
        assert_eq!(
            buf.push_line("  initial .x = 0;"),
            MultiLineStatus::Incomplete
        );
        assert_eq!(buf.push_line("  x' = x + 1;"), MultiLineStatus::Incomplete);
        assert_eq!(
            buf.push_line("}"),
            MultiLineStatus::Complete("loop i {\n  initial .x = 0;\n  x' = x + 1;\n}".to_owned())
        );

        // String interpolation holes with nested quotes, braces, and comments never desync.
        assert_eq!(
            buf.push_line("msg = \"a ${if true { \"{\" } else { \"}\" }} b\";"),
            MultiLineStatus::Complete(
                "msg = \"a ${if true { \"{\" } else { \"}\" }} b\";".to_owned()
            )
        );
        // Multi-line interpolation hole inside triple-quoted string with comments & nested triple string.
        assert_eq!(
            buf.push_line("doc = \"\"\"hi ${"),
            MultiLineStatus::Incomplete
        );
        assert_eq!(
            buf.push_line("  /* c */ \"\"\"inner\"\"\" // tail"),
            MultiLineStatus::Incomplete
        );
        assert_eq!(buf.push_line("  { a: 1 }"), MultiLineStatus::Incomplete);
        assert_eq!(
            buf.push_line("}\"\"\""),
            MultiLineStatus::Complete(
                "doc = \"\"\"hi ${\n  /* c */ \"\"\"inner\"\"\" // tail\n  { a: 1 }\n}\"\"\""
                    .to_owned()
            )
        );

        // Open paren with line comment ending in `;` MUST NOT prematurely complete!
        assert_eq!(buf.push_line("foo("), MultiLineStatus::Incomplete);
        assert_eq!(buf.push_line("  1 // note;"), MultiLineStatus::Incomplete);
        assert_eq!(
            buf.push_line(")"),
            MultiLineStatus::Complete("foo(\n  1 // note;\n)".to_owned())
        );
        // Unmatched closing delimiters saturate cleanly at 0.
        assert_eq!(
            buf.push_line(")]}"),
            MultiLineStatus::Complete(")]}".to_owned())
        );
        // Interpolation hole inside single-line string with line comment closes cleanly at EOL.
        assert_eq!(
            buf.push_line("s = \"${ 1 // comment"),
            MultiLineStatus::Complete("s = \"${ 1 // comment".to_owned())
        );
    }
}
