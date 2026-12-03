//! Iterative [`TyDoc`] document IR with non-recursive [`Drop`], [`Clone`],
//! [`PartialEq`], and single-allocation UTF-8 rendering.

/// Structured type formatting document IR (zero string-sentinel hacks).
///
/// Uses explicit iterative [`Drop`], [`Clone`], and [`PartialEq`]
/// implementations so arbitrarily deep document trees never overflow the
/// native call stack.
#[derive(Debug)]
pub enum TyDoc {
    /// Atomic literal text fragment.
    Text(String),
    /// Adjacent sequence of sub-documents.
    Seq(Vec<Self>),
    /// Delimited separator-joined sequence (`open`, `parts.join(sep)`, `close`).
    Group {
        /// Opening delimiter (may be empty).
        open: &'static str,
        /// Separator between adjacent parts.
        sep: &'static str,
        /// Closing delimiter (may be empty).
        close: &'static str,
        /// Ordered child documents.
        parts: Vec<Self>,
    },
    /// Parenthesized sub-document `(<inner>)`.
    Paren(Box<Self>),
}

impl Eq for TyDoc {}

impl Drop for TyDoc {
    fn drop(&mut self) {
        let mut stack = Vec::new();
        drain_doc_children(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            drain_doc_children(&mut node, &mut stack);
        }
    }
}

fn drain_doc_children(doc: &mut TyDoc, stack: &mut Vec<TyDoc>) {
    match doc {
        TyDoc::Seq(parts) | TyDoc::Group { parts, .. } => stack.append(parts),
        TyDoc::Paren(inner) => {
            stack.push(std::mem::replace(
                inner.as_mut(),
                TyDoc::Text(String::new()),
            ));
        }
        TyDoc::Text(_) => {}
    }
}

impl PartialEq for TyDoc {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            match (a, b) {
                (Self::Text(x), Self::Text(y)) if x == y => {}
                (Self::Paren(x), Self::Paren(y)) => stack.push((x, y)),
                (Self::Seq(xs), Self::Seq(ys)) if xs.len() == ys.len() => {
                    stack.extend(xs.iter().zip(ys.iter()));
                }
                (
                    Self::Group {
                        open: o1,
                        sep: s1,
                        close: c1,
                        parts: p1,
                    },
                    Self::Group {
                        open: o2,
                        sep: s2,
                        close: c2,
                        parts: p2,
                    },
                ) if o1 == o2 && s1 == s2 && c1 == c2 && p1.len() == p2.len() => {
                    stack.extend(p1.iter().zip(p2.iter()));
                }
                _ => return false,
            }
        }
        true
    }
}

impl Clone for TyDoc {
    fn clone(&self) -> Self {
        enum Step<'a> {
            Enter(&'a TyDoc),
            FinishSeq(usize),
            FinishGroup {
                open: &'static str,
                sep: &'static str,
                close: &'static str,
                len: usize,
            },
            FinishParen,
        }
        let mut work = vec![Step::Enter(self)];
        let mut out: Vec<Self> = Vec::new();
        while let Some(step) = work.pop() {
            match step {
                Step::Enter(Self::Text(s)) => out.push(Self::Text(s.clone())),
                Step::Enter(Self::Seq(parts)) => {
                    work.push(Step::FinishSeq(parts.len()));
                    for p in parts.iter().rev() {
                        work.push(Step::Enter(p));
                    }
                }
                Step::Enter(Self::Group {
                    open,
                    sep,
                    close,
                    parts,
                }) => {
                    work.push(Step::FinishGroup {
                        open,
                        sep,
                        close,
                        len: parts.len(),
                    });
                    for p in parts.iter().rev() {
                        work.push(Step::Enter(p));
                    }
                }
                Step::Enter(Self::Paren(inner)) => {
                    work.push(Step::FinishParen);
                    work.push(Step::Enter(inner));
                }
                Step::FinishSeq(len) => {
                    let start = out.len().saturating_sub(len);
                    let parts: Vec<Self> = out.drain(start..).collect();
                    out.push(Self::Seq(parts));
                }
                Step::FinishGroup {
                    open,
                    sep,
                    close,
                    len,
                } => {
                    let start = out.len().saturating_sub(len);
                    let parts: Vec<Self> = out.drain(start..).collect();
                    out.push(Self::Group {
                        open,
                        sep,
                        close,
                        parts,
                    });
                }
                Step::FinishParen => {
                    if let Some(inner) = out.pop() {
                        out.push(Self::Paren(Box::new(inner)));
                    }
                }
            }
        }
        match out.pop() {
            Some(doc) => doc,
            None => Self::Text(String::new()),
        }
    }
}

impl TyDoc {
    /// Computes the exact UTF-8 byte length of [`Self::render`] iteratively in
    /// `O(nodes)` time and `O(depth)` stack space.
    #[must_use]
    pub fn rendered_len(&self) -> usize {
        let mut total = 0usize;
        let mut stack: Vec<&Self> = vec![self];
        while let Some(doc) = stack.pop() {
            match doc {
                Self::Text(s) => total += s.len(),
                Self::Seq(parts) => stack.extend(parts.iter()),
                Self::Paren(inner) => {
                    total += 2;
                    stack.push(inner);
                }
                Self::Group {
                    open,
                    sep,
                    close,
                    parts,
                } => {
                    total += open.len() + close.len();
                    if parts.len() > 1 {
                        total += sep.len() * (parts.len() - 1);
                    }
                    stack.extend(parts.iter());
                }
            }
        }
        total
    }

    /// Iteratively renders this document tree into a canonical UTF-8 [`String`]
    /// using `O(depth)` stack space and a single output allocation.
    #[must_use]
    pub fn render(&self) -> String {
        if let Self::Text(s) = self {
            return s.clone();
        }
        let mut out = String::with_capacity(self.rendered_len());
        self.render_into(&mut out);
        out
    }

    pub(crate) fn render_into(&self, out: &mut String) {
        enum Item<'a> {
            Doc(&'a TyDoc),
            GroupRest {
                sep: &'static str,
                close: &'static str,
                parts: &'a [TyDoc],
            },
            Lit(&'static str),
        }
        let mut stack: Vec<Item<'_>> = vec![Item::Doc(self)];
        while let Some(item) = stack.pop() {
            match item {
                Item::Lit(s) => out.push_str(s),
                Item::Doc(Self::Text(s)) => out.push_str(s),
                Item::Doc(Self::Seq(parts)) => {
                    for part in parts.iter().rev() {
                        stack.push(Item::Doc(part));
                    }
                }
                Item::Doc(Self::Paren(inner)) => {
                    stack.push(Item::Lit(")"));
                    stack.push(Item::Doc(inner));
                    out.push('(');
                }
                Item::Doc(Self::Group {
                    open,
                    sep,
                    close,
                    parts,
                }) => {
                    out.push_str(open);
                    if let Some((first, rest)) = parts.split_first() {
                        stack.push(Item::GroupRest {
                            sep,
                            close,
                            parts: rest,
                        });
                        stack.push(Item::Doc(first));
                    } else {
                        out.push_str(close);
                    }
                }
                Item::GroupRest { sep, close, parts } => {
                    if let Some((first, rest)) = parts.split_first() {
                        out.push_str(sep);
                        stack.push(Item::GroupRest {
                            sep,
                            close,
                            parts: rest,
                        });
                        stack.push(Item::Doc(first));
                    } else {
                        out.push_str(close);
                    }
                }
            }
        }
    }
}
