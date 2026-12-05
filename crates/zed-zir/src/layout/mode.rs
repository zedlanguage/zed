//! Hierarchical mixed static/dynamic `(Shape, Stride)` tree node (`LayoutMode`)
//! with strictly iterative `Clone`, `PartialEq`, and `Drop` (zero native recursion).

#![forbid(unsafe_code)]

use zed_intern::SymId;

use super::dim::LayoutDim;

/// Hierarchical mixed static/dynamic `(Shape, Stride)` tree node.
///
/// Implements strictly iterative `Clone`, `PartialEq`, and `Drop` (zero native recursion).
#[derive(Debug, Eq)]
pub enum LayoutMode {
    /// Leaf `(extent, stride)` pair with optional axis name.
    Leaf {
        /// Optional axis name (e.g. `n`, `h`, `w`, `c`).
        name: Option<SymId>,
        /// Extent along this mode (`>= 0`).
        shape: LayoutDim,
        /// Linear stride along this mode (`>= 0`).
        stride: LayoutDim,
    },
    /// Nested tuple of child modes (`((Tile), (Rest))` or hierarchical axes).
    Tuple {
        /// Optional group name.
        name: Option<SymId>,
        /// Ordered child modes.
        children: Vec<LayoutMode>,
    },
}

impl LayoutMode {
    /// Constructs an unnamed leaf `(shape, stride)`.
    #[must_use]
    pub const fn leaf(shape: LayoutDim, stride: LayoutDim) -> Self {
        Self::Leaf {
            name: None,
            shape,
            stride,
        }
    }

    /// Constructs a named leaf `(shape, stride)`.
    #[must_use]
    pub const fn named_leaf(name: SymId, shape: LayoutDim, stride: LayoutDim) -> Self {
        Self::Leaf {
            name: Some(name),
            shape,
            stride,
        }
    }

    /// Constructs an unnamed tuple of child modes.
    #[must_use]
    pub const fn tuple(children: Vec<Self>) -> Self {
        Self::Tuple {
            name: None,
            children,
        }
    }

    /// Returns the optional name attached to this mode.
    #[must_use]
    pub const fn name(&self) -> Option<SymId> {
        match self {
            Self::Leaf { name, .. } | Self::Tuple { name, .. } => *name,
        }
    }
}

impl Clone for LayoutMode {
    fn clone(&self) -> Self {
        enum Step<'a> {
            Enter(&'a LayoutMode),
            FinishTuple { name: Option<SymId>, count: usize },
        }
        let mut work = vec![Step::Enter(self)];
        let mut out: Vec<Self> = Vec::new();
        while let Some(step) = work.pop() {
            match step {
                Step::Enter(Self::Leaf {
                    name,
                    shape,
                    stride,
                }) => out.push(Self::Leaf {
                    name: *name,
                    shape: shape.clone(),
                    stride: stride.clone(),
                }),
                Step::Enter(Self::Tuple { name, children }) => {
                    work.push(Step::FinishTuple {
                        name: *name,
                        count: children.len(),
                    });
                    for child in children.iter().rev() {
                        work.push(Step::Enter(child));
                    }
                }
                Step::FinishTuple { name, count } => {
                    let start = out.len().saturating_sub(count);
                    let children = out.split_off(start);
                    out.push(Self::Tuple { name, children });
                }
            }
        }
        match out.pop() {
            Some(root) => root,
            None => Self::leaf(LayoutDim::one(), LayoutDim::zero()),
        }
    }
}

impl PartialEq for LayoutMode {
    fn eq(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            match (a, b) {
                (
                    Self::Leaf {
                        name: na,
                        shape: sa,
                        stride: da,
                    },
                    Self::Leaf {
                        name: nb,
                        shape: sb,
                        stride: db,
                    },
                ) => {
                    if na != nb || sa != sb || da != db {
                        return false;
                    }
                }
                (
                    Self::Tuple {
                        name: na,
                        children: ca,
                    },
                    Self::Tuple {
                        name: nb,
                        children: cb,
                    },
                ) => {
                    if na != nb || ca.len() != cb.len() {
                        return false;
                    }
                    for (x, y) in ca.iter().zip(cb) {
                        stack.push((x, y));
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

impl Drop for LayoutMode {
    fn drop(&mut self) {
        if let Self::Tuple { children, .. } = self {
            let mut stack = std::mem::take(children);
            while let Some(mut cur) = stack.pop() {
                if let Self::Tuple { children: sub, .. } = &mut cur {
                    stack.extend(std::mem::take(sub));
                }
            }
        }
    }
}
