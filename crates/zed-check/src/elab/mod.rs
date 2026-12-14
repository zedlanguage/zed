//! Checked typed-AST to canonical RVSDG ZIR elaboration, minimal free-variable
//! closure conversion, and `zed-kernel` differential oracle translation (`R1-07b`).
//!
//! Refuses to elaborate any unit with resolution or type errors, translates
//! semantic types and `zed-domains` bounds into explicit [`zed_zir::EdgeFact`]s,
//! converts lambdas with exact minimal per-object captures, and verifies every
//! emitted [`zed_zir::ZirModule`] through `validate_module`, `plan_module_rc`,
//! and `verify_rc_balance`.

pub(crate) mod block_elab;
pub(crate) mod block_plan;
pub(crate) mod call_reorder;
mod corpus_helpers;
mod corpus_khelpers;
pub(crate) mod kernel_bridge;
mod kernel_bridge_coll;
mod kernel_bridge_flow;
mod kernel_bridge_keypath;
mod kernel_bridge_ops;
mod kernel_bridge_pat;
mod kernel_bridge_pat_cond;
mod kernel_bridge_pat_ext;
mod kernel_bridge_pat_or;
mod kernel_bridge_r3;
mod kernel_bridge_r3_ops;
mod kernel_bridge_rec;
mod kernel_bridge_record;
mod kernel_bridge_reduce;
mod kernel_bridge_remap;
mod kernel_bridge_remap_expr;
mod kernel_bridge_step;
mod kernel_bridge_with;
mod kernel_call_args;
mod kernel_coll_corpus;
mod kernel_unit_rw;
mod lower_ad;
mod lower_ad_fin;
mod lower_as_into;
pub(crate) mod lower_as_into_fold;
mod lower_as_into_kernel;
mod lower_call_args;
mod lower_cast;
pub mod lower_closure;
mod lower_closure_walk;
mod lower_coll_corpus;
mod lower_discard;
pub mod lower_expr;
mod lower_expr_call;
mod lower_expr_coll;
mod lower_expr_ctrl;
mod lower_expr_decl;
mod lower_expr_else;
mod lower_expr_enter;
mod lower_expr_keypath;
mod lower_expr_pat;
mod lower_expr_pat_bind;
mod lower_expr_pat_pred;
mod lower_expr_record;
mod lower_expr_remap;
mod lower_expr_remap_key;
pub(crate) mod lower_expr_step;
mod lower_expr_with;
mod lower_ffi;
pub mod lower_gen;
mod lower_gen_body;
mod lower_gen_branch;
mod lower_gen_break;
mod lower_gen_finish;
mod lower_gen_for;
mod lower_gen_for_ops;
mod lower_gen_loop_ops;
mod lower_gen_parse;
pub mod lower_gen_plan;
mod lower_gen_tree;
mod lower_interp;
pub(crate) mod lower_intrinsic;
pub(crate) mod lower_is;
mod lower_linalg;
mod lower_local_decl;
pub(crate) mod lower_mut_method;
mod lower_overload_val;
mod lower_par_bool;
pub(crate) mod lower_ports;
mod lower_r3_finish;
mod lower_r3_ops;
mod lower_r7_wire;
mod lower_r7_wire_kernel;
mod lower_reduce;
pub mod lower_remap;
mod lower_show_kernel;
mod lower_show_plan;
mod lower_show_zir;
pub mod lower_stream;
mod lower_stream_plan;
pub mod lower_ty;
pub(crate) mod lower_unit_rw;
mod pat_ty;
#[cfg(test)]
mod r3_elab_tests;
mod r3_plan_flags;
pub mod reach;
mod reach_walk;
pub(crate) mod reduce_par_lower;
pub(crate) mod reduce_plan;
pub mod verify;
pub mod zir_to_kernel;
mod zir_to_kernel_ops;

use std::collections::BTreeMap;

use thiserror::Error;
use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_kernel::{
    BuiltinAtoms, Commutes, EvalConfig, KernelError, MemoryPorts, Term, TermArena, TermId, Value,
    eval_with_ports,
};
use zed_resolve::{DefId, DefKind, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Decl, DeclId, ExprId, Param, Stmt};
use zed_zir::{FuncId, ModuleRcPlan, RcPlanError, ZirError, ZirModule};

pub use block_elab::prune_uniform_excused_resolve_errors;
pub use block_elab::stdio_push::stdio_push_port_sym;
pub use kernel_bridge::lower_unit_to_kernel;
pub use lower_closure::{CaptureScratch, CaptureSet, compute_lambda_captures};
pub use lower_expr_with::lower_unit_to_zir;
pub use lower_gen::{LoweredGenUnit, lower_gen_checked, lower_gen_unit_to_zir};
pub use lower_gen_plan::{
    build_frame_plan_from_theta, build_theta_plan_from_gen, extract_unit_theta_plans,
};
pub use lower_remap::{ElaboratedAsInto, lower_as_into_to_zir_and_kernel, lower_cert_to_zir};
pub use lower_ty::{lower_type_to_edge_fact, parse_rat_lit, unescape_string_lit};
pub use reach::{ElabReachRoots, ElabReachSummary, compute_live_top_decls};
pub use verify::{
    elaborate_checked, elaborate_module_source, elaborate_unit_checked,
    elaborate_unit_checked_with_roots,
};
pub use zir_to_kernel::zir_module_to_kernel_oracle;

/// Errors emitted when elaborating a typed R1 unit into ZIR and kernel terms.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ElabError {
    /// Elaboration refused because resolution or type checking reported errors.
    #[error("cannot elaborate untypechecked unit ({error_count} error(s) present)")]
    UntypecheckedInput {
        /// Combined number of resolution and type-checking errors.
        error_count: usize,
    },
    /// AST handle was missing from [`AstArena`].
    #[error("missing AST {kind} handle {id}")]
    MissingAstNode {
        /// AST entity kind (`"expr"`, `"stmt"`, `"decl"`, `"pat"`).
        kind: &'static str,
        /// Raw `u32` handle index.
        id: u32,
    },
    /// Expression form is outside the R1 elaboration subset.
    #[error("unsupported R1 expression `{kind}` at {span:?}")]
    UnsupportedExpr {
        /// Description of the unsupported expression kind.
        kind: &'static str,
        /// Source span of the expression.
        span: Span,
    },
    /// Literal token could not be decoded into an exact semantic constant.
    #[error("invalid {kind} literal at {span:?}")]
    InvalidLiteral {
        /// Literal category (`"int"`, `"rat"`, `"float"`, `"string"`).
        kind: &'static str,
        /// Source span of the literal.
        span: Span,
    },
    /// Local or parameter binding could not be matched to a resolved [`DefId`].
    #[error("unresolved binding `{name:?}` at {span:?}")]
    UnresolvedBinding {
        /// Interned symbol of the binding.
        name: SymId,
        /// Binding source span.
        span: Span,
    },
    /// Ambient stdio call (`print`, `println`, `eprint`, `eprintln`) was rejected
    /// because Zed requires explicit capability port pushes (`m.stdout <-` / `m.stderr <-`).
    #[error(
        "ambient stdio call `{name}(...)` requires an explicit capability port at {span:?}; use `m.stdout <- ...` or `m.stderr <- ...` instead"
    )]
    AmbientStdioCapability {
        /// Ambient stdio builtin name that was called.
        name: String,
        /// Source span of the rejected call.
        span: Span,
    },
    /// Emitted [`ZirModule`] failed structural validation.
    #[error("elaborated ZIR failed validation: {0}")]
    Zir(#[from] ZirError),
    /// Emitted [`ZirModule`] failed Perceus RC planning or balance verification.
    #[error("elaborated ZIR failed RC verification: {0}")]
    RcPlan(#[from] RcPlanError),
    /// Generation `Theta` plan validation or lowering failed.
    #[error("elaborated generation Theta plan failed validation: {0}")]
    Theta(#[from] zed_zir::ThetaError),
}

/// Translated `zed-kernel` reference oracle for differential verification
/// (`JIT == AOT == kernel`).
#[derive(Clone, Debug)]
pub struct KernelOracle {
    /// Flat arena holding all translated kernel terms with source spans.
    pub arena: TermArena,
    /// Optional entry term (for `main()` with 0 params or top-level expression).
    pub entry: Option<TermId>,
    /// Ordered top-level function definitions `(surface_name, def_id, synthetic_sym)`.
    pub functions: Vec<(SymId, DefId, SymId)>,
    /// Top-level `Let` preamble bindings `(synthetic_sym, value_term)` in evaluation order.
    pub preamble: Vec<(SymId, TermId)>,
    /// Map from function/binding [`DefId`] to its translated [`TermId`].
    pub def_terms: DenseMap<DefId, TermId>,
    /// Loop step/local/primed [`DefId`] -> synthetic [`SymId`] trace bindings.
    pub def_trace_syms: FastHashMap<DefId, Vec<SymId>>,
}

impl KernelOracle {
    /// Registers `"stdout"`, `"stderr"`, and `"log"` output ports on `ports`
    /// so `Term::Port(PortOp::Push)` statements execute cleanly in `zed-kernel`.
    pub fn register_stdio_outputs(ports: &mut MemoryPorts, interner: &mut Interner) {
        let stdout = interner.intern("stdout");
        let stderr = interner.intern("stderr");
        let log = interner.intern("log");
        ports.add_output(stdout, Commutes::None, None);
        ports.add_output(stderr, Commutes::None, None);
        ports.add_log(log);
    }

    /// Evaluates the module entry term (if present) using [`zed_kernel::eval_with_ports`].
    pub fn eval_entry(&self, interner: &mut Interner) -> Result<Option<Value>, KernelError> {
        let Some(entry) = self.entry else {
            return Ok(None);
        };
        let atoms = BuiltinAtoms::from_interner(interner);
        let mut env = BTreeMap::new();
        let mut ports = MemoryPorts::new();
        Self::register_stdio_outputs(&mut ports, interner);
        let val = eval_with_ports(
            &self.arena,
            entry,
            &mut env,
            &mut ports,
            atoms,
            EvalConfig::default(),
        )?;
        Ok(Some(val))
    }

    /// Evaluates a named top-level function on concrete kernel argument values.
    pub fn eval_call(
        &self,
        func_name: SymId,
        args: &[Value],
        interner: &mut Interner,
    ) -> Result<Value, KernelError> {
        let mut ports = MemoryPorts::new();
        Self::register_stdio_outputs(&mut ports, interner);
        self.eval_call_with_ports(func_name, args, &mut ports, interner)
    }

    /// Evaluates a named top-level function against caller-supplied [`zed_kernel::PortHost`]
    /// so callers can inspect committed `stdout` / `stderr` entries or bridge runtime ports.
    pub fn eval_call_with_ports<P: zed_kernel::PortHost>(
        &self,
        func_name: SymId,
        args: &[Value],
        ports: &mut P,
        interner: &mut Interner,
    ) -> Result<Value, KernelError> {
        let Some(&(_, _, fn_sym)) = self.functions.iter().find(|&&(n, _, _)| n == func_name) else {
            return Err(KernelError::UnboundVar(func_name));
        };
        self.eval_call_sym_with_ports(fn_sym, args, ports, interner)
    }

    /// Evaluates a specific top-level callable [`DefId`] (disambiguating overloads)
    /// on concrete kernel argument values.
    pub fn eval_call_def(
        &self,
        def_id: DefId,
        args: &[Value],
        interner: &mut Interner,
    ) -> Result<Value, KernelError> {
        let Some(&(_, _, fn_sym)) = self.functions.iter().find(|&&(_, d, _)| d == def_id) else {
            return Err(KernelError::UnboundVar(SymId(def_id.0)));
        };
        let mut ports = MemoryPorts::new();
        Self::register_stdio_outputs(&mut ports, interner);
        self.eval_call_sym_with_ports(fn_sym, args, &mut ports, interner)
    }

    fn eval_call_sym_with_ports<P: zed_kernel::PortHost>(
        &self,
        fn_sym: SymId,
        args: &[Value],
        ports: &mut P,
        interner: &mut Interner,
    ) -> Result<Value, KernelError> {
        let mut arena = self.arena.clone();
        let callee = arena.alloc(Term::Var(fn_sym));
        let arg_terms: Vec<TermId> = args
            .iter()
            .cloned()
            .map(|v| arena.alloc(Term::Lit(v)))
            .collect();
        let mut body = arena.alloc(Term::App {
            callee,
            args: arg_terms,
        });
        for &(sym, val_term) in self.preamble.iter().rev() {
            body = arena.alloc(Term::Let {
                name: sym,
                value: val_term,
                body,
            });
        }
        let atoms = BuiltinAtoms::from_interner(interner);
        let mut env = BTreeMap::new();
        eval_with_ports(&arena, body, &mut env, ports, atoms, EvalConfig::default())
    }
}

/// Verified end-to-end elaboration output produced by [`elaborate_checked`].
#[derive(Clone, Debug)]
pub struct ElaboratedUnit {
    /// Structurally validated, RC-verified canonical RVSDG [`ZirModule`].
    pub module: ZirModule,
    /// Verified static Perceus RC plan (`verify_rc_balance(&module, &rc_plan) == Ok(())`).
    pub rc_plan: ModuleRcPlan,
    /// Ground-truth `zed-kernel` oracle translated from the same typed AST.
    pub kernel: KernelOracle,
    /// Mapping from resolved callable [`DefId`]s to emitted ZIR [`FuncId`]s.
    pub func_ids: DenseMap<DefId, FuncId>,
}

use crate::infer_step::PunSite;

/// Resolved source for one formal parameter slot at a call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ArgSource {
    /// Explicit expression argument.
    Expr(ExprId),
    /// Punned `name:` argument referencing lexical variable `sym`.
    Pun {
        sym: SymId,
        span: Span,
        site: Option<PunSite>,
    },
    /// Omitted parameter supplied by its declaration default expression.
    Default(ExprId),
    /// Pre-evaluated ZIR value (used to avoid double-evaluating `*.` receivers).
    PreEvalZir(zed_zir::ValueId, Option<zed_types::TypeId>),
    /// Pre-evaluated Kernel term (used to avoid double-evaluating `*.` receivers).
    PreEvalKernel(zed_kernel::TermId, Option<zed_types::TypeId>),
}

/// Unwraps outer `Decl::Annotated` wrappers to reach the underlying declaration handle.
#[must_use]
pub(crate) fn unwrap_annotated(ast: &AstArena, mut decl_id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(decl_id) {
        decl_id = *decl;
    }
    decl_id
}

/// Indexes `(SymId, Span) -> DefId` for all parameter, local, and top-level value binders.
#[must_use]
pub(crate) fn build_binder_index(resolved: &ResolvedUnit) -> FastHashMap<(SymId, Span), DefId> {
    let mut map = FastHashMap::default();
    for (def_id, info) in resolved.defs.iter_enumerated() {
        if matches!(info.kind, DefKind::Param | DefKind::Local | DefKind::Value) {
            map.insert((info.name, info.span), def_id);
        }
    }
    map
}

/// Reconstructs top-level declaration handles from `ast` in ascending source order.
#[must_use]
pub(crate) fn collect_top_decls(ast: &AstArena) -> Vec<DeclId> {
    let total = ast.decl_count();
    let mut nested = vec![false; total];
    for raw in 0..total {
        let id = DeclId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(Decl::Annotated { decl, .. }) = ast.decl(id)
            && let Some(slot) = nested.get_mut(decl.0 as usize)
        {
            *slot = true;
        }
    }
    for raw in 0..ast.stmt_count() {
        let id = zed_syntax::ast::StmtId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(Stmt::Decl(decl)) = ast.stmt(id)
            && let Some(slot) = nested.get_mut(decl.0 as usize)
        {
            *slot = true;
        }
    }
    let mut top: Vec<DeclId> = (0..total)
        .filter(|&i| !nested[i])
        .map(|i| DeclId(u32::try_from(i).unwrap_or(u32::MAX)))
        .collect();
    top.sort_by_key(|&id| {
        ast.decl_span(id)
            .map_or((0u32, 0u32), |s| (s.start.0, s.end.0))
    });
    top
}

/// Matches call arguments (positional, labeled, punned, UFCS receiver, defaults)
/// into formal parameter slot order for a known callable signature.
pub(crate) fn match_call_args(
    params: &[Param],
    is_method: bool,
    receiver: Option<ExprId>,
    args: &[CallArg],
) -> Vec<ArgSource> {
    match_call_args_at(None, 0, params, is_method, receiver, args)
}

/// Matches call arguments into formal parameter slot order, tagging punned
/// arguments with their exact [`PunSite::CallArg`] when `call_id` is supplied.
pub(crate) fn match_call_args_at(
    call_id: Option<ExprId>,
    arg_offset: usize,
    params: &[Param],
    is_method: bool,
    receiver: Option<ExprId>,
    args: &[CallArg],
) -> Vec<ArgSource> {
    let total_slots = params.len() + usize::from(is_method);
    let mut slots: Vec<Option<ArgSource>> = vec![None; total_slots];
    let mut next_pos = 0usize;

    if let Some(recv) = receiver
        && !slots.is_empty()
    {
        slots[0] = Some(ArgSource::Expr(recv));
        next_pos = 1;
    }

    let param_offset = usize::from(is_method);
    for (idx, arg) in args.iter().enumerate() {
        let src = if let Some(val) = arg.value {
            ArgSource::Expr(val)
        } else if let Some(sym) = arg.label {
            let site = call_id.map(|cid| {
                PunSite::CallArg(cid, u32::try_from(idx + arg_offset).unwrap_or(u32::MAX))
            });
            ArgSource::Pun {
                sym,
                span: arg.span,
                site,
            }
        } else {
            continue;
        };
        let slot = if let Some(label) = arg.label {
            params
                .iter()
                .position(|p| p.name == label)
                .map(|i| i + param_offset)
        } else {
            while next_pos < slots.len() && slots[next_pos].is_some() {
                next_pos += 1;
            }
            if next_pos < slots.len() {
                let s = next_pos;
                next_pos += 1;
                Some(s)
            } else {
                None
            }
        };
        if let Some(s) = slot
            && s < slots.len()
        {
            slots[s] = Some(src);
        }
    }

    let mut out = Vec::with_capacity(total_slots);
    for (idx, item) in slots.into_iter().enumerate() {
        if let Some(src) = item {
            out.push(src);
        } else if idx >= param_offset
            && let Some(def_expr) = params.get(idx - param_offset).and_then(|p| p.default)
        {
            out.push(ArgSource::Default(def_expr));
        }
    }
    out
}
