//! Unit facts the body walker needs about the whole unit: unit-annotated
//! function signatures, top-level values with declared units, and the
//! numeric carrier of each type (`design/04-04 §4.1`, `§4.6`, `§4.7`).

#![forbid(unsafe_code)]

use zed_domains::units_affine::NumericKind;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Param, TypeId};
use zed_types::{FloatDomain, TypeArena, TypeId as TyId, TypeNode};

use crate::env::TypedUnit;
use crate::unit_check::{
    AssumedUnitPosition, GradedUnit, QuantityType, UnitCheckEnv, UnitDeclAnnotation, UnitFnParam,
    UnitFnSig, UnitOrigin, check_decl_unit_spec, extract_single_str_arg,
};

/// Numeric carrier of a type (`None` for non-numeric types).
pub(super) fn numeric_of_ty(arena: &TypeArena, ty: TyId) -> Option<NumericKind> {
    match arena.get(ty)? {
        TypeNode::Int(_) => Some(NumericKind::Int),
        TypeNode::Rat => Some(NumericKind::Rat),
        TypeNode::Float(FloatDomain::F64(_)) => Some(NumericKind::F64),
        TypeNode::Float(FloatDomain::F32(_)) => Some(NumericKind::F32),
        _ => None,
    }
}

/// The unrefined carrier type of a numeric kind.
pub(super) fn carrier_ty(arena: &TypeArena, numeric: NumericKind) -> TyId {
    match numeric {
        NumericKind::Int => arena.int_ty,
        NumericKind::Rat => arena.rat_ty,
        NumericKind::F64 => arena.f64_ty,
        NumericKind::F32 => arena.f32_ty,
    }
}

/// The quantity a declared unit denotes, keeping its `assumedUnits` bit.
pub(super) fn declared(numeric: NumericKind, g: GradedUnit) -> QuantityType {
    if g.assumed {
        QuantityType::assumed(numeric, g.unit, UnitOrigin::Written)
    } else {
        QuantityType::strict(numeric, g.unit, UnitOrigin::Written)
    }
}

/// Per-element unit descriptor for tuple-returning AD operators (`gradient`, `jvp`, `vjp`, `hvp`).
#[derive(Clone, Debug)]
pub(super) enum TupleElemUnit {
    Scalar(QuantityType),
    CotangentScaled {
        base: QuantityType,
        seed: Option<ExprId>,
    },
    Nested(Vec<Option<TupleElemUnit>>),
}

/// A function or method with at least one unit-annotated numeric parameter
/// or result.
#[derive(Clone)]
pub(super) struct UnitCallee {
    /// Name of its signature in the checker context.
    pub(super) sym: SymId,
    pub(super) params: Vec<Param>,
    pub(super) is_method: bool,
    pub(super) is_vjp: bool,
    /// Per argument slot (receiver first for methods): index of the checked
    /// signature parameter, if the slot is unit-annotated.
    pub(super) slot_sig: Vec<Option<usize>>,
    /// Expected quantity of each checked signature parameter.
    pub(super) param_q: Vec<QuantityType>,
    /// Declared result quantity, if the result is unit-annotated.
    pub(super) ret: Option<QuantityType>,
    /// Per-element tuple return quantities for multi-output AD operators (`gradient`, `jvp`, `vjp`, `hvp`).
    pub(super) tuple_ret: Option<Vec<Option<TupleElemUnit>>>,
}

/// One function or method body to check.
pub(super) struct FnBody {
    pub(super) body: ExprId,
    /// Unit-annotated parameters with their quantities.
    pub(super) params: Vec<(DefId, QuantityType)>,
    pub(super) ret: Option<QuantityType>,
}

/// Unit-wide facts shared by every body walk.
pub(super) struct Shared<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) resolved: &'a ResolvedUnit,
    pub(super) typed: &'a TypedUnit,
    pub(super) interner: &'a mut Interner,
    pub(super) binders: FastHashMap<(SymId, Span), DefId>,
    pub(super) values: FastHashMap<DefId, QuantityType>,
    pub(super) callees: FastHashMap<DefId, UnitCallee>,
    pub(super) ho_callees: FastHashMap<DefId, super::ho_fn::HoCalleeSlots>,
    /// Function-typed parameter slots of inline lambdas, keyed by lambda expression.
    pub(super) ho_lambdas: FastHashMap<ExprId, super::ho_fn::HoCalleeSlots>,
    /// Full higher-order unit signatures for functions, methods, and function-typed bindings/params.
    pub(super) ho_fn_defs: FastHashMap<DefId, super::ho_fn::HoFnUnits>,
    /// Non-call values checked against a declared function type (parameter defaults, typed bindings).
    pub(super) ho_expected_sites: Vec<(ExprId, super::ho_fn::HoFnUnits)>,
    pub(super) ad_expr_callees: FastHashMap<ExprId, UnitCallee>,
    pub(super) fn_bodies: FastHashMap<DefId, (ExprId, Vec<(DefId, QuantityType)>)>,
    pub(super) lambda_params: FastHashMap<ExprId, Vec<(DefId, QuantityType)>>,
    /// Declared quantity of every unit-annotated function, method, or lambda parameter.
    pub(super) param_units: FastHashMap<DefId, QuantityType>,
    /// Single-name binding initializers `(expr, declared_units_text, span)` by `DefId`.
    pub(super) local_inits: FastHashMap<DefId, (ExprId, Option<String>, Span)>,
    /// Memoized synthesized quantity of captured bindings (`None` = unitless/unknown).
    pub(super) capture_units: FastHashMap<DefId, Option<QuantityType>>,
    pub(super) top_fn_bindings: Vec<(DefId, ExprId)>,
    pub(super) def_syms: FastHashMap<DefId, SymId>,
    /// Name of discarded `Let` bindings; never read.
    pub(super) hole_sym: SymId,
}

impl Shared<'_> {
    /// The checker-scope name of a definition (unique per definition, so
    /// shadowing in the source cannot capture it).
    pub(super) fn def_sym(&mut self, def: DefId) -> SymId {
        if let Some(&s) = self.def_syms.get(&def) {
            return s;
        }
        let s = self.interner.intern(&format!("%u{}", def.0));
        self.def_syms.insert(def, s);
        s
    }

    /// `(definition, declared units text)` of a single-name block binding.
    pub(super) fn local_binding(
        &self,
        targets: &[BindTarget],
        ty: Option<TypeId>,
        span: Span,
    ) -> (Option<DefId>, Option<String>) {
        let [target] = targets else {
            return (None, None);
        };
        match facet_texts(self.ast, self.interner, ty) {
            // `assumedUnits` is not legal on a local (`E_UNIT_ASSUMED_POSITION`,
            // reported by the annotation check), so the local stays unknown.
            (_, Some(_)) => (None, None),
            (units, None) => (self.target_def(target, span), units),
        }
    }

    /// The local a block binding target introduces, if it is a name.
    pub(super) fn target_def(&self, target: &BindTarget, span: Span) -> Option<DefId> {
        match target {
            BindTarget::Name(sym) => self.binders.get(&(*sym, span)).copied(),
            BindTarget::Wild => None,
        }
    }

    pub(super) fn numeric_of_def(&self, def: DefId) -> Option<NumericKind> {
        numeric_of_ty(&self.typed.arena, self.typed.def_type(def)?)
    }

    fn ret_numeric(&self, def: DefId) -> Option<NumericKind> {
        let ty = self.typed.def_type(def)?;
        match self.typed.arena.get(ty)? {
            TypeNode::Fn { ret, .. } => numeric_of_ty(&self.typed.arena, *ret),
            _ => None,
        }
    }
}

/// `(units, assumedUnits)` text attached directly to an AST type, if any.
pub(super) fn facet_texts(
    ast: &AstArena,
    interner: &Interner,
    ty: Option<TypeId>,
) -> (Option<String>, Option<String>) {
    let mut out = (None, None);
    for f in ty.and_then(|t| ast.type_facets(t)).unwrap_or_default() {
        match interner.resolve(f.facet) {
            Some("units") => out.0 = extract_single_str_arg(ast, &f.args, interner),
            Some("assumedUnits") => out.1 = extract_single_str_arg(ast, &f.args, interner),
            _ => {}
        }
    }
    out
}

pub(super) fn grade(
    env: &mut UnitCheckEnv,
    interner: &mut Interner,
    (units, assumed): (Option<String>, Option<String>),
    position: AssumedUnitPosition,
    span: Span,
) -> Option<Option<GradedUnit>> {
    let spec = UnitDeclAnnotation {
        units_text: units.as_deref(),
        assumed_units_text: assumed.as_deref(),
        position,
        span,
    };
    check_decl_unit_spec(env, &spec, interner).ok()
}

/// Every function and method declaration (nested ones included) with the
/// `@units(...)` annotation text of its wrappers.
pub(super) fn all_fn_decls(ast: &AstArena, interner: &Interner) -> Vec<(DeclId, Option<String>)> {
    let mut wrapper: FastHashMap<DeclId, (DeclId, Option<String>)> = FastHashMap::default();
    let mut fns = Vec::new();
    for raw in 0..ast.decl_count() {
        let did = DeclId(u32::try_from(raw).unwrap_or(u32::MAX));
        match ast.decl(did) {
            Some(Decl::Annotated { annots, decl }) => {
                wrapper.insert(*decl, (did, units_annot(ast, interner, annots)));
            }
            Some(Decl::Function { .. } | Decl::Method { .. }) => fns.push(did),
            _ => {}
        }
    }
    let annot_of = |mut cur: DeclId| {
        let mut text = None;
        while let Some((outer, t)) = wrapper.get(&cur) {
            text = text.or_else(|| t.clone());
            cur = *outer;
        }
        text
    };
    fns.into_iter().map(|d| (d, annot_of(d))).collect()
}

fn units_annot(ast: &AstArena, interner: &Interner, annots: &[Annot]) -> Option<String> {
    annots
        .iter()
        .find(|a| interner.resolve(a.name) == Some("units"))
        .and_then(|a| extract_single_str_arg(ast, &a.args, interner))
}

/// Grades one function declaration's parameters and result, registering it
/// as a unit callee when any of them carries a unit and none is invalid (the
/// annotation pass reports invalid ones).
pub(super) fn register_fn(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    did: DeclId,
    annot: Option<String>,
) -> Option<FnBody> {
    let (params, ret_ty, body, is_method) = match sh.ast.decl(did)? {
        Decl::Function {
            params,
            ret_ty,
            body,
            ..
        } => (params, *ret_ty, *body, false),
        Decl::Method {
            params,
            ret_ty,
            body,
            ..
        } => (params, *ret_ty, *body, true),
        _ => return None,
    };
    let span = sh.ast.decl_span(did).unwrap_or_else(Span::synthetic);
    let (mut out, sig_params, slot_sig, mut valid) =
        grade_fn_params(sh, env, params, body, is_method);
    let fn_def = sh.resolved.decl_def(did);
    super::ho_fn::register_fn_ho_params(sh, env, fn_def, params, is_method);
    let ret_numeric = fn_def.and_then(|d| sh.ret_numeric(d));
    let mut ret_texts = facet_texts(sh.ast, sh.interner, ret_ty);
    ret_texts.0 = ret_texts.0.or(annot);
    let g = grade(
        env,
        sh.interner,
        ret_texts,
        AssumedUnitPosition::ResultType,
        span,
    );
    valid &= g.is_some();
    out.ret = ret_numeric.zip(g.flatten()).map(|(n, g)| declared(n, g));
    if let Some(def) = fn_def {
        sh.fn_bodies.insert(def, (body, out.params.clone()));
    }
    for (def, q) in &out.params {
        sh.param_units.insert(*def, q.clone());
    }
    let tuple_ret = super::extract_decl_tuple_ret(sh, env, fn_def, ret_ty, span);
    if let Some(def) = fn_def {
        super::ho_fn_sub::register_fn_ho_def(
            sh,
            env,
            def,
            params,
            &slot_sig,
            &sig_params,
            is_method,
            ret_ty,
            out.ret.clone(),
            tuple_ret.clone(),
            span,
        );
    }
    let has_units = !sig_params.is_empty() || out.ret.is_some() || tuple_ret.is_some();
    if let Some(def) = fn_def.filter(|_| valid && has_units) {
        let callee = UnitCallee {
            sym: sh.def_sym(def),
            params: params.clone(),
            is_method,
            is_vjp: false,
            slot_sig,
            param_q: sig_params,
            ret: out.ret.clone(),
            tuple_ret,
        };
        sh.callees.insert(def, callee);
    }
    Some(out)
}

/// The checker signature of a registered unit callee.
pub(super) fn callee_sig(c: &UnitCallee) -> UnitFnSig {
    let ret = c.ret.as_ref();
    let params = c
        .param_q
        .iter()
        .map(|q| UnitFnParam {
            name: c.sym,
            numeric: q.numeric,
            unit: q.unit.clone(),
        })
        .collect();
    UnitFnSig {
        name: c.sym,
        params,
        ret_numeric: ret.map_or(NumericKind::Int, |q| q.numeric),
        ret_unit: ret.and_then(|q| q.unit.clone()),
    }
}

/// Records the declared quantity of a top-level single-name binding.
pub(super) fn register_value(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    did: DeclId,
) -> Option<(ExprId, Option<QuantityType>)> {
    let Some(Decl::Bind {
        targets, ty, value, ..
    }) = sh.ast.decl(did)
    else {
        return None;
    };
    let texts = facet_texts(sh.ast, sh.interner, *ty);
    let span = sh.ast.decl_span(did).unwrap_or_else(Span::synthetic);
    let def = match targets.as_slice() {
        [BindTarget::Name(_)] => sh.resolved.decl_def(did),
        _ => None,
    };
    let numeric = def.and_then(|d| sh.numeric_of_def(d));
    let g = grade(
        env,
        sh.interner,
        texts,
        AssumedUnitPosition::LocalBinding,
        span,
    );
    let q = numeric.zip(g.flatten()).map(|(n, g)| declared(n, g));
    if let (Some(d), Some(q)) = (def, &q) {
        sh.values.insert(d, q.clone());
    }
    if let Some(d) = def
        && (matches!(sh.ast.expr(*value), Some(Expr::Lambda { .. }))
            || sh.typed.linalg_ad.ad_calls.contains_key(value))
    {
        sh.top_fn_bindings.push((d, *value));
    }
    Some((*value, q))
}

/// Pre-grades unit-annotated parameters of all inline `Expr::Lambda` nodes.
pub(super) fn register_lambdas(sh: &mut Shared<'_>, env: &mut UnitCheckEnv) {
    for raw in 0..sh.ast.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        let Some(Expr::Lambda { params, .. }) = sh.ast.expr(eid).cloned() else {
            continue;
        };
        let mut graded = Vec::new();
        for p in &params {
            let texts = facet_texts(sh.ast, sh.interner, p.ty);
            let Some(def) = sh.binders.get(&(p.name, p.span)).copied() else {
                continue;
            };
            let Some(numeric) = sh.numeric_of_def(def) else {
                continue;
            };
            let Some(Some(g)) = grade(
                env,
                sh.interner,
                texts,
                AssumedUnitPosition::ParamOrStructField,
                p.span,
            ) else {
                continue;
            };
            graded.push((def, declared(numeric, g)));
        }
        for (def, q) in &graded {
            sh.param_units.insert(*def, q.clone());
        }
        if !graded.is_empty() {
            sh.lambda_params.insert(eid, graded);
        }
        super::ho_fn::register_lambda_ho_params(sh, env, eid, &params);
    }
}

/// Builds a synthetic [`UnitCallee`] from derived AD/lambda parameter and return units.
pub(super) fn build_derived_callee(
    sym: SymId,
    params: &[Option<QuantityType>],
    ret: Option<QuantityType>,
    tuple_ret: Option<Vec<Option<TupleElemUnit>>>,
    is_vjp: bool,
) -> UnitCallee {
    let mut slot_sig = Vec::with_capacity(params.len());
    let mut param_q = Vec::new();
    for p in params {
        if let Some(q) = p {
            slot_sig.push(Some(param_q.len()));
            param_q.push(q.clone());
        } else {
            slot_sig.push(None);
        }
    }
    UnitCallee {
        sym,
        params: Vec::new(),
        is_method: false,
        is_vjp,
        slot_sig,
        param_q,
        ret,
        tuple_ret,
    }
}

fn grade_fn_params(
    sh: &mut Shared<'_>,
    env: &mut UnitCheckEnv,
    params: &[Param],
    body: ExprId,
    is_method: bool,
) -> (FnBody, Vec<QuantityType>, Vec<Option<usize>>, bool) {
    let mut out = FnBody {
        body,
        params: Vec::new(),
        ret: None,
    };
    let mut sig_params = Vec::new();
    let mut slot_sig = vec![None; usize::from(is_method)];
    let mut valid = true;
    for p in params {
        let texts = facet_texts(sh.ast, sh.interner, p.ty);
        let def = sh.binders.get(&(p.name, p.span)).copied();
        let numeric = def.and_then(|d| sh.numeric_of_def(d));
        let g = grade(
            env,
            sh.interner,
            texts,
            AssumedUnitPosition::ParamOrStructField,
            p.span,
        );
        valid &= g.is_some();
        let (Some(def), Some(numeric), Some(Some(g))) = (def, numeric, g) else {
            slot_sig.push(None);
            continue;
        };
        let q = declared(numeric, g);
        slot_sig.push(Some(sig_params.len()));
        sig_params.push(q.clone());
        out.params.push((def, q));
    }
    (out, sig_params, slot_sig, valid)
}
