//! `R7` grammar static-method type-receiver resolution and `with store(...)`
//! declarative facet descriptor skipping for [`crate::walk::WalkCtx`].

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_syntax::ast::{Expr, ExprId};

use crate::model::Resolution;
use crate::walk::WalkCtx;

/// Returns `true` when `facet` is a declarative `store(...)` descriptor facet
/// whose argument tokens (`file`, `postgres`, `sql`, `kv`, codec identifiers)
/// are validated statically by `zed-check::store_schema` rather than resolved
/// as runtime value expressions.
pub(crate) fn is_store_descriptor_facet(interner: &Interner, facet: SymId) -> bool {
    matches!(
        interner.resolve(facet),
        Some("store" | "commit" | "commitMode" | "check")
    )
}

impl WalkCtx<'_> {
    /// Resolves `TypeName.parseText(...)` / `parseBytes(...)` / `serializeText(...)` /
    /// `serializeBytes(...)` / `parseTextRecovering(...)` when `TypeName` names a
    /// type alias or struct without a value binding.
    pub(crate) fn try_resolve_grammar_type_receiver(
        &mut self,
        receiver: ExprId,
        method: SymId,
    ) -> bool {
        if !matches!(
            self.interner.resolve(method),
            Some(
                "parseText"
                    | "parseTextRecovering"
                    | "parseBytes"
                    | "serializeText"
                    | "serializeBytes"
            )
        ) {
            return false;
        }
        let Some(Expr::Name(sym)) = self.arena.expr(receiver) else {
            return false;
        };
        if self.env.lookup_value(*sym).is_some() {
            return false;
        }
        if let Ok(Some(ty_def)) = self.env.lookup_type_checked(*sym) {
            self.mark_def_read(ty_def);
            let _ = self.expr_res.insert(receiver.0, Resolution::Single(ty_def));
            return true;
        }
        false
    }
}
