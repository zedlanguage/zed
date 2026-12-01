# Zed Diagnostics, Repairs, and Safety Tiers (`R3`)

## Four-Part Diagnostic Contract

Every compiler diagnostic carries:
1. A permanent rule identifier (`E_LEX_*`, `E_SYN_*`, `E_RES_*`, `E_STAGE_*`, `E_TYPE_MISMATCH`, `E_UNHANDLED_FAILURE`, `E_TARGET_BLOCKED`).
2. Primary and secondary source spans with sanitized terminal excerpts.
3. Active domain/refinement premises (`active_constraints`) and derivation steps.
4. Checker-verified closed repairs tagged with a `RepairSafety` tier.

## RepairSafety Tiers

- `format-only`: whitespace, BOM, or syntax-only normalization.
- `behavior-preserving`: exact semantic preservation (e.g., typo fix, exact widening).
- `local-control-or-fallback`: inserts a local `else #atom -> fallback` or branch guard.
- `api-changing`: alters an exported function signature or struct contract.
- `capability-or-target-changing`: modifies manifest grants or target requirements.
- `precision-or-order-relaxing`: opts into `@approx` or relaxed reduction order.
- `proof-waiver`: introduces an explicit assumption waiver.

## Handling Failure Atoms Cleanly

Unhandled `#divByZero` is statically rejected:

```zed,fail
main() -> int = 10 div 0;
```

Attach an explicit `else #divByZero -> fallback` handler so the function stays total:

```zed
main() -> int = (10 div 0) else #divByZero -> 0;
```
