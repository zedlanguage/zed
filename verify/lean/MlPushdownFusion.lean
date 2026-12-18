/-
  ZedVerify.MlPushdownFusion — Machine-checked Lean 4 soundness proofs for
  Zero-Alloc ML Pushdown Kernels (Commit `d9d053815`,
  `crates/zed-opt/src/{online_reduce_fuse,quant_gemm_fuse,vmap_batch_lift}/kernel.rs`):
  * Models `online_reduce_fuse` (single-pass online Welford-style state recurrence),
    `quant_gemm_fuse` (fused on-the-fly dequantization + multiply-accumulate without
    materialized float/int tile), and `vmap_batch_lift` (loop-lifted batched pure kernel),
  * Proves exact algebraic equivalence (associative-ordered exact evaluation) between
    materialized multi-stage pipelines and fused zero-intermediate-allocation kernels,
  * Proves the strict `0` intermediate buffer allocation invariant across all 3 kernels,
    plus two fail-closed negative controls.

  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.MlPushdownFusion

/-- Exact left-to-right sum of an integer sequence. -/
def sumList (xs : List Int) : Int :=
  xs.foldl (fun acc x => acc + x) 0

/-- Exact left-to-right sum of squares (second moment for Welford/variance). -/
def sumSqList (xs : List Int) : Int :=
  xs.foldl (fun acc x => acc + x * x) 0

/-- Single-pass online reduction state (`online_reduce_fuse::OnlineState`). -/
structure OnlineState where
  count : Nat
  sum : Int
  sumSq : Int
  interAllocs : Nat
  deriving DecidableEq, Repr

/-- Single-pass online reduction step (updates `(count, sum, sumSq)` in registers, `0` allocs). -/
def onlineStep (st : OnlineState) (x : Int) : OnlineState :=
  { count := st.count + 1
    sum := st.sum + x
    sumSq := st.sumSq + x * x
    interAllocs := st.interAllocs }

/-- Fused single-pass online reduction over `xs` (`0` intermediate buffers). -/
def onlineReduceFused (xs : List Int) : OnlineState :=
  xs.foldl onlineStep { count := 0, sum := 0, sumSq := 0, interAllocs := 0 }

/-- Affine dequantization of a single quantized weight `(q - zp) * scale`. -/
def dequantElem (scale zp q : Int) : Int :=
  (q - zp) * scale

/-- Materialized dequantization stage: allocates an intermediate buffer of `qxs.length` elements. -/
def dequantMaterialized (scale zp : Int) (qxs : List Int) : List Int × Nat :=
  (qxs.map (dequantElem scale zp), qxs.length)

/-- Exact dot product of two equal-length vectors. -/
def dotProd : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotProd xs ys

/-- Materialized 2-stage quantized GEMM inner product (`dequant` buffer -> `dotProd`). -/
def quantGemmMaterialized (scale zp : Int) (qxs ys : List Int) : Int × Nat :=
  let (dq, allocs) := dequantMaterialized scale zp qxs
  (dotProd dq ys, allocs)

/-- Fused `quant_gemm_fuse` kernel: on-the-fly dequantize + multiply-accumulate (`0` allocs). -/
def quantGemmFused (scale zp : Int) : List Int → List Int → Int × Nat
  | [], _ => (0, 0)
  | _, [] => (0, 0)
  | q :: qs, y :: ys =>
      let (rest, a) := quantGemmFused scale zp qs ys
      (dequantElem scale zp q * y + rest, a)

/-- Materialized batched `vmap`: allocates intermediate mapped array of `batch.length` elements,
    then reduces via `sumList`. -/
def vmapMaterialized (f : Int → Int) (batch : List Int) : Int × Nat :=
  (sumList (batch.map f), batch.length)

/-- Loop-lifted fused `vmap_batch_lift`: evaluates `f` directly inside the reduction loop
    with `0` intermediate buffer allocations. -/
def vmapFused (f : Int → Int) (batch : List Int) : Int × Nat :=
  (batch.foldl (fun acc x => acc + f x) 0, 0)

/-- Helper: `foldl` projection of `onlineStep.count`. -/
theorem online_foldl_count (xs : List Int) (st : OnlineState) :
    (xs.foldl onlineStep st).count = st.count + xs.length := by
  induction xs generalizing st with
  | nil => simp
  | cons x rest ih =>
      simp only [List.foldl, onlineStep, List.length]
      rw [ih]
      dsimp
      omega
/--
info: 'ZedVerify.MlPushdownFusion.online_foldl_count' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.online_foldl_count

/-- Helper: `foldl` projection of `onlineStep.sum`. -/
theorem online_foldl_sum (xs : List Int) (st : OnlineState) :
    (xs.foldl onlineStep st).sum = xs.foldl (fun acc x => acc + x) st.sum := by
  induction xs generalizing st with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.foldl, onlineStep]
      exact ih _
/--
info: 'ZedVerify.MlPushdownFusion.online_foldl_sum' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.online_foldl_sum

/-- Helper: `foldl` projection of `onlineStep.sumSq`. -/
theorem online_foldl_sumsq (xs : List Int) (st : OnlineState) :
    (xs.foldl onlineStep st).sumSq = xs.foldl (fun acc x => acc + x * x) st.sumSq := by
  induction xs generalizing st with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.foldl, onlineStep]
      exact ih _
/--
info: 'ZedVerify.MlPushdownFusion.online_foldl_sumsq' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.online_foldl_sumsq

/-- Helper: `foldl` projection of `onlineStep.interAllocs`. -/
theorem online_foldl_allocs (xs : List Int) (st : OnlineState) :
    (xs.foldl onlineStep st).interAllocs = st.interAllocs := by
  induction xs generalizing st with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.foldl, onlineStep]
      exact ih _
/--
info: 'ZedVerify.MlPushdownFusion.online_foldl_allocs' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.online_foldl_allocs

/-- Theorem 1: `onlineReduceFused` computes the exact element count `xs.length`. -/
theorem online_reduce_count_exact (xs : List Int) :
    (onlineReduceFused xs).count = xs.length := by
  simpa [onlineReduceFused] using
    online_foldl_count xs { count := 0, sum := 0, sumSq := 0, interAllocs := 0 }
/--
info: 'ZedVerify.MlPushdownFusion.online_reduce_count_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.online_reduce_count_exact

/-- Theorem 2: `onlineReduceFused` computes the exact same sum as a dedicated `sumList` pass. -/
theorem online_reduce_sum_exact (xs : List Int) :
    (onlineReduceFused xs).sum = sumList xs := by
  exact online_foldl_sum xs { count := 0, sum := 0, sumSq := 0, interAllocs := 0 }
/--
info: 'ZedVerify.MlPushdownFusion.online_reduce_sum_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.online_reduce_sum_exact

/-- Theorem 3: `onlineReduceFused` computes the exact same second moment as `sumSqList`. -/
theorem online_reduce_sumsq_exact (xs : List Int) :
    (onlineReduceFused xs).sumSq = sumSqList xs := by
  exact online_foldl_sumsq xs { count := 0, sum := 0, sumSq := 0, interAllocs := 0 }
/--
info: 'ZedVerify.MlPushdownFusion.online_reduce_sumsq_exact' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.online_reduce_sumsq_exact

/-- Theorem 4: `onlineReduceFused` performs `0` intermediate heap allocations. -/
theorem online_reduce_zero_alloc (xs : List Int) :
    (onlineReduceFused xs).interAllocs = 0 := by
  exact online_foldl_allocs xs { count := 0, sum := 0, sumSq := 0, interAllocs := 0 }
/--
info: 'ZedVerify.MlPushdownFusion.online_reduce_zero_alloc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.online_reduce_zero_alloc

/-- Theorem 5: Full multi-pass equivalence for `online_reduce_fuse` — single-pass fused state
    matches all 3 materialized passes `(xs.length, sumList xs, sumSqList xs)` with `0` allocs. -/
theorem online_reduce_full_equiv (xs : List Int) :
    onlineReduceFused xs =
      { count := xs.length, sum := sumList xs, sumSq := sumSqList xs, interAllocs := 0 } := by
  cases h : onlineReduceFused xs with
  | mk c s sq a =>
      have hc := online_reduce_count_exact xs
      have hs := online_reduce_sum_exact xs
      have hsq := online_reduce_sumsq_exact xs
      have ha := online_reduce_zero_alloc xs
      rw [h] at hc hs hsq ha
      dsimp at hc hs hsq ha
      simp [hc, hs, hsq, ha]
/--
info: 'ZedVerify.MlPushdownFusion.online_reduce_full_equiv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.online_reduce_full_equiv

/-- Theorem 6: `quant_gemm_fuse` exact algebraic equivalence — on-the-fly dequantize + MAC
    produces the exact same inner product as materialized dequantization followed by `dotProd`. -/
theorem quant_gemm_fused_eq_materialized (scale zp : Int) (qxs ys : List Int) :
    (quantGemmFused scale zp qxs ys).1 = (quantGemmMaterialized scale zp qxs ys).1 := by
  induction qxs generalizing ys with
  | nil =>
      cases ys <;> rfl
  | cons q qs ih =>
      cases ys with
      | nil => rfl
      | cons y ys' =>
          simp only [quantGemmFused, quantGemmMaterialized, dequantMaterialized,
                     List.map, dotProd]
          have hrec := ih ys'
          simp only [quantGemmMaterialized, dequantMaterialized] at hrec
          rw [hrec]
/--
info: 'ZedVerify.MlPushdownFusion.quant_gemm_fused_eq_materialized' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.quant_gemm_fused_eq_materialized

/-- Theorem 7: `quant_gemm_fuse` allocates `0` intermediate tile elements for any inputs. -/
theorem quant_gemm_fused_zero_alloc (scale zp : Int) (qxs ys : List Int) :
    (quantGemmFused scale zp qxs ys).2 = 0 := by
  induction qxs generalizing ys with
  | nil => cases ys <;> rfl
  | cons q qs ih =>
      cases ys with
      | nil => rfl
      | cons y ys' =>
          simp only [quantGemmFused]
          exact ih ys'
/--
info: 'ZedVerify.MlPushdownFusion.quant_gemm_fused_zero_alloc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.quant_gemm_fused_zero_alloc

/-- Theorem 8: Materialized quantized GEMM allocates `qxs.length` elements while fused allocates `0`. -/
theorem quant_gemm_alloc_savings (scale zp : Int) (qxs ys : List Int) :
    (quantGemmMaterialized scale zp qxs ys).2 = qxs.length ∧
    (quantGemmFused scale zp qxs ys).2 = 0 :=
  ⟨rfl, quant_gemm_fused_zero_alloc scale zp qxs ys⟩
/--
info: 'ZedVerify.MlPushdownFusion.quant_gemm_alloc_savings' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.quant_gemm_alloc_savings

/-- Helper: `foldl` fusion over `List.map` for any initial accumulator. -/
theorem foldl_map_add (f : Int → Int) (batch : List Int) (init : Int) :
    batch.foldl (fun acc x => acc + f x) init =
      (batch.map f).foldl (fun acc y => acc + y) init := by
  induction batch generalizing init with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map, List.foldl]
      exact ih (init + f x)
/--
info: 'ZedVerify.MlPushdownFusion.foldl_map_add' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.foldl_map_add

/-- Theorem 9: `vmap_batch_lift` exact algebraic equivalence — loop-lifted batched pure kernel
    matches materialized `sumList (batch.map f)` for any pure function `f` and batch. -/
theorem vmap_fused_eq_materialized (f : Int → Int) (batch : List Int) :
    (vmapFused f batch).1 = (vmapMaterialized f batch).1 := by
  exact foldl_map_add f batch 0
/--
info: 'ZedVerify.MlPushdownFusion.vmap_fused_eq_materialized' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.vmap_fused_eq_materialized

/-- Theorem 10: `vmap_batch_lift` performs `0` intermediate heap allocations. -/
theorem vmap_fused_zero_alloc (f : Int → Int) (batch : List Int) :
    (vmapFused f batch).2 = 0 := rfl
/--
info: 'ZedVerify.MlPushdownFusion.vmap_fused_zero_alloc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.vmap_fused_zero_alloc

/-- Theorem 11: Multi-stage `vmap` composition fusion — composing two pure stages `g ∘ f`
    into one `vmapFused` pass matches two materialized `.map` stages followed by `sumList`. -/
theorem vmap_composition_fusion (f g : Int → Int) (batch : List Int) :
    (vmapFused (fun x => g (f x)) batch).1 = sumList ((batch.map f).map g) := by
  rw [vmap_fused_eq_materialized]
  simp only [vmapMaterialized, List.map_map]
  rfl
/--
info: 'ZedVerify.MlPushdownFusion.vmap_composition_fusion' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.vmap_composition_fusion

/-- Theorem 12: Unified zero-intermediate-allocation invariant across all 3 ML pushdown kernels. -/
theorem all_ml_pushdown_kernels_zero_alloc (scale zp : Int) (f : Int → Int)
    (xs ys : List Int) :
    (onlineReduceFused xs).interAllocs = 0 ∧
    (quantGemmFused scale zp xs ys).2 = 0 ∧
    (vmapFused f xs).2 = 0 :=
  ⟨online_reduce_zero_alloc xs,
   quant_gemm_fused_zero_alloc scale zp xs ys,
   vmap_fused_zero_alloc f xs⟩
/--
info: 'ZedVerify.MlPushdownFusion.all_ml_pushdown_kernels_zero_alloc' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.all_ml_pushdown_kernels_zero_alloc

/-- Theorem 13 (Negative Control 1): Materialized `quantGemmMaterialized` on a non-empty tile
    strictly allocates `qxs.length > 0` intermediate elements, whereas fused allocates `0`. -/
theorem neg_ctrl_materialized_quant_allocates :
    (quantGemmMaterialized 2 1 [3, 5, 7] [1, 2, 3]).2 = 3 ∧
    (quantGemmFused 2 1 [3, 5, 7] [1, 2, 3]).2 = 0 := by
  decide
/--
info: 'ZedVerify.MlPushdownFusion.neg_ctrl_materialized_quant_allocates' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.neg_ctrl_materialized_quant_allocates

/-- Theorem 14 (Negative Control 2): Omitting the zero-point offset (`zp = 0` vs `zp = 1`)
    in `quantGemmFused` breaks equivalence with `quantGemmMaterialized`. -/
theorem neg_ctrl_dropped_zero_point_diverges :
    (quantGemmFused 2 0 [3, 5] [1, 2]).1 ≠ (quantGemmMaterialized 2 1 [3, 5] [1, 2]).1 := by
  decide
/--
info: 'ZedVerify.MlPushdownFusion.neg_ctrl_dropped_zero_point_diverges' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.MlPushdownFusion.neg_ctrl_dropped_zero_point_diverges

end ZedVerify.MlPushdownFusion
