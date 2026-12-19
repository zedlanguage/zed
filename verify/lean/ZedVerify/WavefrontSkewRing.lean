/-
  Zero-Trust Lean 4 Proofs (`--trust=0 -DwarningAsError=true`):
  Soundness of `zed/selfhost/rt/wavefront_full/` and 2D/3D Wavefront DP Scheduling:
  (1) Unimodular skew matrices (`det = +-1`) are bijections on `Int x Int` (and 3D)
      preserving every lattice cell;
  (2) Positive hyperplane normal (`n . d > 0` for all deps `d`) guarantees strict
      read-before-write causality and intra-wavefront SIMD/parallel independence;
  (3) Rolling-ring modulo indexing (`t mod k` where `k > max_d (n . d)`) never
      overwrites a live dependency cell and is injective under projected slabs.
-/
namespace ZedVerify.WavefrontSkewRing

abbrev Vec2 := Int × Int
abbrev Vec3 := Int × Int × Int

/-! ## 1. Unimodular Skew Matrices (`det = ±1`) as Lattice Bijections -/

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving Repr, DecidableEq

def Mat2.det (m : Mat2) : Int := m.a * m.d - m.b * m.c
def Mat2.isUnimodular (m : Mat2) : Prop := m.det = 1 ∨ m.det = -1

def Mat2.apply (m : Mat2) (p : Vec2) : Vec2 :=
  (m.a * p.1 + m.b * p.2, m.c * p.1 + m.d * p.2)

def Mat2.mul (m n : Mat2) : Mat2 :=
  { a := m.a * n.a + m.b * n.c
    b := m.a * n.b + m.b * n.d
    c := m.c * n.a + m.d * n.c
    d := m.c * n.b + m.d * n.d }

def Mat2.inv (m : Mat2) : Mat2 :=
  if m.det = 1 then { a := m.d, b := -m.b, c := -m.c, d := m.a }
  else { a := -m.d, b := m.b, c := m.c, d := -m.a }

def Mat2.id : Mat2 := { a := 1, b := 0, c := 0, d := 1 }
def Mat2.shearRow0 (f : Int) : Mat2 := { a := 1, b := f, c := 0, d := 1 }
def Mat2.shearRow1 (f : Int) : Mat2 := { a := 1, b := 0, c := f, d := 1 }
def Mat2.swapRows : Mat2 := { a := 0, b := 1, c := 1, d := 0 }
def Mat2.negRow0 : Mat2 := { a := -1, b := 0, c := 0, d := 1 }

/-- Theorem 1: Left inverse `U^-1 (U p) = p` for every unimodular 2x2 matrix. -/
theorem mat2_left_inv (m : Mat2) (hu : m.isUnimodular) (p : Vec2) :
    m.inv.apply (m.apply p) = p := by
  rcases p with ⟨x, y⟩
  rcases hu with h1 | hm1
  · have hdet : m.a * m.d - m.b * m.c = 1 := h1
    simp only [Mat2.inv, h1, ↓reduceIte, Mat2.apply]
    apply Prod.ext <;> grind
  · have hne : m.det ≠ 1 := by omega
    have hdet : m.a * m.d - m.b * m.c = -1 := hm1
    simp only [Mat2.inv, hne, ↓reduceIte, Mat2.apply]
    apply Prod.ext <;> grind
/--
info: 'ZedVerify.WavefrontSkewRing.mat2_left_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.mat2_left_inv

/-- Theorem 2: Right inverse `U (U^-1 q) = q` for every unimodular 2x2 matrix. -/
theorem mat2_right_inv (m : Mat2) (hu : m.isUnimodular) (q : Vec2) :
    m.apply (m.inv.apply q) = q := by
  rcases q with ⟨x, y⟩
  rcases hu with h1 | hm1
  · have hdet : m.a * m.d - m.b * m.c = 1 := h1
    simp only [Mat2.inv, h1, ↓reduceIte, Mat2.apply]
    apply Prod.ext <;> grind
  · have hne : m.det ≠ 1 := by omega
    have hdet : m.a * m.d - m.b * m.c = -1 := hm1
    simp only [Mat2.inv, hne, ↓reduceIte, Mat2.apply]
    apply Prod.ext <;> grind
/--
info: 'ZedVerify.WavefrontSkewRing.mat2_right_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.mat2_right_inv

/-- Theorem 3: Unimodular 2x2 skew is injective on `Int x Int` (no lattice collision). -/
theorem mat2_injective (m : Mat2) (hu : m.isUnimodular) (p₁ p₂ : Vec2)
    (heq : m.apply p₁ = m.apply p₂) : p₁ = p₂ := by
  have h := congrArg m.inv.apply heq
  rw [mat2_left_inv m hu p₁, mat2_left_inv m hu p₂] at h
  exact h
/--
info: 'ZedVerify.WavefrontSkewRing.mat2_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.mat2_injective

/-- Theorem 4: Unimodular 2x2 skew is surjective onto `Int x Int` (every lattice cell hit). -/
theorem mat2_surjective (m : Mat2) (hu : m.isUnimodular) (q : Vec2) :
    ∃ p : Vec2, m.apply p = q :=
  ⟨m.inv.apply q, mat2_right_inv m hu q⟩
/--
info: 'ZedVerify.WavefrontSkewRing.mat2_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.mat2_surjective

/-- Theorem 5: Unimodular 2x2 skew is a bijection on `Int x Int`. -/
theorem mat2_bijection (m : Mat2) (hu : m.isUnimodular) :
    (∀ p₁ p₂ : Vec2, m.apply p₁ = m.apply p₂ → p₁ = p₂) ∧
    (∀ q : Vec2, ∃ p : Vec2, m.apply p = q) :=
  ⟨mat2_injective m hu, mat2_surjective m hu⟩
/--
info: 'ZedVerify.WavefrontSkewRing.mat2_bijection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.mat2_bijection

/-- Theorem 6: Multiplicativity of 2x2 determinant `det(M * N) = det(M) * det(N)`. -/
theorem mat2_det_mul (m n : Mat2) : (m.mul n).det = m.det * n.det := by
  simp only [Mat2.mul, Mat2.det]
  grind
/--
info: 'ZedVerify.WavefrontSkewRing.mat2_det_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.mat2_det_mul

/-- Theorem 7: `GL_2(Z)` closure — product of unimodular matrices is unimodular. -/
theorem mat2_mul_unimodular (m n : Mat2) (hm : m.isUnimodular) (hn : n.isUnimodular) :
    (m.mul n).isUnimodular := by
  rw [Mat2.isUnimodular, mat2_det_mul]
  rcases hm with h | h <;> rcases hn with h' | h' <;> rw [h, h'] <;> decide
/--
info: 'ZedVerify.WavefrontSkewRing.mat2_mul_unimodular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.mat2_mul_unimodular

/-- Theorem 8: Elementary unimodular generators from `affine_skew.zed` have `det = +-1`. -/
theorem mat2_elementary_unimodular (f : Int) :
    Mat2.id.isUnimodular ∧
    (Mat2.shearRow0 f).isUnimodular ∧
    (Mat2.shearRow1 f).isUnimodular ∧
    Mat2.swapRows.isUnimodular ∧
    Mat2.negRow0.isUnimodular := by
  refine ⟨Or.inl rfl, Or.inl ?_, Or.inl ?_, Or.inr rfl, Or.inr rfl⟩
  · simp [Mat2.shearRow0, Mat2.det]
  · simp [Mat2.shearRow1, Mat2.det]
/--
info: 'ZedVerify.WavefrontSkewRing.mat2_elementary_unimodular' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.mat2_elementary_unimodular

/-- 3D lower-unitriangular skew `U` and its exact integer inverse `U^-1`. -/
def skew3Apply (f10 f20 f21 : Int) (p : Vec3) : Vec3 :=
  (p.1, f10 * p.1 + p.2.1, f20 * p.1 + f21 * p.2.1 + p.2.2)

def skew3Inv (f10 f20 f21 : Int) (q : Vec3) : Vec3 :=
  (q.1, q.2.1 - f10 * q.1, q.2.2 - f21 * q.2.1 + (f10 * f21 - f20) * q.1)

/-- Theorem 9: 3D lower-unitriangular integer skew (`det = 1`) is a bijection on `Int^3`. -/
theorem skew3_unitriangular_bijection (f10 f20 f21 : Int) :
    (∀ p : Vec3, skew3Inv f10 f20 f21 (skew3Apply f10 f20 f21 p) = p) ∧
    (∀ q : Vec3, skew3Apply f10 f20 f21 (skew3Inv f10 f20 f21 q) = q) := by
  constructor
  · rintro ⟨x, y, z⟩
    simp only [skew3Apply, skew3Inv]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> grind
  · rintro ⟨x, y, z⟩
    simp only [skew3Apply, skew3Inv]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> grind
/--
info: 'ZedVerify.WavefrontSkewRing.skew3_unitriangular_bijection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.skew3_unitriangular_bijection

/-- Theorem 10 (Negative Control 1): Singular (`det = 0`) and `det = 2` matrices fail bijection. -/
theorem neg_non_unimodular_not_bijection :
    (let m0 : Mat2 := { a := 1, b := 1, c := 2, d := 2 }
     m0.det = 0 ∧ m0.apply (0, 0) = m0.apply (1, -1) ∧ (0, 0) ≠ ((1, -1) : Vec2)) ∧
    (let m2 : Mat2 := { a := 2, b := 0, c := 0, d := 1 }
     m2.det = 2 ∧ ∀ p : Vec2, m2.apply p ≠ (1, 0)) := by
  refine ⟨⟨rfl, rfl, by decide⟩, ⟨rfl, ?_⟩⟩
  rintro ⟨x, y⟩ h
  simp only [Mat2.apply, Prod.mk.injEq] at h
  omega
/--
info: 'ZedVerify.WavefrontSkewRing.neg_non_unimodular_not_bijection' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.neg_non_unimodular_not_bijection

/-! ## 2. Positive Hyperplane Normal (`n · d > 0`) & Intra-Wavefront Independence -/

def dot2 (n p : Vec2) : Int := n.1 * p.1 + n.2 * p.2
def sub2 (p d : Vec2) : Vec2 := (p.1 - d.1, p.2 - d.2)
def add2 (p v : Vec2) : Vec2 := (p.1 + v.1, p.2 + v.2)
def scale2 (j : Int) (v : Vec2) : Vec2 := (j * v.1, j * v.2)

def dot3 (n p : Vec3) : Int := n.1 * p.1 + n.2.1 * p.2.1 + n.2.2 * p.2.2
def sub3 (p d : Vec3) : Vec3 := (p.1 - d.1, p.2.1 - d.2.1, p.2.2 - d.2.2)
def add3 (p v : Vec3) : Vec3 := (p.1 + v.1, p.2.1 + v.2.1, p.2.2 + v.2.2)
def scale3 (j : Int) (v : Vec3) : Vec3 := (j * v.1, j * v.2.1, j * v.2.2)

def ValidNormal2 (n : Vec2) (deps : List Vec2) : Prop := ∀ d ∈ deps, dot2 n d > 0
def ValidNormal3 (n : Vec3) (deps : List Vec3) : Prop := ∀ d ∈ deps, dot3 n d > 0

/-- Theorem 11: 2D hyperplane linearity `n . (p - d) = n . p - n . d`. -/
theorem dot2_sub (n p d : Vec2) : dot2 n (sub2 p d) = dot2 n p - dot2 n d := by
  simp only [dot2, sub2, Int.mul_sub]
  omega
/--
info: 'ZedVerify.WavefrontSkewRing.dot2_sub' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.dot2_sub

/-- Theorem 12: Positive 2D normal guarantees every dependency read precedes the current wave. -/
theorem wave2_dep_strictly_earlier (n : Vec2) (deps : List Vec2)
    (hv : ValidNormal2 n deps) (p d : Vec2) (hd : d ∈ deps) :
    dot2 n (sub2 p d) < dot2 n p := by
  have hpos : dot2 n d > 0 := hv d hd
  rw [dot2_sub]
  omega
/--
info: 'ZedVerify.WavefrontSkewRing.wave2_dep_strictly_earlier' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.wave2_dep_strictly_earlier

/-- Theorem 13: Intra-wavefront 2D cells are mutually independent (parallel-safe). -/
theorem wave2_intra_independent (n : Vec2) (deps : List Vec2)
    (hv : ValidNormal2 n deps) (p q d : Vec2) (hd : d ∈ deps)
    (hsame : dot2 n p = dot2 n q) : sub2 p d ≠ q := by
  intro heq
  have hlt := wave2_dep_strictly_earlier n deps hv p d hd
  rw [heq, hsame] at hlt
  omega
/--
info: 'ZedVerify.WavefrontSkewRing.wave2_intra_independent' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.wave2_intra_independent

/-- Theorem 14: SIMD strip step `v in ker(n)` keeps every lane `p + j * v` on wave `n . p`. -/
theorem wave2_simd_strip_same_wave (n p v : Vec2) (hker : dot2 n v = 0) (j : Int) :
    dot2 n (add2 p (scale2 j v)) = dot2 n p := by
  simp only [dot2, add2, scale2] at hker ⊢
  grind
/--
info: 'ZedVerify.WavefrontSkewRing.wave2_simd_strip_same_wave' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.wave2_simd_strip_same_wave

/-- Theorem 15: All lanes of a 2D SIMD strip (`n . v = 0`) are mutually data-independent. -/
theorem wave2_simd_strip_independent (n : Vec2) (deps : List Vec2)
    (hv : ValidNormal2 n deps) (p v d : Vec2) (hker : dot2 n v = 0)
    (hd : d ∈ deps) (j₁ j₂ : Int) :
    sub2 (add2 p (scale2 j₁ v)) d ≠ add2 p (scale2 j₂ v) := by
  apply wave2_intra_independent n deps hv _ _ d hd
  rw [wave2_simd_strip_same_wave n p v hker j₁, wave2_simd_strip_same_wave n p v hker j₂]
/--
info: 'ZedVerify.WavefrontSkewRing.wave2_simd_strip_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.wave2_simd_strip_independent

/-- Theorem 16: Positive 3D normal guarantees strict read-before-write causality. -/
theorem wave3_dep_strictly_earlier (n : Vec3) (deps : List Vec3)
    (hv : ValidNormal3 n deps) (p d : Vec3) (hd : d ∈ deps) :
    dot3 n (sub3 p d) < dot3 n p := by
  have hpos : dot3 n d > 0 := hv d hd
  simp only [dot3, sub3, Int.mul_sub] at hpos ⊢
  omega
/--
info: 'ZedVerify.WavefrontSkewRing.wave3_dep_strictly_earlier' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.wave3_dep_strictly_earlier

/-- Theorem 17: Intra-wavefront 3D cells and 3D SIMD strips (`n . v = 0`) are parallel-safe. -/
theorem wave3_intra_and_simd_independent (n : Vec3) (deps : List Vec3)
    (hv : ValidNormal3 n deps) (p q v d : Vec3) (hker : dot3 n v = 0) (hd : d ∈ deps) :
    (dot3 n p = dot3 n q → sub3 p d ≠ q) ∧
    (∀ j₁ j₂ : Int, sub3 (add3 p (scale3 j₁ v)) d ≠ add3 p (scale3 j₂ v)) := by
  have hind : ∀ x y : Vec3, dot3 n x = dot3 n y → sub3 x d ≠ y := by
    intro x y hsame heq
    have hlt := wave3_dep_strictly_earlier n deps hv x d hd
    rw [heq, hsame] at hlt
    omega
  refine ⟨hind p q, fun j₁ j₂ => hind _ _ ?_⟩
  have hlane : ∀ j : Int, dot3 n (add3 p (scale3 j v)) = dot3 n p := by
    intro j
    simp only [dot3, add3, scale3] at hker ⊢
    grind
  rw [hlane j₁, hlane j₂]
/--
info: 'ZedVerify.WavefrontSkewRing.wave3_intra_and_simd_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.wave3_intra_and_simd_independent

/-- Theorem 18: Unimodular skew preserves hyperplane dot product under `n' = (U^-1)^T n`. -/
theorem wave2_skew_preserves_dot (m : Mat2) (hu : m.isUnimodular) (n d : Vec2) :
    let mInv := m.inv
    let n' : Vec2 := (mInv.a * n.1 + mInv.c * n.2, mInv.b * n.1 + mInv.d * n.2)
    dot2 n' (m.apply d) = dot2 n d := by
  rcases d with ⟨dx, dy⟩
  have hinv := mat2_left_inv m hu (dx, dy)
  simp only [Mat2.apply, Prod.mk.injEq] at hinv
  rcases hinv with ⟨hx, hy⟩
  dsimp only [dot2, Mat2.apply]
  grind
/--
info: 'ZedVerify.WavefrontSkewRing.wave2_skew_preserves_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.wave2_skew_preserves_dot

/-- Theorem 19 (Negative Control 2): Zero normal projection `n . d = 0` causes intra-wave RAW hazard. -/
theorem neg_zero_normal_dot_causes_raw_hazard :
    let n : Vec2 := (1, 0)
    let d : Vec2 := (0, 1)
    let p : Vec2 := (5, 1)
    let q : Vec2 := (5, 0)
    dot2 n d = 0 ∧ dot2 n p = dot2 n q ∧ sub2 p d = q := by
  decide
/--
info: 'ZedVerify.WavefrontSkewRing.neg_zero_normal_dot_causes_raw_hazard' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.neg_zero_normal_dot_causes_raw_hazard

/-! ## 3. Rolling-Ring Modulo Indexing (`t mod k`, `k > max_d (n · d)`) -/

def ringSlot (t wMin k : Int) : Int := (t - wMin) % k

/-- Theorem 20: Ring slot index is always within `[0, k)` for `k > 0`. -/
theorem ring_slot_in_bounds (t wMin k : Int) (hk : k > 0) :
    0 ≤ ringSlot t wMin k ∧ ringSlot t wMin k < k := by
  simp only [ringSlot]
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hk⟩
/--
info: 'ZedVerify.WavefrontSkewRing.ring_slot_in_bounds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.ring_slot_in_bounds

/-- Theorem 21: Distinct wavefronts within distance `< k` never collide modulo `k`. -/
theorem ring_distinct_within_window (t₁ t₂ wMin k : Int) (hk : k > 0)
    (hne : t₁ ≠ t₂) (hdist : t₁ - t₂ < k) (hdist2 : t₂ - t₁ < k) :
    ringSlot t₁ wMin k ≠ ringSlot t₂ wMin k := by
  intro heq
  simp only [ringSlot] at heq
  have hdvd : k ∣ (t₁ - wMin) - (t₂ - wMin) := (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq) |>
    Int.dvd_of_emod_eq_zero
  have hsub : (t₁ - wMin) - (t₂ - wMin) = t₁ - t₂ := by omega
  rw [hsub] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    intro hz; subst hz; simp at hq; omega
  have hge : q ≥ 1 ∨ q ≤ -1 := by omega
  rcases hge with hpos | hneg
  · have : k * q ≥ k * 1 := Int.mul_le_mul_of_nonneg_left hpos (by omega)
    omega
  · have : k * q ≤ k * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
    omega
/--
info: 'ZedVerify.WavefrontSkewRing.ring_distinct_within_window' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.ring_distinct_within_window

/-- Theorem 22: Writing wave `t` never collides with any live dependency wave `t - lag` when `k > maxLag`. -/
theorem ring_no_live_dep_collision (t wMin k maxLag lag : Int)
    (hk : k > maxLag) (hlag_pos : 1 ≤ lag) (hlag_le : lag ≤ maxLag) :
    ringSlot t wMin k ≠ ringSlot (t - lag) wMin k := by
  apply ring_distinct_within_window t (t - lag) wMin k (by omega) (by omega) (by omega) (by omega)
/--
info: 'ZedVerify.WavefrontSkewRing.ring_no_live_dep_collision' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.ring_no_live_dep_collision

/-- Theorem 23: No intermediate write `t_p < t_w <= t_c` overwrites producer wave `t_p` before consumption at `t_c`. -/
theorem ring_no_overwrite_during_lifetime (t_p t_w t_c wMin k maxLag : Int)
    (hk : k > maxLag) (h_after : t_p < t_w) (h_before : t_w ≤ t_c)
    (h_span : t_c - t_p ≤ maxLag) :
    ringSlot t_w wMin k ≠ ringSlot t_p wMin k := by
  apply ring_distinct_within_window t_w t_p wMin k (by omega) (by omega) (by omega) (by omega)
/--
info: 'ZedVerify.WavefrontSkewRing.ring_no_overwrite_during_lifetime' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.ring_no_overwrite_during_lifetime

/-- Theorem 24: Projected 2D ring address `(ringSlot (n . p) wMin k, p.2)` is injective on live window `[t - maxLag, t]` when `n.1 != 0`. -/
theorem ring_projected_slab_injective_2d (n p q : Vec2) (t wMin k maxLag : Int)
    (hn1 : n.1 ≠ 0) (hk : k > maxLag)
    (hp_lo : t - maxLag ≤ dot2 n p) (hp_hi : dot2 n p ≤ t)
    (hq_lo : t - maxLag ≤ dot2 n q) (hq_hi : dot2 n q ≤ t)
    (hslot : ringSlot (dot2 n p) wMin k = ringSlot (dot2 n q) wMin k)
    (hsub : p.2 = q.2) : p = q := by
  have hwave : dot2 n p = dot2 n q := by
    by_cases heq : dot2 n p = dot2 n q
    · exact heq
    · exfalso
      exact ring_distinct_within_window (dot2 n p) (dot2 n q) wMin k (by omega) heq
        (by omega) (by omega) hslot
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  simp only [dot2] at hwave hsub
  subst hsub
  have hmul : n.1 * px = n.1 * qx := by omega
  have hpx : px = qx := Int.eq_of_mul_eq_mul_left hn1 hmul
  subst hpx
  rfl
/--
info: 'ZedVerify.WavefrontSkewRing.ring_projected_slab_injective_2d' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.ring_projected_slab_injective_2d

/-- Functional rolling-ring buffer state: maps slot index to stored wave value. -/
def ringWrite (buf : Int → Int) (slot val : Int) : Int → Int :=
  fun s => if s = slot then val else buf s

def ringWriteRange (buf : Int → Int) (valFn : Int → Int) (wMin k : Int) :
    Int → Nat → Int → Int
  | _, 0 => buf
  | t0, n + 1 =>
      let prev := ringWriteRange buf valFn wMin k t0 n
      let tw := t0 + (n : Int)
      ringWrite prev (ringSlot tw wMin k) (valFn tw)

/-- Theorem 25: Writing waves `t_p + 1 .. t_p + steps` preserves `t_p`'s slot when `steps < k`. -/
theorem ring_state_preserves_live_producer (buf : Int → Int) (valFn : Int → Int)
    (t_p wMin k : Int) (steps : Nat) (hk : (steps : Int) < k) :
    ringWriteRange buf valFn wMin k (t_p + 1) steps (ringSlot t_p wMin k) =
      buf (ringSlot t_p wMin k) := by
  induction steps with
  | zero => rfl
  | succ n ih =>
      simp only [ringWriteRange, ringWrite]
      have hne : ringSlot (t_p + 1 + (n : Int)) wMin k ≠ ringSlot t_p wMin k :=
        ring_distinct_within_window (t_p + 1 + (n : Int)) t_p wMin k
          (by omega) (by omega) (by omega) (by omega)
      have hne' : ringSlot t_p wMin k ≠ ringSlot (t_p + 1 + (n : Int)) wMin k :=
        Ne.symm hne
      simp only [hne', ↓reduceIte]
      exact ih (by omega)
/--
info: 'ZedVerify.WavefrontSkewRing.ring_state_preserves_live_producer' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.ring_state_preserves_live_producer

/-- Theorem 26 (Negative Control 3): Undersized ring (`k = maxLag`) aliases live lag-`k` dependency. -/
theorem neg_undersized_ring_overwrites_live_dep (t wMin : Int) :
    ringSlot t wMin 2 = ringSlot (t - 2) wMin 2 := by
  simp only [ringSlot]
  have h : t - 2 - wMin = (t - wMin) + (-1) * 2 := by omega
  rw [h, Int.add_mul_emod_self_right]
/--
info: 'ZedVerify.WavefrontSkewRing.neg_undersized_ring_overwrites_live_dep' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.WavefrontSkewRing.neg_undersized_ring_overwrites_live_dep

end ZedVerify.WavefrontSkewRing
