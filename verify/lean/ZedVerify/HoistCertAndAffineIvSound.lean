/-!
# Wave 18B: `hoist_cert` & `iv_mod_sr::affine` Soundness

Standalone zero-trust Lean 4 formalization of Wave 2A-1 (`#182`) invariants:
- Part A: `hoist_cert` pure loop-invariant hoisting soundness, depth decrease,
  multi-step composition, and fallible zero-trip guard safety.
- Part B: `iv_mod_sr::affine` induction-variable strength reduction exactness,
  closed `i64` interval addition `[lo, hi] + [slo, shi]`, and 4-corner product
  hull `i64` overflow prevention.
- Part C: Fail-closed negative controls (`@cryptosafe`, unguarded fallible
  zero-trip hoisting, and `i64` interval addition/multiplication overflow).
-/

namespace ZedVerify.W18Hoist

/-! ## Part A: `hoist_cert` Pure Loop-Invariant Hoisting -/

inductive Purity where
  | pure
  | impure
  deriving DecidableEq, Repr

inductive HoistStepKind where
  | initOnce
  | loopInvariant (targetDepth : Nat) (lazyGuarded : Bool)
  deriving DecidableEq, Repr

structure HoistNode where
  purity : Purity
  fallible : Bool
  cryptoSafe : Bool
  deriving DecidableEq, Repr

structure HoistCert where
  node : HoistNode
  fromDepth : Nat
  toDepth : Nat
  kind : HoistStepKind
  inputsInvariant : Bool
  nonZeroTrip : Bool
  deriving DecidableEq, Repr

def HoistStepKind.isLazyGuarded : HoistStepKind -> Bool
  | .initOnce => false
  | .loopInvariant _ lg => lg

def HoistStepKind.targetDepthMatch (toDepth : Nat) : HoistStepKind -> Prop
  | .initOnce => toDepth = 0
  | .loopInvariant td _ => toDepth = td

/-- Admissibility certificate predicate mirroring `hoist_check.rs`. -/
def hoistCertValid (c : HoistCert) : Prop :=
  c.node.purity = .pure ∧
  c.node.cryptoSafe = false ∧
  c.fromDepth ≥ 1 ∧
  c.toDepth < c.fromDepth ∧
  c.inputsInvariant = true ∧
  c.kind.targetDepthMatch c.toDepth ∧
  (c.node.fallible = true ->
    c.nonZeroTrip = true ∨ c.kind.isLazyGuarded = true)

/-- Original `Theta` loop evaluating `expr inv` on every iteration. -/
def runLoopOrig {Env State Val : Type}
    (n : Nat) (st : State) (step : State -> Val -> State)
    (expr : Env -> Option Val) (inv : Env) : Option State :=
  match n with
  | 0 => some st
  | k + 1 =>
    match expr inv with
    | none => none
    | some v => runLoopOrig k (step st v) step expr inv

/-- Pure iteration kernel once `v` is hoisted out of the loop. -/
def iterState {State Val : Type}
    (n : Nat) (st : State) (step : State -> Val -> State) (v : Val) : State :=
  match n with
  | 0 => st
  | k + 1 => iterState k (step st v) step v

/-- Eagerly hoisted loop: evaluates `expr inv` once before iteration 0. -/
def runLoopHoisted {Env State Val : Type}
    (n : Nat) (st : State) (step : State -> Val -> State)
    (expr : Env -> Option Val) (inv : Env) : Option State :=
  match expr inv with
  | none => none
  | some v => some (iterState n st step v)

/-- Lazy-guarded hoisted loop (`lazy_guarded = true`): skips `expr` on 0 trips. -/
def runLoopLazyHoisted {Env State Val : Type}
    (n : Nat) (st : State) (step : State -> Val -> State)
    (expr : Env -> Option Val) (inv : Env) : Option State :=
  match n with
  | 0 => some st
  | k + 1 => runLoopHoisted (k + 1) st step expr inv

private theorem runLoopOrig_some {Env State Val : Type}
    (n : Nat) (st : State) (step : State -> Val -> State)
    (expr : Env -> Option Val) (inv : Env) (v : Val)
    (he : expr inv = some v) :
    runLoopOrig n st step expr inv = some (iterState n st step v) := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih =>
    simp only [runLoopOrig, iterState, he]
    exact ih (step st v)

/-- Theorem 1: Infallible pure invariant expression hoisting is exact for all
trip counts `n` (including `n = 0`). -/
theorem hoist_pure_infallible_equiv {Env State Val : Type}
    (n : Nat) (st : State) (step : State -> Val -> State)
    (expr : Env -> Option Val) (inv : Env) (v : Val)
    (he : expr inv = some v) :
    runLoopOrig n st step expr inv = runLoopHoisted n st step expr inv := by
  rw [runLoopOrig_some n st step expr inv v he]
  simp only [runLoopHoisted, he]

/-- info: 'ZedVerify.W18Hoist.hoist_pure_infallible_equiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms hoist_pure_infallible_equiv

/-- Theorem 2: On guaranteed non-zero-trip loops (`n ≥ 1`), eager hoisting is
exact even when `expr` is fallible (preserves traps). -/
theorem hoist_nonzero_trip_equiv {Env State Val : Type}
    (n : Nat) (hn : n ≥ 1) (st : State) (step : State -> Val -> State)
    (expr : Env -> Option Val) (inv : Env) :
    runLoopOrig n st step expr inv = runLoopHoisted n st step expr inv := by
  cases n with
  | zero => cases hn
  | succ k =>
    cases he : expr inv with
    | none =>
      simp only [runLoopOrig, runLoopHoisted, he]
    | some v =>
      exact hoist_pure_infallible_equiv (k + 1) st step expr inv v he

/-- info: 'ZedVerify.W18Hoist.hoist_nonzero_trip_equiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms hoist_nonzero_trip_equiv

/-- Theorem 3: Lazy-guarded hoisting (`lazy_guarded = true`) is exact for ALL
trip counts `n` (including `n = 0`) and ALL expressions (even fallible). -/
theorem hoist_lazy_guarded_equiv {Env State Val : Type}
    (n : Nat) (st : State) (step : State -> Val -> State)
    (expr : Env -> Option Val) (inv : Env) :
    runLoopOrig n st step expr inv = runLoopLazyHoisted n st step expr inv := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [runLoopLazyHoisted]
    exact hoist_nonzero_trip_equiv (k + 1) (Nat.succ_pos k) st step expr inv

/-- info: 'ZedVerify.W18Hoist.hoist_lazy_guarded_equiv' depends on axioms: [propext] -/
#guard_msgs in #print axioms hoist_lazy_guarded_equiv

/-- Theorem 4: Every valid `HoistCert` strictly decreases nesting depth,
guaranteeing termination of iterative hoisting. -/
theorem hoist_depth_strictly_dec (c : HoistCert) (h : hoistCertValid c) :
    c.toDepth < c.fromDepth :=
  h.2.2.2.1

/-- info: 'ZedVerify.W18Hoist.hoist_depth_strictly_dec' does not depend on any axioms -/
#guard_msgs in #print axioms hoist_depth_strictly_dec

/-- Theorem 5: Composing two valid hoist certificates across nested loops
yields a strictly decreasing depth and preserves purity and non-`@cryptosafe`. -/
theorem hoist_chain_comp_sound (c1 c2 : HoistCert)
    (h1 : hoistCertValid c1) (h2 : hoistCertValid c2)
    (hlink : c1.toDepth = c2.fromDepth) :
    c2.toDepth < c1.fromDepth ∧
    c1.node.purity = .pure ∧ c2.node.purity = .pure ∧
    c1.node.cryptoSafe = false ∧ c2.node.cryptoSafe = false := by
  refine ⟨?_, h1.1, h2.1, h1.2.1, h2.2.1⟩
  have hd1 : c1.toDepth < c1.fromDepth := h1.2.2.2.1
  have hd2 : c2.toDepth < c2.fromDepth := h2.2.2.2.1
  rw [← hlink] at hd2
  exact Nat.lt_trans hd2 hd1

/-- info: 'ZedVerify.W18Hoist.hoist_chain_comp_sound' does not depend on any axioms -/
#guard_msgs in #print axioms hoist_chain_comp_sound

/-! ## Part B: `iv_mod_sr::affine` Strength Reduction & Closed `i64` Intervals -/

def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int := 9223372036854775807

def fitsI64 (x : Int) : Prop :=
  I64_MIN ≤ x ∧ x ≤ I64_MAX

instance (x : Int) : Decidable (fitsI64 x) := by
  unfold fitsI64
  infer_instance

/-- Closed `i64` interval `[lo, hi]` with `lo ≤ hi` and both endpoints in `i64`. -/
structure I64Interval where
  lo : Int
  hi : Int
  valid : lo ≤ hi
  lo_ok : fitsI64 lo
  hi_ok : fitsI64 hi

def inInterval (x : Int) (iv : I64Interval) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

/-- Loop-carried affine strength-reduction recurrence `aff' = aff + stride`. -/
def affineStep (stride : Int) (n : Nat) (acc : Int) : Int :=
  match n with
  | 0 => acc
  | m + 1 => affineStep stride m (acc + stride)

/-- Theorem 6: Affine IV strength reduction (`aff_0 = k0 * stride + base`,
`aff' = aff + stride`) computes `(k0 + n) * stride + base` exactly at step `n`. -/
theorem affine_iv_sr_exact (k0 stride base : Int) (n : Nat) :
    affineStep stride n (k0 * stride + base) =
      (k0 + (n : Int)) * stride + base := by
  induction n generalizing k0 with
  | zero =>
    simp only [affineStep, Int.ofNat_zero, Int.add_zero]
  | succ m ih =>
    simp only [affineStep]
    have hstep : k0 * stride + base + stride = (k0 + 1) * stride + base := by
      rw [Int.add_mul, Int.one_mul]
      omega
    rw [hstep, ih (k0 + 1)]
    have hnat : (↑(m + 1) : Int) = (m : Int) + 1 := by omega
    rw [hnat]
    have hring : k0 + 1 + (m : Int) = k0 + ((m : Int) + 1) := by omega
    rw [hring]

/-- info: 'ZedVerify.W18Hoist.affine_iv_sr_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms affine_iv_sr_exact

/-- Theorem 7: Zero-start fast path (`k0 = 0`, `aff_0 = base`) computes
`n * stride + base` exactly. -/
theorem affine_zero_init_sound (stride base : Int) (n : Nat) :
    affineStep stride n base = (n : Int) * stride + base := by
  have h := affine_iv_sr_exact 0 stride base n
  simp only [Int.zero_mul, Int.zero_add] at h
  exact h

/-- info: 'ZedVerify.W18Hoist.affine_zero_init_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms affine_zero_init_sound

/-- Mirrors `affine_slot_facts` in `iv_mod_sr/affine.rs`: adds closed intervals
`[lo, hi] + [slo, shi]` and returns `some` iff both endpoints fit in `i64`. -/
def affineNextBounds (target stride : I64Interval) : Option I64Interval :=
  let nl := target.lo + stride.lo
  let nh := target.hi + stride.hi
  if h : fitsI64 nl ∧ fitsI64 nh then
    some {
      lo := nl
      hi := nh
      valid := Int.add_le_add target.valid stride.valid
      lo_ok := h.1
      hi_ok := h.2
    }
  else
    none

/-- Theorem 8: Closed interval addition preservation (`[lo, hi] + [slo, shi]`):
when `affineNextBounds` succeeds, `x + s` lies inside the returned interval. -/
theorem affine_next_interval_sound (target stride nextIv : I64Interval)
    (x s : Int)
    (hres : affineNextBounds target stride = some nextIv)
    (hx : inInterval x target) (hs : inInterval s stride) :
    inInterval (x + s) nextIv := by
  dsimp only [affineNextBounds] at hres
  split at hres
  · injection hres with heq
    rw [← heq]
    exact ⟨Int.add_le_add hx.1 hs.1, Int.add_le_add hx.2 hs.2⟩
  · cases hres

/-- info: 'ZedVerify.W18Hoist.affine_next_interval_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms affine_next_interval_sound

/-- Theorem 9: Every value inside a closed `I64Interval` (in particular
`x + s` from `affineNextBounds`) fits strictly within `[I64_MIN, I64_MAX]`. -/
theorem affine_next_i64_no_overflow (target stride nextIv : I64Interval)
    (x s : Int)
    (hres : affineNextBounds target stride = some nextIv)
    (hx : inInterval x target) (hs : inInterval s stride) :
    fitsI64 (x + s) := by
  have hin := affine_next_interval_sound target stride nextIv x s hres hx hs
  exact ⟨Int.le_trans nextIv.lo_ok.1 hin.1, Int.le_trans hin.2 nextIv.hi_ok.2⟩

/-- info: 'ZedVerify.W18Hoist.affine_next_i64_no_overflow' depends on axioms: [propext] -/
#guard_msgs in #print axioms affine_next_i64_no_overflow

def min4 (a b c d : Int) : Int := min (min a b) (min c d)
def max4 (a b c d : Int) : Int := max (max a b) (max c d)

private theorem min4_le_max4 (a b c d : Int) : min4 a b c d ≤ max4 a b c d := by
  unfold min4 max4
  omega

private theorem mul_le_of_nonpos_left {a b c : Int} (ha : a ≤ 0) (hbc : b ≤ c) :
    a * c ≤ a * b := by
  have h := Int.mul_le_mul_of_nonneg_left hbc (by omega : 0 ≤ -a)
  rw [Int.neg_mul, Int.neg_mul] at h
  omega

private theorem mul_in_corners (al ah bl bh x y : Int)
    (hx1 : al ≤ x) (hx2 : x ≤ ah) (hy1 : bl ≤ y) (hy2 : y ≤ bh) :
    min4 (al * bl) (al * bh) (ah * bl) (ah * bh) ≤ x * y ∧
    x * y ≤ max4 (al * bl) (al * bh) (ah * bl) (ah * bh) := by
  have hx_bound : al * y ≤ x * y ∧ x * y ≤ ah * y ∨
                  ah * y ≤ x * y ∧ x * y ≤ al * y := by
    rcases Int.le_total 0 y with hy | hy'
    · left
      exact ⟨Int.mul_le_mul_of_nonneg_right hx1 hy,
             Int.mul_le_mul_of_nonneg_right hx2 hy⟩
    · right
      exact ⟨Int.mul_le_mul_of_nonpos_right hx2 hy',
             Int.mul_le_mul_of_nonpos_right hx1 hy'⟩
  have hal_bound : min (al * bl) (al * bh) ≤ al * y ∧
                   al * y ≤ max (al * bl) (al * bh) := by
    rcases Int.le_total 0 al with ha | ha'
    · have p1 := Int.mul_le_mul_of_nonneg_left hy1 ha
      have p2 := Int.mul_le_mul_of_nonneg_left hy2 ha
      omega
    · have ha' : al ≤ 0 := by omega
      have p1 := mul_le_of_nonpos_left ha' hy2
      have p2 := mul_le_of_nonpos_left ha' hy1
      omega
  have hah_bound : min (ah * bl) (ah * bh) ≤ ah * y ∧
                   ah * y ≤ max (ah * bl) (ah * bh) := by
    rcases Int.le_total 0 ah with ha | ha'
    · have p1 := Int.mul_le_mul_of_nonneg_left hy1 ha
      have p2 := Int.mul_le_mul_of_nonneg_left hy2 ha
      omega
    · have ha' : ah ≤ 0 := by omega
      have p1 := mul_le_of_nonpos_left ha' hy2
      have p2 := mul_le_of_nonpos_left ha' hy1
      omega
  unfold min4 max4
  rcases hx_bound with ⟨l, r⟩ | ⟨l, r⟩ <;> omega

/-- Mirrors `emit_affine_init` 4-corner product hull checked for `i64` fit. -/
def mulHullBounds (a b : I64Interval) : Option I64Interval :=
  let c1 := a.lo * b.lo
  let c2 := a.lo * b.hi
  let c3 := a.hi * b.lo
  let c4 := a.hi * b.hi
  let lo := min4 c1 c2 c3 c4
  let hi := max4 c1 c2 c3 c4
  if h : fitsI64 lo ∧ fitsI64 hi then
    some {
      lo := lo
      hi := hi
      valid := min4_le_max4 c1 c2 c3 c4
      lo_ok := h.1
      hi_ok := h.2
    }
  else
    none

/-- Theorem 10: 4-corner product hull soundness (`emit_affine_init`): when
`mulHullBounds a b = some prodIv`, `x * y` is in `prodIv` and fits in `i64`. -/
theorem affine_mul_hull (a b prodIv : I64Interval) (x y : Int)
    (hres : mulHullBounds a b = some prodIv)
    (hx : inInterval x a) (hy : inInterval y b) :
    inInterval (x * y) prodIv ∧ fitsI64 (x * y) := by
  dsimp only [mulHullBounds] at hres
  split at hres
  · rename_i hfits
    injection hres with heq
    rw [← heq]
    have hmul := mul_in_corners a.lo a.hi b.lo b.hi x y hx.1 hx.2 hy.1 hy.2
    exact ⟨hmul, ⟨Int.le_trans hfits.1.1 hmul.1, Int.le_trans hmul.2 hfits.2.2⟩⟩
  · cases hres

/-- info: 'ZedVerify.W18Hoist.affine_mul_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms affine_mul_hull

/-! ## Part C: Fail-Closed Negative Controls -/

/-- Theorem 11 (Negative Control): A `@cryptosafe` node is unconditionally
rejected by `hoistCertValid`. -/
theorem neg_hoist_cryptosafe_rej (c : HoistCert)
    (hcs : c.node.cryptoSafe = true) :
    ¬ hoistCertValid c := by
  intro h
  have hf := h.2.1
  rw [hcs] at hf
  cases hf

/-- info: 'ZedVerify.W18Hoist.neg_hoist_cryptosafe_rej' does not depend on any axioms -/
#guard_msgs in #print axioms neg_hoist_cryptosafe_rej

/-- Theorem 12 (Negative Control): A fallible node in a potentially zero-trip
loop without `lazyGuarded = true` is rejected by `hoistCertValid`, and eager
hoisting is unsound on `n = 0`. -/
theorem neg_hoist_unguarded_fallible_rej (c : HoistCert)
    (hfall : c.node.fallible = true)
    (hzero : c.nonZeroTrip = false)
    (hnolazy : c.kind.isLazyGuarded = false) :
    ¬ hoistCertValid c ∧
    runLoopOrig 0 (0 : Nat) (fun s (v : Nat) => s + v) (fun (_ : Unit) => none) () ≠
    runLoopHoisted 0 (0 : Nat) (fun s (v : Nat) => s + v) (fun (_ : Unit) => none) () := by
  refine ⟨?_, ?_⟩
  · intro h
    have hdisj := h.2.2.2.2.2.2 hfall
    rcases hdisj with hnz | hlg
    · rw [hzero] at hnz; cases hnz
    · rw [hnolazy] at hlg; cases hlg
  · intro heq
    cases heq

/-- info: 'ZedVerify.W18Hoist.neg_hoist_unguarded_fallible_rej' does not depend on any axioms -/
#guard_msgs in #print axioms neg_hoist_unguarded_fallible_rej

/-- Theorem 13 (Negative Control): When `lo + slo` or `hi + shi` overflows
`i64`, `affineNextBounds` fails closed and returns `none`. -/
theorem neg_affine_i64_overflow_rej :
    let maxIv : I64Interval := {
      lo := 0
      hi := I64_MAX
      valid := by decide
      lo_ok := by decide
      hi_ok := by decide
    }
    let oneIv : I64Interval := {
      lo := 1
      hi := 1
      valid := by decide
      lo_ok := by decide
      hi_ok := by decide
    }
    affineNextBounds maxIv oneIv = none := by
  decide

/-- info: 'ZedVerify.W18Hoist.neg_affine_i64_overflow_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_affine_i64_overflow_rej

/-- Theorem 14 (Negative Control): When the 4-corner product hull overflows
`i64`, `mulHullBounds` fails closed and returns `none`. -/
theorem neg_affine_mul_overflow_rej :
    let bigIv : I64Interval := {
      lo := 0
      hi := I64_MAX
      valid := by decide
      lo_ok := by decide
      hi_ok := by decide
    }
    let twoIv : I64Interval := {
      lo := 0
      hi := 2
      valid := by decide
      lo_ok := by decide
      hi_ok := by decide
    }
    mulHullBounds bigIv twoIv = none := by
  decide

/-- info: 'ZedVerify.W18Hoist.neg_affine_mul_overflow_rej' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms neg_affine_mul_overflow_rej

end ZedVerify.W18Hoist
