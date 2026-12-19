/-
  Zero-Trust Lean 4 (`--trust=0`) Formal Proofs:
  (1) E-Graph Congruence Closure & Sound Rewrite-Rule Unioning Soundness
  (2) Minimum-Cost Acyclic Extraction (Knuth-Dijkstra): Well-Foundedness,
      Exact Semantic Preservation, and Cost Optimality (`cost(extracted) <= cost(orig)`)
  (3) Certificate Replay Soundness & Fail-Closed Rejection of Unproved Rules,
      Mismatched Rules, Cyclic Step Witnesses, and Cyclic Term Arenas
  Mirrors `crates/zed-opt/src/egraph/` and `crates/zed-verify/src/egraph_verify/`.
-/
namespace ZedVerify.EGraphExtractSound

/-! ## 1. Terms, E-Nodes, E-Graph Semantics & Congruence Closure -/

inductive UnOp where | neg | bitNot deriving DecidableEq, Repr
inductive BinOp where | add | sub | mul deriving DecidableEq, Repr

inductive Term where
  | const (n : Int) | var (x : Nat)
  | unary (op : UnOp) (a : Term) | binary (op : BinOp) (a b : Term)
deriving DecidableEq, Repr

def evalUnOp : UnOp → Int → Int
  | .neg, v => -v | .bitNot, v => -v - 1

def evalBinOp : BinOp → Int → Int → Int
  | .add, a, b => a + b | .sub, a, b => a - b | .mul, a, b => a * b

def evalTerm (env : Nat → Int) : Term → Int
  | .const n => n | .var x => env x
  | .unary op a => evalUnOp op (evalTerm env a)
  | .binary op a b => evalBinOp op (evalTerm env a) (evalTerm env b)

inductive ENode where
  | const (n : Int) | var (x : Nat)
  | unary (op : UnOp) (a : Nat) | binary (op : BinOp) (a b : Nat)
deriving DecidableEq, Repr

def evalENode (env val : Nat → Int) : ENode → Int
  | .const n => n | .var x => env x
  | .unary op a => evalUnOp op (val a) | .binary op a b => evalBinOp op (val a) (val b)

structure EGraph where
  nodes : List (Nat × ENode)
  eqv : Nat → Nat → Prop

def ValidModel (env val : Nat → Int) (eg : EGraph) : Prop :=
  (∀ c n, (c, n) ∈ eg.nodes → evalENode env val n = val c) ∧
  (∀ c1 c2, eg.eqv c1 c2 → val c1 = val c2)

inductive Represents (eg : EGraph) : Nat → Term → Prop where
  | const {c c' : Nat} {n : Int} :
      eg.eqv c c' → (c', .const n) ∈ eg.nodes → Represents eg c (.const n)
  | var {c c' x : Nat} :
      eg.eqv c c' → (c', .var x) ∈ eg.nodes → Represents eg c (.var x)
  | unary {c c' ca : Nat} {op : UnOp} {a : Term} :
      eg.eqv c c' → (c', .unary op ca) ∈ eg.nodes →
      Represents eg ca a → Represents eg c (.unary op a)
  | binary {c c' ca cb : Nat} {op : BinOp} {a b : Term} :
      eg.eqv c c' → (c', .binary op ca cb) ∈ eg.nodes →
      Represents eg ca a → Represents eg cb b → Represents eg c (.binary op a b)

/-- Theorem 1: Any term represented in class `c` evaluates to `val c` under a valid model. -/
theorem represents_eval_eq {env val : Nat → Int} {eg : EGraph} {c : Nat} {t : Term}
    (hm : ValidModel env val eg) (hr : Represents eg c t) : evalTerm env t = val c := by
  induction hr with
  | const heq hmem =>
      have h1 := hm.1 _ _ hmem; have h2 := hm.2 _ _ heq
      simp only [evalTerm, evalENode] at h1 ⊢; omega
  | var heq hmem =>
      have h1 := hm.1 _ _ hmem; have h2 := hm.2 _ _ heq
      simp only [evalTerm, evalENode] at h1 ⊢; omega
  | unary heq hmem _ iha =>
      have h1 := hm.1 _ _ hmem; have h2 := hm.2 _ _ heq
      simp only [evalTerm, evalENode] at h1 ⊢; rw [iha, h1, ← h2]
  | binary heq hmem _ _ iha ihb =>
      have h1 := hm.1 _ _ hmem; have h2 := hm.2 _ _ heq
      simp only [evalTerm, evalENode] at h1 ⊢; rw [iha, ihb, h1, ← h2]
/-- info: 'ZedVerify.EGraphExtractSound.represents_eval_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.represents_eval_eq

/-- Theorem 2: Terms represented in equivalent e-classes have identical semantics. -/
theorem equivalent_classes_same_semantics {env val : Nat → Int} {eg : EGraph}
    {c1 c2 : Nat} {t1 t2 : Term} (hm : ValidModel env val eg)
    (h1 : Represents eg c1 t1) (h2 : Represents eg c2 t2) (heq : eg.eqv c1 c2) :
    evalTerm env t1 = evalTerm env t2 := by
  rw [represents_eval_eq hm h1, represents_eval_eq hm h2, hm.2 c1 c2 heq]
/-- info: 'ZedVerify.EGraphExtractSound.equivalent_classes_same_semantics' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.equivalent_classes_same_semantics

inductive CongClosure (nodes : List (Nat × ENode)) (base : Nat → Nat → Prop) :
    Nat → Nat → Prop where
  | of_base {a b} : base a b → CongClosure nodes base a b
  | refl (a) : CongClosure nodes base a a
  | symm {a b} : CongClosure nodes base a b → CongClosure nodes base b a
  | trans {a b c} : CongClosure nodes base a b → CongClosure nodes base b c →
      CongClosure nodes base a c
  | cong_const {c1 c2 n} :
      (c1, .const n) ∈ nodes → (c2, .const n) ∈ nodes → CongClosure nodes base c1 c2
  | cong_var {c1 c2 x} :
      (c1, .var x) ∈ nodes → (c2, .var x) ∈ nodes → CongClosure nodes base c1 c2
  | cong_unary {c1 c2 op a1 a2} :
      (c1, .unary op a1) ∈ nodes → (c2, .unary op a2) ∈ nodes →
      CongClosure nodes base a1 a2 → CongClosure nodes base c1 c2
  | cong_binary {c1 c2 op a1 b1 a2 b2} :
      (c1, .binary op a1 b1) ∈ nodes → (c2, .binary op a2 b2) ∈ nodes →
      CongClosure nodes base a1 a2 → CongClosure nodes base b1 b2 →
      CongClosure nodes base c1 c2

/-- Theorem 3: Congruence closure preserves semantic equality of all merged e-classes. -/
theorem cong_closure_sound {env val : Nat → Int} {nodes : List (Nat × ENode)}
    {base : Nat → Nat → Prop}
    (hnodes : ∀ c n, (c, n) ∈ nodes → evalENode env val n = val c)
    (hbase : ∀ a b, base a b → val a = val b)
    {c1 c2 : Nat} (hc : CongClosure nodes base c1 c2) : val c1 = val c2 := by
  induction hc with
  | of_base h => exact hbase _ _ h
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong_const h1 h2 =>
      have e1 := hnodes _ _ h1; have e2 := hnodes _ _ h2
      simp only [evalENode] at e1 e2; rw [← e1, e2]
  | cong_var h1 h2 =>
      have e1 := hnodes _ _ h1; have e2 := hnodes _ _ h2
      simp only [evalENode] at e1 e2; rw [← e1, e2]
  | cong_unary h1 h2 _ iha =>
      have e1 := hnodes _ _ h1; have e2 := hnodes _ _ h2
      simp only [evalENode] at e1 e2; rw [← e1, ← e2, iha]
  | cong_binary h1 h2 _ _ iha ihb =>
      have e1 := hnodes _ _ h1; have e2 := hnodes _ _ h2
      simp only [evalENode] at e1 e2; rw [← e1, ← e2, iha, ihb]
/-- info: 'ZedVerify.EGraphExtractSound.cong_closure_sound' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.cong_closure_sound

def SoundRule (lhs rhs : Term) : Prop := ∀ env, evalTerm env lhs = evalTerm env rhs
def unionPair (base : Nat → Nat → Prop) (u v : Nat) : Nat → Nat → Prop :=
  fun a b => base a b ∨ (a = u ∧ b = v)

/-- Theorem 4: Unioning a sound rewrite-rule pair preserves `ValidModel` across congruence closure. -/
theorem union_sound_rule_preserves_model {env val : Nat → Int}
    {nodes : List (Nat × ENode)} {base : Nat → Nat → Prop}
    {c1 c2 : Nat} {lhs rhs : Term}
    (hm : ValidModel env val ⟨nodes, CongClosure nodes base⟩)
    (hr1 : Represents ⟨nodes, CongClosure nodes base⟩ c1 lhs)
    (hr2 : Represents ⟨nodes, CongClosure nodes base⟩ c2 rhs)
    (hsound : SoundRule lhs rhs) :
    ValidModel env val ⟨nodes, CongClosure nodes (unionPair base c1 c2)⟩ := by
  refine ⟨hm.1, fun a b hc => cong_closure_sound hm.1 ?_ hc⟩
  intro x y hxy
  cases hxy with
  | inl hb => exact hm.2 x y (.of_base hb)
  | inr huv =>
      rcases huv with ⟨rfl, rfl⟩
      rw [← represents_eval_eq hm hr1, ← represents_eval_eq hm hr2, hsound env]
/-- info: 'ZedVerify.EGraphExtractSound.union_sound_rule_preserves_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.union_sound_rule_preserves_model

/-- Theorem 5: Unioning a batch of sound class pairs preserves `ValidModel` across congruence closure. -/
theorem union_sound_pairs_preserves_model {env val : Nat → Int}
    {nodes : List (Nat × ENode)} {base : Nat → Nat → Prop} (pairs : List (Nat × Nat))
    (hm : ValidModel env val ⟨nodes, CongClosure nodes base⟩)
    (hpairs : ∀ p, p ∈ pairs → ∃ lhs rhs,
      Represents ⟨nodes, CongClosure nodes base⟩ p.1 lhs ∧
      Represents ⟨nodes, CongClosure nodes base⟩ p.2 rhs ∧ SoundRule lhs rhs) :
    ValidModel env val ⟨nodes, CongClosure nodes (fun a b => base a b ∨ (a, b) ∈ pairs)⟩ := by
  refine ⟨hm.1, fun a b hc => cong_closure_sound hm.1 ?_ hc⟩
  intro x y hxy
  cases hxy with
  | inl hb => exact hm.2 x y (.of_base hb)
  | inr hp =>
      rcases hpairs (x, y) hp with ⟨lhs, rhs, h1, h2, hs⟩
      rw [← represents_eval_eq hm h1, ← represents_eval_eq hm h2, hs env]
/-- info: 'ZedVerify.EGraphExtractSound.union_sound_pairs_preserves_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.union_sound_pairs_preserves_model

/-- Theorem 6: Core algebraic rewrite rules (`x+0=x`, `x+y=y+x`, `x-x=0`, `-(-x)=x`) are sound. -/
theorem builtin_rules_sound (x y : Nat) :
    SoundRule (.binary .add (.var x) (.const 0)) (.var x) ∧
    SoundRule (.binary .add (.var x) (.var y)) (.binary .add (.var y) (.var x)) ∧
    SoundRule (.binary .sub (.var x) (.var x)) (.const 0) ∧
    SoundRule (.unary .neg (.unary .neg (.var x))) (.var x) := by
  refine ⟨fun env => ?_, fun env => ?_, fun env => ?_, fun env => ?_⟩ <;>
    simp only [evalTerm, evalBinOp, evalUnOp] <;> omega
/-- info: 'ZedVerify.EGraphExtractSound.builtin_rules_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.builtin_rules_sound

/-- Theorem 7 (Negative Control): Unioning an unsound rule `x + 1 = x` admits no valid model. -/
theorem neg_unsound_rule_no_model (env val : Nat → Int) :
    ¬ ValidModel env val
      ⟨[(0, .var 0), (1, .const 1), (2, .binary .add 0 1)], fun a b => a = 2 ∧ b = 0⟩ := by
  intro ⟨hn, heq⟩
  have h0 := hn 0 (.var 0) (by simp); have h1 := hn 1 (.const 1) (by simp)
  have h2 := hn 2 (.binary .add 0 1) (by simp); have hu := heq 2 0 ⟨rfl, rfl⟩
  simp only [evalENode, evalBinOp] at h0 h1 h2; omega
/-- info: 'ZedVerify.EGraphExtractSound.neg_unsound_rule_no_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.neg_unsound_rule_no_model

/-! ## 2. Minimum-Cost Acyclic Extraction (Knuth-Dijkstra) -/

structure CostModel where
  constCost : Nat
  varCost : Nat
  unCost : UnOp → Nat
  binCost : BinOp → Nat

def termCost (cm : CostModel) : Term → Nat
  | .const _ => cm.constCost | .var _ => cm.varCost
  | .unary op a => cm.unCost op + termCost cm a
  | .binary op a b => cm.binCost op + termCost cm a + termCost cm b

def enodeCost (cm : CostModel) (cCost : Nat → Nat) : ENode → Nat
  | .const _ => cm.constCost | .var _ => cm.varCost
  | .unary op a => cm.unCost op + cCost a
  | .binary op a b => cm.binCost op + cCost a + cCost b

def extractByFuel (choice : Nat → Option ENode) : Nat → Nat → Option Term
  | 0, _ => none
  | k + 1, c =>
      match choice c with
      | none => none | some (.const n) => some (.const n) | some (.var x) => some (.var x)
      | some (.unary op a) => (extractByFuel choice k a).map (.unary op)
      | some (.binary op a b) =>
          match extractByFuel choice k a, extractByFuel choice k b with
          | some ta, some tb => some (.binary op ta tb) | _, _ => none

structure AcyclicPlan (eg : EGraph) (cm : CostModel) where
  settled : Nat → Prop
  choice : Nat → Option ENode
  rank : Nat → Nat
  bestCost : Nat → Nat
  choice_valid : ∀ c, settled c → ∃ n, choice c = some n ∧ (c, n) ∈ eg.nodes
  acyclic_unary : ∀ c op a, settled c → choice c = some (.unary op a) →
      settled a ∧ rank a < rank c
  acyclic_binary : ∀ c op a b, settled c → choice c = some (.binary op a b) →
      settled a ∧ settled b ∧ rank a < rank c ∧ rank b < rank c
  cost_exact : ∀ c n, settled c → choice c = some n → bestCost c = enodeCost cm bestCost n
  cost_optimal : ∀ c c' n, settled c → eg.eqv c c' → (c', n) ∈ eg.nodes →
      bestCost c ≤ enodeCost cm bestCost n

/-- Theorem 8: Acyclic extraction terminates with a well-founded `Term` for every settled class. -/
theorem extract_terminates {eg : EGraph} {cm : CostModel} (p : AcyclicPlan eg cm)
    (fuel c : Nat) (hs : p.settled c) (hf : p.rank c < fuel) :
    ∃ t, extractByFuel p.choice fuel c = some t := by
  induction fuel generalizing c with
  | zero => omega
  | succ k ih =>
      rcases p.choice_valid c hs with ⟨n, hch, _⟩
      cases n with
      | const v => exact ⟨.const v, by simp [extractByFuel, hch]⟩
      | var x => exact ⟨.var x, by simp [extractByFuel, hch]⟩
      | unary op a =>
          have ⟨hsa, _⟩ := p.acyclic_unary c op a hs hch
          rcases ih a hsa (by omega) with ⟨ta, hta⟩
          exact ⟨.unary op ta, by simp [extractByFuel, hch, hta]⟩
      | binary op a b =>
          have ⟨hsa, hsb, _, _⟩ := p.acyclic_binary c op a b hs hch
          rcases ih a hsa (by omega) with ⟨ta, hta⟩
          rcases ih b hsb (by omega) with ⟨tb, htb⟩
          exact ⟨.binary op ta tb, by simp [extractByFuel, hch, hta, htb]⟩
/-- info: 'ZedVerify.EGraphExtractSound.extract_terminates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.extract_terminates

/-- Theorem 9: Extracted terms are fuel-invariant once `fuel > rank c`. -/
theorem extract_fuel_invariant {eg : EGraph} {cm : CostModel} (p : AcyclicPlan eg cm)
    (f1 f2 c : Nat) (hs : p.settled c) (h1 : p.rank c < f1) (h2 : p.rank c < f2) :
    extractByFuel p.choice f1 c = extractByFuel p.choice f2 c := by
  induction f1 generalizing f2 c with
  | zero => omega
  | succ k1 ih =>
      cases f2 with
      | zero => omega
      | succ k2 =>
          rcases p.choice_valid c hs with ⟨n, hch, _⟩
          cases n with
          | const _ => simp [extractByFuel, hch]
          | var _ => simp [extractByFuel, hch]
          | unary op a =>
              have ⟨hsa, _⟩ := p.acyclic_unary c op a hs hch
              simp only [extractByFuel, hch]; rw [ih k2 a hsa (by omega) (by omega)]
          | binary op a b =>
              have ⟨hsa, hsb, _, _⟩ := p.acyclic_binary c op a b hs hch
              simp only [extractByFuel, hch]
              rw [ih k2 a hsa (by omega) (by omega), ih k2 b hsb (by omega) (by omega)]
/-- info: 'ZedVerify.EGraphExtractSound.extract_fuel_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.extract_fuel_invariant

/-- Theorem 10: Every extracted term is represented in its e-class and has cost `bestCost c`. -/
theorem extract_represents_and_cost {eg : EGraph} {cm : CostModel} (p : AcyclicPlan eg cm)
    (hrefl : ∀ c, eg.eqv c c) (fuel c : Nat) (t : Term)
    (hs : p.settled c) (hext : extractByFuel p.choice fuel c = some t) :
    Represents eg c t ∧ termCost cm t = p.bestCost c := by
  induction fuel generalizing c t with
  | zero => simp [extractByFuel] at hext
  | succ k ih =>
      rcases p.choice_valid c hs with ⟨n, hch, hmem⟩
      cases n with
      | const v =>
          simp only [extractByFuel, hch, Option.some.injEq] at hext; subst hext
          exact ⟨.const (hrefl c) hmem, (p.cost_exact c _ hs hch).symm⟩
      | var x =>
          simp only [extractByFuel, hch, Option.some.injEq] at hext; subst hext
          exact ⟨.var (hrefl c) hmem, (p.cost_exact c _ hs hch).symm⟩
      | unary op a =>
          have ⟨hsa, _⟩ := p.acyclic_unary c op a hs hch
          simp only [extractByFuel, hch] at hext
          cases hta : extractByFuel p.choice k a with
          | none => simp [hta] at hext
          | some ta =>
              simp only [hta, Option.map_some, Option.some.injEq] at hext; subst hext
              have ⟨hra, hca⟩ := ih a ta hsa hta
              refine ⟨.unary (hrefl c) hmem hra, ?_⟩
              have hex := p.cost_exact c _ hs hch; simp only [termCost, enodeCost] at hex ⊢; omega
      | binary op a b =>
          have ⟨hsa, hsb, _, _⟩ := p.acyclic_binary c op a b hs hch
          simp only [extractByFuel, hch] at hext
          cases hta : extractByFuel p.choice k a with
          | none => simp [hta] at hext
          | some ta =>
              cases htb : extractByFuel p.choice k b with
              | none => simp [hta, htb] at hext
              | some tb =>
                  simp only [hta, htb, Option.some.injEq] at hext; subst hext
                  have ⟨hra, hca⟩ := ih a ta hsa hta; have ⟨hrb, hcb⟩ := ih b tb hsb htb
                  refine ⟨.binary (hrefl c) hmem hra hrb, ?_⟩
                  have hex := p.cost_exact c _ hs hch; simp only [termCost, enodeCost] at hex ⊢; omega
/-- info: 'ZedVerify.EGraphExtractSound.extract_represents_and_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.extract_represents_and_cost

/-- Theorem 11: Bellman optimality — `bestCost c <= termCost cm t0` for every represented term `t0`. -/
theorem best_cost_le_represented {eg : EGraph} {cm : CostModel} (p : AcyclicPlan eg cm)
    (hsettled_all : ∀ c, p.settled c) {c : Nat} {t0 : Term}
    (hr : Represents eg c t0) : p.bestCost c ≤ termCost cm t0 := by
  induction hr with
  | const heq hmem => exact p.cost_optimal _ _ _ (hsettled_all _) heq hmem
  | var heq hmem => exact p.cost_optimal _ _ _ (hsettled_all _) heq hmem
  | unary heq hmem _ iha =>
      have hopt := p.cost_optimal _ _ _ (hsettled_all _) heq hmem
      simp only [termCost, enodeCost] at hopt ⊢; omega
  | binary heq hmem _ _ iha ihb =>
      have hopt := p.cost_optimal _ _ _ (hsettled_all _) heq hmem
      simp only [termCost, enodeCost] at hopt ⊢; omega
/-- info: 'ZedVerify.EGraphExtractSound.best_cost_le_represented' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.best_cost_le_represented

/-- Theorem 12 (Main Extraction Soundness): Acyclic extraction yields a well-founded term with
    exact equal semantics and cost `<=` the original represented term `t0`. -/
theorem extract_acyclic_sound_and_optimal {env val : Nat → Int} {eg : EGraph} {cm : CostModel}
    (p : AcyclicPlan eg cm) (hm : ValidModel env val eg)
    (hrefl : ∀ c, eg.eqv c c) (hsettled_all : ∀ c, p.settled c)
    {c : Nat} {t0 : Term} (hr0 : Represents eg c t0) :
    ∃ t, extractByFuel p.choice (p.rank c + 1) c = some t ∧
      evalTerm env t = evalTerm env t0 ∧ termCost cm t ≤ termCost cm t0 := by
  rcases extract_terminates p (p.rank c + 1) c (hsettled_all c) (Nat.lt_succ_self _) with ⟨t, ht⟩
  have ⟨hrt, hct⟩ := extract_represents_and_cost p hrefl (p.rank c + 1) c t (hsettled_all c) ht
  refine ⟨t, ht, ?_, ?_⟩
  · rw [represents_eval_eq hm hrt, represents_eval_eq hm hr0]
  · rw [hct]; exact best_cost_le_represented p hsettled_all hr0
/--
info: 'ZedVerify.EGraphExtractSound.extract_acyclic_sound_and_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.extract_acyclic_sound_and_optimal

/-- Theorem 13 (Negative Control): A cyclic extraction choice admits no strict rank ordering. -/
theorem neg_cyclic_choice_no_rank :
    ¬ ∃ rank : Nat → Nat, rank 1 < rank 0 ∧ rank 0 < rank 1 := by
  intro ⟨_, h1, h2⟩; omega
/-- info: 'ZedVerify.EGraphExtractSound.neg_cyclic_choice_no_rank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.neg_cyclic_choice_no_rank

/-! ## 3. Certificate Replay Soundness & Fail-Closed Controls -/

def nodeAcyclic (idx : Nat) : ENode → Bool
  | .const _ => true | .var _ => true
  | .unary _ a => a < idx | .binary _ a b => a < idx && b < idx

def arenaAcyclicAux : Nat → List ENode → Bool
  | _, [] => true | i, n :: rest => nodeAcyclic i n && arenaAcyclicAux (i + 1) rest

def arenaAcyclic (arena : List ENode) : Bool := arenaAcyclicAux 0 arena

def evalArena (env : Nat → Int) (arena : List ENode) : Nat → Nat → Option Int
  | 0, _ => none
  | k + 1, i =>
      match arena[i]? with
      | none => none | some (.const n) => some n | some (.var x) => some (env x)
      | some (.unary op a) => (evalArena env arena k a).map (evalUnOp op)
      | some (.binary op a b) =>
          match evalArena env arena k a, evalArena env arena k b with
          | some va, some vb => some (evalBinOp op va vb) | _, _ => none

private theorem arenaAcyclicAux_get {i k : Nat} {xs : List ENode} {n : ENode}
    (ha : arenaAcyclicAux i xs = true) (hg : xs[k]? = some n) :
    nodeAcyclic (i + k) n = true := by
  induction xs generalizing i k with
  | nil => simp at hg
  | cons x rest ih =>
      simp only [arenaAcyclicAux, Bool.and_eq_true] at ha
      cases k with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hg; subst hg; simpa using ha.1
      | succ k' =>
          simp only [List.getElem?_cons_succ] at hg
          have h := ih ha.2 hg; have heq : i + 1 + k' = i + (k' + 1) := by omega
          rwa [heq] at h

/-- Theorem 14: Every node in an acyclic term arena evaluates deterministically. -/
theorem eval_arena_total (env : Nat → Int) (arena : List ENode)
    (ha : arenaAcyclic arena = true) (fuel i : Nat) (hi : i < arena.length) (hf : i < fuel) :
    ∃ v, evalArena env arena fuel i = some v := by
  induction fuel generalizing i with
  | zero => omega
  | succ k ih =>
      have hn : arena[i]? = some arena[i] := List.getElem?_eq_getElem hi
      have hna := arenaAcyclicAux_get (i := 0) ha hn; simp only [Nat.zero_add] at hna
      cases hnd : arena[i] with
      | const v => exact ⟨v, by simp [evalArena, hn, hnd]⟩
      | var x => exact ⟨env x, by simp [evalArena, hn, hnd]⟩
      | unary op a =>
          rw [hnd] at hna; simp only [nodeAcyclic, decide_eq_true_eq] at hna
          rcases ih a (by omega) (by omega) with ⟨va, hva⟩
          exact ⟨evalUnOp op va, by simp [evalArena, hn, hnd, hva]⟩
      | binary op a b =>
          rw [hnd] at hna; simp only [nodeAcyclic, Bool.and_eq_true, decide_eq_true_eq] at hna
          rcases ih a (by omega) (by omega) with ⟨va, hva⟩
          rcases ih b (by omega) (by omega) with ⟨vb, hvb⟩
          exact ⟨evalBinOp op va vb, by simp [evalArena, hn, hnd, hva, hvb]⟩
/-- info: 'ZedVerify.EGraphExtractSound.eval_arena_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.eval_arena_total

/-- Theorem 15: Acyclic arena evaluation is fuel-invariant for all `fuel > i`. -/
theorem eval_arena_fuel_inv (env : Nat → Int) (arena : List ENode)
    (ha : arenaAcyclic arena = true) (f1 f2 i : Nat)
    (hi : i < arena.length) (h1 : i < f1) (h2 : i < f2) :
    evalArena env arena f1 i = evalArena env arena f2 i := by
  induction f1 generalizing f2 i with
  | zero => omega
  | succ k1 ih =>
      cases f2 with
      | zero => omega
      | succ k2 =>
          have hn : arena[i]? = some arena[i] := List.getElem?_eq_getElem hi
          have hna := arenaAcyclicAux_get (i := 0) ha hn; simp only [Nat.zero_add] at hna
          cases hnd : arena[i] with
          | const _ => simp [evalArena, hn, hnd]
          | var _ => simp [evalArena, hn, hnd]
          | unary op a =>
              rw [hnd] at hna; simp only [nodeAcyclic, decide_eq_true_eq] at hna
              simp only [evalArena, hn, hnd]; rw [ih k2 a (by omega) (by omega) (by omega)]
          | binary op a b =>
              rw [hnd] at hna; simp only [nodeAcyclic, Bool.and_eq_true, decide_eq_true_eq] at hna
              simp only [evalArena, hn, hnd]
              rw [ih k2 a (by omega) (by omega) (by omega), ih k2 b (by omega) (by omega) (by omega)]
/-- info: 'ZedVerify.EGraphExtractSound.eval_arena_fuel_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.eval_arena_fuel_inv

def evalNodeFull (env : Nat → Int) (arena : List ENode) (i : Nat) : Option Int :=
  evalArena env arena arena.length i

inductive CertJust where
  | refl | rule (ruleId : Nat) (forward : Bool)
  | congUnary (childStep : Option Nat) | congBinary (lhsStep rhsStep : Option Nat)
  | chain (s1 s2 : Nat)
deriving DecidableEq, Repr

structure CertStep where
  lhs : Nat
  rhs : Nat
  just : CertJust
deriving DecidableEq, Repr

def matchPair (p : Nat × Nat) (a b : Nat) : Bool :=
  (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

def checkChildProof (proved : List (Nat × Nat)) (idx : Nat) (sr : Option Nat) (a b : Nat) : Bool :=
  match sr with
  | none => a == b
  | some pi =>
      if pi < idx then match proved[pi]? with | some p => matchPair p a b | none => false
      else false

def checkRuleBuiltin (arena : List ENode) (rid l r : Nat) : Bool :=
  match rid with
  | 1 => match arena[l]? with
      | some (.binary .add a z) => arena[z]? == some (.const 0) && a == r | _ => false
  | 2 => match arena[l]?, arena[r]? with
      | some (.binary .add a1 b1), some (.binary .add a2 b2) => a1 == b2 && b1 == a2 | _, _ => false
  | 3 => match arena[l]?, arena[r]? with
      | some (.binary .sub a b), some (.const 0) => a == b | _, _ => false
  | _ => false

def checkStep (arena : List ENode) (proved : List (Nat × Nat)) (idx : Nat) (s : CertStep) : Bool :=
  if s.lhs < arena.length && s.rhs < arena.length then
    match s.just with
    | .refl => s.lhs == s.rhs
    | .rule rid fwd =>
        if fwd then checkRuleBuiltin arena rid s.lhs s.rhs else checkRuleBuiltin arena rid s.rhs s.lhs
    | .congUnary cs =>
        match arena[s.lhs]?, arena[s.rhs]? with
        | some (.unary op1 a1), some (.unary op2 a2) =>
            op1 == op2 && checkChildProof proved idx cs a1 a2
        | _, _ => false
    | .congBinary ls rs =>
        match arena[s.lhs]?, arena[s.rhs]? with
        | some (.binary op1 a1 b1), some (.binary op2 a2 b2) =>
            op1 == op2 && checkChildProof proved idx ls a1 a2 && checkChildProof proved idx rs b1 b2
        | _, _ => false
    | .chain s1 s2 =>
        if s1 < idx && s2 < idx then
          match proved[s1]?, proved[s2]? with
          | some p1, some p2 =>
              (p1.1 == s.lhs && matchPair p2 p1.2 s.rhs) ||
              (p1.2 == s.lhs && matchPair p2 p1.1 s.rhs)
          | _, _ => false
        else false
  else false

def replaySteps (arena : List ENode) : List CertStep → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], proved => some proved
  | s :: rest, proved =>
      if checkStep arena proved proved.length s then
        replaySteps arena rest (proved ++ [(s.lhs, s.rhs)])
      else none

def verifyCert (arena : List ENode) (initRoot finalRoot : Nat) (steps : List CertStep) : Bool :=
  if arenaAcyclic arena && initRoot < arena.length && finalRoot < arena.length then
    match replaySteps arena steps [] with
    | none => false
    | some proved =>
        match proved.getLast? with
        | none => initRoot == finalRoot
        | some last => matchPair last initRoot finalRoot
  else false

private theorem evalNodeFull_unfold (env : Nat → Int) (arena : List ENode)
    (ha : arenaAcyclic arena = true) {i : Nat} (hi : i < arena.length) :
    evalNodeFull env arena i =
      match arena[i]? with
      | none => none | some (.const n) => some n | some (.var x) => some (env x)
      | some (.unary op a) => (evalNodeFull env arena a).map (evalUnOp op)
      | some (.binary op a b) =>
          match evalNodeFull env arena a, evalNodeFull env arena b with
          | some va, some vb => some (evalBinOp op va vb) | _, _ => none := by
  have ⟨m, hm⟩ : ∃ m, arena.length = m + 1 := ⟨arena.length - 1, by omega⟩
  have hstep : evalNodeFull env arena i = evalArena env arena (m + 1) i := by simp only [evalNodeFull, hm]
  rw [hstep]
  have hn : arena[i]? = some arena[i] := List.getElem?_eq_getElem hi
  have hna := arenaAcyclicAux_get (i := 0) ha hn; simp only [Nat.zero_add] at hna
  cases hnd : arena[i] with
  | const _ => simp [evalArena, hn, hnd]
  | var _ => simp [evalArena, hn, hnd]
  | unary op a =>
      rw [hnd] at hna; simp only [nodeAcyclic, decide_eq_true_eq] at hna
      simp only [evalArena, hn, hnd, evalNodeFull]
      rw [eval_arena_fuel_inv env arena ha m arena.length a (by omega) (by omega) (by omega)]
  | binary op a b =>
      rw [hnd] at hna; simp only [nodeAcyclic, Bool.and_eq_true, decide_eq_true_eq] at hna
      simp only [evalArena, hn, hnd, evalNodeFull]
      rw [eval_arena_fuel_inv env arena ha m arena.length a (by omega) (by omega) (by omega),
          eval_arena_fuel_inv env arena ha m arena.length b (by omega) (by omega) (by omega)]

/-- Theorem 16: Every built-in certificate rule checked by `checkRuleBuiltin` is semantically sound. -/
theorem checkRuleBuiltin_sound (env : Nat → Int) (arena : List ENode)
    (ha : arenaAcyclic arena = true) (rid l r : Nat)
    (hl : l < arena.length) (hr : r < arena.length)
    (hchk : checkRuleBuiltin arena rid l r = true) :
    evalNodeFull env arena l = evalNodeFull env arena r := by
  unfold checkRuleBuiltin at hchk
  split at hchk
  · split at hchk
    · rename_i a z hget
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨hz, rfl⟩
      have hna := arenaAcyclicAux_get (i := 0) ha hget
      simp only [Nat.zero_add, nodeAcyclic, Bool.and_eq_true, decide_eq_true_eq] at hna
      rw [evalNodeFull_unfold env arena ha hl, hget]
      dsimp only
      rw [evalNodeFull_unfold env arena ha (by omega : z < arena.length), hz]
      rcases eval_arena_total env arena ha arena.length a (by omega) (by omega) with ⟨va, hva⟩
      simp only [evalNodeFull, hva, evalBinOp, Int.add_zero]
    · cases hchk
  · split at hchk
    · rename_i a1 b1 a2 b2 hgl hgr
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨rfl, rfl⟩
      rw [evalNodeFull_unfold env arena ha hl, hgl, evalNodeFull_unfold env arena ha hr, hgr]
      dsimp only
      cases evalNodeFull env arena a1 <;> cases evalNodeFull env arena b1 <;>
        simp only [evalBinOp]
      exact congrArg some (Int.add_comm _ _)
    · cases hchk
  · split at hchk
    · rename_i a b hgl hgr
      simp only [beq_iff_eq] at hchk; subst hchk
      have hna := arenaAcyclicAux_get (i := 0) ha hgl
      simp only [Nat.zero_add, nodeAcyclic, Bool.and_eq_true, decide_eq_true_eq] at hna
      rw [evalNodeFull_unfold env arena ha hl, hgl, evalNodeFull_unfold env arena ha hr, hgr]
      rcases eval_arena_total env arena ha arena.length a (by omega) (by omega) with ⟨va, hva⟩
      simp only [evalNodeFull, hva, evalBinOp, Int.sub_self]
    · cases hchk
  · cases hchk
/-- info: 'ZedVerify.EGraphExtractSound.checkRuleBuiltin_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.checkRuleBuiltin_sound

private theorem matchPair_eval {env : Nat → Int} {arena : List ENode} {p : Nat × Nat} {a b : Nat}
    (hp : evalNodeFull env arena p.1 = evalNodeFull env arena p.2)
    (hm : matchPair p a b = true) : evalNodeFull env arena a = evalNodeFull env arena b := by
  simp only [matchPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hp
  · exact hp.symm

private theorem checkChildProof_sound {env : Nat → Int} {arena : List ENode}
    {proved : List (Nat × Nat)} {idx : Nat} {sr : Option Nat} {a b : Nat}
    (hinv : ∀ p, p ∈ proved → evalNodeFull env arena p.1 = evalNodeFull env arena p.2)
    (hchk : checkChildProof proved idx sr a b = true) :
    evalNodeFull env arena a = evalNodeFull env arena b := by
  cases sr with
  | none => simp only [checkChildProof, beq_iff_eq] at hchk; subst hchk; rfl
  | some pi =>
      simp only [checkChildProof] at hchk; split at hchk
      · cases hg : proved[pi]? with
        | none => simp [hg] at hchk
        | some p => simp only [hg] at hchk; exact matchPair_eval (hinv p (List.mem_of_getElem? hg)) hchk
      · cases hchk

/-- Theorem 17: Every accepted certificate step preserves semantic equality. -/
theorem checkStep_sound (env : Nat → Int) (arena : List ENode)
    (ha : arenaAcyclic arena = true) (proved : List (Nat × Nat))
    (hinv : ∀ p, p ∈ proved → evalNodeFull env arena p.1 = evalNodeFull env arena p.2)
    (s : CertStep) (hchk : checkStep arena proved proved.length s = true) :
    evalNodeFull env arena s.lhs = evalNodeFull env arena s.rhs := by
  unfold checkStep at hchk; split at hchk
  · rename_i hbounds
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds; rcases hbounds with ⟨hl, hr⟩
    cases hj : s.just with
    | refl => simp only [hj, beq_iff_eq] at hchk; rw [hchk]
    | rule rid fwd =>
        simp only [hj] at hchk
        cases fwd
        · exact (checkRuleBuiltin_sound env arena ha rid s.rhs s.lhs hr hl hchk).symm
        · exact checkRuleBuiltin_sound env arena ha rid s.lhs s.rhs hl hr hchk
    | congUnary cs =>
        simp only [hj] at hchk
        cases hgl : arena[s.lhs]? with
        | none => simp [hgl] at hchk
        | some nl =>
            cases hgr : arena[s.rhs]? with
            | none => simp [hgl, hgr] at hchk
            | some nr =>
                cases nl <;> cases nr <;> simp only [hgl, hgr] at hchk <;> try cases hchk
                simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨rfl, hc⟩
                have haeq := checkChildProof_sound hinv hc
                rw [evalNodeFull_unfold env arena ha hl, hgl, evalNodeFull_unfold env arena ha hr, hgr]; dsimp only; rw [haeq]
    | congBinary ls rs =>
        simp only [hj] at hchk
        cases hgl : arena[s.lhs]? with
        | none => simp [hgl] at hchk
        | some nl =>
            cases hgr : arena[s.rhs]? with
            | none => simp [hgl, hgr] at hchk
            | some nr =>
                cases nl <;> cases nr <;> simp only [hgl, hgr] at hchk <;> try cases hchk
                simp only [Bool.and_eq_true, beq_iff_eq] at hchk; rcases hchk with ⟨⟨rfl, hcl⟩, hcr⟩
                have haeq := checkChildProof_sound hinv hcl; have hbeq := checkChildProof_sound hinv hcr
                rw [evalNodeFull_unfold env arena ha hl, hgl, evalNodeFull_unfold env arena ha hr, hgr]; dsimp only; rw [haeq, hbeq]
    | chain s1 s2 =>
        simp only [hj] at hchk; split at hchk
        · cases hg1 : proved[s1]? with
          | none => simp [hg1] at hchk
          | some p1 =>
              cases hg2 : proved[s2]? with
              | none => simp [hg1, hg2] at hchk
              | some p2 =>
                  simp only [hg1, hg2, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
                  have hp1 := hinv p1 (List.mem_of_getElem? hg1)
                  have hp2 := hinv p2 (List.mem_of_getElem? hg2)
                  rcases hchk with ⟨hlhs, hm2⟩ | ⟨hlhs, hm2⟩
                  · rw [← hlhs]; exact hp1.trans (matchPair_eval hp2 hm2)
                  · rw [← hlhs]; exact hp1.symm.trans (matchPair_eval hp2 hm2)
        · cases hchk
  · cases hchk
/-- info: 'ZedVerify.EGraphExtractSound.checkStep_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.checkStep_sound

private theorem replaySteps_sound (env : Nat → Int) (arena : List ENode)
    (ha : arenaAcyclic arena = true) (steps : List CertStep) (proved out : List (Nat × Nat))
    (hinv : ∀ p, p ∈ proved → evalNodeFull env arena p.1 = evalNodeFull env arena p.2)
    (hrep : replaySteps arena steps proved = some out) :
    ∀ p, p ∈ out → evalNodeFull env arena p.1 = evalNodeFull env arena p.2 := by
  induction steps generalizing proved with
  | nil => simp only [replaySteps, Option.some.injEq] at hrep; subst hrep; exact hinv
  | cons s rest ih =>
      simp only [replaySteps] at hrep; split at hrep
      · rename_i hchk
        apply ih (proved ++ [(s.lhs, s.rhs)]) ?_ hrep
        intro p hp; simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hinv p hp
        · exact checkStep_sound env arena ha proved hinv s hchk
      · cases hrep

/-- Theorem 18 (Main Certificate Replay Soundness): Any accepted certificate proves
    exact semantic equality between `initRoot` and `finalRoot`. -/
theorem verifyCert_sound (env : Nat → Int) (arena : List ENode)
    (initRoot finalRoot : Nat) (steps : List CertStep)
    (hok : verifyCert arena initRoot finalRoot steps = true) :
    evalNodeFull env arena initRoot = evalNodeFull env arena finalRoot := by
  unfold verifyCert at hok; split at hok
  · rename_i hpre
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre; rcases hpre with ⟨⟨ha, _⟩, _⟩
    cases hr : replaySteps arena steps [] with
    | none => simp [hr] at hok
    | some proved =>
        simp only [hr] at hok
        have hall := replaySteps_sound env arena ha steps [] proved (by simp) hr
        cases hl : proved.getLast? with
        | none => simp only [hl, beq_iff_eq] at hok; rw [hok]
        | some last => simp only [hl] at hok; exact matchPair_eval (hall last (List.mem_of_getLast? hl)) hok
  · cases hok
/-- info: 'ZedVerify.EGraphExtractSound.verifyCert_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.verifyCert_sound

/-! ## 4. Positive & Fail-Closed Negative Controls for Certificate Replay -/

def sampleArena : List ENode := [.var 0, .const 0, .binary .add 0 1]

/-- Theorem 19 (Positive Control): Valid `add_zero_right` certificate is accepted. -/
theorem pos_valid_cert_accepted :
    verifyCert sampleArena 2 0 [⟨2, 0, .rule 1 true⟩] = true := by decide
/-- info: 'ZedVerify.EGraphExtractSound.pos_valid_cert_accepted' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.pos_valid_cert_accepted

/-- Theorem 20 (Negative Control): Unproved / unknown rule ID fails closed. -/
theorem neg_unproved_rule_rejected :
    verifyCert sampleArena 2 0 [⟨2, 0, .rule 99 true⟩] = false := by decide
/-- info: 'ZedVerify.EGraphExtractSound.neg_unproved_rule_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.neg_unproved_rule_rejected

/-- Theorem 21 (Negative Control): Valid rule ID with mismatched endpoints fails closed. -/
theorem neg_mismatched_rule_rejected :
    verifyCert sampleArena 2 1 [⟨2, 1, .rule 1 true⟩] = false := by decide
/-- info: 'ZedVerify.EGraphExtractSound.neg_mismatched_rule_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.neg_mismatched_rule_rejected

/-- Theorem 22 (Negative Control): Cyclic / self-referential congruence witness fails closed. -/
theorem neg_cyclic_step_witness_rejected :
    verifyCert [.var 0, .unary .neg 0, .unary .neg 1] 1 2 [⟨1, 2, .congUnary (some 0)⟩] = false := by decide
/-- info: 'ZedVerify.EGraphExtractSound.neg_cyclic_step_witness_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.neg_cyclic_step_witness_rejected

/-- Theorem 23 (Negative Control): Cyclic chain step witness fails closed. -/
theorem neg_cyclic_chain_witness_rejected :
    verifyCert sampleArena 2 0 [⟨2, 0, .chain 0 0⟩] = false := by decide
/-- info: 'ZedVerify.EGraphExtractSound.neg_cyclic_chain_witness_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.neg_cyclic_chain_witness_rejected

/-- Theorem 24 (Negative Control): Cyclic term arena fails closed. -/
theorem neg_cyclic_term_arena_rejected :
    verifyCert [.unary .neg 0] 0 0 [⟨0, 0, .refl⟩] = false := by decide
/-- info: 'ZedVerify.EGraphExtractSound.neg_cyclic_term_arena_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.neg_cyclic_term_arena_rejected

/-- Theorem 25 (Negative Control): Endpoint mismatch fails closed. -/
theorem neg_endpoint_mismatch_rejected :
    verifyCert sampleArena 2 1 [⟨2, 0, .rule 1 true⟩] = false := by decide
/-- info: 'ZedVerify.EGraphExtractSound.neg_endpoint_mismatch_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.EGraphExtractSound.neg_endpoint_mismatch_rejected

end ZedVerify.EGraphExtractSound
