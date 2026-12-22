/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
public import CslibFrontier.Computability.Pebbling.Clause
public import Mathlib.Data.Set.Card
import CslibFrontier.Computability.Circuit.Monotone.Synthesis
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.Relation.TopologicalOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Generation on a directed acyclic graph

Replace each vertex by a copy for each letter of a finite alphabet. A rule makes a copy
available from one chosen copy of each predecessor. There is an independent input bit for
each rule and one for each exit from the target. The output says whether we can exit.

This is the arbitrary-DAG construction in the author's original work on monotone formulas.
Unlike the pyramid implementation in `PebblingLifting`,
the input layout uses exactly the predecessors present, including the empty tuple at a source.
The reduction permits any gadget, with the alphabet on the row side and no constraint on the
column side. It keeps the target rule distinct from the final exit in clause search.

## Main definitions

* `GenerationInput`, `generationInputSize` and `generationInputEquiv` describe the layout.
* `GenerationReachable` and `generationFn` give derivability and the Boolean function.

## Main results

* `exists_protocol_of_eformulaDepth_generationFn_le` reduces lifted pebbling clause search
  to monotone formula depth without increasing depth.
* `exists_monotoneCircuit_generationFn` synthesizes all copy values in topological order
  using at most four monotone gates per input for indegree at most two.
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib.Communication Cslib.Pebbling Finset

variable {V : Type} (G : Digraph V) (t : V) (A : Type)

/-- A generation input bit, indexed by its rule. -/
inductive GenerationInput where
  /-- Produce copy `a` of `v` using one chosen copy of each predecessor. -/
  | rule (v : V) (p : {u // G.Adj u v} → A) (a : A)
  /-- Exit from copy `a` of the target. -/
  | exit (a : A)

/-- A copy is reachable if there is a finite derivation by enabled rules. -/
inductive GenerationReachable (w : GenerationInput G A → Bool) : V → A → Prop where
  /-- Apply the indicated rule after deriving all its antecedents. -/
  | step {v : V} {p : {u // G.Adj u v} → A} {a : A}
      (enabled : w (.rule v p a) = true)
      (parents : ∀ u, GenerationReachable w u.val (p u)) :
      GenerationReachable w v a

section Layout

variable [Fintype V] [Fintype A]

/-- One bit per local choice of copies, plus one exit bit per target copy. -/
@[expose] noncomputable def generationInputSize : ℕ :=
  (∑ v, Fintype.card A ^ {u | G.Adj u v}.ncard * Fintype.card A) + Fintype.card A

open Classical in
/-- Bijection identifying the rule and exit bits with the input wires of a circuit.
The bounds below are independent of which enumeration the finite types use. -/
noncomputable def generationInputEquiv : GenerationInput G A ≃ Fin (generationInputSize G A) :=
  let e : GenerationInput G A ≃ ((Σ v, ({u // G.Adj u v} → A) × A) ⊕ A) :=
    { toFun
        | .rule v p a => .inl ⟨v, p, a⟩
        | .exit a => .inr a
      invFun
        | .inl ⟨v, p, a⟩ => .rule v p a
        | .inr a => .exit a
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro (⟨v, p, a⟩ | _) <;> rfl }
  e.trans (Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun,
      generationInputSize, Set.ncard_ofPred, Nat.card_eq_fintype_card]))

open Classical in
/-- Generate a copy of the target with its exit enabled. -/
@[expose] noncomputable def generationFn : BooleanFunction (generationInputSize G A) :=
  fun w => decide (∃ a, GenerationReachable G A (w ∘ generationInputEquiv G A) t a ∧
    w (generationInputEquiv G A (.exit a)) = true)

variable [Nonempty A]

theorem card_le_generationInputSize : Fintype.card V ≤ generationInputSize G A := by
  have hA : 0 < Fintype.card A := Fintype.card_pos
  calc
    Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v, Fintype.card A ^ {u | G.Adj u v}.ncard * Fintype.card A :=
      sum_le_sum fun _ _ => Nat.mul_pos (Nat.pow_pos hA) hA
    _ ≤ _ := Nat.le_add_right _ _

omit [Nonempty A] in
theorem generationInputSize_le (hd : ∀ v, {u | G.Adj u v}.ncard ≤ 2) :
    generationInputSize G A ≤ Fintype.card V * Fintype.card A ^ 3 + Fintype.card A := by
  unfold generationInputSize
  refine Nat.add_le_add_right ?_ _
  calc
    _ ≤ ∑ _v : V, Fintype.card A ^ 2 * Fintype.card A :=
      sum_le_sum fun v _ => by
        by_cases h : Fintype.card A = 0
        · simp [h]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) (hd v))
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, ← pow_succ]

end Layout

/-! ## Planted positive and negative instances -/

variable {G t A} {B : Type}

open Classical in
private noncomputable def planted (x : V → A) : GenerationInput G A → Bool
  | .rule v p a => decide (p = (fun u => x u.val) ∧ a = x v)
  | .exit a => decide (a = x t)

open Classical in
private noncomputable def marked (g : A → B → Bool) (y : V → B) :
    GenerationInput G A → Bool
  | .rule v p a => decide ((∀ u, g (p u) (y u.val) = true) → g a (y v) = true)
  | .exit a => !(g a (y t))

private def clauseOf : GenerationInput G A → Option V
  | .rule v _ _ => some v
  | .exit _ => none

private theorem planted_reachable (hwf : WellFounded G.Adj) (x : V → A) (v : V) :
    GenerationReachable G A (planted (t := t) x) v (x v) := by
  induction v using hwf.induction with
  | h v ih =>
    exact .step (p := fun u => x u.val) (by simp [planted]) fun u => ih u.val u.property

private theorem marked_reachable (g : A → B → Bool) (y : V → B) {v : V} {a : A}
    (h : GenerationReachable G A (marked (t := t) g y) v a) :
    g a (y v) = true := by
  induction h with
  | step hen _ ih =>
    simp only [marked, decide_eq_true_eq] at hen
    exact hen ih

private theorem pebblingClause_of_exceedsAt (g : A → B → Bool) (x : V → A) (y : V → B)
    (i : GenerationInput G A) (ha : planted (t := t) x i = true)
    (hb : marked (t := t) g y i = false) :
    PebblingClause G t (fun v => g (x v) (y v)) (clauseOf i) := by
  cases i with
  | exit a =>
    simp only [planted, decide_eq_true_eq] at ha
    simpa [clauseOf, PebblingClause, marked, ha] using hb
  | rule v p a =>
    simp only [planted, decide_eq_true_eq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    simp only [marked, decide_eq_false_iff_not, not_imp, Bool.not_eq_true] at hb
    exact ⟨hb.2, fun u hu => hb.1 ⟨u, hu⟩⟩

variable [Fintype V] [Fintype A]

/-- The positive and negative generation instances admit a local decoding of every
monotone Karchmer–Wigderson answer into a violated pebbling clause. -/
theorem exists_generation_reduction (hwf : WellFounded G.Adj) (g : A → B → Bool) :
    ∃ (x : (V → A) → Fin (generationInputSize G A) → Bool)
      (y : (V → B) → Fin (generationInputSize G A) → Bool)
      (label : Fin (generationInputSize G A) → Option V),
      (∀ a, generationFn G t A (x a) = true) ∧ (∀ b, generationFn G t A (y b) = false) ∧
      ∀ a b i, x a i = true → y b i = false →
        PebblingClause G t (fun v => g (a v) (b v)) (label i) := by
  let e := generationInputEquiv G A
  let left (x : V → A) := planted (G := G) (t := t) x ∘ e.symm
  let right (y : V → B) := marked (G := G) (t := t) g y ∘ e.symm
  refine ⟨left, right, clauseOf ∘ e.symm, ?_, ?_,
    fun x y i => pebblingClause_of_exceedsAt g x y (e.symm i)⟩
  · intro x
    have he : left x ∘ generationInputEquiv G A = planted (t := t) x := by
      funext i
      simp [left, e]
    simp only [generationFn, decide_eq_true_eq, he]
    exact ⟨x t, planted_reachable hwf x t, by simp [left, e, planted]⟩
  · intro y
    have he : right y ∘ generationInputEquiv G A = marked (t := t) g y := by
      funext i
      simp [right, e]
    simp only [generationFn, decide_eq_false_iff_not, he]
    rintro ⟨a, ha, h⟩
    simp [right, e, marked, marked_reachable g y ha] at h

variable [Nonempty A]

/-- A depth bound on generation yields a deterministic bit protocol for pebbling clause search
lifted by an arbitrary gadget with row alphabet `A`. -/
theorem exists_protocol_of_eformulaDepth_generationFn_le
    (hwf : WellFounded G.Adj) (g : A → B → Bool) {d : ℕ}
    (hd : eformulaDepth (generationFn G t A) ≤ (d : ℕ∞)) :
    ∃ p : Protocol (V → A) (V → B) (Option V),
      (∀ x y, PebblingClause G t (fun v => g (x v) (y v)) (p.run x y)) ∧ p.depth ≤ d := by
  let : NeZero (generationInputSize G A) := ⟨by
    exact (Nat.add_pos_right _ (Fintype.card_pos (α := A))).ne'⟩
  rw [eformulaDepth_eq_ecomplexity] at hd
  obtain ⟨p, hp, hpd⟩ := Protocol.ecomplexity_le_iff.mp hd
  obtain ⟨left, right, label, hl, hr, h⟩ := exists_generation_reduction (t := t) hwf g
  refine ⟨(p.comap left right).map label, ?_, ?_⟩
  · intro x y
    have hex := hp (left x) (hl x) (right y) (hr y)
    rw [Protocol.run_map, Protocol.run_comap]
    exact h x y _ hex.1 hex.2
  · simpa only [Protocol.depth_map, Protocol.depth_comap] using hpd

/-! ## Synthesis in topological order -/

section Local

variable {n : ℕ} {s : Set (BooleanFunction n)} {ι : Type} [Fintype ι]

/-- Use the enabling bit as the seed, including for a rule with no parents. -/
private theorem synthesizeRule (f : BooleanFunction n) (hf : f ∈ s)
    (p : ι → BooleanFunction n) (hp : ∀ i, p i ∈ s) (z : BooleanFunction n)
    (hz : ∀ x, z x = true ↔ f x = true ∧ ∀ i, p i x = true) :
    Synthesis interpretation s {z} (Fintype.card ι) := by
  classical
  have aux (I : Finset ι) :
      Synthesis interpretation s
        {fun x => f x && decide (∀ i ∈ I, p i x = true)} I.card := by
    induction I using Finset.induction_on with
    | empty => simpa using Synthesis.of_mem (I := interpretation) hf
    | insert i I hi ih =>
      have he : (fun x => f x && decide (∀ j ∈ insert i I, p j x = true)) =
          (fun x => (f x && decide (∀ j ∈ I, p j x = true)) && p i x) := by
        funext x
        rw [Bool.eq_iff_iff]
        simp [and_left_comm, and_comm]
      rw [he, card_insert_of_notMem hi]
      exact ih.monotone_and (.of_mem (hp i))
  have he : z = (fun x => f x && decide (∀ i ∈ univ, p i x = true)) := by
    funext x
    rw [Bool.eq_iff_iff, hz]
    simp
  rw [he, ← card_univ]
  exact aux univ

private theorem synthesizeAlternatives [Nonempty ι] (f : ι → BooleanFunction n) {k : ℕ}
    (hf : ∀ i, Synthesis interpretation s {f i} k) (z : BooleanFunction n)
    (hz : ∀ x, z x = true ↔ ∃ i, f i x = true) :
    Synthesis interpretation s {z} (Fintype.card ι * (k + 2)) := by
  classical
  have aux (I : Finset ι) :
      Synthesis interpretation s {fun x => decide (∃ i ∈ I, f i x = true)}
        (I.card * (k + 1) + 1) := by
    induction I using Finset.induction_on with
    | empty => simpa using Synthesis.monotone_const (s := s) false
    | insert i I hi ih =>
      have he : (fun x => decide (∃ j ∈ insert i I, f j x = true)) =
          (fun x => f i x || decide (∃ j ∈ I, f j x = true)) := by
        funext x
        rw [Bool.eq_iff_iff]
        simp
      rw [he, card_insert_of_notMem hi, Nat.succ_mul]
      exact ((hf i).monotone_or ih).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  refine (aux univ).mono Set.Subset.rfl ?_ ?_
  · rw [Set.singleton_subset_iff, Set.mem_singleton_iff]
    funext x
    rw [Bool.eq_iff_iff, hz]
    simp
  · rw [card_univ, Nat.mul_succ _ (k + 1)]
    exact Nat.add_le_add_left Fintype.card_pos _

end Local

open Classical in
private noncomputable def copyValue (G : Digraph V) (A : Type) [Fintype A] (v : V) (a : A) :
    BooleanFunction (generationInputSize G A) :=
  fun w => decide (GenerationReachable G A (w ∘ generationInputEquiv G A) v a)

private theorem synthesizeCopy (v : V) (a : A) (hd : {u | G.Adj u v}.ncard ≤ 2)
    {s : Set (BooleanFunction (generationInputSize G A))}
    (hs : inputs _ ⊆ s)
    (hp : ∀ u, G.Adj u v → ∀ b, copyValue G A u b ∈ s) :
    Synthesis interpretation s {copyValue G A v a}
      (Fintype.card A ^ {u | G.Adj u v}.ncard * 4) := by
  classical
  let enabled (p : {u // G.Adj u v} → A) : BooleanFunction (generationInputSize G A) :=
    fun w => w (generationInputEquiv G A (.rule v p a))
  let term (p : {u // G.Adj u v} → A) : BooleanFunction (generationInputSize G A) :=
    fun w => enabled p w && decide (∀ u, copyValue G A u.val (p u) w = true)
  have hterm (p : {u // G.Adj u v} → A) : Synthesis interpretation s {term p} 2 := by
    have h := synthesizeRule (enabled p) (hs ⟨_, rfl⟩)
      (fun u => copyValue G A u.val (p u)) (fun u => hp u.val u.property (p u))
      (term p) (by simp [term])
    exact h.mono Set.Subset.rfl Set.Subset.rfl (by
      simpa only [Set.ncard_ofPred, Nat.card_eq_fintype_card] using hd)
  rw [Set.ncard_ofPred, Nat.card_eq_fintype_card, ← Fintype.card_fun]
  apply synthesizeAlternatives term hterm
  intro x
  simp only [term, enabled, copyValue, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hs'⟩
    exact ⟨_, h, hs'⟩
  · rintro ⟨p, h, hs'⟩
    exact .step h hs'

private theorem synthesizeExit {s : Set (BooleanFunction (generationInputSize G A))}
    (hs : inputs _ ⊆ s) (ht : ∀ b, copyValue G A t b ∈ s) :
    Synthesis interpretation s {generationFn G t A} (Fintype.card A * 3) := by
  let term (a : A) : BooleanFunction (generationInputSize G A) :=
    fun w => copyValue G A t a w && w (generationInputEquiv G A (.exit a))
  have hterm (a : A) : Synthesis interpretation s {term a} 1 :=
    (Synthesis.of_mem (ht a)).monotone_and (.of_mem (hs ⟨_, rfl⟩))
  apply synthesizeAlternatives term hterm
  intro x
  simp only [generationFn, term, copyValue, Bool.and_eq_true, decide_eq_true_eq]

/-- The wires in `s` include all inputs and all copy values outside `pending`.
Generate a minimal pending vertex and keep all its values for subsequent steps. -/
private theorem synthesizePending (hwf : WellFounded G.Adj) (hd : ∀ v, {u | G.Adj u v}.ncard ≤ 2)
    (pending : Finset V) (s : Set (BooleanFunction (generationInputSize G A)))
    (hs : inputs _ ⊆ s) (hp : ∀ v ∉ pending, ∀ a, copyValue G A v a ∈ s) :
    Synthesis interpretation s {generationFn G t A}
      ((∑ v ∈ pending, Fintype.card A ^ {u | G.Adj u v}.ncard * Fintype.card A * 4) +
        Fintype.card A * 3) := by
  classical
  induction pending using Finset.strongInductionOn generalizing s with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | hne
    · subst S
      rw [sum_empty, zero_add]
      exact synthesizeExit hs (hp t (notMem_empty _))
    obtain ⟨v, hv, hmin⟩ :=
      Cslib.ForMathlib.Relation.Acyclic.exists_minimal_mem hwf.transGen.irrefl hne
    have hprev : ∀ u, G.Adj u v → ∀ b, copyValue G A u b ∈ s :=
      fun u hu => hp u (fun h => hmin u h (.single hu))
    have hstep : Synthesis interpretation s (Set.range (copyValue G A v))
        (Fintype.card A ^ {u | G.Adj u v}.ncard * Fintype.card A * 4) := by
      have h := Synthesis.family (copyValue G A v)
        (fun _ => Fintype.card A ^ {u | G.Adj u v}.ncard * 4)
        (fun a => synthesizeCopy v a (hd v) hs hprev)
      rwa [sum_const, card_univ, smul_eq_mul, ← mul_assoc, mul_comm (Fintype.card A)] at h
    rw [← add_sum_erase S _ hv, add_assoc]
    apply hstep.trans
    refine ih (S.erase v) (erase_ssubset hv) _ (hs.trans Set.subset_union_left) ?_
    intro u hu a
    by_cases heq : u = v
    · subst u
      exact Set.mem_union_right _ ⟨a, rfl⟩
    · exact Set.mem_union_left _ (hp u (fun h => hu (mem_erase.mpr ⟨heq, h⟩)) a)

/-- A single monotone circuit generates the target using at most four gates per input bit.
Each copy value is computed once, even when many successors reference it. -/
theorem exists_monotoneCircuit_generationFn (G : Digraph V) (t : V) (A : Type)
    [Fintype A] [Nonempty A] (hwf : WellFounded G.Adj) (hd : ∀ v, {u | G.Adj u v}.ncard ≤ 2) :
    ∃ C : Circuit signature (generationInputSize G A) 1,
      C.Computes interpretation (single (generationFn G t A)) ∧
      C.size ≤ 4 * generationInputSize G A := by
  have h := synthesizePending (t := t) (A := A) hwf hd univ (inputs _) Set.Subset.rfl
    (fun v hv => (hv (mem_univ v)).elim)
  obtain ⟨C, hC, hc⟩ := h.exists_circuit
  refine ⟨C, hC, hc.trans ?_⟩
  rw [← sum_mul, generationInputSize]
  omega

end Cslib.Circuits.Monotone
