/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.Swap
public import CslibFrontier.Probability.Uniform
import Mathlib.GroupTheory.Coset.Basic

/-!
# Uniform consistent swaps

A step toward #17396. `swapGroup G r W` is the group of consistent swaps on a set `W` of
variables. Under the expansion condition of Section 3, restriction to a subset is surjective
when `100 * #W ≤ N`, so the restriction of a uniformly random consistent swap is uniformly
random (Lemma 2 of [HeckettCostaWaldchen2026]). If in addition no small set of constraints
has a boundary of one variable, each bit of a uniformly random consistent swap is a fair coin.
The two conditions on the graph are hypotheses here. Graph existence is outside the scope
of this module.
-/

public section

namespace Cslib.GameTheory.Debate.SAT

open Finset Cslib.Probability
noncomputable section

variable {κ : Type*} {N r : ℕ} {G : κ → Fin N → Prop} [∀ c v, Decidable (G c v)]
  {W U : Finset (Fin N)}

/-- Extend a partial swap by leaving all other variables fixed. -/
@[expose] def extendBits (f : ↥W → Bool) (i : Fin N) : Bool :=
  if h : i ∈ W then f ⟨i, h⟩ else false

/-- Consistency depends only on the values on the given set. -/
theorem ConsistentSwap.congr {f g : Fin N → Bool} (hf : ConsistentSwap G r f W)
    (he : ∀ i ∈ W, f i = g i) : ConsistentSwap G r g W := by
  intro C hc hs
  exact (parityOn_congr fun i hi => (he i (hs hi)).symm).trans (hf C hc hs)

/-- The group `H(W)` of [HeckettCostaWaldchen2026, Section 4.1, p. 17] consists of the
consistent swaps on exactly the variables of `W`, under bitwise addition. -/
@[expose] def swapGroup (G : κ → Fin N → Prop) [∀ c v, Decidable (G c v)]
    (r : ℕ) (W : Finset (Fin N)) : AddSubgroup (↥W → Bool) where
  carrier := {f | ConsistentSwap G r (extendBits f) W}
  zero_mem' := by
    intro C hc hs
    rw [parityOn_eq_sum]
    exact Finset.sum_eq_zero fun i _ => by simp [extendBits]
  add_mem' := by
    intro f g hf hg C hc hs
    have he : extendBits (f + g) = extendBits f + extendBits g := by
      ext i
      simp only [extendBits, Pi.add_apply]
      split <;> rfl
    rw [he, parityOn_add, hf C hc hs, hg C hc hs]
    rfl
  neg_mem' := by
    intro f hf
    have he : -f = f := by
      funext i
      rw [Pi.neg_apply]
      cases f i <;> rfl
    rwa [he]

instance (G : κ → Fin N → Prop) [∀ c v, Decidable (G c v)] (r : ℕ) (W : Finset (Fin N)) :
    Fintype (swapGroup G r W) := Fintype.ofFinite _

/-- Forget all bits outside U. -/
@[expose] def restrictSwap (h : U ⊆ W) : swapGroup G r W →+ swapGroup G r U where
  toFun f := ⟨fun i => f.val ⟨i.val, h i.property⟩, by
    have hc : ConsistentSwap G r (extendBits f.val) U :=
      fun C hn hs => f.property C hn (hs.trans h)
    apply hc.congr
    intro i hi
    simp [extendBits, hi, h hi]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The uniform distribution over consistent swaps, without extra bits off W. -/
@[expose] def uniformSwap (G : κ → Fin N → Prop) [∀ c v, Decidable (G c v)]
    (r : ℕ) (W : Finset (Fin N)) : PMF (swapGroup G r W) :=
  PMF.uniformOfFintype (swapGroup G r W)

/-- Every consistent swap on a subset of the variables lifts. -/
theorem restrictSwap_surjective
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r →
      N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))
    (hs : 100 * #W ≤ N) (h : U ⊆ W) :
    Function.Surjective (restrictSwap (G := G) (r := r) h) := by
  intro g
  have hL (C : Finset κ) (hC : r < #C) (hc : #C ≤ 2 * r) :
      #W ≤ #(parityBoundary (fun c => {i | G c i}) C) := by
    have := h2 C hC hc
    omega
  have go (S : Finset (Fin N)) (hS : S ⊆ W) :
      ∃ f : Fin N → Bool, ConsistentSwap G r f (S ∪ U) ∧
        ∀ i : ↥U, f i = g.val i := by
    induction S using Finset.induction_on with
    | empty =>
      rw [empty_union]
      exact ⟨extendBits g.val, g.property, fun i => by simp [extendBits, i.property]⟩
    | @insert i S hi ih =>
      obtain ⟨hiW, hSW⟩ := insert_subset_iff.mp hS
      obtain ⟨f, hf, he⟩ := ih hSW
      rw [insert_union]
      by_cases hi' : i ∈ S ∪ U
      · rw [insert_eq_of_mem hi']
        exact ⟨f, hf, he⟩
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨union_subset hSW h, fun heq => hi' (heq.symm ▸ hiW)⟩)
      obtain ⟨f', hff, hf'⟩ := ConsistentSwap.exists_extend hL hf hlt i
      exact ⟨f', hf', fun j => (hff _ (mem_union_right _ j.property)).trans (he j)⟩
  obtain ⟨f, hf, he⟩ := go W (Finset.Subset.refl _)
  rw [union_eq_left.mpr h] at hf
  refine ⟨⟨fun i => f i, hf.congr ?_⟩, Subtype.ext (funext he)⟩
  intro i hi
  simp [extendBits, hi]

open Classical in
/-- Restriction has equal, positive fibre sizes (Lemma 2 of [HeckettCostaWaldchen2026]). -/
theorem restrictSwap_fibres
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r →
      N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))
    (hs : 100 * #W ≤ N) (h : U ⊆ W) :
    ∃ k : ℕ, 0 < k ∧ ∀ g : swapGroup G r U,
      Fintype.card {f : swapGroup G r W // restrictSwap h f = g} = k := by
  let F := restrictSwap (G := G) (r := r) h
  refine ⟨Fintype.card F.ker, Fintype.card_pos, fun g => ?_⟩
  exact Fintype.card_congr
    (AddMonoidHom.fiberEquivKerOfSurjective (restrictSwap_surjective h2 hs h) g)

/-- The restriction of a uniform consistent swap is uniform (Lemma 2). -/
theorem uniformSwap_restrict
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r →
      N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))
    (hs : 100 * #W ≤ N) (h : U ⊆ W) :
    (uniformSwap G r W).map (restrictSwap h) = uniformSwap G r U := by
  exact PMF.uniformOfFintype_map_addHom _ (restrictSwap_surjective h2 hs h)

/-- Each coordinate of a uniform consistent swap is a fair bit (Lemma 2).
Here `h1` allows either value on a singleton by `consistentSwap_singleton`. -/
theorem uniformSwap_bit
    (h1 : ∀ C : Finset κ, #C ≤ r → #(parityBoundary (fun c => {i | G c i}) C) ≠ 1)
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r →
      N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))
    (hs : 100 * #W ≤ N) (i : ↥W) :
    (uniformSwap G r W).map (fun f => f.val i) = PMF.uniformOfFintype Bool := by
  let E : swapGroup G r W →+ Bool := ⟨⟨fun f => f.val i, rfl⟩, fun _ _ => rfl⟩
  apply PMF.uniformOfFintype_map_addHom E
  intro b
  have h : {i.val} ⊆ W := singleton_subset_iff.mpr i.property
  let g : swapGroup G r {i.val} := ⟨fun _ => b, consistentSwap_singleton h1 _ i.val⟩
  obtain ⟨f, hf⟩ := restrictSwap_surjective h2 hs h g
  exact ⟨f, congrArg (fun u : swapGroup G r {i.val} => u.val ⟨i.val, mem_singleton_self _⟩) hf⟩

section Boundary
open Cslib.Probability
variable {n : ℕ} {U W : Finset (Fin n)}

private abbrev emptyGraph (_ : Empty) (_ : Fin n) := False

private theorem empty_card (W : Finset (Fin n)) (r : ℕ) :
    Fintype.card (swapGroup emptyGraph r W) = 2 ^ #W := by
  let e : swapGroup emptyGraph r W ≃ (↥W → Bool) := {
    toFun := Subtype.val
    invFun := fun f => ⟨f, by
      intro C _ _
      have : C = ∅ := eq_empty_of_forall_notMem fun i => i.elim
      simp [this]⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun]
  simp

-- Without constraints every assignment on the forgotten variables is possible.
open Classical in
private example (r : ℕ) (h : U ⊆ W) (g : swapGroup emptyGraph r U) :
    Fintype.card {f : swapGroup emptyGraph r W // restrictSwap h f = g} =
      2 ^ (#W - #U) := by
  let p := restrictSwap (G := emptyGraph) (r := r) h
  have surj : Function.Surjective p := by
    intro b
    refine ⟨⟨fun i => extendBits b.val i.val, ?_⟩, ?_⟩
    · intro C _ _
      have : C = ∅ := eq_empty_of_forall_notMem fun i => i.elim
      simp [this]
    · apply Subtype.ext
      funext i
      change extendBits b.val i.val = _
      simp [extendBits]
  have hf (a : swapGroup emptyGraph r U) :
      Fintype.card {f // p f = a} = Fintype.card p.ker :=
    Fintype.card_congr (AddMonoidHom.fiberEquivKerOfSurjective surj a)
  have hc : Fintype.card (swapGroup emptyGraph r W) =
      Fintype.card (swapGroup emptyGraph r U) * Fintype.card p.ker := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv p), Fintype.card_sigma]
    simp [hf]
  rw [empty_card, empty_card] at hc
  rw [hf]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ #U by positivity)
  rw [← hc, ← pow_add, Nat.add_sub_of_le (card_le_card h)]

private example (i : Fin 100) :
    (uniformSwap emptyGraph 1 {i}).map (fun f => f.val ⟨i, mem_singleton_self i⟩) =
      PMF.uniformOfFintype Bool := by
  apply uniformSwap_bit
  · intro C _
    have : C = ∅ := eq_empty_of_forall_notMem fun j => j.elim
    simp [this]
  · intro C hc
    have : C = ∅ := eq_empty_of_forall_notMem fun j => j.elim
    simp [this] at hc
  · simp

-- The two rows force opposite values on the new variable. The size bound holds at equality.
private abbrev forkRows (c : Bool) (i : Fin 300) :=
  i ∈ ({if c then 1 else 0, 2} : Finset (Fin 300))

private example :
    ConsistentSwap forkRows 1 (fun i => decide (i = 1)) {0, 1} ∧
      ¬ ∃ f : Fin 300 → Bool, f 0 = false ∧ f 1 = true ∧
        ConsistentSwap forkRows 1 f {0, 1, 2} := by
  have rows (c : Bool) :
      parityBoundary (fun c => {i | forkRows c i}) {c} =
        ({if c then 1 else 0, 2} : Finset (Fin 300)) := by
    rw [parityBoundary_singleton]
    ext i
    simp [forkRows]
  constructor
  · intro C hc hs
    rcases (card_le_one_iff_subset_singleton.mp hc) with ⟨c, h⟩
    rcases subset_singleton_iff.mp h with rfl | rfl
    · simp
    · rw [rows] at hs
      exact absurd (hs (mem_insert_of_mem (mem_singleton_self _))) (by decide)
  · rintro ⟨f, h0, h1, hf⟩
    have h (c : Bool) := hf {c} (by simp) (by rw [rows]; cases c <;> decide)
    have a := h false
    have b := h true
    rw [rows, parityOn_insert (by decide), parityOn_singleton,
      ite_eq_right (by decide), h0] at a
    rw [rows, parityOn_insert (by decide), parityOn_singleton,
      ite_eq_left rfl, h1] at b
    cases he : f 2 <;> simp [he] at a b

end Boundary

end

end Cslib.GameTheory.Debate.SAT
