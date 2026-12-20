/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Computability.Circuit.Boolean.Restriction
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Monotone.Basic
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Tactic.FinsetCard

/-!
# Subcubes, the ordering lemma and Corollary 1 of Impagliazzo, Paturi and Saks

This module collects the restriction bookkeeping and the first combinatorial step of the
superlinear wire lower bound for threshold circuits computing parity
[Impagliazzo, Paturi and Saks][ImpagliazzoPaturiSaks1997].

A function `f : BitString n → Bool` is *generalized monotone with orientation `β`* if
`fun x => f (x + β)` is monotone, where `+` is the bitwise exclusive or; these are the unate
functions (`Cslib.BitString.IsUnate`). Every real-weight threshold gate is of this form, with
`β i` true exactly for the negative weights.

The proof works with subcubes given by a set `F` of free variables and a default assignment `z`
for the others. `AgreesOff F z x` says that `x` lies in this subcube; it is
`(PartialAssignment.outside F z).Agrees x` (`agrees_outside_iff`). `ConstOn f z F` says that `f`
is constant on the subcube (`isConstAfter_outside_iff`), and `Refines z F z' F'` says that the
second subcube lies in the first.

* **Lemma 2.1 (ordering lemma).** If `f` has orientation `β` and is not constant, then for every
  ordering of the variables there is a cut `j` such that setting the variables before `j` to `β`
  makes `f` false, and setting the variables from `j - 1` on to `¬β` makes `f` true
  (`exists_cut`; the monotone case is `exists_cut_of_monotone`).
* **Corollary 1.** Fixing at most `⌈n/2⌉` variables makes such an `f` constant
  (`exists_isConstAfter`, and relative to a subcube `exists_refines_constOn`).

Relative statements reduce to the cube `BitString F.card` through `lift z F`, which fills the
coordinates outside `F` from `z`; `isUnate`-type hypotheses survive (`monotone_lift_add`).

## Main definitions

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.AgreesOff`,
  `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.ConstOn`,
  `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.Refines`: subcubes, constancy on a subcube, and
  refinement of subcubes.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.lift`: completing an assignment of the free
  variables to a full assignment.

## Main results

* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.exists_cut`: Lemma 2.1.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.exists_isConstAfter`: Corollary 1.
* `Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks.not_constOn_parity`: parity is constant on no
  subcube with a free variable.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold Circuits*,
  Section 2, Lemma 2.1 and Corollary 1][ImpagliazzoPaturiSaks1997]
-/

public section

namespace Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks

open Finset BitString

variable {n : ℕ}

/-! ### Subcubes -/

/-- `x` lies in the subcube with free variables `F` and default `z`: it agrees with `z` outside
`F`. -/
@[expose] def AgreesOff (F : Finset (Fin n)) (z x : BitString n) : Prop :=
  ∀ i, i ∉ F → x i = z i

/-- `f` is constant on the subcube with free variables `F` and default `z`. -/
@[expose] def ConstOn (f : BitString n → Bool) (z : BitString n) (F : Finset (Fin n)) : Prop :=
  ∀ x y, AgreesOff F z x → AgreesOff F z y → f x = f y

/-- The subcube `(z', F')` lies in the subcube `(z, F)`. -/
structure Refines (z : BitString n) (F : Finset (Fin n)) (z' : BitString n)
    (F' : Finset (Fin n)) : Prop where
  /-- The new free variables are free before. -/
  subset : F' ⊆ F
  /-- The new default agrees with the old one outside the old free variables. -/
  eq_of_notMem : ∀ i, i ∉ F → z' i = z i

/-- The default of a subcube lies in it. -/
theorem AgreesOff.refl (F : Finset (Fin n)) (z : BitString n) : AgreesOff F z z :=
  fun _ _ => rfl

/-- A point of a refined subcube lies in the original subcube. -/
theorem Refines.agreesOff {z z' : BitString n} {F F' : Finset (Fin n)} (h : Refines z F z' F')
    {x : BitString n} (hx : AgreesOff F' z' x) : AgreesOff F z x := fun i hi => by
  rw [hx i fun h' => hi (h.subset h'), h.eq_of_notMem i hi]

/-- Refinement is transitive. -/
theorem Refines.trans {z z' z'' : BitString n} {F F' F'' : Finset (Fin n)} (h : Refines z F z' F')
    (h' : Refines z' F' z'' F'') : Refines z F z'' F'' :=
  ⟨h'.subset.trans h.subset, fun i hi => by
    rw [h'.eq_of_notMem i fun h1 => hi (h.subset h1), h.eq_of_notMem i hi]⟩

/-- Constancy passes to refined subcubes. -/
theorem ConstOn.refines {f : BitString n → Bool} {z z' : BitString n} {F F' : Finset (Fin n)}
    (hk : ConstOn f z F) (h : Refines z F z' F') : ConstOn f z' F' :=
  fun x y hx hy => hk x y (h.agreesOff hx) (h.agreesOff hy)

/-- One direction of `constOn_congr`. -/
private theorem ConstOn.of_support {f : BitString n → Bool} {S F F' : Finset (Fin n)}
    {ρ ρ' : BitString n} (hS : ∀ α α', (∀ x ∈ S, α x = α' x) → f α = f α')
    (hF : ∀ x ∈ S, x ∈ F' → x ∈ F) (hρ : ∀ x ∈ S, x ∉ F → ρ x = ρ' x)
    (hk : ConstOn f ρ F) : ConstOn f ρ' F' := by
  have key : ∀ γ : BitString n, AgreesOff F' ρ' γ →
      f γ = f (fun x => if x ∈ S then γ x else ρ x) ∧
        AgreesOff F ρ (fun x => if x ∈ S then γ x else ρ x) := fun γ hγ =>
    ⟨hS _ _ fun x hx => by simp [hx], fun x hx => by
      dsimp only
      split_ifs with hxS
      · rw [hγ x fun h => hx (hF x hxS h), hρ x hxS hx]
      · rfl⟩
  exact fun α α' h1 h2 =>
    (key α h1).1.trans ((hk _ _ (key α h1).2 (key α' h2).2).trans (key α' h2).1.symm)

/-- Constancy of a function with support `S` depends only on the subcube's data on `S`. -/
theorem constOn_congr {f : BitString n → Bool} {S F F' : Finset (Fin n)} {ρ ρ' : BitString n}
    (hS : ∀ α α', (∀ x ∈ S, α x = α' x) → f α = f α')
    (hFS : F ∩ S = F' ∩ S) (hρ : ∀ x ∈ S, x ∉ F → ρ x = ρ' x) :
    ConstOn f ρ F ↔ ConstOn f ρ' F' := by
  have hFF : ∀ x ∈ S, (x ∈ F ↔ x ∈ F') := fun x hx => by
    simpa [mem_inter, hx] using congrArg (x ∈ ·) hFS
  exact ⟨ConstOn.of_support hS (fun x hx => (hFF x hx).2) hρ,
    ConstOn.of_support hS (fun x hx => (hFF x hx).1)
      fun x hx hxF => (hρ x hx fun h => hxF ((hFF x hx).1 h)).symm⟩

/-- The subcube `(z, F)` is the set of points agreeing with `PartialAssignment.outside F z`. -/
theorem agrees_outside_iff {F : Finset (Fin n)} {z x : BitString n} :
    (PartialAssignment.outside F z).Agrees x ↔ AgreesOff F z x := by
  simp only [PartialAssignment.Agrees, PartialAssignment.outside, AgreesOff]
  refine ⟨fun h i hi => h i (z i) (by simp [hi]), fun h i b hb => ?_⟩
  split_ifs at hb with hi
  cases hb
  exact h i hi

/-- Constancy on the subcube `(z, F)` is constant collapse under `PartialAssignment.outside F z`.
-/
theorem isConstAfter_outside_iff {f : BitString n → Bool} {z : BitString n}
    {F : Finset (Fin n)} : IsConstAfter f (PartialAssignment.outside F z) ↔ ConstOn f z F := by
  simp [isConstAfter_iff_eq_of_agrees, agrees_outside_iff, ConstOn]

/-! ### Parity on subcubes -/

/-- Parity is constant on no subcube with a free variable. -/
theorem not_constOn_parity (z : BitString n) {F : Finset (Fin n)} (hF : F.Nonempty) :
    ¬ ConstOn (parity n) z F := by
  obtain ⟨i, hi⟩ := hF
  intro hk
  have h := hk _ _ (AgreesOff.refl F z) fun k hk' =>
    Function.update_of_ne (ne_of_mem_of_not_mem hi hk').symm (!z i) z
  simp [parity_update_not] at h

/-! ### The ordering lemma (Lemma 2.1) -/

/-- **Ordering lemma, monotone form**: a monotone nonconstant `h` and positions `pos i < N` have a
cut `1 ≤ j ≤ N` such that `h` is false once the variables at positions below `j` are false, and
true once the variables at positions from `j - 1` on are true. -/
theorem exists_cut_of_monotone {h : BitString n → Bool} (hm : Monotone h)
    (hnk : ∃ x y, h x ≠ h y) (pos : Fin n → ℕ) (N : ℕ) (hN : ∀ i, pos i < N) :
    ∃ j, 1 ≤ j ∧ j ≤ N ∧
      (∀ x : BitString n, (∀ i, pos i < j → x i = false) → h x = false) ∧
      (∀ x : BitString n, (∀ i, j ≤ pos i + 1 → x i = true) → h x = true) := by
  classical
  let g : ℕ → Bool := fun j => h (fun i => decide (j ≤ pos i))
  obtain ⟨x₀, y₀, hne⟩ := hnk
  have hgN : g N = false := by
    have he : g N = h (fun _ => false) :=
      congrArg h (funext fun i => decide_eq_false (not_le.2 (hN i)))
    by_contra h0
    have h1 : ∀ z, h z = true := fun z =>
      top_le_iff.1 <| (he.symm.trans (Bool.eq_true_of_not_eq_false h0)).symm.trans_le
        (hm (fun _ => Bool.false_le _))
    exact hne ((h1 x₀).trans (h1 y₀).symm)
  have hex : ∃ j, g j = false := ⟨N, hgN⟩
  let j := Nat.find hex
  have hj : g j = false := Nat.find_spec hex
  have hj1 : 1 ≤ j := by
    refine Nat.pos_of_ne_zero fun hj0 => ?_
    have he : g 0 = h (fun _ => true) := congrArg h (funext fun _ => by simp)
    have h0 : ∀ z, h z = false := fun z =>
      le_bot_iff.1 <| (hm (fun _ => Bool.le_true _)).trans_eq (he.symm.trans (hj0 ▸ hj))
    exact hne ((h0 x₀).trans (h0 y₀).symm)
  have hjm : g (j - 1) = true :=
    Bool.eq_true_of_not_eq_false <| Nat.find_min hex (Nat.sub_lt hj1 Nat.one_pos)
  refine ⟨j, hj1, Nat.find_min' hex hgN, fun x hx => le_bot_iff.1 ?_,
    fun x hx => top_le_iff.1 ?_⟩
  · exact (hm fun i => by
      by_cases hi : pos i < j
      · simp [hx i hi]
      · simp [Nat.le_of_not_lt hi]).trans_eq hj
  · exact hjm.symm.trans_le <| hm fun i => by
      by_cases hi : j ≤ pos i + 1
      · simp [hx i hi]
      · simp [show ¬ j - 1 ≤ pos i by omega]

/-- **Lemma 2.1 (ordering lemma)** [Impagliazzo, Paturi and Saks, Lemma 2.1]
[ImpagliazzoPaturiSaks1997]: if `f` has orientation `β` (`fun x => f (x + β)` is monotone) and is
not constant, then for positions `pos i < N` there is a cut `1 ≤ j ≤ N` such that `f` is false
once the variables at positions below `j` agree with `β`, and true once the variables at
positions from `j - 1` on agree with `¬β`. -/
theorem exists_cut {f : BitString n → Bool} {β : BitString n} (hf : Monotone fun x => f (x + β))
    (hnk : ∃ x y, f x ≠ f y) (pos : Fin n → ℕ) (N : ℕ) (hN : ∀ i, pos i < N) :
    ∃ j, 1 ≤ j ∧ j ≤ N ∧
      (∀ x : BitString n, (∀ i, pos i < j → x i = β i) → f x = false) ∧
      (∀ x : BitString n, (∀ i, j ≤ pos i + 1 → x i = !β i) → f x = true) := by
  obtain ⟨x, y, hne⟩ := hnk
  obtain ⟨j, h1, h2, hA, hB⟩ := exists_cut_of_monotone hf
    ⟨x + β, y + β, by rwa [BitString.add_cancel_right, BitString.add_cancel_right]⟩ pos N hN
  refine ⟨j, h1, h2, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← BitString.add_cancel_right x β]
    exact hA _ fun i hi => by simp [hx i hi, Bool.add_eq_xor]
  · rw [← BitString.add_cancel_right x β]
    exact hB _ fun i hi => by simp [hx i hi, Bool.add_eq_xor]

/-! ### Corollary 1 -/

/-- Corollary 1 in subcube form: a function with an orientation is constant on a subcube with at
least `n / 2` free variables. -/
private theorem exists_constOn {f : BitString n → Bool} {β : BitString n}
    (hf : Monotone fun x => f (x + β)) :
    ∃ z : BitString n, ∃ F : Finset (Fin n), n / 2 ≤ F.card ∧ ConstOn f z F := by
  classical
  by_cases hk : ∃ x y, f x ≠ f y
  · obtain ⟨j, hj1, hjn, hA, hB⟩ := exists_cut hf hk (fun i => i.val) n fun i => i.isLt
    have hc : n ≤ #(univ.filter fun i : Fin n => j ≤ i.val) +
        #(univ.filter fun i : Fin n => i.val + 1 < j) + 1 := by
      have hcov : (univ : Finset (Fin n)) ⊆ (univ.filter fun i : Fin n => j ≤ i.val) ∪
          (univ.filter fun i : Fin n => i.val + 1 < j) ∪ {⟨j - 1, by omega⟩} := by
        intro i _
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
        omega
      finset_card [hcov]
    by_cases hAB : #(univ.filter fun i : Fin n => i.val + 1 < j) ≤
        #(univ.filter fun i : Fin n => j ≤ i.val)
    · refine ⟨β, univ.filter fun i : Fin n => j ≤ i.val, by omega, fun x y hx hy => ?_⟩
      have hval : ∀ z, AgreesOff (univ.filter fun i : Fin n => j ≤ i.val) β z → f z = false :=
        fun z hz => hA z fun i hi => hz i (by simpa using not_le.2 hi)
      exact (hval x hx).trans (hval y hy).symm
    · refine ⟨fun i => !β i, univ.filter fun i : Fin n => i.val + 1 < j, by omega,
        fun x y hx hy => ?_⟩
      have hval : ∀ z, AgreesOff (univ.filter fun i : Fin n => i.val + 1 < j)
          (fun i => !β i) z → f z = true :=
        fun z hz => hB z fun i hi => hz i (by simpa using not_lt.2 hi)
      exact (hval x hx).trans (hval y hy).symm
  · push Not at hk
    exact ⟨fun _ => false, univ, by simpa using Nat.div_le_self n 2, fun x y _ _ => hk x y⟩

/-- **Corollary 1** [Impagliazzo, Paturi and Saks, Corollary 1][ImpagliazzoPaturiSaks1997]: a
function with an orientation (equivalently, a unate function) becomes constant after fixing all
but at least `n / 2` of its variables. -/
theorem exists_isConstAfter {f : BitString n → Bool} {β : BitString n}
    (hf : Monotone fun x => f (x + β)) :
    ∃ ρ : PartialAssignment (Fin n), n / 2 ≤ #ρ.free ∧ IsConstAfter f ρ := by
  obtain ⟨z, F, hc, hk⟩ := exists_constOn hf
  exact ⟨PartialAssignment.outside F z, by rwa [PartialAssignment.free_outside],
    isConstAfter_outside_iff.2 hk⟩

/-! ### Relativization to a subcube -/

section Relative

variable (z : BitString n) (F : Finset (Fin n))

/-- The embedding of the enumerated free variables `Fin F.card` into `Fin n`. -/
@[expose] noncomputable def embed : Fin F.card ↪ Fin n :=
  F.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

/-- An enumerated free variable is free. -/
theorem embed_mem (j : Fin F.card) : embed F j ∈ F := (F.equivFin.symm j).property

/-- Enumerating a free variable and embedding it back gives the variable. -/
theorem embed_equivFin {i : Fin n} (hi : i ∈ F) : embed F (F.equivFin ⟨i, hi⟩) = i := by
  simp [embed]

/-- Complete an assignment of the enumerated free variables of `F` by `z` outside `F`. -/
@[expose] noncomputable def lift (γ : BitString F.card) : BitString n :=
  fun i => if hi : i ∈ F then γ (F.equivFin ⟨i, hi⟩) else z i

/-- Read off the free variables of `F` from a full assignment. -/
@[expose] noncomputable def proj (x : BitString n) : BitString F.card :=
  fun j => x (embed F j)

/-- A point of the subcube is the lift of its free part. -/
theorem lift_proj {x : BitString n} (hx : AgreesOff F z x) : lift z F (proj F x) = x :=
  funext fun i => by
    unfold lift proj
    split_ifs with hi
    · simp [embed]
    · exact (hx i hi).symm

/-- Orientations survive restriction to a subcube: if `f` has orientation `β`, then
`f ∘ lift z F` has orientation `β ∘ embed F`. -/
theorem monotone_lift_add {f : BitString n → Bool} {β : BitString n}
    (hf : Monotone fun x => f (x + β)) :
    Monotone fun γ : BitString F.card => f (lift z F (γ + fun j => β (embed F j))) := by
  have he : ∀ γ, lift z F (γ + fun j => β (embed F j)) = lift (z + β) F γ + β := fun γ =>
    funext fun i => by
      simp only [lift, Pi.add_apply]
      split_ifs with hi
      · simp [embed_equivFin F hi]
      · rw [add_assoc, BooleanRing.add_self, add_zero]
  intro γ δ hγδ
  simp only [he]
  exact hf fun i => by
    unfold lift
    split_ifs
    · exact hγδ _
    · exact le_rfl

/-- Points of the lifted subcube `(lift z F zk, Fk.map (embed F))` lie in `(z, F)`. -/
theorem agreesOff_of_lift {zk : BitString F.card} {Fk : Finset (Fin F.card)} {x : BitString n}
    (hx : AgreesOff (Fk.map (embed F)) (lift z F zk) x) : AgreesOff F z x := fun i hi => by
  rw [hx i fun hm => hi <| (mem_map.1 hm).elim fun j hj => hj.2 ▸ embed_mem F j]
  simp [lift, hi]

/-- The free part of a point of the lifted subcube lies in `(zk, Fk)`. -/
theorem agreesOff_proj {zk : BitString F.card} {Fk : Finset (Fin F.card)} {x : BitString n}
    (hx : AgreesOff (Fk.map (embed F)) (lift z F zk) x) :
    AgreesOff Fk zk (proj F x) := fun j hj => by
  rw [proj, hx _ fun hm => hj <| by simpa using hm]
  simp [lift, embed]

/-- The lifted subcube refines `(z, F)`. -/
theorem refines_lift (zk : BitString F.card) (Fk : Finset (Fin F.card)) :
    Refines z F (lift z F zk) (Fk.map (embed F)) :=
  ⟨fun _ hi => (mem_map.1 hi).elim fun j hj => hj.2 ▸ embed_mem F j,
   fun _ hi => by simp [lift, hi]⟩

/-- Constancy of `f ∘ lift z F` on `(zk, Fk)` is constancy of `f` on the lifted subcube. -/
theorem ConstOn.of_lift {f : BitString n → Bool} {zk : BitString F.card}
    {Fk : Finset (Fin F.card)} (hk : ConstOn (fun γ => f (lift z F γ)) zk Fk) :
    ConstOn f (lift z F zk) (Fk.map (embed F)) := by
  intro x y hx hy
  rw [← lift_proj z F (agreesOff_of_lift z F hx), ← lift_proj z F (agreesOff_of_lift z F hy)]
  exact hk _ _ (agreesOff_proj z F hx) (agreesOff_proj z F hy)

/-- **Corollary 1 relative to a subcube**: a function with an orientation is constant on a
refinement of `(z, F)` keeping at least `|F| / 2` free variables. -/
theorem exists_refines_constOn {f : BitString n → Bool} {β : BitString n}
    (hf : Monotone fun x => f (x + β)) :
    ∃ z' F', Refines z F z' F' ∧ F.card / 2 ≤ F'.card ∧ ConstOn f z' F' := by
  obtain ⟨zk, Fk, hc, hk⟩ := exists_constOn (f := fun γ => f (lift z F γ))
    (β := fun j => β (embed F j)) (monotone_lift_add z F hf)
  exact ⟨_, _, refines_lift z F zk Fk, by rwa [card_map], ConstOn.of_lift z F hk⟩

end Relative

end Cslib.Circuits.Boolean.ImpagliazzoPaturiSaks
