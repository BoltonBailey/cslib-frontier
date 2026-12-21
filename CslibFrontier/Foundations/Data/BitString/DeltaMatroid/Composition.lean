/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.DeltaMatroid.Operations

/-!
# Composition of Boolean delta-matroids

Composition identifies shared coordinates and existentially removes them. This formalizes
Proposition 6 and its evenness corollary of [KazdaKolmogorovRolinek2018], arXiv v6,
printed pp. 4–5. In addition to the source's exchange hypotheses we require a nonempty output:
nonempty inputs alone need not have compatible shared coordinates. Empty external coordinate
types are allowed. The proof uses one-sided exchange twice to eliminate one equal pair,
then eliminates finitely many pairs; it assumes no simultaneous exchange principle.

## Main definitions

* `comp`: relational composition along finitely many shared Boolean coordinates.
* `tracePair`, `trace`: eliminate one equal pair, or a finite family of equal pairs.
* `oneHotRelation`: exactly-one on an arbitrary coordinate type.
* `star`, `starAt`: the all-zero or single-internal/connector-pair gadget and its twists.

## Main results

* `IsDeltaMatroid.comp`, `IsEvenDeltaMatroid.comp`: closure with compatible output.
* `isEvenDeltaMatroid_oneHotRelation`: exactly-one has odd common parity.
* `isEvenDeltaMatroid_starAt`: the reference-based contraction gadget is even.
-/

public section

namespace Cslib.BitString

open Finset

universe u

variable {ι κ τ : Type u} [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

attribute [local grind =] flipOn_apply Sum.elim_inl Sum.elim_inr

/-- The direct product of Boolean relations on disjoint coordinate types. -/
@[expose] def sumProd (R : Set (ι → Bool)) (S : Set (κ → Bool)) : Set ((ι ⊕ κ) → Bool) :=
  {x | (fun i => x (.inl i)) ∈ R ∧ (fun k => x (.inr k)) ∈ S}

/-- Direct products preserve one-sided exchange. -/
theorem IsDeltaMatroid.sumProd {R : Set (ι → Bool)} {S : Set (κ → Bool)}
    (hR : IsDeltaMatroid R) (hS : IsDeltaMatroid S) : IsDeltaMatroid (sumProd R S) :=
  ⟨hR.nonempty.elim fun x hx => hS.nonempty.elim fun y hy => ⟨Sum.elim x y, hx, hy⟩,
    fun x y ⟨hxR, hxS⟩ ⟨hyR, hyS⟩ => by
      rintro (i | k) hi
      · obtain ⟨j, hj, hf⟩ := hR.exchange hxR hyR hi
        exact ⟨.inl j, hj, (congrArg (· ∈ R) <| funext fun _ => by simp [flipOn]).mpr hf,
          by simpa [flipOn] using hxS⟩
      · obtain ⟨j, hj, hf⟩ := hS.exchange hxS hyS hi
        exact ⟨.inr j, hj, by simpa [flipOn] using hxR,
          (congrArg (· ∈ S) <| funext fun _ => by simp [flipOn]).mpr hf⟩⟩

/-- Parity splits over disjoint coordinate types. -/
theorem parityOn_univ_sum {α β : Type*} [Fintype α] [Fintype β] (x : (α ⊕ β) → Bool) :
    parityOn univ x = (parityOn univ (fun i => x (.inl i)) ^^
      parityOn univ (fun k => x (.inr k))) := by
  simp only [parityOn_eq_sum, Fintype.sum_sum_type, Bool.add_eq_xor]

/-- Direct products preserve common parity, including odd parity inputs. -/
theorem IsEvenDeltaMatroid.sumProd [Fintype ι] [Fintype κ]
    {R : Set (ι → Bool)} {S : Set (κ → Bool)}
    (hR : IsEvenDeltaMatroid R) (hS : IsEvenDeltaMatroid S) :
    IsEvenDeltaMatroid (sumProd R S) :=
  ⟨hR.isDeltaMatroid.sumProd hS.isDeltaMatroid, fun _ _ ⟨hxR, hxS⟩ ⟨hyR, hyS⟩ => by
    simp only [parityOn_univ_sum, hR.parity_eq hxR hyR, hS.parity_eq hxS hyS]⟩

/-- Identify two coordinates, indexed by `Bool`, and remove both. -/
@[expose] def tracePair (R : Set ((ι ⊕ Bool) → Bool)) : Set (ι → Bool) :=
  {x | ∃ b : Bool, Sum.elim x (fun _ => b) ∈ R}

/-- Eliminating one equal pair preserves exchange, provided the result is nonempty.
When exchange enters the hidden pair, a second exchange exits it. Both steps move toward
the same feasible target, so the second cannot undo the first external coordinate. -/
theorem IsDeltaMatroid.tracePair {R : Set ((ι ⊕ Bool) → Bool)}
    (hR : IsDeltaMatroid R) (hne : (tracePair R).Nonempty) :
    IsDeltaMatroid (tracePair R) :=
  ⟨hne, fun x y ⟨b, hx⟩ ⟨c, hy⟩ i hi => by
    obtain ⟨j | a, hj, hf⟩ := hR.exchange hx hy (i := .inl i) hi
    · exact ⟨j, hj, b, (congrArg (· ∈ R) <| funext fun t => by cases t <;> grind).mpr hf⟩
    · obtain ⟨k | d, hk, hff⟩ := hR.exchange hf hy (i := .inr (!a)) (by grind)
      · have : k ≠ i := by cases hxi : x i <;> cases hyi : y i <;> grind
        exact ⟨k, by grind, c,
          (congrArg (· ∈ R) <| funext fun t => by cases t <;> grind [cases Bool]).mpr hff⟩
      · have : d ≠ a := by grind [cases Bool]
        exact ⟨i, hi, c,
          (congrArg (· ∈ R) <| funext fun t => by cases t <;> grind [cases Bool]).mpr hff⟩⟩

/-- An eliminated equal pair contributes zero parity. -/
theorem IsEvenDeltaMatroid.tracePair [Fintype ι] {R : Set ((ι ⊕ Bool) → Bool)}
    (hR : IsEvenDeltaMatroid R) (hne : (tracePair R).Nonempty) :
    IsEvenDeltaMatroid (tracePair R) :=
  ⟨hR.isDeltaMatroid.tracePair hne, fun _ _ ⟨_, hx⟩ ⟨_, hy⟩ => by
    simpa [parityOn_univ_sum, parityOn_eq_sum, two_mul, Bool.add_eq_xor] using hR.parity_eq hx hy⟩

/-- Identify and eliminate a finite family of disjoint equal pairs. -/
@[expose] def trace (R : Set ((ι ⊕ (κ × Bool)) → Bool)) : Set (ι → Bool) :=
  {x | ∃ z : κ → Bool, Sum.elim x (fun p => z p.1) ∈ R}

private def optionPairEquiv : (ι ⊕ (Option κ × Bool)) ≃ ((ι ⊕ (κ × Bool)) ⊕ Bool) where
  toFun
    | .inl i => .inl (.inl i)
    | .inr (none, b) => .inr b
    | .inr (some k, b) => .inl (.inr (k, b))
  invFun
    | .inl (.inl i) => .inl i
    | .inl (.inr (k, b)) => .inr (some k, b)
    | .inr b => .inr (none, b)
  left_inv := by rintro (i | ⟨_ | k, b⟩) <;> rfl
  right_inv := by rintro ((i | ⟨k, b⟩) | b) <;> rfl

/-- Finite equal-pair elimination preserves exchange. The output must have a witness. -/
theorem IsDeltaMatroid.trace [Finite κ] {R : Set ((ι ⊕ (κ × Bool)) → Bool)}
    (hR : IsDeltaMatroid R) (hne : (trace R).Nonempty) : IsDeltaMatroid (trace R) := by
  classical
  have := Fintype.ofFinite κ
  induction hn : Fintype.card κ generalizing κ with
  | zero =>
    have hκ : IsEmpty κ := Fintype.card_eq_zero_iff.1 hn
    exact (Set.ext fun _ => Unique.exists_iff.trans <| iff_of_eq <| congrArg (· ∈ R) <|
      funext fun | .inl _ => rfl | .inr ⟨a, _⟩ => hκ.elim a :
      BitString.trace R = {x | (fun i => x (Equiv.sumEmpty ι (κ × Bool) i)) ∈ R}) ▸ hR.reindex _
  | succ n ih =>
    obtain ⟨k₀⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card κ)
    let e := Equiv.optionSubtypeNe k₀
    let E := (Equiv.sumCongr (.refl ι) (e.symm.prodCongr (.refl Bool))).trans optionPairEquiv
    have he : BitString.trace (BitString.tracePair {x | (fun i => x (E i)) ∈ R}) =
        BitString.trace R := Set.ext fun _ => by
      simp only [BitString.trace, BitString.tracePair, Set.mem_ofPred_eq]
      rw [exists_comm, ← Prod.exists']
      exact ((Equiv.piOptionEquivProd (β := fun _ => Bool)).symm.trans
        (e.arrowCongr (.refl Bool))).exists_congr fun _ => iff_of_eq <| congrArg (· ∈ R) <|
        funext fun
          | .inl _ => rfl
          | .inr ⟨k, _⟩ => by cases h : e.symm k <;> simp [E, optionPairEquiv, h]
    obtain ⟨_, _, hz⟩ := he.symm ▸ hne
    exact he ▸ ih ((hR.reindex E).tracePair ⟨_, hz⟩) (he.symm ▸ hne) inferInstance
      (by grind [Fintype.card_congr e, Fintype.card_option])

/-- Eliminating equal pairs preserves common parity. -/
theorem IsEvenDeltaMatroid.trace [Fintype ι] [Fintype κ]
    {R : Set ((ι ⊕ (κ × Bool)) → Bool)} (hR : IsEvenDeltaMatroid R)
    (hne : (trace R).Nonempty) : IsEvenDeltaMatroid (trace R) :=
  ⟨hR.isDeltaMatroid.trace hne, fun _ _ ⟨_, hx⟩ ⟨_, hy⟩ => by
    simpa [parityOn_univ_sum, parityOn_eq_sum, Fintype.sum_prod_type, two_mul, Bool.add_eq_xor]
      using hR.parity_eq hx hy⟩

/-- Composition by existential equality of the shared coordinates `κ`.
The external coordinates retain the `ι`, then `τ`, order. -/
@[expose] def comp (R : Set ((ι ⊕ κ) → Bool)) (S : Set ((κ ⊕ τ) → Bool)) :
    Set ((ι ⊕ τ) → Bool) :=
  {x | ∃ z : κ → Bool, Sum.elim (fun i => x (.inl i)) z ∈ R ∧
    Sum.elim z (fun k => x (.inr k)) ∈ S}

private def compEquiv : ((ι ⊕ κ) ⊕ (κ ⊕ τ)) ≃ ((ι ⊕ τ) ⊕ (κ × Bool)) where
  toFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr k) => .inr (k, false)
    | .inr (.inl k) => .inr (k, true)
    | .inr (.inr l) => .inl (.inr l)
  invFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr l) => .inr (.inr l)
    | .inr (k, false) => .inl (.inr k)
    | .inr (k, true) => .inr (.inl k)
  left_inv := by rintro ((i | k) | (k | l)) <;> rfl
  right_inv := by rintro ((i | l) | ⟨k, _ | _⟩) <;> rfl

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] in
private theorem comp_eq_trace (R : Set ((ι ⊕ κ) → Bool)) (S : Set ((κ ⊕ τ) → Bool)) :
    comp R S = trace {x | (fun i => x (compEquiv i)) ∈ sumProd R S} :=
  Set.ext fun _ => exists_congr fun _ => and_congr
    (iff_of_eq <| congrArg (· ∈ R) <| funext fun | .inl _ => rfl | .inr _ => rfl)
    (iff_of_eq <| congrArg (· ∈ S) <| funext fun | .inl _ => rfl | .inr _ => rfl)

/-- Proposition 6 of [KazdaKolmogorovRolinek2018], with compatibility explicit.
Neither input nonemptiness nor nonempty external coordinates imply compatibility. -/
theorem IsDeltaMatroid.comp [Finite κ]
    {R : Set ((ι ⊕ κ) → Bool)} {S : Set ((κ ⊕ τ) → Bool)}
    (hR : IsDeltaMatroid R) (hS : IsDeltaMatroid S) (hne : (comp R S).Nonempty) :
    IsDeltaMatroid (comp R S) :=
  (comp_eq_trace R S).symm ▸ ((hR.sumProd hS).reindex compEquiv).trace (comp_eq_trace R S ▸ hne)

/-- The parity corollary after Proposition 6, with nonempty output explicit. -/
theorem IsEvenDeltaMatroid.comp [Fintype ι] [Fintype κ] [Fintype τ]
    {R : Set ((ι ⊕ κ) → Bool)} {S : Set ((κ ⊕ τ) → Bool)}
    (hR : IsEvenDeltaMatroid R) (hS : IsEvenDeltaMatroid S)
    (hne : (comp R S).Nonempty) : IsEvenDeltaMatroid (comp R S) :=
  (comp_eq_trace R S).symm ▸ ((hR.sumProd hS).reindex compEquiv).trace (comp_eq_trace R S ▸ hne)

/-- The relation with exactly one true coordinate. The coordinate type must be inhabited
for this relation to be a delta-matroid. -/
@[expose] def oneHotRelation (ι : Type*) [DecidableEq ι] : Set (ι → Bool) :=
  Set.range (fun i j : ι => decide (j = i))

/-- Exactly-one is an even delta-matroid of odd common parity.
This is Example 17 of [KazdaKolmogorovRolinek2018], printed p. 7, with a nonempty coordinate
type explicit: the arity-zero relation has no tuples and is excluded by Definition 5. -/
theorem isEvenDeltaMatroid_oneHotRelation [Fintype ι] [Nonempty ι] :
    IsEvenDeltaMatroid (oneHotRelation ι) :=
  ⟨⟨Set.range_nonempty _, by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ i hi
      exact ⟨if i = a then b else a, by grind, b, funext fun _ => by grind⟩⟩,
    fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => by simp [← ha, ← hb, parityOn, filter_eq']⟩

/-- The even star gadget in Section 5.3 of [KazdaKolmogorovRolinek2018], printed p. 12.
It accepts all-zero, and each tuple with one internal bit and the final connector true.
It is exactly-one twisted at the connector, rather than exactly-one on all ports. -/
@[expose] def star (κ : Type*) [DecidableEq κ] : Set ((κ ⊕ Unit) → Bool) :=
  flipOn {Sum.inr ()} ⁻¹' oneHotRelation (κ ⊕ Unit)

/-- The star relation is an even delta-matroid, including with no internal coordinates. -/
theorem isEvenDeltaMatroid_star [Fintype κ] : IsEvenDeltaMatroid (star κ) :=
  isEvenDeltaMatroid_oneHotRelation.twist {Sum.inr ()}

/-- The star's two cases: all internal bits zero, or exactly one true internal bit.
The connector is false in the first case and true in the second. -/
theorem mem_star_iff {x : (κ ⊕ Unit) → Bool} : x ∈ star κ ↔
    ((∀ k, x (.inl k) = false) ∧ x (.inr ()) = false) ∨
      ∃ k, (∀ j, x (.inl j) = decide (j = k)) ∧ x (.inr ()) = true := by
  simp only [star, Set.mem_preimage, oneHotRelation, Set.mem_range, funext_iff, Sum.exists,
    Sum.forall, flipOn_apply, mem_singleton, reduceCtorEq, ↓reduceIte, Unique.exists_iff,
    Unique.forall_iff, PUnit.default_eq_unit, decide_true, decide_false, Sum.inl.injEq]
  exact or_comm.trans <| or_congr (and_congr (forall_congr' fun _ => eq_comm) (by grind))
    (exists_congr fun _ => and_congr (forall_congr' fun _ => eq_comm) (by grind))

/-- The star gadget based at an arbitrary internal reference tuple; its connector reference
is false. Only the internal coordinates are twisted. -/
@[expose] def starAt [Fintype κ] (reference : κ → Bool) : Set ((κ ⊕ Unit) → Bool) :=
  flipOn (univ.filter (fun i => Sum.elim reference (fun _ : Unit => false) i = true)) ⁻¹' star κ

/-- The reference-based star remains even. -/
theorem isEvenDeltaMatroid_starAt [Fintype κ] (reference : κ → Bool) :
    IsEvenDeltaMatroid (starAt reference) :=
  isEvenDeltaMatroid_star.twist _

/-- Membership in the reference-based star records zero or one internal deviations. -/
theorem mem_starAt_iff [Fintype κ] (reference : κ → Bool) {x : (κ ⊕ Unit) → Bool} :
    x ∈ starAt reference ↔
      ((∀ k, (x (.inl k) != reference k) = false) ∧ x (.inr ()) = false) ∨
        ∃ k, (∀ j, (x (.inl j) != reference j) = decide (j = k)) ∧
          x (.inr ()) = true := by
  simp [starAt, mem_star_iff, flipOn,
    show ∀ a b : Bool, (if b = true then !a else a) = (a != b) by decide]

end Cslib.BitString
