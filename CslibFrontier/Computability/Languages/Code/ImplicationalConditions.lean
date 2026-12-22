/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.SyntacticMonoid
public import CslibFrontier.Computability.Languages.Code.ShuffleCodes
public import CslibFrontier.Computability.Languages.Code.Semaphore
public import CslibFrontier.Computability.Languages.Code.Solid
import CslibFrontier.Computability.Languages.Code.ShuffleCodeFiniteness

/-!
# Invariant implicational conditions

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §8, Table 8.1, p. 570] express
several classes of codes by *implicational conditions* on pointed monoids `(M, Λ)`, and prove in
Proposition 8.2 (p. 571) that the conditions `I_pₙ`, `I_iₙ`, `I_oₙ`, `I_sₙ`, `I_pₙ,sₙ`,
`I_iₙ,oₙ`, `I_pi`, `I_si`, `I_h` and `I_solid` are invariant (`PointedPredicate.IsInvariant`).
The condition `I_i` of infix codes, the `n = 1` case of `I_iₙ` (p. 552), is in
`SyntacticMonoid.lean`.

The shuffle conditions encode their variables as lists of pairs, as the shuffle relations
`PShuffle`, `SShuffle`, `IShuffle` and `OShuffle` do: `I_pₙ` reads
`x₁ ⋯ xₙ ∈ Λ ∧ x₁ y₁ ⋯ xₙ yₙ ∈ Λ → y₁ = ⋯ = yₙ = 1` for the pairs `(xᵢ, yᵢ)`.

## Main results

* `isInvariant_pShuffleCondition`, `isInvariant_sShuffleCondition`,
  `isInvariant_iShuffleCondition`, `isInvariant_oShuffleCondition`, `isInvariant_pInfixCondition`,
  `isInvariant_sInfixCondition`, `isInvariant_solidCondition`, `isInvariant_hypercodeCondition`
  (Proposition 8.2); `I_pₙ,sₙ` and `I_iₙ,oₙ` follow by `PointedPredicate.IsInvariant.and`.
  `isInvariant_overlapFreeCondition` (overlap-freeness is not among the Proposition 8.2
  conditions) is the step toward the solid-code condition.
* The index `n = 0` is admitted: there `I_pₙ`, `I_sₙ` and `I_oₙ` are trivially true, while
  `I_iₙ` keeps its leading insertion `y₀` and reads `1 ∈ Λ → Λ ⊆ {1}`.
* `pShuffleCondition_iff`, `sShuffleCondition_iff`, `iShuffleCondition_iff`,
  `oShuffleCondition_iff`, `pInfixCondition_iff`, `sInfixCondition_iff`, `overlapFreeCondition_iff`,
  `solidCondition_iff`, `hypercodeCondition_iff`: on the free monoid over any alphabet, each
  condition defines its class from §6; as for the shuffle codes, the languages may contain the
  empty word.
* `exists_mulEquiv_syntacticMonoid_isHypercode_iff`, `exists_mulEquiv_syntacticMonoid_isSolid_iff`:
  Theorem 8.1 for hypercodes and solid codes, two of the classes named on p. 574.

The invariance proofs are direct; the proof idea in the source derives them from a general
sufficient condition (premisses built from inclusions, conclusions from equations `x = 1`).
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory FreeMonoid

namespace PointedPredicate

/-- A conjunction of invariant predicates is invariant. -/
theorem IsInvariant.and {P Q : PointedPredicate} (hP : P.IsInvariant) (hQ : Q.IsInvariant) :
    PointedPredicate.IsInvariant fun M _ A => P M A ∧ Q M A :=
  ⟨fun M N _ _ φ hφ A h => ⟨hP.1 M N φ hφ A h.1, hQ.1 M N φ hφ A h.2⟩,
    fun M N _ _ φ hφ hne A h => ⟨hP.2 M N φ hφ hne A h.1, hQ.2 M N φ hφ hne A h.2⟩⟩

/-- A conjunction of a family of invariant predicates is invariant. -/
theorem IsInvariant.forall {ι : Sort*} {P : ι → PointedPredicate}
    (hP : ∀ i, (P i).IsInvariant) : PointedPredicate.IsInvariant fun M _ A => ∀ i, P i M A :=
  ⟨fun M N _ _ φ hφ A h i => (hP i).1 M N φ hφ A (h i),
    fun M N _ _ φ hφ hne A h i => (hP i).2 M N φ hφ hne A (h i)⟩

end PointedPredicate

/-- The implicational condition `I_pₙ` of `pₙ`-codes [JurgensenKonstantinidis1997, Table 8.1]:
`x₁ ⋯ xₙ ∈ Λ ∧ x₁ y₁ ⋯ xₙ yₙ ∈ Λ → y₁ = ⋯ = yₙ = 1`, for the pairs `(xᵢ, yᵢ)`. -/
def pShuffleCondition (n : ℕ) : PointedPredicate :=
  fun M _ A => ∀ ps : List (M × M), ps.length = n → (ps.map Prod.fst).prod ∈ A →
    (ps.map fun p => p.1 * p.2).prod ∈ A → ∀ p ∈ ps, p.2 = 1

/-- The implicational condition `I_sₙ` of `sₙ`-codes [JurgensenKonstantinidis1997, Table 8.1]:
`x₁ ⋯ xₙ ∈ Λ ∧ y₁ x₁ ⋯ yₙ xₙ ∈ Λ → y₁ = ⋯ = yₙ = 1`, for the pairs `(yᵢ, xᵢ)`. -/
def sShuffleCondition (n : ℕ) : PointedPredicate :=
  fun M _ A => ∀ ps : List (M × M), ps.length = n → (ps.map Prod.snd).prod ∈ A →
    (ps.map fun p => p.1 * p.2).prod ∈ A → ∀ p ∈ ps, p.1 = 1

/-- The implicational condition `I_iₙ` of `iₙ`-codes [JurgensenKonstantinidis1997, Table 8.1]:
`x₁ ⋯ xₙ ∈ Λ ∧ y₀ x₁ y₁ ⋯ xₙ yₙ ∈ Λ → y₀ = ⋯ = yₙ = 1`, for the pairs `(xᵢ, yᵢ)`. -/
def iShuffleCondition (n : ℕ) : PointedPredicate :=
  fun M _ A => ∀ y₀ : M, ∀ ps : List (M × M), ps.length = n → (ps.map Prod.fst).prod ∈ A →
    y₀ * (ps.map fun p => p.1 * p.2).prod ∈ A → y₀ = 1 ∧ ∀ p ∈ ps, p.2 = 1

/-- The implicational condition `I_oₙ` of `oₙ`-codes [JurgensenKonstantinidis1997, Table 8.1]:
`x₀ x₁ ⋯ xₙ ∈ Λ ∧ x₀ y₁ x₁ ⋯ yₙ xₙ ∈ Λ → y₁ = ⋯ = yₙ = 1`, for the pairs `(yᵢ, xᵢ)`. -/
def oShuffleCondition (n : ℕ) : PointedPredicate :=
  fun M _ A => ∀ x₀ : M, ∀ ps : List (M × M), ps.length = n → x₀ * (ps.map Prod.snd).prod ∈ A →
    x₀ * (ps.map fun p => p.1 * p.2).prod ∈ A → ∀ p ∈ ps, p.1 = 1

/-- The implicational condition `I_pi` of p-infix codes [JurgensenKonstantinidis1997,
Table 8.1]: `u ∈ Λ ∧ x u y ∈ Λ → y = 1`. -/
def pInfixCondition : PointedPredicate :=
  fun M _ A => ∀ u ∈ A, ∀ x y : M, x * u * y ∈ A → y = 1

/-- The implicational condition `I_si` of s-infix codes [JurgensenKonstantinidis1997,
Table 8.1]: `u ∈ Λ ∧ x u y ∈ Λ → x = 1`. -/
def sInfixCondition : PointedPredicate :=
  fun M _ A => ∀ u ∈ A, ∀ x y : M, x * u * y ∈ A → x = 1

/-- The implicational condition `I_ol-free` of overlap-free languages
[JurgensenKonstantinidis1997, Table 8.1]: `x y ∈ Λ ∧ y z ∈ Λ → x = 1 ∨ z = 1 ∨ y = 1`. -/
def overlapFreeCondition : PointedPredicate :=
  fun M _ A => ∀ x y z : M, x * y ∈ A → y * z ∈ A → x = 1 ∨ z = 1 ∨ y = 1

/-- The implicational condition `I_solid = I_i ∧ I_ol-free` of solid codes
[JurgensenKonstantinidis1997, Table 8.1]. -/
def solidCondition : PointedPredicate :=
  fun M _ A => infixCondition M A ∧ overlapFreeCondition M A

/-- The condition `I_h` of hypercodes [JurgensenKonstantinidis1997, p. 570], quantifying over
the number of variables: `x₀ ⋯ xₙ ∈ Λ ∧ x₀ y₁ x₁ ⋯ yₙ xₙ ∈ Λ → y₁ = ⋯ = yₙ = 1` for every `n`,
that is, `I_oₙ` for every `n`. -/
def hypercodeCondition : PointedPredicate :=
  fun M _ A => ∀ n, oShuffleCondition n M A

section Invariance

variable {M N : Type} [Monoid M] [Monoid N]

/-- Every list of pairs in the codomain of a surjective morphism lifts along it. -/
private theorem exists_map_prodMap {φ : M →* N} (hφ : Function.Surjective φ)
    (ps : List (N × N)) : ∃ qs : List (M × M), qs.map (Prod.map φ φ) = ps :=
  ⟨ps.map (Prod.map (Function.surjInv hφ) (Function.surjInv hφ)), by
    rw [List.map_map]
    exact (List.map_congr_left fun p _ => Prod.ext (Function.surjInv_eq hφ _)
      (Function.surjInv_eq hφ _)).trans (List.map_id _)⟩

/-- **[JurgensenKonstantinidis1997, Proposition 8.2]** for `I_pₙ`. -/
theorem isInvariant_pShuffleCondition (n : ℕ) : (pShuffleCondition n).IsInvariant := by
  refine ⟨fun M N _ _ φ hφ A h ps hl h₁ h₂ => ?_, fun M N _ _ φ _ hne A h ps hl h₁ h₂ => ?_⟩
  · obtain ⟨qs, rfl⟩ := exists_map_prodMap hφ ps
    have := h qs (by simpa using hl) (by simpa [map_list_prod, Function.comp_def] using h₁)
      (by simpa [map_list_prod, Function.comp_def] using h₂)
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ q hq rfl
    simp [this q hq]
  · have := h (ps.map (Prod.map φ φ)) (by simpa using hl)
      (by simpa [map_list_prod, Function.comp_def] using h₁)
      (by simpa [map_list_prod, Function.comp_def] using h₂)
    exact fun p hp => hne _ (this _ (List.mem_map_of_mem hp))

/-- **[JurgensenKonstantinidis1997, Proposition 8.2]** for `I_sₙ`. -/
theorem isInvariant_sShuffleCondition (n : ℕ) : (sShuffleCondition n).IsInvariant := by
  refine ⟨fun M N _ _ φ hφ A h ps hl h₁ h₂ => ?_, fun M N _ _ φ _ hne A h ps hl h₁ h₂ => ?_⟩
  · obtain ⟨qs, rfl⟩ := exists_map_prodMap hφ ps
    have := h qs (by simpa using hl) (by simpa [map_list_prod, Function.comp_def] using h₁)
      (by simpa [map_list_prod, Function.comp_def] using h₂)
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ q hq rfl
    simp [this q hq]
  · have := h (ps.map (Prod.map φ φ)) (by simpa using hl)
      (by simpa [map_list_prod, Function.comp_def] using h₁)
      (by simpa [map_list_prod, Function.comp_def] using h₂)
    exact fun p hp => hne _ (this _ (List.mem_map_of_mem hp))

/-- **[JurgensenKonstantinidis1997, Proposition 8.2]** for `I_iₙ`. -/
theorem isInvariant_iShuffleCondition (n : ℕ) : (iShuffleCondition n).IsInvariant := by
  refine ⟨fun M N _ _ φ hφ A h y₀ ps hl h₁ h₂ => ?_,
    fun M N _ _ φ _ hne A h y₀ ps hl h₁ h₂ => ?_⟩
  · obtain ⟨qs, rfl⟩ := exists_map_prodMap hφ ps
    obtain ⟨z₀, rfl⟩ := hφ y₀
    obtain ⟨hz, hq⟩ := h z₀ qs (by simpa using hl)
      (by simpa [map_list_prod, Function.comp_def] using h₁)
      (by simpa [map_list_prod, Function.comp_def] using h₂)
    refine ⟨by simp [hz], ?_⟩
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ q hq' rfl
    simp [hq q hq']
  · obtain ⟨hy, hp⟩ := h (φ y₀) (ps.map (Prod.map φ φ)) (by simpa using hl)
      (by simpa [map_list_prod, Function.comp_def] using h₁)
      (by simpa [map_list_prod, Function.comp_def] using h₂)
    exact ⟨hne _ hy, fun p hp' => hne _ (hp _ (List.mem_map_of_mem hp'))⟩

/-- **[JurgensenKonstantinidis1997, Proposition 8.2]** for `I_oₙ`. -/
theorem isInvariant_oShuffleCondition (n : ℕ) : (oShuffleCondition n).IsInvariant := by
  refine ⟨fun M N _ _ φ hφ A h x₀ ps hl h₁ h₂ => ?_,
    fun M N _ _ φ _ hne A h x₀ ps hl h₁ h₂ => ?_⟩
  · obtain ⟨qs, rfl⟩ := exists_map_prodMap hφ ps
    obtain ⟨z₀, rfl⟩ := hφ x₀
    have := h z₀ qs (by simpa using hl) (by simpa [map_list_prod, Function.comp_def] using h₁)
      (by simpa [map_list_prod, Function.comp_def] using h₂)
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ q hq rfl
    simp [this q hq]
  · have := h (φ x₀) (ps.map (Prod.map φ φ)) (by simpa using hl)
      (by simpa [map_list_prod, Function.comp_def] using h₁)
      (by simpa [map_list_prod, Function.comp_def] using h₂)
    exact fun p hp => hne _ (this _ (List.mem_map_of_mem hp))

/-- **[JurgensenKonstantinidis1997, Proposition 8.2]** for `I_pi`. -/
theorem isInvariant_pInfixCondition : pInfixCondition.IsInvariant := by
  refine ⟨fun M N _ _ φ hφ A h u hu x y hxuy => ?_, fun M N _ _ φ _ hne A h u hu x y hxuy => ?_⟩
  · obtain ⟨u', rfl⟩ := hφ u
    obtain ⟨x', rfl⟩ := hφ x
    obtain ⟨y', rfl⟩ := hφ y
    rw [h u' hu x' y' (by simpa [map_mul] using hxuy), map_one]
  · exact hne y (h (φ u) hu (φ x) (φ y) (by simpa [map_mul] using hxuy))

/-- **[JurgensenKonstantinidis1997, Proposition 8.2]** for `I_si`. -/
theorem isInvariant_sInfixCondition : sInfixCondition.IsInvariant := by
  refine ⟨fun M N _ _ φ hφ A h u hu x y hxuy => ?_, fun M N _ _ φ _ hne A h u hu x y hxuy => ?_⟩
  · obtain ⟨u', rfl⟩ := hφ u
    obtain ⟨x', rfl⟩ := hφ x
    obtain ⟨y', rfl⟩ := hφ y
    rw [h u' hu x' y' (by simpa [map_mul] using hxuy), map_one]
  · exact hne x (h (φ u) hu (φ x) (φ y) (by simpa [map_mul] using hxuy))

/-- The condition `I_ol-free` is invariant; this is the step of
[JurgensenKonstantinidis1997, Proposition 8.2] for `I_solid` beyond `I_i`. -/
theorem isInvariant_overlapFreeCondition : overlapFreeCondition.IsInvariant := by
  refine ⟨fun M N _ _ φ hφ A h x y z hxy hyz => ?_,
    fun M N _ _ φ _ hne A h x y z hxy hyz => ?_⟩
  · obtain ⟨x', rfl⟩ := hφ x
    obtain ⟨y', rfl⟩ := hφ y
    obtain ⟨z', rfl⟩ := hφ z
    rcases h x' y' z' (by simpa [map_mul] using hxy) (by simpa [map_mul] using hyz) with
      rfl | rfl | rfl <;> simp
  · rcases h (φ x) (φ y) (φ z) (by simpa [map_mul] using hxy) (by simpa [map_mul] using hyz)
      with h' | h' | h'
    · exact .inl (hne _ h')
    · exact .inr (.inl (hne _ h'))
    · exact .inr (.inr (hne _ h'))

/-- **[JurgensenKonstantinidis1997, Proposition 8.2]** for `I_solid`. -/
theorem isInvariant_solidCondition : solidCondition.IsInvariant :=
  isInvariant_infixCondition.and isInvariant_overlapFreeCondition

/-- **[JurgensenKonstantinidis1997, Proposition 8.2]** for `I_h`. -/
theorem isInvariant_hypercodeCondition : hypercodeCondition.IsInvariant :=
  PointedPredicate.IsInvariant.forall isInvariant_oShuffleCondition

end Invariance

section FreeMonoid

variable {X : Type}

private theorem length_weave (ps : List (List X × List X)) : (weave ps).length =
    ((ps.map Prod.fst).flatten).length + ((ps.map Prod.snd).flatten).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [weave_cons, List.map_cons, List.flatten_cons,
      List.length_append, ih]; omega

private theorem forall_eq_nil_of_length_eq_zero {ps : List (List X × List X)}
    {f : List X × List X → List X} (h : ((ps.map f).flatten).length = 0) : ∀ p ∈ ps, f p = [] := by
  simpa using List.length_eq_zero_iff.mp h

private theorem weave_eq_of_forall_snd {ps : List (List X × List X)} (h : ∀ p ∈ ps, p.2 = []) :
    weave ps = (ps.map Prod.fst).flatten := by
  simp only [weave]
  congr 1
  exact List.map_congr_left fun p hp => by simp [h p hp]

private theorem weave_eq_of_forall_fst {ps : List (List X × List X)} (h : ∀ p ∈ ps, p.1 = []) :
    weave ps = (ps.map Prod.snd).flatten := by
  simp only [weave]
  congr 1
  exact List.map_congr_left fun p hp => by simp [h p hp]

private theorem toList_prod_map_fst (ps : List (FreeMonoid X × FreeMonoid X)) :
    toList (ps.map Prod.fst).prod = ((ps.map (Prod.map toList toList)).map Prod.fst).flatten := by
  simp [toList_prod, List.map_map, Function.comp_def]

private theorem toList_prod_map_snd (ps : List (FreeMonoid X × FreeMonoid X)) :
    toList (ps.map Prod.snd).prod = ((ps.map (Prod.map toList toList)).map Prod.snd).flatten := by
  simp [toList_prod, List.map_map, Function.comp_def]

private theorem toList_prod_map_mul (ps : List (FreeMonoid X × FreeMonoid X)) :
    toList (ps.map fun p => p.1 * p.2).prod = weave (ps.map (Prod.map toList toList)) := by
  simp [toList_prod, weave, List.map_map, Function.comp_def]

private theorem map_toList_map_ofList (ws : List (List X × List X)) :
    (ws.map (Prod.map ofList ofList)).map (Prod.map toList toList) = ws := by
  rw [List.map_map]
  exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)

private theorem eq_one_of_toList {x : FreeMonoid X} (h : toList x = []) : x = 1 := by
  rw [← ofList_toList x, h]
  rfl

/-- In the free monoid, `I_pₙ` defines exactly the `pₙ`-codes. -/
theorem pShuffleCondition_iff {n : ℕ} {L : Set (List X)} :
    pShuffleCondition n (FreeMonoid X) (toList ⁻¹' L) ↔ IsAntichain (PShuffle n) L := by
  constructor
  · rintro h u hu v hv hne ⟨ws, hl, rfl, rfl⟩
    have := h (ws.map (Prod.map ofList ofList)) (by simpa using hl)
      (by rwa [Set.mem_preimage, toList_prod_map_fst, map_toList_map_ofList])
      (by rwa [Set.mem_preimage, toList_prod_map_mul, map_toList_map_ofList])
    refine hne (weave_eq_of_forall_snd fun w hw => ?_).symm
    exact congrArg toList (this _ (List.mem_map_of_mem hw))
  · intro hL ps hl h₁ h₂
    rw [Set.mem_preimage, toList_prod_map_fst] at h₁
    rw [Set.mem_preimage, toList_prod_map_mul] at h₂
    have := congrArg List.length (hL.eq h₁ h₂ ⟨_, by simpa using hl, rfl, rfl⟩)
    rw [length_weave] at this
    have h0 := forall_eq_nil_of_length_eq_zero (ps := ps.map (Prod.map toList toList))
      (f := Prod.snd) (by omega)
    exact fun p hp => eq_one_of_toList (h0 _ (List.mem_map_of_mem hp))

/-- In the free monoid, `I_sₙ` defines exactly the `sₙ`-codes. -/
theorem sShuffleCondition_iff {n : ℕ} {L : Set (List X)} :
    sShuffleCondition n (FreeMonoid X) (toList ⁻¹' L) ↔ IsAntichain (SShuffle n) L := by
  constructor
  · rintro h u hu v hv hne ⟨ws, hl, rfl, rfl⟩
    have := h (ws.map (Prod.map ofList ofList)) (by simpa using hl)
      (by rwa [Set.mem_preimage, toList_prod_map_snd, map_toList_map_ofList])
      (by rwa [Set.mem_preimage, toList_prod_map_mul, map_toList_map_ofList])
    refine hne (weave_eq_of_forall_fst fun w hw => ?_).symm
    exact congrArg toList (this _ (List.mem_map_of_mem hw))
  · intro hL ps hl h₁ h₂
    rw [Set.mem_preimage, toList_prod_map_snd] at h₁
    rw [Set.mem_preimage, toList_prod_map_mul] at h₂
    have := congrArg List.length (hL.eq h₁ h₂ ⟨_, by simpa using hl, rfl, rfl⟩)
    rw [length_weave] at this
    have h0 := forall_eq_nil_of_length_eq_zero (ps := ps.map (Prod.map toList toList))
      (f := Prod.fst) (by omega)
    exact fun p hp => eq_one_of_toList (h0 _ (List.mem_map_of_mem hp))

/-- In the free monoid, `I_iₙ` defines exactly the `iₙ`-codes. -/
theorem iShuffleCondition_iff {n : ℕ} {L : Set (List X)} :
    iShuffleCondition n (FreeMonoid X) (toList ⁻¹' L) ↔ IsAntichain (IShuffle n) L := by
  constructor
  · rintro h u hu v hv hne ⟨v₀, ws, hl, rfl, rfl⟩
    obtain ⟨hv₀, hws⟩ := h (ofList v₀) (ws.map (Prod.map ofList ofList)) (by simpa using hl)
      (by rwa [Set.mem_preimage, toList_prod_map_fst, map_toList_map_ofList])
      (by rwa [Set.mem_preimage, toList_mul, toList_prod_map_mul, map_toList_map_ofList])
    have hv₀' : v₀ = [] := congrArg toList hv₀
    refine hne ?_
    rw [hv₀', List.nil_append, weave_eq_of_forall_snd fun w hw =>
      congrArg toList (hws _ (List.mem_map_of_mem hw))]
  · intro hL y₀ ps hl h₁ h₂
    rw [Set.mem_preimage, toList_prod_map_fst] at h₁
    rw [Set.mem_preimage, toList_mul, toList_prod_map_mul] at h₂
    have := congrArg List.length (hL.eq h₁ h₂ ⟨_, _, by simpa using hl, rfl, rfl⟩)
    rw [List.length_append, length_weave] at this
    have h0 := forall_eq_nil_of_length_eq_zero (ps := ps.map (Prod.map toList toList))
      (f := Prod.snd) (by omega)
    exact ⟨eq_one_of_toList (List.length_eq_zero_iff.mp (by omega)),
      fun p hp => eq_one_of_toList (h0 _ (List.mem_map_of_mem hp))⟩

/-- In the free monoid, `I_oₙ` defines exactly the `oₙ`-codes. -/
theorem oShuffleCondition_iff {n : ℕ} {L : Set (List X)} :
    oShuffleCondition n (FreeMonoid X) (toList ⁻¹' L) ↔ IsAntichain (OShuffle n) L := by
  constructor
  · rintro h u hu v hv hne ⟨u₀, ws, hl, rfl, rfl⟩
    have := h (ofList u₀) (ws.map (Prod.map ofList ofList)) (by simpa using hl)
      (by rwa [Set.mem_preimage, toList_mul, toList_prod_map_snd, map_toList_map_ofList])
      (by rwa [Set.mem_preimage, toList_mul, toList_prod_map_mul, map_toList_map_ofList])
    refine hne ?_
    rw [weave_eq_of_forall_fst fun w hw => congrArg toList (this _ (List.mem_map_of_mem hw))]
  · intro hL x₀ ps hl h₁ h₂
    rw [Set.mem_preimage, toList_mul, toList_prod_map_snd] at h₁
    rw [Set.mem_preimage, toList_mul, toList_prod_map_mul] at h₂
    have := congrArg List.length (hL.eq h₁ h₂ ⟨_, _, by simpa using hl, rfl, rfl⟩)
    rw [List.length_append, List.length_append, length_weave] at this
    have h0 := forall_eq_nil_of_length_eq_zero (ps := ps.map (Prod.map toList toList))
      (f := Prod.fst) (by omega)
    exact fun p hp => eq_one_of_toList (h0 _ (List.mem_map_of_mem hp))

/-- In the free monoid, `I_pi` defines exactly the p-infix codes. -/
theorem pInfixCondition_iff {L : Set (List X)} :
    pInfixCondition (FreeMonoid X) (toList ⁻¹' L) ↔ IsPInfix L :=
  ⟨fun h v hv u₁ u₂ hm => congrArg toList (h (ofList v) hv (ofList u₁) (ofList u₂) hm),
    fun hL _ hu x y h => eq_one_of_toList (hL _ hu x.toList y.toList h)⟩

/-- In the free monoid, `I_si` defines exactly the s-infix codes. -/
theorem sInfixCondition_iff {L : Set (List X)} :
    sInfixCondition (FreeMonoid X) (toList ⁻¹' L) ↔ IsSInfix L :=
  ⟨fun h v hv u₁ u₂ hm => congrArg toList (h (ofList v) hv (ofList u₁) (ofList u₂) hm),
    fun hL _ hu x y h => eq_one_of_toList (hL _ hu x.toList y.toList h)⟩

/-- In the free monoid, `I_ol-free` defines exactly the overlap-free languages. -/
theorem overlapFreeCondition_iff {L : Set (List X)} :
    overlapFreeCondition (FreeMonoid X) (toList ⁻¹' L) ↔ IsOverlapFree L := by
  constructor
  · intro h u₁ u₂ u₃ h₁ h₂ h₃ hm₁ hm₂
    rcases h (ofList u₁) (ofList u₂) (ofList u₃) hm₁ hm₂ with e | e | e
    · exact h₁ (congrArg toList e)
    · exact h₃ (congrArg toList e)
    · exact h₂ (congrArg toList e)
  · intro hL x y z hxy hyz
    by_contra hc
    simp only [not_or] at hc
    exact hL x.toList y.toList z.toList (fun e => hc.1 (eq_one_of_toList e))
      (fun e => hc.2.2 (eq_one_of_toList e)) (fun e => hc.2.1 (eq_one_of_toList e)) hxy hyz

/-- In the free monoid, `I_solid` defines exactly the overlap-free infix codes; these are the
solid codes (`IsSolid`) when the empty word is excluded. -/
theorem solidCondition_iff {L : Set (List X)} :
    solidCondition (FreeMonoid X) (toList ⁻¹' L) ↔ IsInfixFree L ∧ IsOverlapFree L :=
  and_congr infixCondition_iff overlapFreeCondition_iff

/-- In the free monoid, `I_h` defines exactly the hypercodes. -/
theorem hypercodeCondition_iff {L : Set (List X)} :
    hypercodeCondition (FreeMonoid X) (toList ⁻¹' L) ↔ IsHypercode L := by
  rw [isHypercode_iff_forall_isAntichain_iShuffle]
  refine (forall_congr' fun n => oShuffleCondition_iff).trans
    ⟨fun h n => isAntichain_iShuffle_of_oShuffle_succ (h (n + 1)),
      fun h n => isAntichain_oShuffle_of_iShuffle_succ (h (n + 1))⟩

/-- **[JurgensenKonstantinidis1997, Theorem 8.1, (1) ⇔ (2), for `P = I_h`]** (applicability
stated on p. 574): a monoid is isomorphic to the syntactic monoid of a nonempty hypercode of
nonempty words over a finite alphabet iff it has the properties (M₀)–(M₃) and `I_h` holds on
`(M, {c})`. -/
theorem exists_mulEquiv_syntacticMonoid_isHypercode_iff (M : Type) [Monoid M] :
    (∃ (X : Type) (_ : Finite X) (L : Language X), (∃ u, u ∈ L) ∧ [] ∉ L ∧ IsHypercode L ∧
        Nonempty (M ≃* L.SyntacticMonoid)) ↔
      IsMulFG M ∧ (∀ x y : M, x * y = 1 → x = 1 ∧ y = 1) ∧ (∃ z : M, IsZeroElem z) ∧
        ∃ c : M, IsDisjunctiveElem c ∧ c ≠ 1 ∧ (∀ z, IsZeroElem z → c ≠ z) ∧
          (∀ x y, c = x * c * y → x = 1 ∧ y = 1) ∧ hypercodeCondition M {c} := by
  rw [← exists_mulEquiv_syntacticMonoid_iff isInvariant_hypercodeCondition
    (fun _ _ _ _ h => (hypercodeCondition_iff.mp h).isInfixFree) M]
  exact exists_congr fun X => exists_congr fun _ => exists_congr fun L => and_congr_right'
    (and_congr_right' (and_congr_left' (hypercodeCondition_iff (L := L)).symm))

/-- **[JurgensenKonstantinidis1997, Theorem 8.1, (1) ⇔ (2), for `P = I_solid`]** (applicability
stated on p. 574): a monoid is isomorphic to the syntactic monoid of a nonempty solid code over
a finite alphabet iff it has the properties (M₀)–(M₃) and `I_solid` holds on `(M, {c})`. -/
theorem exists_mulEquiv_syntacticMonoid_isSolid_iff (M : Type) [Monoid M] :
    (∃ (X : Type) (_ : Finite X) (L : Language X), (∃ u, u ∈ L) ∧ IsSolid L ∧
        Nonempty (M ≃* L.SyntacticMonoid)) ↔
      IsMulFG M ∧ (∀ x y : M, x * y = 1 → x = 1 ∧ y = 1) ∧ (∃ z : M, IsZeroElem z) ∧
        ∃ c : M, IsDisjunctiveElem c ∧ c ≠ 1 ∧ (∀ z, IsZeroElem z → c ≠ z) ∧
          (∀ x y, c = x * c * y → x = 1 ∧ y = 1) ∧ solidCondition M {c} := by
  rw [← exists_mulEquiv_syntacticMonoid_iff isInvariant_solidCondition
    (fun _ _ _ _ h => (solidCondition_iff.mp h).1) M]
  exact exists_congr fun X => exists_congr fun _ => exists_congr fun L =>
    ⟨fun ⟨hu, ⟨h₀, hs⟩, he⟩ => ⟨hu, h₀, (solidCondition_iff (L := L)).mpr hs, he⟩,
      fun ⟨hu, h₀, hs, he⟩ => ⟨hu, ⟨h₀, (solidCondition_iff (L := L)).mp hs⟩, he⟩⟩

end FreeMonoid

end Cslib.Language
