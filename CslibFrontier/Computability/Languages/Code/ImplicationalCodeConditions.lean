/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Intercode
public import CslibFrontier.Computability.Languages.Code.PSCodes
public import CslibFrontier.Computability.Languages.Code.SyntacticMonoid

import CslibFrontier.Foundations.Combinatorics.Words.DefectTheorem

/-!
# The implicational conditions `I_ac`, `I_d` and `I_interₙ`

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §8, Table 8.1, p. 570] list
implicational conditions on pointed monoids `(M, Λ)` for classes of codes from §6. This module
covers the three rows of Table 8.1 not treated in `ImplicationalConditions.lean`:

* `I_ac` for `𝓛_ac = 𝓛_2-code`: `u ∈ Λ ∧ v ∈ Λ ∧ u v = v u → u = v` (`acCondition`);
* `I_d` for `𝓛_d = 𝓛_2-ps`: `u ∈ Λ ∧ u x ∈ Λ ∧ y u ∈ Λ ∧ u x = y u → x = y = 1` (`dCondition`);
* `I_interₙ` for the intercodes of index `n`: `u₁, …, uₙ₊₁, v₁, …, vₙ ∈ Λ` and
  `u₁ ⋯ uₙ₊₁ = x v₁ ⋯ vₙ y` imply `x = 1 ∧ y = uₙ₊₁` or `x = u₁ ∧ y = 1`
  (`intercodeCondition`).

## Main results

* `isNCode_two_iff_acCondition`, `dCondition_iff`, `isIntercode_iff_intercodeCondition`: on the
  free monoid over any alphabet, each condition defines its class. The table is stated for
  languages of nonempty words (p. 522); here the ambient set is `List X`, so the empty word is
  excluded explicitly where the class excludes it. `I_ac` and `I_interₙ` hold for `{[]}`, which
  is neither a `2`-code nor an intercode; `I_d` and `2`-ps-codes agree on all languages.

The chapter does not claim that these three conditions are invariant: Proposition 8.2 (p. 571)
omits them, and the chapter notes after it that `I_inter₁` does not satisfy condition (1) of the
proof of Proposition 8.2, which asks that a false premiss stay false under surjective
pointed-monoid morphisms. An example below illustrates this with a morphism onto the trivial
monoid.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory FreeMonoid

/-- The implicational condition `I_ac` of `2`-codes [JurgensenKonstantinidis1997, Table 8.1]:
`u ∈ Λ ∧ v ∈ Λ ∧ u v = v u → u = v`. -/
def acCondition : PointedPredicate :=
  fun _ _ A => ∀ u ∈ A, ∀ v ∈ A, u * v = v * u → u = v

/-- The implicational condition `I_d` of `2`-ps-codes [JurgensenKonstantinidis1997, Table 8.1]:
`u ∈ Λ ∧ u x ∈ Λ ∧ y u ∈ Λ ∧ u x = y u → x = y = 1`. -/
def dCondition : PointedPredicate :=
  fun M _ A => ∀ u ∈ A, ∀ x y : M, u * x ∈ A → y * u ∈ A → u * x = y * u → x = 1 ∧ y = 1

/-- The implicational condition `I_interₙ` of intercodes of index `n`
[JurgensenKonstantinidis1997, Table 8.1]: if `u₁, …, uₙ₊₁, v₁, …, vₙ ∈ Λ` and
`u₁ ⋯ uₙ₊₁ = x v₁ ⋯ vₙ y`, then `x = 1 ∧ y = uₙ₊₁` or `x = u₁ ∧ y = 1`. -/
def intercodeCondition (n : ℕ) : PointedPredicate :=
  fun M _ A => ∀ (u : Fin (n + 1) → M) (v : Fin n → M) (x y : M), (∀ i, u i ∈ A) →
    (∀ j, v j ∈ A) → (List.ofFn u).prod = x * (List.ofFn v).prod * y →
      (x = 1 ∧ y = u (Fin.last n)) ∨ (x = u 0 ∧ y = 1)

variable {X : Type}

/-- In the free monoid, `I_ac` together with `1 ∉ Λ` defines exactly the `2`-codes. -/
theorem isNCode_two_iff_acCondition {L : Set (List X)} :
    IsNCode 2 L ↔ [] ∉ L ∧ acCondition (FreeMonoid X) (toList ⁻¹' L) := by
  rw [isNCode_two_iff]
  refine and_congr_right fun _ => ⟨fun h u hu v hv huv => ?_, fun h u hu v hv huv hc => ?_⟩
  · by_contra hne
    exact h _ hu _ hv (fun he => hne (FreeMonoid.ext he)) (congrArg toList huv)
  · exact huv (congrArg toList (h (ofList u) hu (ofList v) hv (FreeMonoid.ext hc)))

/-- In the free monoid, `I_d` defines exactly the `2`-ps-codes. -/
theorem dCondition_iff {L : Set (List X)} :
    dCondition (FreeMonoid X) (toList ⁻¹' L) ↔ IsNPSCode 2 L := by
  rw [isNPSCode_two_iff]
  refine ⟨fun h u hu w hw ⟨x, hx⟩ ⟨y, hy⟩ => ?_, fun h u hu x y hx hy hxy => ?_⟩
  · subst hx
    obtain ⟨hx1, -⟩ := h (ofList u) hu (ofList x) (ofList y) hw (show y ++ u ∈ L from hy ▸ hw)
      (FreeMonoid.ext hy.symm)
    have hx0 : x = [] := congrArg FreeMonoid.toList hx1
    rw [hx0, List.append_nil]
  · have hu' : toList u = toList u ++ toList x :=
      h _ hu _ hx ⟨_, rfl⟩ ⟨toList y, (congrArg toList hxy).symm⟩
    have hl := congrArg List.length (congrArg toList hxy)
    have hl' := congrArg List.length hu'
    simp only [toList_mul, List.length_append] at hl hl'
    exact ⟨FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)),
      FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))⟩

/-- In a prefix code without the empty word, if `(us ++ [w]).flatten = vs.flatten ++ y` for code
words `us`, `w`, `vs` with `us` and `vs` of equal length, then `y = w`. -/
private theorem eq_of_flatten_concat_eq {K : Set (List X)} (hK : IsPrefixFree K) (hε : [] ∉ K)
    {us vs : List (List X)} {w y : List X} (hus : ∀ u ∈ us, u ∈ K) (hw : w ∈ K)
    (hvs : ∀ v ∈ vs, v ∈ K) (hl : vs.length = us.length)
    (h : (us ++ [w]).flatten = vs.flatten ++ y) : y = w := by
  have hp := Cslib.Combinatorics.Words.prefix_of_flatten_prefix_of_isPrefixFree hK hε hvs
    (fun u hu => (List.mem_append.mp hu).elim (hus u) fun h => (List.mem_singleton.mp h) ▸ hw)
    ⟨y, h.symm⟩
  obtain rfl : vs = us := (List.prefix_of_prefix_length_le hp (List.prefix_append us [w])
    hl.le).eq_of_length hl
  simpa using h.symm

/-- In the free monoid, `I_interₙ` together with `1 ∉ Λ` defines exactly the intercodes of
index `n`. -/
theorem isIntercode_iff_intercodeCondition {n : ℕ} {L : Set (List X)} :
    IsIntercode n L ↔ [] ∉ L ∧ intercodeCondition n (FreeMonoid X) (toList ⁻¹' L) := by
  refine ⟨fun hL => ⟨hL.1, fun u v x y hu hv h => ?_⟩, fun ⟨hε, h⟩ => ⟨hε, ?_⟩⟩
  · replace h := congrArg toList h
    simp only [toList_mul, toList_prod, List.map_ofFn] at h
    by_cases hx : toList x = []
    · refine .inl ⟨FreeMonoid.ext hx, FreeMonoid.ext ?_⟩
      rw [List.ofFn_succ', List.concat_eq_append, hx, List.nil_append] at h
      exact eq_of_flatten_concat_eq hL.isPrefixFree hL.1
        (List.forall_mem_ofFn_iff.mpr fun _ => hu _) (hu _)
        (List.forall_mem_ofFn_iff.mpr fun _ => hv _) (by simp) h
    by_cases hy : toList y = []
    · refine .inr ⟨FreeMonoid.ext ?_, FreeMonoid.ext hy⟩
      replace h := congrArg List.reverse h
      rw [List.ofFn_succ, hy, List.append_nil, List.reverse_append, List.reverse_flatten,
        List.reverse_flatten, List.map_cons, List.reverse_cons] at h
      have hK : IsPrefixFree (List.reverse ⁻¹' L) := fun a ha b hb hab =>
        List.reverse_injective (hL.isSuffixFree _ ha _ hb (List.reverse_suffix.mpr hab))
      simpa using eq_of_flatten_concat_eq hK (by simpa using hL.1)
        (fun _ hw => by
          obtain ⟨_, hw', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hw)
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw'
          simpa using hu i.succ)
        (by simpa using hu 0)
        (fun _ hw => by
          obtain ⟨_, hw', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hw)
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw'
          simpa using hv i) (by simp) h
    exact (hL.2 (List.ofFn (toList ∘ u)) (List.ofFn (toList ∘ v)) List.length_ofFn
      List.length_ofFn (List.forall_mem_ofFn_iff.mpr fun _ => hu _)
      (List.forall_mem_ofFn_iff.mpr fun _ => hv _) _ _ hx hy h).elim
  · intro us vs hus hvs hu hv w₁ w₂ h₁ h₂ heq
    have key := h (fun i => ofList (us[i.val]'(by omega))) (fun j => ofList (vs[j.val]'(by omega)))
      (ofList w₁) (ofList w₂) (fun i => hu _ (List.getElem_mem _))
      (fun j => hv _ (List.getElem_mem _)) (FreeMonoid.ext ?_)
    · rcases key with ⟨h, -⟩ | ⟨-, h⟩
      exacts [h₁ (congrArg toList h), h₂ (congrArg toList h)]
    · have hU : List.ofFn (toList ∘ fun i : Fin (n + 1) => ofList (us[i.val]'(by omega))) = us :=
        List.ext_getElem (by rw [List.length_ofFn, hus]) fun _ _ _ => by
          simp only [List.getElem_ofFn, Function.comp_apply]
      have hV : List.ofFn (toList ∘ fun j : Fin n => ofList (vs[j.val]'(by omega))) = vs :=
        List.ext_getElem (by rw [List.length_ofFn, hvs]) fun _ _ _ => by
          simp only [List.getElem_ofFn, Function.comp_apply]
      rw [toList_mul, toList_mul, toList_prod, toList_prod, List.map_ofFn, List.map_ofFn, hU, hV]
      exact heq

/-- [JurgensenKonstantinidis1997, p. 571] `I_inter₁` does not satisfy condition (1) of the proof
of Proposition 8.2. Take all of `u₁, u₂, v₁, x, y` to be the one-letter word `true` and `Λ` the
whole monoid: the premiss equation `u₁ u₂ = x v₁ y` fails in `{false, true}*` (lengths `2` and
`3`) but holds after the surjective morphism onto the trivial monoid. -/
example : ∃ φ : FreeMonoid Bool →* Unit, Function.Surjective φ ∧
    ∃ (u : Fin 2 → FreeMonoid Bool) (v : Fin 1 → FreeMonoid Bool) (x y : FreeMonoid Bool),
      (List.ofFn u).prod ≠ x * (List.ofFn v).prod * y ∧
        (List.ofFn (φ ∘ u)).prod = φ x * (List.ofFn (φ ∘ v)).prod * φ y :=
  ⟨1, fun _ => ⟨1, rfl⟩, fun _ => of true, fun _ => of true, of true, of true,
    fun h => by simpa using congrArg (List.length ∘ toList) h, rfl⟩

end Cslib.Language
