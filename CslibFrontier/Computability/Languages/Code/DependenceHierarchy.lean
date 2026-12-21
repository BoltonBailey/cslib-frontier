/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Dependence
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Collapse of hierarchies built from dependence systems

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §7, pp. 565–566] build classes of
languages from a family `𝔻 = (Dᵢ)_{i ∈ I}` of dependence systems: `L ∈ 𝓛_{m,𝔻}` if every subset
of `L` with fewer than `m` elements is `Dᵢ`-independent for some `i`. For `𝔻 = {D_p, D_s}` and
`m = n + 1` these are the `n`-ps-codes (Example 7.1, `Cslib.Language.isNPSCode_iff_isMIndependent`
in `CslibFrontier.Computability.Languages.Code.DependenceClasses`).

The bounds in Proposition 7.1 and Theorem 7.5(b) here are natural numbers. The chapter
also allows the countable bound ℵ₀ (p. 516). Testing all finite subsets is expressed here
by requiring `IsMIndependent m D L` for every natural `m`, as in Theorem 7.6(a).

## Main definitions

* `Cslib.Language.IsMIndependent`: the class `𝓛_{m,𝔻}` of sets whose subsets of cardinality `< m`
  each lie outside some `D i`.

## Main results

* `Cslib.Language.IsMIndependent.anti` (Proposition 7.1): the classes `𝓛_{m,𝔻}` decrease as `m`
  grows.
* `Cslib.Language.IsMIndependent.of_notMem`: every set outside an upward-closed
  member `D i` (in particular, every `D i`-independent set of a dependence system) lies in
  `𝓛_{m,𝔻}`.
* `Cslib.Language.isNDependenceSystem_setOf_not_isMIndependent`: if some `D i` omits `∅`, the
  sets outside `𝓛_{m,𝔻}` form an `m`-dependence system.
* `Cslib.Language.isMIndependent_iff_exists_notMem` (Theorem 7.5(b)): if `I` is finite, each `Dᵢ`
  is an `nᵢ`-dependence system and `m > ∑ᵢ (nᵢ - 1)`, then `𝓛_{m,𝔻} = ⋃ᵢ 𝓛_{Dᵢ}`. The collapse of
  the `n`-ps-code hierarchy at `n = 4` is the case `n_p = n_s = 3` (Example 7.2).
* `Cslib.Language.forall_isMIndependent_iff_exists_notMem` (Theorem 7.6(a)): if `⋃ᵢ 𝓛_{Dᵢ}` has
  finite character (`Order.IsOfFiniteCharacter`), then `⋂ₘ 𝓛_{m,𝔻} = ⋃ᵢ 𝓛_{Dᵢ}`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

variable {S ι : Type*}

/-- The class `𝓛_{m,𝔻}` of [JurgensenKonstantinidis1997, §7]: every subset of `L` with fewer than
`m` elements is independent for some member of the family `D`. -/
@[expose] def IsMIndependent (m : ℕ) (D : ι → Set (Set S)) (L : Set S) : Prop :=
  ∀ L' ⊆ L, L'.encard < m → ∃ i, L' ∉ D i

/-- **[JurgensenKonstantinidis1997, Proposition 7.1, finite bounds]** The classes `𝓛_{m,𝔻}`
decrease as the bound `m` grows. -/
theorem IsMIndependent.anti {m n : ℕ} (hmn : m ≤ n) {D : ι → Set (Set S)} {L : Set S}
    (h : IsMIndependent n D L) : IsMIndependent m D L :=
  fun L' hL' hc => h L' hL' (hc.trans_le (by exact_mod_cast hmn))

/-- Subsets of sets in `𝓛_{m,𝔻}` are in `𝓛_{m,𝔻}`. -/
theorem IsMIndependent.of_subset {m : ℕ} {D : ι → Set (Set S)} {L M : Set S}
    (h : IsMIndependent m D M) (hLM : L ⊆ M) : IsMIndependent m D L :=
  fun L' hL' hc => h L' (hL'.trans hLM) hc

/-- Every set outside an upward-closed member
`D i` (in particular, every `D i`-independent set of a dependence system) lies in `𝓛_{m,𝔻}`. -/
theorem IsMIndependent.of_notMem {m : ℕ} {D : ι → Set (Set S)} {i : ι}
    (hD : IsUpperSet (D i)) {L : Set S} (hL : L ∉ D i) :
    IsMIndependent m D L :=
  fun _ hL' _ => ⟨i, fun h => hL (hD hL' h)⟩

/-- The sets outside `𝓛_{m,𝔻}` form an `m`-dependence system, provided some `D i` does not
contain `∅`. Without that hypothesis `∅` itself lies outside `𝓛_{m,𝔻}` for `m ≥ 1`. This covers
the `(m + 1)`-dependence systems `D_{m-inter_n}` and `D_{m-inter}` of
[JurgensenKonstantinidis1997, §6, p. 555]. -/
theorem isNDependenceSystem_setOf_not_isMIndependent {m : ℕ} {D : ι → Set (Set S)}
    (hD : ∃ i, ∅ ∉ D i) : IsNDependenceSystem m {L | ¬ IsMIndependent m D L} := by
  intro L
  refine ⟨fun hL => ?_, fun ⟨L', hL', _, _, hD'⟩ h => hD' (h.of_subset hL')⟩
  simp only [Set.mem_ofPred_eq, IsMIndependent, not_forall, not_exists, not_not] at hL
  obtain ⟨L', hL', hc, hall⟩ := hL
  refine ⟨L', hL', hc, Set.ne_empty_iff_nonempty.mp ?_, fun h => ?_⟩
  · rintro rfl
    obtain ⟨i, hi⟩ := hD
    exact hi (hall i)
  · obtain ⟨i, hi⟩ := h L' subset_rfl hc
    exact hi (hall i)

/-- **[JurgensenKonstantinidis1997, Theorem 7.5(b), finite bounds]** For finitely many
`nᵢ`-dependence systems `Dᵢ` and `m > ∑ᵢ (nᵢ - 1)`, a set lies in `𝓛_{m,𝔻}` iff it is
`Dᵢ`-independent for some `i`.
If `L` were dependent for every `Dᵢ`, the union of witnesses `Lᵢ ⊆ L` with `|Lᵢ| ≤ nᵢ - 1` would
be a subset with fewer than `m` elements dependent for every `Dᵢ`. -/
theorem isMIndependent_iff_exists_notMem [Fintype ι] {m : ℕ} {n : ι → ℕ}
    {D : ι → Set (Set S)} (hD : ∀ i, IsNDependenceSystem (n i) (D i))
    (hm : ∑ i, (n i - 1) < m) {L : Set S} :
    IsMIndependent m D L ↔ ∃ i, L ∉ D i := by
  refine ⟨fun h => ?_, fun ⟨i, hi⟩ =>
    .of_notMem (fun _ _ hsub hd => (hD i).isDependenceSystem.mem_of_subset hd hsub) hi⟩
  by_contra hcon
  push Not at hcon
  choose W hWL hWc _ hWD using fun i => ((hD i) L).mp (hcon i)
  have hle : ∀ i, (W i).encard ≤ (n i - 1 : ℕ) := by
    intro i
    have hlt := hWc i
    cases hn : n i with
    | zero => simp [hn] at hlt
    | succ k =>
      rw [hn, Nat.cast_add, Nat.cast_one] at hlt
      exact Order.le_of_lt_add_one hlt
  have hcard : (⋃ i, W i).encard < m := calc
    (⋃ i, W i).encard ≤ ∑ i, (W i).encard := Set.encard_iUnion_le_of_fintype W
    _ ≤ ∑ i, ((n i - 1 : ℕ) : ℕ∞) := Finset.sum_le_sum fun i _ => hle i
    _ = ((∑ i, (n i - 1) : ℕ) : ℕ∞) := (Nat.cast_sum ..).symm
    _ < m := by exact_mod_cast hm
  obtain ⟨i, hi⟩ := h (⋃ i, W i) (Set.iUnion_subset hWL) hcard
  exact hi ((hD i).isDependenceSystem.mem_of_subset (hWD i) (Set.subset_iUnion W i))

/-- **[JurgensenKonstantinidis1997, Theorem 7.6(a)]** If `⋃ᵢ 𝓛_{Dᵢ}` has finite character, then
`⋂ₘ 𝓛_{m,𝔻} = ⋃ᵢ 𝓛_{Dᵢ}`. -/
theorem forall_isMIndependent_iff_exists_notMem {D : ι → Set (Set S)}
    (hsub : Order.IsOfFiniteCharacter {L : Set S | ∃ i, L ∉ D i}) {L : Set S} :
    (∀ m, IsMIndependent m D L) ↔ ∃ i, L ∉ D i := by
  refine ⟨fun h => (hsub L).mpr fun F hF hfin => h (F.ncard + 1) F hF ?_,
    fun hL _ L' hL' hcard => (hsub L).mp hL L' hL' (Set.finite_of_encard_le_coe hcard.le)⟩
  rw [← hfin.cast_ncard_eq]
  exact_mod_cast Nat.lt_succ_self _

end Cslib.Language
