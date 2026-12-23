/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.DependenceHierarchy
public import Mathlib.Order.UpperLower.Closure

import Mathlib.Data.Finset.Order

/-!
# The lattice of `n`-dependence systems, the gap theorem, and `𝓛_{m,𝔻}`

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §7, pp. 561–563] study, for a
class `𝓛` of subsets of a set `S`, which `n`-dependence systems `D` have `𝓛` as their class
`𝓛_D` of independent sets. Here a dependence system `D` is the family of its dependent sets, so
`𝓛_D` is the complement `Dᶜ`, and `𝓛 ⊆ 𝓛_D` says `D ⊆ 𝓛ᶜ`.

* Remark 7.1 is immediate in this notation: `D₁ ⊆ D₂` gives `D₂ᶜ ⊆ D₁ᶜ`, and
  `(D₁ ∪ D₂)ᶜ = D₁ᶜ ∩ D₂ᶜ` (`Set.compl_union`).
* Lemma 7.1: `n`-dependence systems are closed under arbitrary unions
  (`IsNDependenceSystem.sUnion`; the empty union gives the minimum `∅`), so every family `E` of
  sets contains a largest `n`-dependence system `nDependenceCore n E`
  (`isGreatest_nDependenceCore`). For a family `𝒟` of `n`-dependence systems the chapter's meet
  `⋀ₙ 𝒟` is `nDependenceCore n (⋂₀ 𝒟)`, and for a class `𝓛` the system `D_𝓛^(n)` is
  `nDependenceCore n 𝓛ᶜ`. For `2 ≤ n` the maximum is the family of nonempty sets
  (`isGreatest_setOf_nonempty`).
* Lemma 7.2: `D_𝓛^(n) ⊆ D_𝓛^(m)` for `n ≤ m` (`nDependenceCore_mono`), with equality if
  `𝓛 = 𝓛_{D_𝓛^(n)}` (`nDependenceCore_eq_of_le`). If `𝓛 = 𝓛_D` for an `n`-dependence
  system `D`, then `D = D_𝓛^(n)` (`nDependenceCore_eq_self_iff`).
* p. 563: the upward closure `compl(G)` of a family `G` of nonempty sets with fewer than `n`
  elements is an `n`-dependence system (`isNDependenceSystem_upperClosure`), and
  `D_𝓛^(n) ⊆ compl({L ∉ 𝓛 | 0 < |L| < n})` (`nDependenceCore_compl_subset_upperClosure`).
* Theorem 7.2. (a) `Ψₙ(𝓛) = {D | D ⊆ 𝓛ᶜ}` (over `n`-dependence systems) is closed under
  unions and has the maximum `D_𝓛^(n)` (`IsNDependenceSystem.sUnion`,
  `isGreatest_nDependenceCore`). (b) `ψₙ(𝓛) = {D | Dᶜ ⊆ 𝓛}` is closed under nonempty unions
  and has a maximum when it is nonempty (`isGreatest_sUnion_compl_subset`).
  (c) `D_𝓛^(n) = compl({L ∉ 𝓛 | 0 < |L| < n})` for a lower set `𝓛`
  (`nDependenceCore_compl_eq_upperClosure`). (d) Below every member of `ψₙ(𝓛)` there is a
  minimal one, by Zorn's lemma, if `𝓛` has finite character
  (`exists_minimal_compl_subset`). (e) `D` is the minimum of `ψₙ(𝓛)` iff `D` is an
  `n`-dependence system with `𝓛_D = 𝓛`, for a lower set `𝓛` (`isLeast_compl_subset_iff`).
* Theorem 7.3 (gap theorem): if `𝓛 ⊆ 𝓛₁ ⊊ 𝓛_{D_𝓛^(n)}`, no `n`-dependence system has `𝓛₁`
  as its class of independent sets (`compl_ne_of_ssubset_compl_nDependenceCore`).

For the classes `𝓛_{m,𝔻}` of `Cslib.Language.IsMIndependent` (pp. 565–566):

* Proposition 7.2: `⋃ⱼ 𝓛_{mⱼ,𝔻ⱼ} ⊆ 𝓛_{m,⋃ⱼ 𝔻ⱼ}` if `m ≤ mⱼ` for all `j`, one `j` at a time
  (`IsMIndependent.sigma`).
* Theorem 7.5(a): `𝓛_{m,𝔻} ⊆ 𝓛_{m,{⋀ᵢ Dᵢ}}`, for every `E ⊆ ⋂ᵢ Dᵢ` in place of the meet
  (`IsMIndependent.of_subset_iInter`).
* Theorem 7.6(b): if a dependence system `D` is not an `m`-dependence system, the sequence
  `𝓛_{m,{D}}` has a proper inclusion beyond `m`; so beyond every `m` when `D` is not an
  `n`-dependence system for any natural `n` (`exists_lt_isMIndependent_not_isMIndependent`).

The bound `n` ranges over `ℕ∞`, as the chapter's `n` ranges over `ℕ ∪ {ℵ₀}`: the case
`n = ℵ₀` is `n = ⊤`, whose `n`-dependence systems are the dependence systems
(`isNDependenceSystem_top_iff`). So Lemmas 7.1 and 7.2 and Theorems 7.2 and 7.3 cover `n = ℵ₀`
(pp. 562–563), with the deviations listed next; Lemma 7.2 gives `D_𝓛^(n) ⊆ D_𝓛^(ℵ₀)` for every
finite `n`. The classes `𝓛_{m,𝔻}` keep natural bounds `m`. Where the chapter assumes `𝓛` to be
`Sub_ℵ₀`-determined, that is, of finite character, parts (c) and (e) of Theorem 7.2 only use
that `𝓛` is closed under subsets (`IsLowerSet`); part (d) uses finite character. The chapter
calls `2^S_{≠∅}` the maximum in Lemma 7.1 for every `n`; for `n ≤ 1` the only `n`-dependence
system is `∅`. In Theorem 7.2(b) the maximum exists only when `ψₙ(𝓛)` is nonempty; `ψₙ(∅)` is
empty, since the empty set is independent for every dependence system.

## Main definitions

* `Cslib.Language.nDependenceCore`: the largest `n`-dependence system contained in a family.

## Main results

* `Cslib.Language.IsNDependenceSystem.sUnion`, `Cslib.Language.isGreatest_nDependenceCore`
  (Lemma 7.1).
* `Cslib.Language.nDependenceCore_mono`, `Cslib.Language.nDependenceCore_eq_of_le`
  (Lemma 7.2).
* `Cslib.Language.isGreatest_sUnion_compl_subset` (Theorem 7.2(b)).
* `Cslib.Language.nDependenceCore_compl_eq_upperClosure`,
  `Cslib.Language.exists_minimal_compl_subset`, `Cslib.Language.isLeast_compl_subset_iff`
  (Theorem 7.2(c)–(e)); Theorem 7.2(a) is `Cslib.Language.isGreatest_nDependenceCore` applied
  to `𝓛ᶜ`.
* `Cslib.Language.compl_ne_of_ssubset_compl_nDependenceCore` (Theorem 7.3).
* `Cslib.Language.IsMIndependent.sigma`, `Cslib.Language.IsMIndependent.of_subset_iInter`,
  `Cslib.Language.exists_lt_isMIndependent_not_isMIndependent` (Proposition 7.2, Theorem 7.5(a),
  Theorem 7.6(b)).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

variable {S : Type*} {n m : ℕ∞} {D E 𝓛 : Set (Set S)}

/-- An `n`-dependence system is an `m`-dependence system for every `m ≥ n`. -/
theorem IsNDependenceSystem.mono (hnm : n ≤ m) (hD : IsNDependenceSystem n D) :
    IsNDependenceSystem m D := fun L =>
  ⟨fun h => let ⟨L', hL', hc, hne, h'⟩ := (hD L).mp h
    ⟨L', hL', hc.trans_le hnm, hne, h'⟩,
   fun ⟨_, hL', _, _, h'⟩ => hD.isDependenceSystem.mem_of_subset h' hL'⟩

/-- **[JurgensenKonstantinidis1997, Lemma 7.1, joins]** A union of `n`-dependence systems is an
`n`-dependence system. -/
theorem IsNDependenceSystem.sUnion {𝒟 : Set (Set (Set S))}
    (h : ∀ D ∈ 𝒟, IsNDependenceSystem n D) : IsNDependenceSystem n (⋃₀ 𝒟) := by
  intro L
  simp only [Set.mem_sUnion]
  constructor
  · rintro ⟨D, hD, hL⟩
    obtain ⟨L', hL', hc, hne, h'⟩ := (h D hD L).mp hL
    exact ⟨L', hL', hc, hne, D, hD, h'⟩
  · rintro ⟨L', hL', -, -, D, hD, h'⟩
    exact ⟨D, hD, (h D hD).isDependenceSystem.mem_of_subset h' hL'⟩

/-- The largest `n`-dependence system contained in `E` [JurgensenKonstantinidis1997, §7,
p. 562]: the union of all `n`-dependence systems `D ⊆ E`. The chapter's meet `⋀ₙ 𝒟` of a family
`𝒟` of `n`-dependence systems is `nDependenceCore n (⋂₀ 𝒟)`, and its maximal `n`-dependence
system `D_𝓛^(n)` with all members of `𝓛` independent is `nDependenceCore n 𝓛ᶜ`. -/
def nDependenceCore (n : ℕ∞) (E : Set (Set S)) : Set (Set S) :=
  ⋃₀ {D | IsNDependenceSystem n D ∧ D ⊆ E}

/-- **[JurgensenKonstantinidis1997, Lemma 7.1, meets]** `nDependenceCore n E` is the largest
`n`-dependence system contained in `E`. -/
theorem isGreatest_nDependenceCore (n : ℕ∞) (E : Set (Set S)) :
    IsGreatest {D | IsNDependenceSystem n D ∧ D ⊆ E} (nDependenceCore n E) :=
  ⟨⟨.sUnion fun _ h => h.1, Set.sUnion_subset fun _ h => h.2⟩,
    fun _ h => Set.subset_sUnion_of_mem h⟩

/-- **[JurgensenKonstantinidis1997, Lemma 7.1, maximum]** For `2 ≤ n`, the nonempty sets form
the largest `n`-dependence system. For `n ≤ 1` the only `n`-dependence system is `∅`. -/
theorem isGreatest_setOf_nonempty (hn : 2 ≤ n) :
    IsGreatest {D : Set (Set S) | IsNDependenceSystem n D} {L | L.Nonempty} := by
  refine ⟨fun L => ⟨fun ⟨x, hx⟩ => ⟨{x}, Set.singleton_subset_iff.mpr hx, ?_,
    Set.singleton_nonempty x, Set.singleton_nonempty x⟩,
    fun ⟨_, hL', _, ⟨x, hx⟩, _⟩ => ⟨x, hL' hx⟩⟩, fun D hD L hL => ?_⟩
  · rw [Set.encard_singleton]
    exact (by norm_num : (1 : ℕ∞) < 2).trans_le hn
  · exact Set.ne_empty_iff_nonempty.mp fun h => hD.isDependenceSystem.empty_notMem (h ▸ hL)

/-- `nDependenceCore n E = E` exactly when `E` is an `n`-dependence system. In particular, if
`𝓛 = 𝓛_D` for an `n`-dependence system `D`, then `D = D_𝓛^(n)`
[JurgensenKonstantinidis1997, §7, p. 562]. -/
theorem nDependenceCore_eq_self_iff : nDependenceCore n E = E ↔ IsNDependenceSystem n E :=
  ⟨fun h => h ▸ (isGreatest_nDependenceCore n E).1.1,
    fun h => (isGreatest_nDependenceCore n E).1.2.antisymm
      ((isGreatest_nDependenceCore n E).2 ⟨h, subset_rfl⟩)⟩

/-- **[JurgensenKonstantinidis1997, Lemma 7.2, first part]** `D_𝓛^(n) ⊆ D_𝓛^(m)` for
`n ≤ m`. -/
theorem nDependenceCore_mono (hnm : n ≤ m) (E : Set (Set S)) :
    nDependenceCore n E ⊆ nDependenceCore m E :=
  (isGreatest_nDependenceCore m E).2
    ⟨(isGreatest_nDependenceCore n E).1.1.mono hnm, (isGreatest_nDependenceCore n E).1.2⟩

/-- **[JurgensenKonstantinidis1997, Lemma 7.2, second part]** If `𝓛 = 𝓛_{D_𝓛^(n)}` and
`n ≤ m`, then `D_𝓛^(m) = D_𝓛^(n)`. -/
theorem nDependenceCore_eq_of_le (hnm : n ≤ m) (h : (nDependenceCore n 𝓛ᶜ)ᶜ = 𝓛) :
    nDependenceCore m 𝓛ᶜ = nDependenceCore n 𝓛ᶜ := by
  have hn : IsNDependenceSystem n 𝓛ᶜ := by
    have := (isGreatest_nDependenceCore n 𝓛ᶜ).1.1
    rwa [← compl_compl (nDependenceCore n 𝓛ᶜ), h] at this
  rw [nDependenceCore_eq_self_iff.mpr (hn.mono hnm), nDependenceCore_eq_self_iff.mpr hn]

/-- **[JurgensenKonstantinidis1997, Theorem 7.2(b)]** If some `n`-dependence system `D` has
`𝓛_D ⊆ 𝓛`, then the union of all of them is the largest such `n`-dependence system. The family
`ψₙ(𝓛)` of these systems is closed under nonempty unions by `IsNDependenceSystem.sUnion`. -/
theorem isGreatest_sUnion_compl_subset (h : ∃ D, IsNDependenceSystem n D ∧ Dᶜ ⊆ 𝓛) :
    IsGreatest {D | IsNDependenceSystem n D ∧ Dᶜ ⊆ 𝓛}
      (⋃₀ {D | IsNDependenceSystem n D ∧ Dᶜ ⊆ 𝓛}) :=
  let ⟨D₀, hD₀⟩ := h
  ⟨⟨.sUnion fun _ h => h.1, fun _ hL => hD₀.2 fun hL₀ => hL ⟨D₀, hD₀, hL₀⟩⟩,
    fun _ h => Set.subset_sUnion_of_mem h⟩

/-- [JurgensenKonstantinidis1997, §7, p. 563] The upward closure `compl(G)` of a family `G` of
nonempty sets with fewer than `n` elements is an `n`-dependence system. -/
theorem isNDependenceSystem_upperClosure {G : Set (Set S)}
    (hG : ∀ L ∈ G, L.Nonempty ∧ L.encard < n) :
    IsNDependenceSystem n (upperClosure G : Set (Set S)) := by
  intro L
  simp only [SetLike.mem_coe, mem_upperClosure]
  constructor
  · rintro ⟨L', hL', hsub⟩
    exact ⟨L', hsub, (hG L' hL').2, (hG L' hL').1, L', hL', le_rfl⟩
  · rintro ⟨L', hsub, -, -, L'', hL'', h⟩
    exact ⟨L'', hL'', h.trans hsub⟩

/-- [JurgensenKonstantinidis1997, §7, p. 563] Every set dependent for `D_𝓛^(n)` contains a
nonempty set outside `𝓛` with fewer than `n` elements. -/
theorem nDependenceCore_compl_subset_upperClosure (𝓛 : Set (Set S)) :
    nDependenceCore n 𝓛ᶜ ⊆ upperClosure {L | L ∉ 𝓛 ∧ L.Nonempty ∧ L.encard < n} := by
  intro L hL
  obtain ⟨L', hL', hc, hne, h⟩ := ((isGreatest_nDependenceCore n 𝓛ᶜ).1.1 L).mp hL
  exact mem_upperClosure.mpr ⟨L', ⟨(isGreatest_nDependenceCore n 𝓛ᶜ).1.2 h, hne, hc⟩, hL'⟩

/-- **[JurgensenKonstantinidis1997, Theorem 7.2(c)]** For a class `𝓛` closed under subsets,
`D_𝓛^(n) = compl({L ∉ 𝓛 | 0 < |L| < n})`. The chapter assumes `𝓛` to be of finite
character. -/
theorem nDependenceCore_compl_eq_upperClosure (h𝓛 : IsLowerSet 𝓛) :
    nDependenceCore n 𝓛ᶜ = upperClosure {L | L ∉ 𝓛 ∧ L.Nonempty ∧ L.encard < n} := by
  refine (nDependenceCore_compl_subset_upperClosure 𝓛).antisymm <|
    (isGreatest_nDependenceCore n 𝓛ᶜ).2
      ⟨isNDependenceSystem_upperClosure fun _ h => h.2, fun L hL hL𝓛 => ?_⟩
  obtain ⟨L', hL', hsub⟩ := mem_upperClosure.mp hL
  exact hL'.1 (h𝓛 hsub hL𝓛)

/-- In a nonempty chain of `n`-dependence systems that all contain a finite set `F`, some
nonempty subset of `F` with fewer than `n` elements is dependent for every member. -/
private theorem exists_subset_forall_mem_of_isChain {c : Set (Set (Set S))}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (hcD : ∀ D ∈ c, IsNDependenceSystem n D)
    {F : Set S} (hF : F.Finite) (hFc : ∀ D ∈ c, F ∈ D) :
    ∃ G ⊆ F, G.encard < n ∧ G.Nonempty ∧ ∀ D ∈ c, G ∈ D := by
  by_contra hcon
  push Not at hcon
  choose! f hfc hfG using hcon
  have : Nonempty c := hne.to_subtype
  have hdir : Directed (· ≥ ·) (Subtype.val : c → Set (Set S)) := fun x y =>
    (hc.total x.property y.property).elim (fun h => ⟨x, le_rfl, h⟩) fun h => ⟨y, h, le_rfl⟩
  have hT : {D : c | ∃ G ⊆ F, G.encard < n ∧ G.Nonempty ∧ f G = D}.Finite :=
    ((hF.powerset.image f).preimage Subtype.val_injective.injOn).subset
      fun _ ⟨G, hG, _, _, h⟩ => ⟨G, hG, h⟩
  obtain ⟨z, hz⟩ := hdir.finset_le hT.toFinset
  obtain ⟨G, hG, hc', hne', hGz⟩ := (hcD z z.property F).mp (hFc z z.property)
  exact hfG G hG hc' hne' <|
    hz ⟨f G, hfc G hG hc' hne'⟩ (hT.mem_toFinset.mpr ⟨G, hG, hc', hne', rfl⟩) hGz

/-- **[JurgensenKonstantinidis1997, Theorem 7.2(d)]** If `𝓛` has finite character, then below
every `n`-dependence system `D` with `𝓛_D ⊆ 𝓛` there is a minimal one. -/
theorem exists_minimal_compl_subset (h𝓛 : Order.IsOfFiniteCharacter 𝓛)
    (hD : IsNDependenceSystem n D) (hD𝓛 : Dᶜ ⊆ 𝓛) :
    ∃ D₀ ⊆ D, Minimal (fun D' => IsNDependenceSystem n D' ∧ D'ᶜ ⊆ 𝓛) D₀ := by
  refine zorn_superset_nonempty {D' | IsNDependenceSystem n D' ∧ D'ᶜ ⊆ 𝓛}
    (fun c hcS hc hne => ?_) D ⟨hD, hD𝓛⟩
  have hcore := isGreatest_nDependenceCore n (⋂₀ c)
  refine ⟨_, ⟨hcore.1.1, fun L hL => by_contra fun hL𝓛 => hL ?_⟩,
    fun s hs => hcore.1.2.trans (Set.sInter_subset_of_mem hs)⟩
  obtain ⟨F, hFL, hF, hF𝓛⟩ : ∃ F ⊆ L, F.Finite ∧ F ∉ 𝓛 := by
    simpa using mt (h𝓛 L).mpr hL𝓛
  obtain ⟨G, hGF, hGc, hGne, hG⟩ := exists_subset_forall_mem_of_isChain hc hne
    (fun D' hD' => (hcS hD').1) hF fun D' hD' => by_contra fun h => hF𝓛 ((hcS hD').2 h)
  refine hcore.2 ⟨isNDependenceSystem_upperClosure (G := {G}) (by simpa using ⟨hGne, hGc⟩),
    fun M hM => Set.mem_sInter.mpr fun D' hD' => ?_⟩ (mem_upperClosure.mpr ⟨G, rfl, hGF.trans hFL⟩)
  obtain ⟨_, rfl, hGM⟩ := mem_upperClosure.mp hM
  exact (hcS hD').1.isDependenceSystem.mem_of_subset (hG D' hD') hGM

/-- The finite-character hypothesis of `exists_minimal_compl_subset` is needed: for the finite
subsets of `ℕ` and `n = 2`, the nonempty sets form a `2`-dependence system whose independent
sets are finite, but no such `2`-dependence system is minimal. -/
private example :
    IsNDependenceSystem 2 {L : Set ℕ | L.Nonempty} ∧ {L : Set ℕ | L.Nonempty}ᶜ ⊆ {L | L.Finite} ∧
      ¬ ∃ D₀ : Set (Set ℕ), Minimal (fun D' => IsNDependenceSystem 2 D' ∧ D'ᶜ ⊆ {L | L.Finite})
        D₀ := by
  refine ⟨(isGreatest_setOf_nonempty le_rfl).1, fun L hL => ?_, fun ⟨D₀, ⟨hD, hsub⟩, hmin⟩ => ?_⟩
  · simp [Set.not_nonempty_iff_eq_empty.mp hL]
  have single {M : Set ℕ} (hM : M ∈ D₀) : ∃ y ∈ M, {y} ∈ D₀ := by
    obtain ⟨G, hGM, hGc, hGne, hG⟩ := (hD M).mp hM
    obtain ⟨y, rfl⟩ := Set.encard_eq_one.mp
      ((Order.le_of_lt_add_one hGc).antisymm (Order.one_le_iff_pos.mpr (Set.encard_pos.mpr hGne)))
    exact ⟨y, Set.singleton_subset_iff.mp hGM, hG⟩
  obtain ⟨x, -, hx⟩ := single (by_contra fun h => Set.infinite_univ (hsub h))
  have hdep := isNDependenceSystem_upperClosure (n := 2) (G := {M | ∃ y ≠ x, {y} ∈ D₀ ∧ M = {y}})
    fun _ ⟨y, _, _, h⟩ => h ▸ ⟨Set.singleton_nonempty y, by rw [Set.encard_singleton]; decide⟩
  have hle : (upperClosure {M : Set ℕ | ∃ y ≠ x, {y} ∈ D₀ ∧ M = {y}} : Set (Set ℕ)) ⊆ D₀ :=
    fun M hM => by
    obtain ⟨_, ⟨y, -, hy, rfl⟩, hyM⟩ := mem_upperClosure.mp hM
    exact hD.isDependenceSystem.mem_of_subset hy hyM
  have hfin : (upperClosure {M : Set ℕ | ∃ y ≠ x, {y} ∈ D₀ ∧ M = {y}} : Set (Set ℕ))ᶜ ⊆
      {L | L.Finite} := fun M hM => by
    have : M \ {x} ∉ D₀ := fun h => by
      obtain ⟨y, hy, hyD⟩ := single h
      exact hM (mem_upperClosure.mpr ⟨{y}, ⟨y, hy.2, hyD, rfl⟩,
        Set.singleton_subset_iff.mpr hy.1⟩)
    exact ((hsub this).insert x).subset fun y hy => by
      by_cases h : y = x
      · exact h ▸ Set.mem_insert y _
      · exact Set.mem_insert_of_mem _ ⟨hy, h⟩
  obtain ⟨_, ⟨y, hyx, -, rfl⟩, hyx'⟩ := mem_upperClosure.mp <| hmin ⟨hdep, hfin⟩ hle hx
  exact hyx (Set.singleton_subset_singleton.mp hyx')

/-- **[JurgensenKonstantinidis1997, Theorem 7.2(e)]** For a class `𝓛` closed under subsets, an
`n`-dependence system `D` is the least `n`-dependence system with `𝓛_D ⊆ 𝓛` iff `𝓛_D = 𝓛`. By
`nDependenceCore_eq_self_iff`, this `D` is then also `D_𝓛^(n)`, the largest one with
`𝓛 ⊆ 𝓛_D`. The chapter assumes `𝓛` to be of finite character. -/
theorem isLeast_compl_subset_iff (h𝓛 : IsLowerSet 𝓛) :
    IsLeast {D | IsNDependenceSystem n D ∧ Dᶜ ⊆ 𝓛} D ↔ IsNDependenceSystem n D ∧ Dᶜ = 𝓛 := by
  refine ⟨fun ⟨⟨hD, hsub⟩, hmin⟩ => ⟨hD, hsub.antisymm fun L hL hLD => ?_⟩,
    fun ⟨hD, h⟩ => ⟨⟨hD, h.le⟩, fun D' ⟨_, hsub⟩ L hL => by_contra fun hL' =>
      (h ▸ hsub hL') hL⟩⟩
  obtain ⟨G, hGL, hGc, hGne, hGD⟩ := (hD L).mp hLD
  have h1 : (1 : ℕ∞) < n := (Order.one_le_iff_pos.mpr (Set.encard_pos.mpr hGne)).trans_lt hGc
  have hdep := isNDependenceSystem_upperClosure (n := n) (G := {M | ∃ x ∉ G, M = {x}})
    fun _ ⟨x, _, h⟩ => h ▸ ⟨Set.singleton_nonempty x, by rwa [Set.encard_singleton]⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hxG⟩ := mem_upperClosure.mp <| hmin ⟨hdep, fun M hM => h𝓛
    (fun y hy => by_contra fun hyG => hM (mem_upperClosure.mpr
      ⟨{y}, ⟨y, hyG, rfl⟩, Set.singleton_subset_iff.mpr hy⟩)) (h𝓛 hGL hL)⟩ hGD
  exact hx (Set.singleton_subset_iff.mp hxG)

/-- **[JurgensenKonstantinidis1997, Theorem 7.3]** (gap theorem) If
`𝓛 ⊆ 𝓛₁ ⊊ 𝓛_{D_𝓛^(n)}`, then no `n`-dependence system `D` has `𝓛_D = 𝓛₁`. -/
theorem compl_ne_of_ssubset_compl_nDependenceCore {𝓛₁ : Set (Set S)} (h₁ : 𝓛 ⊆ 𝓛₁)
    (h₂ : 𝓛₁ ⊂ (nDependenceCore n 𝓛ᶜ)ᶜ) (hD : IsNDependenceSystem n D) : Dᶜ ≠ 𝓛₁ := by
  rintro rfl
  exact h₂.2 (Set.compl_subset_compl.mpr
    ((isGreatest_nDependenceCore n 𝓛ᶜ).2 ⟨hD, Set.subset_compl_comm.mp h₁⟩))

/-- **[JurgensenKonstantinidis1997, Proposition 7.2, finite bounds]** If `m ≤ m'`, then
`𝓛_{m',𝔻ⱼ} ⊆ 𝓛_{m,⋃ⱼ 𝔻ⱼ}`; so `⋃ⱼ 𝓛_{mⱼ,𝔻ⱼ} ⊆ 𝓛_{m,⋃ⱼ 𝔻ⱼ}` when `m ≤ mⱼ` for all `j`. The
union of the families `𝔻ⱼ` is indexed by the sigma type of their index types. -/
theorem IsMIndependent.sigma {J : Type*} {ι : J → Type*} {D : ∀ j, ι j → Set (Set S)}
    {m m' : ℕ} (hm : m ≤ m') {L : Set S} {j : J} (h : IsMIndependent m' (D j) L) :
    IsMIndependent m (fun p : Σ j, ι j => D p.1 p.2) L := fun L' hL' hc =>
  let ⟨i, hi⟩ := h.anti hm L' hL' hc
  ⟨⟨j, i⟩, hi⟩

/-- **[JurgensenKonstantinidis1997, Theorem 7.5(a)]** `𝓛_{m,𝔻} ⊆ 𝓛_{m,{E}}` for every `E`
contained in all members of `𝔻`, in particular for the meet `⋀ᵢ Dᵢ`, and for
`nDependenceCore n (⋂ᵢ Dᵢ)` when each `Dᵢ` is an `n`-dependence system. -/
theorem IsMIndependent.of_subset_iInter {ι : Type*} {m : ℕ} {D : ι → Set (Set S)}
    (hE : E ⊆ ⋂ i, D i) {L : Set S} (h : IsMIndependent m D L) :
    IsMIndependent m (fun _ : Unit => E) L := fun L' hL' hc =>
  let ⟨i, hi⟩ := h L' hL' hc
  ⟨(), fun hE' => hi (Set.mem_iInter.mp (hE hE') i)⟩

/-- **[JurgensenKonstantinidis1997, Theorem 7.6(b), finite bounds]** If a dependence system `D`
is not an `m`-dependence system, then the sequence `𝓛_{m,{D}} ⊇ 𝓛_{m+1,{D}} ⊇ ⋯` has a proper
inclusion. So if `D` is not an `n`-dependence system for any natural `n`, the sequence
`𝓛_{2,{D}} ⊇ 𝓛_{3,{D}} ⊇ ⋯` has infinitely many proper inclusions. Since `𝓛_D = 𝓛_{D'}`
iff `D = D'`, that hypothesis says that `𝓛_D ≠ 𝓛_{D'}` for every `n`-dependence system `D'`
with `n < ℵ₀`. -/
theorem exists_lt_isMIndependent_not_isMIndependent {m : ℕ} (hD : IsDependenceSystem D)
    (hnot : ¬ IsNDependenceSystem m D) :
    ∃ m' > m, ∃ L, IsMIndependent m (fun _ : Unit => D) L ∧
      ¬ IsMIndependent m' (fun _ : Unit => D) L := by
  by_contra h
  push Not at h
  refine hnot ?_
  have hup := isNDependenceSystem_upperClosure (n := m) (G := {L | L ∈ D ∧ L.encard < m})
    fun L hL => ⟨Set.ne_empty_iff_nonempty.mp fun h => hD.empty_notMem (h ▸ hL.1), hL.2⟩
  suffices hDG : D = upperClosure {L | L ∈ D ∧ L.encard < m} by rwa [← hDG] at hup
  refine Set.Subset.antisymm (fun L hL => by_contra fun hLG => ?_) fun L hL => ?_
  · have hm : IsMIndependent m (fun _ : Unit => D) L := fun L' hL' hc =>
      ⟨(), fun h => hLG (mem_upperClosure.mpr ⟨L', ⟨h, hc⟩, hL'⟩)⟩
    have hall : ∀ k, IsMIndependent k (fun _ : Unit => D) L := fun k =>
      (le_or_gt k m).elim (fun hk => hm.anti hk) fun hk => h k hk L hm
    obtain ⟨-, hi⟩ := (forall_isMIndependent_iff_exists_notMem
      (by simpa [Set.compl_def] using hD.isOfFiniteCharacter_compl)).mp hall
    exact hi hL
  · obtain ⟨L', hL', hsub⟩ := mem_upperClosure.mp hL
    exact hD.mem_of_subset hL'.1 hsub

end Cslib.Language
