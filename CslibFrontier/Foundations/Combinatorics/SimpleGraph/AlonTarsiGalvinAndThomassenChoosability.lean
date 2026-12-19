/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.AlonTarsi
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.ErdosRubinTaylor
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.KonigAndKernels
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.AlonTarsiGalvinAndThomassenChoosability.Thomassen

import CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.DeferredAcceptance
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Fintype.EquivFin

/-!
# Alon–Tarsi List Coloring, ERT Bipartite Separations, Galvin–Dinitz, and Thomassen's Inductive Step

Umbrella module re-exporting the purely algebraic and combinatorial formalization (zero `Real`
dependency, checked by `assert_not_exists Real`) of list coloring, Alon–Tarsi orientations,
Erdős–Rubin–Taylor bipartite separations, kernel-perfect orientations, Kőnig's bipartite
edge-coloring theorem, and the inductive `(1, 1, 3, 5)` list-coloring step after Thomassen,
together with Galvin's bipartite list edge-coloring theorem and Dinitz's list Latin square theorem:

* `AlonTarsi`: `IsProperListColoring`, `IsSizeChoosable`, `IsChoosable`, `GraphOrientation`,
  `orientationPoly`, `eulerianSubdigraphs`, `evenEulerianCount`, `oddEulerianCount`,
  `coeff_arcOutdeg_orientationPoly`, `alon_tarsi_isSizeChoosable`,
  `bipartite_oddEulerianCount_eq_zero_and_choosable`, `isChoosable_of_degenerate`,
  `cycleGraph_even_isChoosable_two_and_odd_not`, and `gridGraph_choosability`.
* `ErdosRubinTaylor`: `bipCompleteGraph_isChoosable_iff_lt_pow`,
  `erdos_rubin_taylor_choose_not_isChoosable`, and
  `bipCompleteGraph_two_four_and_three_three_exact`.
* `KonigAndKernels`: `GraphOrientation.IsKernel`, `GraphOrientation.IsKernelPerfect`,
  `isSizeChoosable_of_isKernelPerfect`, `bipMaxDegree`, and `konig_bipartite_edgeColoring`.
* `Thomassen`: `IsThomassenReducible`, `thomassen_reducible_list_colorable`,
  `isChoosable_five_and_boundary_three_of_isThomassenReducible`, `wheelGraph`, `octahedronGraph`,
  `icosahedronGraph`, and `wheel_completeBipartite_octahedron_icosahedron_choosable`.
* This module re-exports all four submodules and proves Galvin's `ch'(G) = Δ(G)` theorem on both
  bipartite edge sets and bipartite `SimpleGraph`s (`galvin_bipartite_list_edgeColoring`,
  `galvin_simpleGraph_edgeChoosable_maxDegree`, deriving the stable-matching kernel from
  `Cslib.Algorithms.Lean.StableMatching.IncompleteInstance.exists_isStable`) and Dinitz's
  `n × n` list Latin square theorem (`dinitz_list_latin_square`).

## Main results

* `Cslib.Combinatorics.Choosability.galvin_bipartite_list_edgeColoring`: Galvin's bipartite list
  edge-coloring theorem on `E : Finset (A × B)`.
* `Cslib.Combinatorics.Choosability.galvin_simpleGraph_edgeChoosable_maxDegree`: Galvin's
  `ch'(G) = Δ(G)` theorem on every finite bipartite `SimpleGraph V`.
* `Cslib.Combinatorics.Choosability.dinitz_list_latin_square`: Dinitz's `n × n` list Latin
  square theorem.

## References

* [AlonTarsi1992]
* [ErdosRubinTaylor1979]
* [GaleShapley1962]
* [Galvin1995]
* [Konig1916]
* [Thomassen1994]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Choosability

universe u

private def galvinPrefList {m : ℕ} (cs : List ℕ) (P : Fin m → Prop) [DecidablePred P]
    (f : Fin m → ℕ) : List (Fin m) :=
  cs.filterMap fun c => (List.finRange m).find? fun y => decide (P y ∧ f y = c)

private lemma mem_galvinPrefList_iff {m : ℕ} {cs : List ℕ} {P : Fin m → Prop} [DecidablePred P]
    {f : Fin m → ℕ} (hf_mem : ∀ x, P x → f x ∈ cs)
    (hf_inj : ∀ x₁ x₂, P x₁ → P x₂ → f x₁ = f x₂ → x₁ = x₂) (x : Fin m) :
    x ∈ galvinPrefList cs P f ↔ P x := by
  simp only [galvinPrefList, List.mem_filterMap]
  refine ⟨fun ⟨_, _, hfind⟩ => ?_, fun hx => ?_⟩
  · have h := List.find?_some hfind
    exact (of_decide_eq_true h).left
  · refine ⟨f x, hf_mem x hx, ?_⟩
    have hsome : ((List.finRange m).find? fun y => decide (P y ∧ f y = f x)).isSome :=
      List.find?_isSome.2 ⟨x, List.mem_finRange x, decide_eq_true ⟨hx, rfl⟩⟩
    obtain ⟨y, hyfind⟩ := Option.isSome_iff_exists.1 hsome
    have hy := List.find?_some hyfind
    have ⟨hyP, hyf⟩ := of_decide_eq_true hy
    rwa [hf_inj y x hyP hx hyf] at hyfind

private lemma rel_of_idxOf_lt_galvinPrefList {m : ℕ} {cs : List ℕ} {R : ℕ → ℕ → Prop}
    (hpw : cs.Pairwise R) {P : Fin m → Prop} [DecidablePred P] {f : Fin m → ℕ} {x₁ x₂ : Fin m}
    (hx₁ : x₁ ∈ galvinPrefList cs P f) (hx₂ : x₂ ∈ galvinPrefList cs P f)
    (hlt : (galvinPrefList cs P f).idxOf x₁ < (galvinPrefList cs P f).idxOf x₂) :
    R (f x₁) (f x₂) := by
  have hpw_fm : (galvinPrefList cs P f).Pairwise fun a b => R (f a) (f b) :=
    hpw.filterMap (fun c => (List.finRange m).find? fun y => decide (P y ∧ f y = c))
      fun _ _ hR _ ha _ hb => by
        have ha' := List.find?_some ha
        have hb' := List.find?_some hb
        rw [(of_decide_eq_true ha').right, (of_decide_eq_true hb').right]
        exact hR
  have h := List.pairwise_iff_getElem.1 hpw_fm _ _
    (List.idxOf_lt_length_of_mem hx₁) (List.idxOf_lt_length_of_mem hx₂) hlt
  simpa only [List.getElem_idxOf] using h

private def bipLineGraph {A B : Type u} (E : Finset (A × B)) : SimpleGraph {e // e ∈ E} where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ (e₁.val.fst = e₂.val.fst ∨ e₁.val.snd = e₂.val.snd)
  symm := ⟨fun _ _ h => ⟨h.left.symm, h.right.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

private def galvinOrientation {A B : Type u} [DecidableEq A] [DecidableEq B]
    (E : Finset (A × B)) (col : A × B → ℕ)
    (hcol_prop : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂) :
    GraphOrientation (bipLineGraph E) where
  arc e₁ e₂ := decide (e₁ ≠ e₂ ∧
    ((e₁.val.fst = e₂.val.fst ∧ col e₁.val < col e₂.val) ∨
     (e₁.val.snd = e₂.val.snd ∧ col e₂.val < col e₁.val)))
  arc_irrefl _ := by simp
  arc_antisymm e₁ e₂ h := by
    have h' := of_decide_eq_true h
    simp only [decide_eq_false_iff_not, not_and]
    intro _ hcases
    rcases h'.right with ⟨hf1, _⟩ | ⟨hs1, _⟩ <;> rcases hcases with ⟨hf2, _⟩ | ⟨hs2, _⟩
    · omega
    · exact h'.left (Subtype.ext (Prod.ext hf1 hs2.symm))
    · exact h'.left (Subtype.ext (Prod.ext hf2.symm hs1))
    · omega
  adj_iff_arc e₁ e₂ := by
    simp only [decide_eq_true_eq, bipLineGraph]
    refine ⟨fun ⟨hne, hsh⟩ => ?_, fun h => ?_⟩
    · have hcne : col e₁.val ≠ col e₂.val :=
        hcol_prop e₁.val e₁.property e₂.val e₂.property (fun h => hne (Subtype.ext h)) hsh
      rcases hsh with hfst | hsnd <;> rcases lt_or_gt_of_ne hcne with hlt | hgt
      · exact Or.inl ⟨hne, Or.inl ⟨hfst, hlt⟩⟩
      · exact Or.inr ⟨hne.symm, Or.inl ⟨hfst.symm, hgt⟩⟩
      · exact Or.inr ⟨hne.symm, Or.inr ⟨hsnd.symm, hlt⟩⟩
      · exact Or.inl ⟨hne, Or.inr ⟨hsnd, hgt⟩⟩
    · rcases h with ⟨hne, ⟨hf, _⟩ | ⟨hs, _⟩⟩ | ⟨hne, ⟨hf, _⟩ | ⟨hs, _⟩⟩
      · exact ⟨hne, Or.inl hf⟩
      · exact ⟨hne, Or.inr hs⟩
      · exact ⟨hne.symm, Or.inl hf.symm⟩
      · exact ⟨hne.symm, Or.inr hs.symm⟩

private lemma galvin_partner_edge_rel {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {E : Finset (A × B)} {S : Finset {e // e ∈ E}}
    {eA : A ≃ Fin (Fintype.card A)} {eB : B ≃ Fin (Fintype.card B)}
    {μ : Cslib.Algorithms.Lean.StableMatching.PartialMatching (Fintype.card A) (Fintype.card B)}
    {m : ℕ} {cs : List ℕ} {R : ℕ → ℕ → Prop} (hpw : cs.Pairwise R)
    {P : Fin m → Prop} [DecidablePred P] {f : Fin m → ℕ} {x₁ x₂ : Fin m}
    (hx₁ : x₁ ∈ galvinPrefList cs P f) (hx₂ : x₂ ∈ galvinPrefList cs P f)
    (hlt : (galvinPrefList cs P f).idxOf x₁ < (galvinPrefList cs P f).idxOf x₂)
    {p : Fin (Fintype.card A)} {r : Fin (Fintype.card B)}
    (hmem : (eA.symm p, eB.symm r) ∈ S.image Subtype.val) (hμ : μ p = some r) :
    ∃ e' ∈ S.filter (fun e => μ (eA e.val.fst) = some (eB e.val.snd)),
      e'.val = (eA.symm p, eB.symm r) ∧ R (f x₁) (f x₂) := by
  obtain ⟨e', he'S, he'val⟩ := Finset.mem_image.1 hmem
  exact ⟨e', Finset.mem_filter.2 ⟨he'S, by
    simpa [congrArg Prod.fst he'val, congrArg Prod.snd he'val] using hμ⟩, he'val,
    rel_of_idxOf_lt_galvinPrefList hpw hx₁ hx₂ hlt⟩

private lemma galvinOrientation_kernel_absorb {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {E : Finset (A × B)} {Δ : ℕ} {col : A × B → ℕ}
    {hcol_prop : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂}
    {S : Finset {e // e ∈ E}} (eA : A ≃ Fin (Fintype.card A)) (eB : B ≃ Fin (Fintype.card B))
    {I : Cslib.Algorithms.Lean.StableMatching.IncompleteInstance
      (Fintype.card A) (Fintype.card B)}
    (hI_prop : I.propPref = fun p => galvinPrefList (List.range Δ).reverse
      (fun r => (eA.symm p, eB.symm r) ∈ S.image Subtype.val)
      (fun r => col (eA.symm p, eB.symm r)))
    (hI_recv : I.recvPref = fun r => galvinPrefList (List.range Δ)
      (fun p => (eA.symm p, eB.symm r) ∈ S.image Subtype.val)
      (fun p => col (eA.symm p, eB.symm r)))
    (hmem_propPref : ∀ p r, r ∈ I.propPref p ↔ (eA.symm p, eB.symm r) ∈ S.image Subtype.val)
    (hmem_recvPref : ∀ r p, p ∈ I.recvPref r ↔ (eA.symm p, eB.symm r) ∈ S.image Subtype.val)
    {μ : Cslib.Algorithms.Lean.StableMatching.PartialMatching (Fintype.card A) (Fintype.card B)}
    (hIR : I.IsIndividuallyRational μ) (hNoBlock : ∀ p r, ¬ I.IsBlockingPair μ p r) :
    ∀ e ∈ S, e ∉ S.filter (fun e => μ (eA e.val.fst) = some (eB e.val.snd)) →
      ∃ e' ∈ S.filter (fun e => μ (eA e.val.fst) = some (eB e.val.snd)),
        (galvinOrientation E col hcol_prop).arc e e' = true := by
  intro e heS heK
  let p : Fin (Fintype.card A) := eA e.val.fst
  let r : Fin (Fintype.card B) := eB e.val.snd
  have hμne : μ p ≠ some r := fun h => heK (Finset.mem_filter.2 ⟨heS, h⟩)
  have heES : (eA.symm p, eB.symm r) ∈ S.image Subtype.val := by
    simpa only [p, r, Equiv.symm_apply_apply, Prod.mk.eta] using
      Finset.mem_image_of_mem Subtype.val heS
  have hrP : r ∈ I.propPref p := (hmem_propPref p r).2 heES
  have hpR : p ∈ I.recvPref r := (hmem_recvPref r p).2 heES
  have hnb := hNoBlock p r
  simp only [Cslib.Algorithms.Lean.StableMatching.IncompleteInstance.IsBlockingPair,
    not_and_or, not_lt] at hnb
  rcases hnb with hple | hrle
  · cases hμp : μ p with
    | none =>
      rw [hμp] at hple
      exact absurd ((I.propRank_some_lt_none_iff p r).2 hrP) (not_lt_of_ge hple)
    | some r' =>
      have hr'P : r' ∈ I.propPref p := (hIR p r' hμp).left
      rw [hμp] at hple
      have hlt_rk : (I.propPref p).idxOf r' < (I.propPref p).idxOf r :=
        lt_of_le_of_ne hple fun heq => hμne
          (hμp.trans (congrArg some (Option.some_injective _ (I.eq_of_propRank_eq hrP heq.symm))))
      rw [congrFun hI_prop p] at hr'P hrP hlt_rk
      exact (galvin_partner_edge_rel (List.pairwise_reverse.2 List.pairwise_lt_range)
        hr'P hrP hlt_rk ((hmem_propPref p r').1 (hIR p r' hμp).left) hμp).imp
        fun e' ⟨he'K, he'val, hclt⟩ =>
          have hclt' : col e.val < col e'.val := by simpa [p, r, he'val] using hclt
          ⟨he'K, decide_eq_true
            ⟨fun h => Nat.ne_of_lt hclt' (congrArg (fun x : {e // e ∈ E} => col x.val) h),
              Or.inl ⟨by simp [p, congrArg Prod.fst he'val], hclt'⟩⟩⟩
  · cases hμr : μ.symm r with
    | none =>
      rw [hμr] at hrle
      exact absurd ((I.recvRank_some_lt_none_iff r p).2 hpR) (not_lt_of_ge hrle)
    | some p' =>
      have hμp' : μ p' = some r := μ.eq_some_iff.1 hμr
      have hp'R : p' ∈ I.recvPref r := (hIR p' r hμp').right
      rw [hμr] at hrle
      have hlt_rk : (I.recvPref r).idxOf p' < (I.recvPref r).idxOf p :=
        lt_of_le_of_ne hrle fun heq => hμne
          ((Option.some_injective _ (I.eq_of_recvRank_eq hpR heq.symm)) ▸ hμp')
      rw [congrFun hI_recv r] at hp'R hpR hlt_rk
      exact (galvin_partner_edge_rel List.pairwise_lt_range
        hp'R hpR hlt_rk ((hmem_recvPref r p').1 (hIR p' r hμp').right) hμp').imp
        fun e' ⟨he'K, he'val, hclt⟩ =>
          have hclt' : col e'.val < col e.val := by simpa [p, r, he'val] using hclt
          ⟨he'K, decide_eq_true
            ⟨fun h => Nat.ne_of_lt hclt' (congrArg (fun x : {e // e ∈ E} => col x.val) h.symm),
              Or.inr ⟨by simp [r, congrArg Prod.snd he'val], hclt'⟩⟩⟩

private lemma galvinOrientation_isKernelPerfect {A B : Type u} [Finite A] [Finite B]
    [DecidableEq A] [DecidableEq B] {E : Finset (A × B)} {Δ : ℕ} {col : A × B → ℕ}
    (hcol_lt : ∀ e ∈ E, col e < Δ)
    (hcol_prop : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂) :
    (galvinOrientation E col hcol_prop).IsKernelPerfect := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  intro S
  let ES : Finset (A × B) := S.image Subtype.val
  have hES_sub : ES ⊆ E := fun _ hx => by
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
    exact e.property
  let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let eB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let I : Cslib.Algorithms.Lean.StableMatching.IncompleteInstance
      (Fintype.card A) (Fintype.card B) :=
    { propPref := fun p => galvinPrefList (List.range Δ).reverse
        (fun r => (eA.symm p, eB.symm r) ∈ ES) (fun r => col (eA.symm p, eB.symm r))
      recvPref := fun r => galvinPrefList (List.range Δ)
        (fun p => (eA.symm p, eB.symm r) ∈ ES) (fun p => col (eA.symm p, eB.symm r)) }
  have hmem_propPref (p : Fin (Fintype.card A)) (r : Fin (Fintype.card B)) :
      r ∈ I.propPref p ↔ (eA.symm p, eB.symm r) ∈ ES :=
    mem_galvinPrefList_iff (P := fun r => (eA.symm p, eB.symm r) ∈ ES)
      (f := fun r => col (eA.symm p, eB.symm r))
      (fun _ h => List.mem_reverse.2 (List.mem_range.2 (hcol_lt _ (hES_sub h))))
      (fun _ _ h1 h2 hc => by_contra fun hne => hcol_prop _ (hES_sub h1) _ (hES_sub h2)
        (fun h => hne (eB.symm.injective (congrArg Prod.snd h))) (Or.inl rfl) hc) r
  have hmem_recvPref (r : Fin (Fintype.card B)) (p : Fin (Fintype.card A)) :
      p ∈ I.recvPref r ↔ (eA.symm p, eB.symm r) ∈ ES :=
    mem_galvinPrefList_iff (P := fun p => (eA.symm p, eB.symm r) ∈ ES)
      (f := fun p => col (eA.symm p, eB.symm r))
      (fun _ h => List.mem_range.2 (hcol_lt _ (hES_sub h)))
      (fun _ _ h1 h2 hc => by_contra fun hne => hcol_prop _ (hES_sub h1) _ (hES_sub h2)
        (fun h => hne (eA.symm.injective (congrArg Prod.fst h))) (Or.inr rfl) hc) p
  obtain ⟨μ, hIR, hNoBlock⟩ := I.exists_isStable
  refine ⟨S.filter fun e => μ (eA e.val.fst) = some (eB e.val.snd), Finset.filter_subset _ S,
    ?_, galvinOrientation_kernel_absorb eA eB rfl rfl hmem_propPref hmem_recvPref hIR hNoBlock⟩
  intro e₁ he₁ e₂ he₂
  by_contra hne_f
  have h' := of_decide_eq_true (Bool.eq_true_of_not_eq_false hne_f)
  have hμ1 : μ (eA e₁.val.fst) = some (eB e₁.val.snd) := (Finset.mem_filter.1 he₁).right
  have hμ2 : μ (eA e₂.val.fst) = some (eB e₂.val.snd) := (Finset.mem_filter.1 he₂).right
  rcases h'.right with ⟨hfst, _⟩ | ⟨hsnd, _⟩
  · rw [hfst] at hμ1
    exact h'.left (Subtype.ext (Prod.ext hfst
      (eB.injective (Option.some_injective _ (hμ1.symm.trans hμ2)))))
  · have h1s := μ.eq_some_iff.2 hμ1
    have h2s := μ.eq_some_iff.2 hμ2
    rw [hsnd] at h1s
    exact h'.left (Subtype.ext (Prod.ext
      (eA.injective (Option.some_injective _ (h1s.symm.trans h2s))) hsnd))

private lemma galvinOrientation_arcOutdeg_lt {A B : Type u} [DecidableEq A] [DecidableEq B]
    {E : Finset (A × B)} {Δ : ℕ} {col : A × B → ℕ}
    (hcol_lt : ∀ e ∈ E, col e < Δ)
    (hcol_prop : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂)
    (e : {e // e ∈ E}) :
    (galvinOrientation E col hcol_prop).arcOutdeg e + 1 ≤ Δ := by
  classical
  let Nout : Finset {e // e ∈ E} :=
    Finset.univ.filter fun e' => (galvinOrientation E col hcol_prop).arc e e' = true
  have hinj : Set.InjOn (fun e' : {e // e ∈ E} => col e'.val) Nout := fun e₁ he₁ e₂ he₂ hcEq => by
    dsimp only at hcEq
    have h1 := of_decide_eq_true (Finset.mem_filter.1 (Finset.mem_coe.1 he₁)).right
    have h2 := of_decide_eq_true (Finset.mem_filter.1 (Finset.mem_coe.1 he₂)).right
    rcases h1.right with ⟨hf1, _⟩ | ⟨hs1, _⟩ <;> rcases h2.right with ⟨hf2, _⟩ | ⟨hs2, _⟩
    · exact by_contra fun hne => hcol_prop e₁.val e₁.property e₂.val e₂.property
        (fun h => hne (Subtype.ext h)) (Or.inl (hf1.symm.trans hf2)) hcEq
    · omega
    · omega
    · exact by_contra fun hne => hcol_prop e₁.val e₁.property e₂.val e₂.property
        (fun h => hne (Subtype.ext h)) (Or.inr (hs1.symm.trans hs2)) hcEq
  have himg_sub : Nout.image (fun e' : {e // e ∈ E} => col e'.val) ⊆
      (Finset.range Δ).erase (col e.val) := fun _ hk => by
    obtain ⟨e', he'N, rfl⟩ := Finset.mem_image.1 hk
    have h' := of_decide_eq_true (Finset.mem_filter.1 he'N).right
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_range.2 (hcol_lt e'.val e'.property)⟩
    rcases h'.right with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hmem_range : col e.val ∈ Finset.range Δ := Finset.mem_range.2 (hcol_lt e.val e.property)
  have hcard_eq : (Nout.image fun e' : {e // e ∈ E} => col e'.val).card =
      (galvinOrientation E col hcol_prop).arcOutdeg e :=
    Finset.card_image_of_injOn hinj
  have hrange_card : (Finset.range Δ).card = Δ := Finset.card_range Δ
  finset_card

/-- Galvin's bipartite list edge-coloring theorem (`[Galvin1995]`) on `E : Finset (A × B)`. -/
theorem galvin_bipartite_list_edgeColoring {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {α : Type*} [Nonempty α]
    (E : Finset (A × B)) (L : A × B → Finset α)
    (hL : ∀ e ∈ E, bipMaxDegree E ≤ (L e).card) :
    ∃ c : A × B → α, (∀ e ∈ E, c e ∈ L e) ∧
      ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → c e₁ ≠ c e₂ := by
  classical
  obtain ⟨col, hcol_lt, hcol_prop⟩ := konig_bipartite_edgeColoring E
  let D := galvinOrientation E col hcol_prop
  obtain ⟨c_sub, hc_mem, hc_adj⟩ :=
    (isSizeChoosable_of_isKernelPerfect D
        (galvinOrientation_isKernelPerfect hcol_lt hcol_prop)).exists_listColoring
      (fun e : {e // e ∈ E} => L e.val)
      fun e => (galvinOrientation_arcOutdeg_lt hcol_lt hcol_prop e).trans (hL e.val e.property)
  refine ⟨fun e => if he : e ∈ E then c_sub ⟨e, he⟩ else ‹Nonempty α›.some,
    fun e he => by simp [he, hc_mem ⟨e, he⟩], fun e₁ he₁ e₂ he₂ hne hsh => ?_⟩
  simp only [he₁, he₂, ↓reduceDIte]
  exact hc_adj ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ⟨fun h => hne (congrArg Subtype.val h), hsh⟩

private lemma bipMaxDegree_le_of_mapsTo {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {E : Finset (A × B)} {d : ℕ}
    (hA : ∀ a : A, ∃ T : Finset B, T.card ≤ d ∧ ∀ p ∈ E, p.fst = a → p.snd ∈ T)
    (hB : ∀ b : B, ∃ T : Finset A, T.card ≤ d ∧ ∀ p ∈ E, p.snd = b → p.fst ∈ T) :
    bipMaxDegree E ≤ d := by
  refine max_le (Finset.sup_le fun a _ => ?_) (Finset.sup_le fun b _ => ?_)
  · obtain ⟨T, hTd, hmaps⟩ := hA a
    exact (Finset.card_le_card_of_injOn Prod.snd
      (fun p hp => hmaps p (Finset.mem_filter.1 hp).left (Finset.mem_filter.1 hp).right)
      (fun _ h1 _ h2 hs => Prod.ext
        ((Finset.mem_filter.1 h1).right.trans (Finset.mem_filter.1 h2).right.symm) hs)).trans hTd
  · obtain ⟨T, hTd, hmaps⟩ := hB b
    exact (Finset.card_le_card_of_injOn Prod.fst
      (fun p hp => hmaps p (Finset.mem_filter.1 hp).left (Finset.mem_filter.1 hp).right)
      (fun _ h1 _ h2 hf => Prod.ext hf
        ((Finset.mem_filter.1 h1).right.trans (Finset.mem_filter.1 h2).right.symm))).trans hTd

private lemma exists_bipartite_edge_pair {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (part : G.Coloring (Fin 2))
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    ∃ p ∈ (Finset.univ.filter fun p : V × V => G.Adj p.fst p.snd ∧ part p.fst = 0),
      s(p.fst, p.snd) = e := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.1 he
    have hne : part u ≠ part v := part.valid hadj
    by_cases hu0 : part u = 0
    · exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, hu0⟩, rfl⟩
    · refine ⟨(v, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj.symm, Fin.ext ?_⟩, Sym2.eq_swap⟩
      have hne' : (part u).val ≠ (part v).val := fun h => hne (Fin.ext h)
      have hu0' : (part u).val ≠ 0 := fun h => hu0 (Fin.ext h)
      have := (part u).isLt
      have := (part v).isLt
      change (part v).val = 0
      omega

/-- Galvin's theorem (`ch'(G) = Δ(G)`, `[Galvin1995]`) on every finite bipartite `SimpleGraph V`. -/
theorem galvin_simpleGraph_edgeChoosable_maxDegree {V : Type u} [Fintype V]
    {α : Type*} [Nonempty α] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbip : G.IsBipartite) (L : Sym2 V → Finset α)
    (hL : ∀ e ∈ G.edgeFinset, G.maxDegree ≤ (L e).card) :
    ∃ c : Sym2 V → α, (∀ e ∈ G.edgeFinset, c e ∈ L e) ∧
      ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset,
        e₁ ≠ e₂ → (∃ v : V, v ∈ e₁ ∧ v ∈ e₂) → c e₁ ≠ c e₂ := by
  classical
  obtain ⟨part⟩ := hbip
  let E : Finset (V × V) := Finset.univ.filter fun p => G.Adj p.fst p.snd ∧ part p.fst = 0
  have hpart_snd (p) (hp : p ∈ E) : part p.snd = 1 := by
    have hne := part.valid (Finset.mem_filter.1 hp).right.left
    have hp0 := (Finset.mem_filter.1 hp).right.right
    omega
  have hdeg (v : V) : (G.neighborFinset v).card ≤ G.maxDegree :=
    (G.card_neighborFinset_eq_degree v).trans_le (G.degree_le_maxDegree v)
  have hmax_le : bipMaxDegree E ≤ G.maxDegree :=
    bipMaxDegree_le_of_mapsTo
      (fun a => ⟨G.neighborFinset a, hdeg a, fun p hp hpa =>
        (G.mem_neighborFinset a p.snd).2 (hpa ▸ (Finset.mem_filter.1 hp).right.left)⟩)
      (fun b => ⟨G.neighborFinset b, hdeg b, fun p hp hpb =>
        (G.mem_neighborFinset b p.fst).2 (hpb ▸ (Finset.mem_filter.1 hp).right.left.symm)⟩)
  obtain ⟨c_pair, hc_mem, hc_prop⟩ :=
    galvin_bipartite_list_edgeColoring E (fun p => L s(p.fst, p.snd)) fun p hp =>
      hmax_le.trans (hL s(p.fst, p.snd) (G.mem_edgeFinset.2 (Finset.mem_filter.1 hp).right.left))
  let c : Sym2 V → α := fun e =>
    if he : e ∈ G.edgeFinset then c_pair (exists_bipartite_edge_pair part he).choose
    else ‹Nonempty α›.some
  refine ⟨c, fun e he => ?_, fun e₁ he₁ e₂ he₂ hne ⟨v, hv₁, hv₂⟩ => ?_⟩
  · have ⟨hpE, hps⟩ := (exists_bipartite_edge_pair part he).choose_spec
    simpa only [c, he, ↓reduceDIte, hps] using hc_mem _ hpE
  · simp only [c, he₁, he₂, ↓reduceDIte]
    set p₁ := (exists_bipartite_edge_pair part he₁).choose
    set p₂ := (exists_bipartite_edge_pair part he₂).choose
    have hp₁_spec : p₁ ∈ E ∧ s(p₁.fst, p₁.snd) = e₁ :=
      (exists_bipartite_edge_pair part he₁).choose_spec
    have hp₂_spec : p₂ ∈ E ∧ s(p₂.fst, p₂.snd) = e₂ :=
      (exists_bipartite_edge_pair part he₂).choose_spec
    have hp_ne : p₁ ≠ p₂ := fun h => hne (hp₁_spec.right.symm.trans (by rw [h, hp₂_spec.right]))
    rw [← hp₁_spec.right, Sym2.mem_iff] at hv₁
    rw [← hp₂_spec.right, Sym2.mem_iff] at hv₂
    have hsh : p₁.fst = p₂.fst ∨ p₁.snd = p₂.snd := by
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
      · exact Or.inl h
      · exact absurd (((Finset.mem_filter.1 hp₁_spec.left).right.right).symm.trans
          (h ▸ hpart_snd p₂ hp₂_spec.left)) (by decide)
      · exact absurd (((Finset.mem_filter.1 hp₂_spec.left).right.right).symm.trans
          (h.symm ▸ hpart_snd p₁ hp₁_spec.left)) (by decide)
      · exact Or.inr h
    exact hc_prop p₁ hp₁_spec.left p₂ hp₂_spec.left hp_ne hsh

/-- Dinitz's conjecture (`[Galvin1995]`): every `n × n` array of lists of size `≥ n` admits a
Latin-square transversal. -/
theorem dinitz_list_latin_square {α : Type*} (n : ℕ)
    (L : Fin n → Fin n → Finset α) (hL : ∀ i j : Fin n, n ≤ (L i j).card) :
    ∃ M : Fin n → Fin n → α,
      (∀ i j : Fin n, M i j ∈ L i j) ∧
      (∀ (i j₁ j₂ : Fin n), j₁ ≠ j₂ → M i j₁ ≠ M i j₂) ∧
      (∀ (i₁ i₂ j : Fin n), i₁ ≠ i₂ → M i₁ j ≠ M i₂ j) := by
  classical
  rcases n with _ | n
  · exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · have : Nonempty α := ⟨(Finset.card_pos.1 (lt_of_lt_of_le (Nat.succ_pos n) (hL 0 0))).choose⟩
    let E : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ
    have hmax : bipMaxDegree E ≤ n + 1 :=
      bipMaxDegree_le_of_mapsTo
        (fun _ => ⟨Finset.univ, by simp, fun _ _ _ => Finset.mem_univ _⟩)
        (fun _ => ⟨Finset.univ, by simp, fun _ _ _ => Finset.mem_univ _⟩)
    obtain ⟨c, hcmem, hcprop⟩ :=
      galvin_bipartite_list_edgeColoring E (fun p => L p.fst p.snd) fun p _ =>
        hmax.trans (hL p.fst p.snd)
    exact ⟨fun i j => c (i, j), fun i j => hcmem (i, j) (Finset.mem_univ _),
      fun i j₁ j₂ hne => hcprop (i, j₁) (Finset.mem_univ _) (i, j₂) (Finset.mem_univ _)
        (fun h => hne (congrArg Prod.snd h)) (Or.inl rfl),
      fun i₁ i₂ j hne => hcprop (i₁, j) (Finset.mem_univ _) (i₂, j) (Finset.mem_univ _)
        (fun h => hne (congrArg Prod.fst h)) (Or.inr rfl)⟩

end Cslib.Combinatorics.Choosability
