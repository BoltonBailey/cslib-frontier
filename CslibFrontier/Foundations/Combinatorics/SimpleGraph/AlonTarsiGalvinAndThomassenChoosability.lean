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
  refine ⟨fun ⟨_, _, hf⟩ => (by simpa using List.find?_some hf : P x ∧ _).1, fun hx => ?_⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome (p := fun y => decide (P y ∧ f y = f x)) |>.2
      ⟨x, List.mem_finRange x, by simpa using hx⟩)
  have ⟨hyP, hyf⟩ : P y ∧ f y = f x := by simpa using List.find?_some hy
  exact ⟨f x, hf_mem x hx, hf_inj y x hyP hx hyf ▸ hy⟩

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
    have ⟨hne, hd⟩ := of_decide_eq_true h
    simp only [decide_eq_false_iff_not, not_and]
    intro _ hc
    rcases hd with ⟨hf1, _⟩ | ⟨hs1, _⟩ <;> rcases hc with ⟨hf2, _⟩ | ⟨hs2, _⟩
    · omega
    · exact hne (Subtype.ext (Prod.ext hf1 hs2.symm))
    · exact hne (Subtype.ext (Prod.ext hf2.symm hs1))
    · omega
  adj_iff_arc e₁ e₂ := by
    simp only [decide_eq_true_eq, bipLineGraph]
    refine ⟨fun ⟨hne, hsh⟩ => ?_, by grind⟩
    have hcne := hcol_prop _ e₁.property _ e₂.property (fun h => hne (Subtype.ext h)) hsh
    grind

private lemma galvin_partner_arc {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {E : Finset (A × B)} {col : A × B → ℕ}
    {hcol_prop : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
      (e₁.fst = e₂.fst ∨ e₁.snd = e₂.snd) → col e₁ ≠ col e₂}
    {S : Finset {e // e ∈ E}} {eA : A ≃ Fin (Fintype.card A)} {eB : B ≃ Fin (Fintype.card B)}
    {μ : Cslib.Algorithms.Lean.StableMatching.PartialMatching (Fintype.card A) (Fintype.card B)}
    {m : ℕ} {cs : List ℕ} {R : ℕ → ℕ → Prop} (hpw : cs.Pairwise R)
    {P : Fin m → Prop} [DecidablePred P] {f : Fin m → ℕ} {x₁ x₂ : Fin m}
    (hx₁ : x₁ ∈ galvinPrefList cs P f) (hx₂ : x₂ ∈ galvinPrefList cs P f)
    (hlt : (galvinPrefList cs P f).idxOf x₁ < (galvinPrefList cs P f).idxOf x₂)
    {p : Fin (Fintype.card A)} {r : Fin (Fintype.card B)} {e : {e // e ∈ E}}
    (hmem : (eA.symm p, eB.symm r) ∈ S.image Subtype.val) (hμ : μ p = some r)
    (harc : R (f x₁) (f x₂) →
      (e.val.fst = eA.symm p ∧ col e.val < col (eA.symm p, eB.symm r)) ∨
      (e.val.snd = eB.symm r ∧ col (eA.symm p, eB.symm r) < col e.val)) :
    ∃ e' ∈ S.filter (fun e => μ (eA e.val.fst) = some (eB e.val.snd)),
      (galvinOrientation E col hcol_prop).arc e e' = true := by
  obtain ⟨e', he'S, he'val⟩ := Finset.mem_image.1 hmem
  have hpw_fm : (galvinPrefList cs P f).Pairwise fun a b => R (f a) (f b) :=
    hpw.filterMap _ fun c₁ c₂ hR a ha b hb => by
      have ⟨_, ha⟩ : P a ∧ f a = c₁ := by simpa using List.find?_some ha
      have ⟨_, hb⟩ : P b ∧ f b = c₂ := by simpa using List.find?_some hb
      exact ha.symm ▸ hb.symm ▸ hR
  have hR : R (f x₁) (f x₂) := by
    simpa only [List.getElem_idxOf] using List.pairwise_iff_getElem.1 hpw_fm _ _
      (List.idxOf_lt_length_of_mem hx₁) (List.idxOf_lt_length_of_mem hx₂) hlt
  have := harc hR
  exact ⟨e', Finset.mem_filter.2 ⟨he'S, by simp [he'val, hμ]⟩,
    decide_eq_true ⟨by grind, by grind⟩⟩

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
  have hkp : D.IsKernelPerfect := fun S => by
    let ES : Finset (A × B) := S.image Subtype.val
    have hES_sub : ES ⊆ E := Finset.image_subset_iff.2 fun e _ => e.property
    let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
    let eB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
    let I : Cslib.Algorithms.Lean.StableMatching.IncompleteInstance
        (Fintype.card A) (Fintype.card B) :=
      { propPref := fun p => galvinPrefList (List.range (bipMaxDegree E)).reverse
          (fun r => (eA.symm p, eB.symm r) ∈ ES) (fun r => col (eA.symm p, eB.symm r))
        recvPref := fun r => galvinPrefList (List.range (bipMaxDegree E))
          (fun p => (eA.symm p, eB.symm r) ∈ ES) (fun p => col (eA.symm p, eB.symm r)) }
    have hmem_prop (p r) : r ∈ I.propPref p ↔ (eA.symm p, eB.symm r) ∈ ES :=
      mem_galvinPrefList_iff (P := fun r => (eA.symm p, eB.symm r) ∈ ES)
        (f := fun r => col (eA.symm p, eB.symm r)) (fun _ h => by simp [hcol_lt _ (hES_sub h)])
        (fun _ _ h1 h2 hc => by_contra fun hne => hcol_prop _ (hES_sub h1) _ (hES_sub h2)
          (by grind [eB.symm.injective]) (Or.inl rfl) hc) r
    have hmem_recv (r p) : p ∈ I.recvPref r ↔ (eA.symm p, eB.symm r) ∈ ES :=
      mem_galvinPrefList_iff (P := fun p => (eA.symm p, eB.symm r) ∈ ES)
        (f := fun p => col (eA.symm p, eB.symm r)) (fun _ h => by simp [hcol_lt _ (hES_sub h)])
        (fun _ _ h1 h2 hc => by_contra fun hne => hcol_prop _ (hES_sub h1) _ (hES_sub h2)
          (by grind [eA.symm.injective]) (Or.inr rfl) hc) p
    obtain ⟨μ, hIR, hNoBlock⟩ := I.exists_isStable
    refine ⟨S.filter fun e => μ (eA e.val.fst) = some (eB e.val.snd), Finset.filter_subset _ S,
      fun e₁ he₁ e₂ he₂ => by_contra fun h => ?_, fun e heS heK => ?_⟩
    · have ⟨hne, hdir⟩ := of_decide_eq_true (Bool.eq_true_of_not_eq_false h)
      rcases hdir with ⟨hf, _⟩ | ⟨hs, _⟩
      · exact hne (Subtype.ext (Prod.ext hf
          (by grind [(Finset.mem_filter.1 he₁).2, (Finset.mem_filter.1 he₂).2, eB.injective])))
      · exact hne (Subtype.ext (Prod.ext (by grind [μ.eq_some_iff.2 (Finset.mem_filter.1 he₁).2,
          μ.eq_some_iff.2 (Finset.mem_filter.1 he₂).2, eA.injective]) hs))
    · let p := eA e.val.fst
      let r := eB e.val.snd
      have hμne : μ p ≠ some r := fun h => heK (Finset.mem_filter.2 ⟨heS, h⟩)
      have heES : (eA.symm p, eB.symm r) ∈ ES := by
        simpa only [p, r, Equiv.symm_apply_apply, Prod.mk.eta] using
          Finset.mem_image_of_mem Subtype.val heS
      have hrP := (hmem_prop p r).2 heES
      have hpR := (hmem_recv r p).2 heES
      rcases not_and_or.1 (hNoBlock p r) with hple | hrle
      · cases hμp : μ p with
        | none => exact ((hμp ▸ hple) ((I.propRank_some_lt_none_iff p r).2 hrP)).elim
        | some r' =>
          rw [hμp, not_lt] at hple
          exact galvin_partner_arc (List.pairwise_reverse.2 List.pairwise_lt_range)
            (hIR p r' hμp).1 hrP
            (lt_of_le_of_ne hple fun h => hμne (hμp.trans (I.eq_of_propRank_eq hrP h.symm)))
            ((hmem_prop p r').1 (hIR p r' hμp).1) hμp fun h =>
              Or.inl ⟨by simp [p], by simpa [p, r] using h⟩
      · cases hμr : μ.symm r with
        | none => exact ((hμr ▸ hrle) ((I.recvRank_some_lt_none_iff r p).2 hpR)).elim
        | some p' =>
          have hμp' := μ.eq_some_iff.1 hμr
          rw [hμr, not_lt] at hrle
          exact galvin_partner_arc List.pairwise_lt_range (hIR p' r hμp').2 hpR
            (lt_of_le_of_ne hrle fun h =>
              hμne ((Option.some.inj (I.eq_of_recvRank_eq hpR h.symm)) ▸ hμp'))
            ((hmem_recv r p').1 (hIR p' r hμp').2) hμp' fun h =>
              Or.inr ⟨by simp [r], by simpa [p, r] using h⟩
  obtain ⟨c_sub, hc_mem, hc_adj⟩ := (isSizeChoosable_of_isKernelPerfect D hkp).exists_listColoring
      (fun e : {e // e ∈ E} => L e.val) fun e => by
    have hle := Finset.card_le_card_of_injOn (fun e' : {e // e ∈ E} => col e'.val)
      (s := Finset.univ.filter fun e' => D.arc e e' = true)
      (t := (Finset.range (bipMaxDegree E)).erase (col e.val))
      (fun e' he' => Finset.mem_erase.2 ⟨by
          have := of_decide_eq_true (Finset.mem_filter.1 he').2
          grind,
        Finset.mem_range.2 (hcol_lt _ e'.property)⟩)
      (fun e₁ h1 e₂ h2 hc => by_contra fun hne => hcol_prop _ e₁.property _ e₂.property
        (fun h => hne (Subtype.ext h)) (by
          have ⟨_, d1⟩ := of_decide_eq_true (Finset.mem_filter.1 (Finset.mem_coe.1 h1)).2
          have ⟨_, d2⟩ := of_decide_eq_true (Finset.mem_filter.1 (Finset.mem_coe.1 h2)).2
          grind) hc)
    have := Finset.card_erase_add_one (Finset.mem_range.2 (hcol_lt _ e.property))
    have := Finset.card_range (bipMaxDegree E)
    have := hL e.val e.property
    grind [GraphOrientation.arcOutdeg]
  exact ⟨fun e => if he : e ∈ E then c_sub ⟨e, he⟩ else ‹Nonempty α›.some,
    fun e he => by simp [he, hc_mem ⟨e, he⟩], fun e₁ he₁ e₂ he₂ hne hsh => by
      simpa only [he₁, he₂, ↓reduceDIte] using
        hc_adj ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ⟨fun h => hne (congrArg Subtype.val h), hsh⟩⟩

private lemma bipMaxDegree_le_of_mapsTo {A B : Type u} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {E : Finset (A × B)} {d : ℕ}
    (hA : ∀ a : A, ∃ T : Finset B, T.card ≤ d ∧ ∀ p ∈ E, p.fst = a → p.snd ∈ T)
    (hB : ∀ b : B, ∃ T : Finset A, T.card ≤ d ∧ ∀ p ∈ E, p.snd = b → p.fst ∈ T) :
    bipMaxDegree E ≤ d :=
  max_le
    (Finset.sup_le fun a _ => let ⟨_, hTd, hm⟩ := hA a
      (Finset.card_le_card_of_injOn Prod.snd (fun p hp => by grind)
        fun _ _ _ _ _ => by grind).trans hTd)
    (Finset.sup_le fun b _ => let ⟨_, hTd, hm⟩ := hB b
      (Finset.card_le_card_of_injOn Prod.fst (fun p hp => by grind)
        fun _ _ _ _ _ => by grind).trans hTd)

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
  let E : Finset (V × V) := Finset.univ.filter fun p => G.Adj p.1 p.2 ∧ part p.1 = 0
  have hrep {e} (he : e ∈ G.edgeFinset) : ∃ p ∈ E, s(p.1, p.2) = e := by
    induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.1 he
    match hu : part u, hv : part v with
    | 0, _ => exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, hu⟩, rfl⟩
    | 1, 0 => exact ⟨(v, u), Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj.symm, hv⟩, Sym2.eq_swap⟩
    | 1, 1 => exact absurd (hu.trans hv.symm) (part.valid hadj)
  have hmax_le : bipMaxDegree E ≤ G.maxDegree := bipMaxDegree_le_of_mapsTo
    (fun a => ⟨G.neighborFinset a, G.card_neighborFinset_eq_degree a ▸ G.degree_le_maxDegree a,
      fun p hp hpa => (G.mem_neighborFinset a p.2).2 (hpa ▸ (Finset.mem_filter.1 hp).2.1)⟩)
    (fun b => ⟨G.neighborFinset b, G.card_neighborFinset_eq_degree b ▸ G.degree_le_maxDegree b,
      fun p hp hpb => (G.mem_neighborFinset b p.1).2 (hpb ▸ (Finset.mem_filter.1 hp).2.1.symm)⟩)
  obtain ⟨c_pair, hc_mem, hc_prop⟩ :=
    galvin_bipartite_list_edgeColoring E (fun p => L s(p.1, p.2)) fun p hp =>
      hmax_le.trans (hL s(p.1, p.2) (G.mem_edgeFinset.2 (Finset.mem_filter.1 hp).2.1))
  refine ⟨fun e => if he : e ∈ G.edgeFinset then c_pair (hrep he).choose else ‹Nonempty α›.some,
    fun e he => by
      simpa only [he, ↓reduceDIte, (hrep he).choose_spec.2] using hc_mem _ (hrep he).choose_spec.1,
    fun e₁ he₁ e₂ he₂ hne ⟨v, hv₁, hv₂⟩ => ?_⟩
  have ⟨hp₁, hs₁⟩ := (hrep he₁).choose_spec
  have ⟨hp₂, hs₂⟩ := (hrep he₂).choose_spec
  simpa only [he₁, he₂, ↓reduceDIte] using hc_prop _ hp₁ _ hp₂
    (fun h => hne (hs₁.symm.trans (h ▸ hs₂)))
    (by grind [part.valid (Finset.mem_filter.1 hp₁).2.1, part.valid (Finset.mem_filter.1 hp₂).2.1])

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
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · have : Nonempty α :=
      ⟨(Finset.card_pos.1 (Nat.lt_of_lt_of_le (Nat.succ_pos n) (hL 0 0))).choose⟩
    have hmax : bipMaxDegree (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))) ≤ n + 1 :=
      bipMaxDegree_le_of_mapsTo (fun _ => ⟨Finset.univ, by simp⟩) (fun _ => ⟨Finset.univ, by simp⟩)
    obtain ⟨c, hm, hp⟩ := galvin_bipartite_list_edgeColoring Finset.univ (fun p => L p.1 p.2)
      fun p _ => hmax.trans (hL p.1 p.2)
    exact ⟨fun i j => c (i, j), fun i j => hm _ (by simp),
      fun i j₁ j₂ h => hp _ (by simp) _ (by simp) (by simp [h]) (Or.inl rfl),
      fun i₁ i₂ j h => hp _ (by simp) _ (by simp) (by simp [h]) (Or.inr rfl)⟩

end Cslib.Combinatorics.Choosability
