/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.CleanDiff
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-gate raw approximation, vertex restriction, and probabilistic tail wrappers

This module builds the single-gate and single-step operations for the bottom-up constant-depth
circuit approximation of `k`-clique ([Rossman2008]):

1. **Probabilistic tail wrappers**:
   * `bernProb_cleanBatch_not_goodOn_le`: combines paired Janson, extended Janson, and heavy
     witness bounds into one bound on `Pr[¬b.GoodOn G E_X]`.
   * `bernExpect_not_isSpread_restrictPosDNF_le`: union bound of `shrink_extSum_bad_prob_le`
     over all `T` of size `≤ r`.
   * `bernProb_posDNF_eval_le`, `bernExpect_plant_posDNF_eval_le`, and
     `bernExpect_plant_highPotential_le`: unplanted and planted weight-to-probability wrappers.
2. **Unshrunk gate combination (`approxAndRaw`)**: merges a list of well-formed `SignedPairDNF`
   children of an `AND` gate via `diffExpand` (only on children with nonempty negative guards),
   `posBranch`, and `cleanDiff`, producing a raw `PairDNF` (allowing `∅ ∈ dom`) with exact
   soundness/completeness outside explicit truncation/batch events and prefix `Small k` witnesses.
3. **Vertex-subsampling restriction (`restrictRawPairDNF`)**: restricts a raw `PairDNF` from `U`
   to `U' ⊆ U` given exterior edges `G_step ⊆ cliqueEdges U \ cliqueEdges U'`, merging colliding
   fibers and `∅`-restrictions via `posBranch` and `diffExpand` to restore strict
   `PairDNF.WellFormed` (nonempty terms, spread `γ_next`, width `r_next`) and `SmallOn`.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.RawPairDNF.WellFormed`, `ChildSmallOrLit`.
* `Cslib.Circuits.Boolean.RossmanClique.approxAndRaw`.
* `Cslib.Circuits.Boolean.RossmanClique.restrictRawPairDNF`.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.bernProb_cleanBatch_not_goodOn_le`.
* `Cslib.Circuits.Boolean.RossmanClique.bernExpect_not_isSpread_restrictPosDNF_le`.
* `Cslib.Circuits.Boolean.RossmanClique.approxAndRaw_wellFormed`, `approxAndRaw_eval_iff`,
  `approxAndRaw_smallOn`.
* `Cslib.Circuits.Boolean.RossmanClique.restrictRawPairDNF_wellFormed`,
  `restrictRawPairDNF_eval_eq`, `restrictRawSigned_eval_eq`, `restrictRawPairDNF_smallOn`.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset

variable {n : ℕ}

/-! ### Section 1: Counting, `RawPairDNF`, and probabilistic tail wrappers -/

/-- Well-formedness of a raw `PairDNF` prior to vertex-subsampling restriction: `dom` may contain
`∅`, while every term has size `≤ r` inside `V` and every negative guard is `BoundedIn V r`. -/
@[expose] def RawPairDNF.WellFormed (V : Finset (Edge n)) (p M_dom M_neg : ℝ) (r : ℕ)
    (F : PairDNF n) : Prop :=
  (∀ A ∈ F.dom, A.card ≤ r ∧ A ⊆ V) ∧ IsSpread p M_dom F.dom ∧
    ∀ A ∈ F.dom, (F.neg A).BoundedIn V r ∧ IsSpread p M_neg (F.neg A) ∧
      ∀ B ∈ F.neg A, Disjoint B A

open scoped Classical in
/-- Combined failure probability bound for a valid `CleanBatch` evaluated on `(G, E_X)`. -/
theorem bernProb_cleanBatch_not_goodOn_le {U : Finset (Fin n)} {V E_X : Finset (Edge n)}
    {p γ τ θ : ℝ} {rPos rNeg : ℕ} {thresh : ℕ → ℝ} {b : CleanBatch n}
    (hVU : V ⊆ cliqueEdges U)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hth_nn : ∀ t, 0 ≤ thresh t)
    (hb : b.Valid V p γ τ rPos rNeg thresh)
    (hμ_pos : 0 < (b.petals.card : ℝ) * p ^ b.petalSize)
    (hμ_inv : 1 ≤ θ * ((b.petals.card : ℝ) * p ^ b.petalSize))
    (hM_ratio : thresh (b.core.card + 1) ≤ θ * ((b.petals.card : ℝ) * p ^ b.petalSize))
    (hγθ : γ * τ⁻¹ ^ rPos ≤ θ) (hτθ : τ ≤ θ)
    (m : ℕ) :
    bernProb (cliqueEdges U) p (fun G => ¬b.GoodOn G E_X) ≤
      2 * Real.exp (-((b.petals.card : ℝ) * p ^ b.petalSize) /
          (8 * (1 + (2 : ℝ) ^ b.petalSize * thresh (b.core.card + 1)))) +
        ((2 : ℝ) ^ (2 * (m * (b.petalSize + rNeg) + E_X.card) + 4) * θ) ^ m +
        ((V.card + 1 : ℝ) ^ rNeg) *
          Real.exp (-(τ * ((b.petals.card : ℝ) * p ^ b.petalSize)) /
            (8 * (1 + (2 : ℝ) ^ b.petalSize * thresh (b.core.card + 1)))) := by
  set μ : ℝ := (b.petals.card : ℝ) * p ^ b.petalSize
  set M_lo : ℝ := thresh (b.core.card + 1)
  have hM0 : 0 ≤ M_lo := hth_nn _
  have hγ_cur_le : γ * τ⁻¹ ^ (rPos - (b.core.card + 1)) ≤ θ :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ((one_le_inv₀ hτ0).mpr hτ1) (Nat.sub_le _ _)) hγ0).trans hγθ
  have hpet := hb.petals_props
  have hBs : ∀ P ∈ b.petals, P ⊆ cliqueEdges U := fun P hP => (hpet P hP).2.1.trans hVU
  have he : ∀ P ∈ b.petals, P.card = b.petalSize := fun P hP => (hpet P hP).1
  let P₁ : Finset (Edge n) → Prop := fun G =>
    ¬(heavyTerms b.petals b.petalNeg τ).eval (G ∪ E_X) ∧
      ∀ P ∈ b.petals, ¬(P ⊆ G ∧ ¬(b.petalNeg P).eval (G ∪ E_X))
  let P₂ : Finset (Edge n) → Prop := fun G => ∀ P ∈ b.petals, ¬P ⊆ G
  let P₃ : Finset (Edge n) → Prop := fun G =>
    ∃ B₀ ∈ b.heavy, ∀ P ∈ b.petals, B₀ ∈ b.petalNeg P → ¬P ⊆ G
  have hsplit : bernProb (cliqueEdges U) p (fun G => ¬b.GoodOn G E_X) ≤
      bernProb (cliqueEdges U) p P₁ + bernProb (cliqueEdges U) p P₂ +
        bernProb (cliqueEdges U) p P₃ := by
    have h1 := bernProb_mono hp0 hp1 (s := cliqueEdges U) (P := fun G => ¬b.GoodOn G E_X)
      (Q := fun G => P₁ G ∨ P₂ G ∨ P₃ G) fun G _ hng => by
        unfold CleanBatch.GoodOn at hng
        rw [hb.heavy_eq] at hng
        by_contra h
        dsimp only [P₁, P₂, P₃] at h
        push Not at h
        refine hng ⟨h.1, h.2.1, fun B₀ hB₀ => h.2.2 B₀ (hb.heavy_eq ▸ hB₀)⟩
    linarith [bernProb_or_le (cliqueEdges U) hp0 hp1 P₁ (fun G => P₂ G ∨ P₃ G),
      bernProb_or_le (cliqueEdges U) hp0 hp1 P₂ P₃]
  have hB1 := bernProb_pairJanson_bad_le (E_X := E_X) hp0 hp1 (by positivity)
    (hγ_cur_le.trans hθ1) hM0 hτ0.le hθ0 hμ_pos hBs he (fun P hP B₀ hB₀ =>
      let hBv := (hpet P hP).2.2.2.2.1 B₀ hB₀
      ⟨hBv.2.2.trans hVU, hBv.2.1,
        disjoint_of_subset_right subset_union_right ((hpet P hP).2.2.2.2.2.2 B₀ hB₀)⟩)
    (fun P hP => (hpet P hP).2.2.2.2.2.1) hb.petals_lo_spread hμ_inv hM_ratio hγ_cur_le hτθ m
  have hB2 := (bernProb_mono hp0 hp1 (P := P₂) fun G _ hG => by
      rw [filter_eq_empty_iff.mpr hG, card_empty, Nat.cast_zero]
      linarith).trans (bernProb_uniform_petal_le_half hp0 hp1 hM0 hBs he hb.petals_lo_spread)
  have hB3 : bernProb (cliqueEdges U) p P₃ ≤
      ((V.card + 1 : ℝ) ^ rNeg) *
        Real.exp (-(τ * μ) / (8 * (1 + (2 : ℝ) ^ b.petalSize * M_lo))) := by
    refine ((bernProb_exists_le b.heavy (cliqueEdges U) hp0 hp1 _).trans
      (sum_le_sum fun B₀ hB₀ => bernProb_heavy_witness_bad_le hp0 hp1 hM0 hBs he
        hb.petals_lo_spread (hb.heavy_eq ▸ hB₀))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact_mod_cast (card_le_card (t := V.powerset.filter fun A : Finset (Edge n) => A.card ≤ rNeg)
      fun B₀ hB₀ => by
        obtain ⟨P, hP, hB₀P⟩ := mem_biUnion.mp (mem_filter.mp (hb.heavy_eq ▸ hB₀)).1
        exact mem_filter.mpr
          ⟨mem_powerset.mpr ((hpet P hP).2.2.2.2.1 B₀ hB₀P).2.2,
            ((hpet P hP).2.2.2.2.1 B₀ hB₀P).2.1⟩).trans
      ((card_filter_powerset_card_le_eq_sum_choose V rNeg).trans_le
        (Cslib.sum_range_choose_le_add_one_pow V.card rNeg))
  linarith

open scoped Classical in
/-- Union bound of the vertex-subsampling shrink lemma over all candidate cores `T` of size `≤ r`.
Automatically handles `T.card ≥ r` (`extSum = 0`) and `¬verts T ⊆ U'` (`extSum = 0`). -/
theorem bernExpect_not_isSpread_restrictPosDNF_le {U : Finset (Fin n)} {p q M γ' : ℝ} {r : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hM0 : 0 ≤ M) (hγ' : 0 < γ')
    {D : PosDNF n} (hDV : ∀ A ∈ D, A.card ≤ r ∧ A ⊆ cliqueEdges U) (hs : IsSpread p M D)
    (m : ℕ) :
    bernExpect U q (fun U' => bernProb (cliqueEdges U) p (fun G =>
      ¬IsSpread p γ' (restrictPosDNF U' (G \ cliqueEdges U') D))) ≤
      (((cliqueEdges U).card + 1 : ℝ) ^ r) *
        (shrinkConst m r * (q * M + p * (1 + M)) / γ') ^ m := by
  set cands := (cliqueEdges U).powerset.filter fun T => T.card ≤ r
  have hcov : ∀ U' ⊆ U, ∀ G ⊆ cliqueEdges U,
      ¬IsSpread p γ' (restrictPosDNF U' (G \ cliqueEdges U') D) →
      ∃ T ∈ cands,
        verts T ⊆ U' ∧ γ' ≤ extSum p (restrictPosDNF U' (G \ cliqueEdges U') D) T := by
    intro U' hU'U G _ hns
    obtain ⟨T, hTgt⟩ : ∃ T, γ' < extSum p (restrictPosDNF U' (G \ cliqueEdges U') D) T := by
      simpa only [IsSpread, not_forall, not_le] using hns
    obtain ⟨A', hA'⟩ : ((restrictPosDNF U' (G \ cliqueEdges U') D).filter (T ⊂ ·)).Nonempty := by
      by_contra hemp
      rw [extSum, not_nonempty_iff_eq_empty.mp hemp, sum_empty] at hTgt
      linarith
    simp only [mem_filter, restrictPosDNF] at hA'
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'.1
    have hTU' : verts T ⊆ U' := subset_cliqueEdges_iff.mp (hA'.2.subset.trans inter_subset_right)
    exact ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (subset_cliqueEdges_iff.mpr (hTU'.trans hU'U)),
      (card_le_card (hA'.2.subset.trans inter_subset_left)).trans (hDV A (mem_filter.mp hA).1).1⟩,
      hTU', hTgt.le⟩
  refine ((bernExpect_le_bernExpect hq0 hq1 fun U' hU' =>
    (bernProb_mono hp0 hp1 (hcov U' hU')).trans
      (bernProb_exists_le cands (cliqueEdges U) hp0 hp1 _)).trans_eq
    (bernExpect_sum cands U q _)).trans ?_
  refine (sum_le_sum fun T hT => by
    simp only [cands, mem_filter, mem_powerset] at hT
    exact shrink_extSum_bad_prob_le hp0 hp1 hq0 hq1 hM0 hγ' hDV hs hT.1 hT.2 m).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by
    unfold shrinkConst
    positivity)
  exact_mod_cast (card_filter_powerset_card_le_eq_sum_choose (cliqueEdges U) r).trans_le
    (Cslib.sum_range_choose_le_add_one_pow _ r)

/-- Unplanted union bound: `Pr[D.eval G] ≤ weightSum p D` for `D` inside `cliqueEdges U`. -/
theorem bernProb_posDNF_eval_le {U : Finset (Fin n)} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {D : PosDNF n} (hDU : ∀ A ∈ D, A ⊆ cliqueEdges U) :
    bernProb (cliqueEdges U) p (fun G => D.eval G) ≤ weightSum p D :=
  (bernProb_exists_le D (cliqueEdges U) hp0 hp1 _).trans
    (sum_le_sum fun A hA => (bernProb_subset (hDU A hA) p).le)

/-- Planted union bound for high-potential witnesses (`Φ₀ ≤ potential k (F ∩ cliqueEdges X)`) over
a `PosDNF` `D` of width `≤ R` inside `cliqueEdges U`. -/
theorem bernExpect_plant_highPotential_le {U : Finset (Fin n)} {k R : ℕ} {β Φ₀ : ℝ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hβ : 0 ≤ β) (hkU : k ≤ U.card)
    (hU : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - β) ≤ (U.card : ℝ))
    {D : PosDNF n} (hD : ∀ F ∈ D, F.card ≤ R ∧ F ⊆ cliqueEdges U) :
    bernExpect (cliqueEdges U) ((n : ℝ) ^ (-cliqueAlpha k)) (fun G =>
      sliceProb U k fun X =>
        ∃ F ∈ D, F ⊆ G ∪ cliqueEdges X ∧ Φ₀ ≤ potential k (F ∩ cliqueEdges X)) ≤
      (2 : ℝ) ^ R * (2 * (k : ℝ)) ^ k * (n : ℝ) ^ (β * (k : ℝ) - Φ₀) *
        weightSum ((n : ℝ) ^ (-cliqueAlpha k)) D := by
  classical
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set p : ℝ := (n : ℝ) ^ (-cliqueAlpha k)
  have hp0 : 0 ≤ p := Real.rpow_nonneg (by positivity) _
  have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_one
    (neg_nonpos.mpr (cliqueAlpha_pos hk).le)
  refine ((bernExpect_le_bernExpect hp0 hp1 fun G _ => sliceProb_exists_le D U k _).trans_eq
    (bernExpect_sum D _ _ _)).trans ?_
  rw [weightSum, mul_sum]
  refine sum_le_sum fun F hF => (prob_subset_plant_le_of_potential (V := U) (U := U) (k := k)
    (β := β) (Φ₀ := Φ₀) hn hk hβ hkU hU (hD F hF).2 _ fun _ _ _ h => h).trans ?_
  have h2p : (2 : ℝ) ^ F.card ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) (hD F hF).1
  gcongr

/-- Planted union bound for any `PosDNF` `D` of width `≤ R` inside `cliqueEdges U`, derived as the
`Φ₀ = 0` specialization of `bernExpect_plant_highPotential_le` via
`potential_nonneg_of_card_verts_le`. -/
theorem bernExpect_plant_posDNF_eval_le {U : Finset (Fin n)} {k R : ℕ} {β : ℝ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hβ : 0 ≤ β) (hkU : k ≤ U.card)
    (hU : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - β) ≤ (U.card : ℝ))
    {D : PosDNF n} (hD : ∀ F ∈ D, F.card ≤ R ∧ F ⊆ cliqueEdges U) :
    bernExpect (cliqueEdges U) ((n : ℝ) ^ (-cliqueAlpha k)) (fun G =>
      sliceProb U k fun X => D.eval (G ∪ cliqueEdges X)) ≤
      (2 : ℝ) ^ R * (2 * (k : ℝ)) ^ k * (n : ℝ) ^ (β * (k : ℝ)) *
        weightSum ((n : ℝ) ^ (-cliqueAlpha k)) D := by
  classical
  refine (bernExpect_le_bernExpect (s := cliqueEdges U)
    (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
      (neg_nonpos.mpr (cliqueAlpha_pos hk).le))
    (g := fun G => sliceProb U k fun X =>
      ∃ F ∈ D, F ⊆ G ∪ cliqueEdges X ∧ (0 : ℝ) ≤ potential k (F ∩ cliqueEdges X))
    fun G _ => sliceProb_mono U k fun X hX ⟨F, hF, hFG⟩ =>
      ⟨F, hF, hFG, potential_nonneg_of_card_verts_le hk
        ((card_le_card (subset_cliqueEdges_iff.mp inter_subset_right)).trans_eq
          (mem_powersetCard.mp hX).2)⟩).trans ?_
  simpa only [sub_zero] using bernExpect_plant_highPotential_le (Φ₀ := 0) hn hk hβ hkU hU hD

/-! ### Section 2: Unshrunk single-gate `AND` combination (`approxAndRaw`) -/

/-- `SmallOn` invariant for a child wire of an `AND` gate: either full `PairDNF.SmallOn` (all
depth-`≥ 1` gates), or a depth-0 edge literal (every `A ∈ dom` is a singleton `{e}` with
`neg A = ∅`). -/
@[expose] def ChildSmallOrLit (k : ℕ) (G E_X : Finset (Edge n)) (S : SignedPairDNF n) : Prop :=
  S.body.SmallOn k G E_X ∨
    (∀ A ∈ S.body.dom, (∃ e : Edge n, A = {e}) ∧ S.body.neg A = ∅)

/-- Check whether a `PairDNF` has any nonempty negative guard (false for depth-0 literals). -/
def PairDNF.hasNeg (F : PairDNF n) : Bool :=
  decide (∃ A ∈ F.dom, (F.neg A).Nonempty)

/-- Characterization of `PairDNF.hasNeg = false`: every term has an empty negative guard. -/
theorem PairDNF.hasNeg_eq_false_iff {F : PairDNF n} :
    F.hasNeg = false ↔ ∀ A ∈ F.dom, F.neg A = ∅ := by
  simp only [PairDNF.hasNeg, decide_eq_false_iff_not, not_exists, not_and,
    not_nonempty_iff_eq_empty]

/-- Paired items contributed by one child `S` to an `AND` gate's `cleanDiff` call. -/
private noncomputable def childDiffItems (s : ℕ) (S : SignedPairDNF n) :
    List (PairTerm n) :=
  if S.pol then
    S.body.dom.toList.map fun A => ⟨A, S.body.neg A⟩
  else if S.body.hasNeg then
    (diffExpand s S.body.dom S.body ∅).accept.toList.map fun E' => ⟨E', reduceDNF E' S.body.dom⟩
  else []

/-- Combined item list for `approxAndRaw`. -/
noncomputable def andRawItems (s : ℕ) (children : List (SignedPairDNF n)) :
    List (PairTerm n) :=
  children.flatMap (childDiffItems s)

/-- List of positive `dom` families among the positive children (`S.pol = false`). -/
@[expose] def andRawPosList (children : List (SignedPairDNF n)) : List (PosDNF n) :=
  (children.filter fun S => !S.pol).map fun S => S.body.dom

/-- Initial positive DNF `D₀` for `approxAndRaw`: `∅` if a positive child is empty, `{∅}` if there
are no positive children, and `(posBranch s (andRawPosList children)).accept` otherwise. -/
@[expose] def andRawD0 (s : ℕ) (children : List (SignedPairDNF n)) : PosDNF n :=
  if children.any (fun S => !S.pol && decide (S.body.dom = ∅)) then ∅
  else if andRawPosList children = [] then {∅}
  else (posBranch s (andRawPosList children)).accept

/-- Unshrunk raw `PairDNF` approximating the conjunction of `children`. -/
noncomputable def approxAndRaw (V : Finset (Edge n)) (p τ : ℝ) (s r : ℕ) (thresh : ℕ → ℝ)
    (children : List (SignedPairDNF n)) : PairDNF n :=
  cleanDiffToPairDNF V p τ ((s + 1) * r) thresh (andRawItems s children) s (andRawD0 s children)

/-- Explicit `cleanDiff` output inside `approxAndRaw` (exposing `trunc` and `nodes`). -/
@[expose] noncomputable def approxAndRawOut (V : Finset (Edge n)) (p τ : ℝ) (s r : ℕ)
    (thresh : ℕ → ℝ) (children : List (SignedPairDNF n)) : PosBranchOut n :=
  cleanDiff V p τ ((s + 1) * r) thresh (andRawItems s children) s (andRawD0 s children)

/-- Every term in `andRawD0 s children` has cardinality `≤ s * r` and lies in `V`. -/
private theorem andRawD0_props {V : Finset (Edge n)} {p γ : ℝ} {s r : ℕ}
    {children : List (SignedPairDNF n)}
    (hch : ∀ S ∈ children, S.body.WellFormed V p γ r)
    {B : Finset (Edge n)} (hB : B ∈ andRawD0 s children) :
    B.card ≤ s * r ∧ B ⊆ V := by
  unfold andRawD0 at hB
  split_ifs at hB with h1 h2
  · cases hB
  · exact mem_singleton.mp hB ▸ ⟨Nat.zero_le _, empty_subset _⟩
  · exact posBranch_nodes_props (V := V) (r := r) (fun D hD A hA => by
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hD
      have hwf := hch S (List.mem_filter.mp hS).1
      exact ⟨(hwf.1 A hA).2.1, (hwf.1 A hA).2.2⟩) B (posBranch_accept_subset_nodes s _ hB)

/-- Every paired item emitted by `andRawItems s children` satisfies `ItemsValid` inside `V`. -/
theorem andRawItems_valid {V : Finset (Edge n)} {p γ : ℝ} {s r : ℕ}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ)
    {children : List (SignedPairDNF n)}
    (hch : ∀ S ∈ children, S.body.WellFormed V p γ r) :
    ItemsValid V p ((2 : ℝ) ^ ((s + 1) * r) * γ) ((s + 1) * r) r (andRawItems s children) := by
  intro it hit
  obtain ⟨S, hS, hitS⟩ := List.mem_flatMap.mp hit
  have hwf := hch S hS
  unfold childDiffItems at hitS
  split_ifs at hitS with hpol hneg
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hitS
    have hAm := mem_toList.mp hA
    have hAv := hwf.1 A hAm
    have hAn := hwf.2.2 A hAm
    exact ⟨hAv.1, hAv.2.1.trans (Nat.le_mul_of_pos_left r (Nat.succ_pos s)), hAv.2.2,
      hAn.1, hAn.2.1.mono_gamma (le_mul_of_one_le_left hγ0 (one_le_pow₀ (by norm_num))), hAn.2.2⟩
  · obtain ⟨E', hE', rfl⟩ := List.mem_map.mp hitS
    have hprops := diffExpand_nodes_props (V := V) (r₀ := r) (r := r)
      (fun B hB => ⟨(hwf.1 B hB).2.1, (hwf.1 B hB).2.2⟩)
      ⟨fun A hA => ⟨(hwf.1 A hA).2.1, (hwf.1 A hA).2.2⟩,
       fun A hA C hC => ⟨((hwf.2.2 A hA).1 C hC).2.1, ((hwf.2.2 A hA).1 C hC).2.2⟩⟩
      E' (diffExpand_accept_subset_nodes s S.body.dom S.body ∅ (mem_toList.mp hE'))
    obtain ⟨B, hB, hBE'⟩ := hprops.1
    have hE'card : E'.card ≤ (s + 1) * r := hprops.2.1.trans_eq (by ring)
    exact ⟨(hwf.1 B hB).1.mono hBE', hE'card, hprops.2.2, fun A' hA' => by
        obtain ⟨hne, _, A, hAD, _, rfl⟩ := mem_reduceDNF_props hA'
        have hAv := hwf.1 A hAD
        exact ⟨hne, (card_le_card sdiff_subset).trans hAv.2.1, sdiff_subset.trans hAv.2.2⟩,
      (isSpread_reduceDNF hp0 hγ0 hwf.2.1 E').mono_gamma
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hE'card) hγ0),
      fun _ hA' => (mem_reduceDNF_props hA').2.1⟩
  · cases hitS

/-- Extension-spread bound on `andRawD0 s children`. -/
private theorem andRawD0_isSpread {V : Finset (Edge n)} {p γ : ℝ} {s r : ℕ}
    {children : List (SignedPairDNF n)}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hch : ∀ S ∈ children, S.body.WellFormed V p γ r) :
    IsSpread p (γ * ((2 : ℝ) ^ (2 * s * r + 1)) ^ s) (andRawD0 s children) := by
  unfold andRawD0
  split_ifs
  · exact isSpread_empty (by positivity)
  · intro T
    rw [extSum, filter_eq_empty_iff.mpr fun _ hA hTA =>
      not_ssubset_empty _ (mem_singleton.mp hA ▸ hTA), sum_empty]
    positivity
  · exact posBranch_isSpread hp0 hγ0 hγ1 fun D hD => by
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hD
      have hwf := hch S (List.mem_filter.mp hS).1
      exact ⟨hwf.2.1, fun A hA => (hwf.1 A hA).2.1⟩

/-- Extension-spread bound on `(approxAndRaw ...).dom`. -/
private theorem approxAndRaw_dom_isSpread {V : Finset (Edge n)} {p γ τ : ℝ} {s r : ℕ}
    {thresh : ℕ → ℝ} {children : List (SignedPairDNF n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hr : 1 ≤ r) (hth_anti : Antitone thresh)
    (hth_one : ∀ t, t < (s + 1) * r → 1 ≤ thresh t) (hth_nn : ∀ t, 0 ≤ thresh t)
    (hch : ∀ S ∈ children, S.body.WellFormed V p γ r)
    (hγ_bound : (2 : ℝ) ^ (s * r + s * ((s + 1) * r + r) + (s + 1) * r) * γ *
      τ⁻¹ ^ ((s + 1) * r) ≤ 1)
    (hwidth : ∀ x ∈ (approxAndRaw V p τ s r thresh children).dom,
      x.card ≤ s * r + s * ((s + 1) * r + r)) :
    IsSpread p
      (((2 : ℝ) ^ (2 * (2 * (s * r + s * ((s + 1) * r + r))) + 2) *
          (1 + cleanSpreadBound ((s + 1) * r) (thresh 0 + 1))) ^ s *
        ((2 : ℝ) ^ (s * r + s * ((s + 1) * r + r)) *
          (1 + γ * ((2 : ℝ) ^ (2 * s * r + 1)) ^ s)))
      (approxAndRaw V p τ s r thresh children).dom := by
  set rPos := (s + 1) * r
  set rStep := rPos + r
  set rOut := s * r + s * rStep
  set M := cleanSpreadBound rPos (thresh 0 + 1)
  have hrPos : 1 ≤ rPos := Nat.mul_pos (Nat.succ_pos s) hr
  have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos (by linarith [hth_nn 0])
  have hitems := andRawItems_valid (s := s) hp0 hγ0 hch
  intro S
  by_cases hS : rOut ≤ S.card
  · rw [extSum_eq_zero_of_width (r := rOut) hwidth hS]
    positivity
  refine ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => pow_nonneg hp0 _).trans
    (sum_pow_sdiff_biUnion_le hp0 _ _ S)).trans ?_
  set K := (2 : ℝ) ^ (2 * (2 * rOut) + 2) * (1 + M)
  have hstep : ∑ B ∈ andRawD0 s children,
      ∑ x ∈ (cleanDiffAux V p τ rPos thresh (andRawItems s children) s B).accept, p ^ (x \ S).card ≤
      K ^ s * ∑ B ∈ andRawD0 s children, p ^ (B \ S).card := by
    rw [mul_sum]
    refine sum_le_sum fun B hB => ?_
    have hBp := andRawD0_props hch hB
    have hγB : (2 : ℝ) ^ (B.card + s * rStep) * ((2 : ℝ) ^ rPos * γ) * τ⁻¹ ^ rPos ≤ 1 :=
      (show (2 : ℝ) ^ (B.card + s * rStep) * ((2 : ℝ) ^ rPos * γ) * τ⁻¹ ^ rPos =
          (2 : ℝ) ^ (B.card + s * rStep + rPos) * γ * τ⁻¹ ^ rPos by
        rw [pow_add]
        ring).trans_le ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Nat.add_le_add_right hBp.1 _) _))
          hγ0) (by positivity)).trans hγ_bound)
    have h1 : B.card + s * (rPos + r) ≤ rOut := Nat.add_le_add_right hBp.1 _
    refine (cleanDiffAux_sum_sdiff_le hp0 hp1 (by positivity) hτ0 hτ1 hrPos hth_anti hth_one hth_nn
      hitems hBp.2 hγB S).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith)) s)
      (pow_nonneg hp0 _))
  exact hstep.trans (mul_le_mul_of_nonneg_left
    ((sum_sdiff_all_le hp0 (andRawD0_isSpread hp0 hγ0 hγ1 hch) S).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)))
    (by positivity))

/-- Raw well-formedness of `approxAndRaw`: every term has size `≤ s * r + s * ((s + 1) * r + r)`,
with explicit polynomial-in-`M` spread bound on `dom` and spread `M` on every negative guard. -/
theorem approxAndRaw_wellFormed {V : Finset (Edge n)} {p γ τ : ℝ} {s r : ℕ}
    {thresh : ℕ → ℝ} {children : List (SignedPairDNF n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hr : 1 ≤ r) (hth_anti : Antitone thresh)
    (hth_one : ∀ t, t < (s + 1) * r → 1 ≤ thresh t) (hth_nn : ∀ t, 0 ≤ thresh t)
    (hch : ∀ S ∈ children, S.body.WellFormed V p γ r)
    (hγ_bound : (2 : ℝ) ^ (s * r + s * ((s + 1) * r + r) + (s + 1) * r) * γ *
      τ⁻¹ ^ ((s + 1) * r) ≤ 1) :
    RawPairDNF.WellFormed V p
      (((2 : ℝ) ^ (2 * (2 * (s * r + s * ((s + 1) * r + r))) + 2) *
          (1 + cleanSpreadBound ((s + 1) * r) (thresh 0 + 1))) ^ s *
        ((2 : ℝ) ^ (s * r + s * ((s + 1) * r + r)) *
          (1 + γ * ((2 : ℝ) ^ (2 * s * r + 1)) ^ s)))
      (cleanSpreadBound ((s + 1) * r) (thresh 0 + 1))
      (s * r + s * ((s + 1) * r + r))
      (approxAndRaw V p τ s r thresh children) := by
  set rPos := (s + 1) * r
  set rOut := s * r + s * (rPos + r)
  have hrPos : 1 ≤ rPos := Nat.mul_pos (Nat.succ_pos s) hr
  have hitems := andRawItems_valid (s := s) hp0 hγ0 hch
  have hdom : ∀ x ∈ (approxAndRaw V p τ s r thresh children).dom, x.card ≤ rOut ∧ x ⊆ V :=
    fun x hx => by
      obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
      have hBp := andRawD0_props hch hB
      have hnp := cleanDiffAux_nodes_props hp0 hp1 (by positivity) hτ0 hτ1 hrPos hth_anti hth_one
        hth_nn hitems hBp.2 x (cleanDiffAux_accept_subset_nodes _ _ _ _ _ _ _ _ hxB)
      exact ⟨hnp.2.1.trans (Nat.add_le_add_right hBp.1 _), hnp.2.2⟩
  refine ⟨hdom, approxAndRaw_dom_isSpread hp0 hp1 hγ0 hγ1 hτ0 hτ1 hr hth_anti hth_one hth_nn
    hch hγ_bound (fun x hx => (hdom x hx).1), fun x hx => ?_⟩
  obtain ⟨B, _, hxB⟩ := mem_biUnion.mp hx
  obtain ⟨_, hhf⟩ := cleanDiffAux_accept_spec hxB
  have hinv := cleanAt_inv hp0 hp1 (by positivity) hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems x
  have h0not :
      (∅ : Finset (Edge n)) ∉ (cleanAt V p τ rPos thresh (andRawItems s children) x).blocked :=
    fun h0 => Bool.false_ne_true (hhf.symm.trans (hinv.halted_iff.mpr h0))
  have hrle : rPos ≤ rOut := by
    cases s with
    | zero => simp [cleanDiffAux_zero] at hxB
    | succ s' =>
      exact Nat.le_add_left_of_le
        ((Nat.le_add_right rPos r).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos s')))
  exact ⟨fun T hT => let hTv := hinv.blocked_sub T hT
      ⟨ne_empty_iff_nonempty.mp fun h => h0not (h ▸ hT), hTv.1.trans hrle,
        hTv.2.trans sdiff_subset⟩,
    by simpa only [approxAndRaw, cleanDiffToPairDNF, cleanDiffNeg, erase_eq_of_notMem h0not] using
      greedyClean_isSpread hp0 hrPos hth_anti hth_one hinv,
    fun T hT => disjoint_of_subset_left (hinv.blocked_sub T hT).2 disjoint_sdiff_self_left⟩

/-- Soundness direction of `approxAndRaw_eval_iff` when no positive child has empty domain. -/
private theorem approxAndRaw_eval_sound {V : Finset (Edge n)} {p γ τ : ℝ} {s r : ℕ}
    {thresh : ℕ → ℝ} {children : List (SignedPairDNF n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hr : 1 ≤ r)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < (s + 1) * r → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hch : ∀ S ∈ children, S.body.WellFormed V p γ r)
    {G E_X : Finset (Edge n)}
    (hfalse' : children.any (fun S => !S.pol && decide (S.body.dom = ∅)) = false)
    (hdiff_trunc : ∀ S ∈ children, S.pol = false → S.body.hasNeg = true →
      ¬(diffExpand s S.body.dom S.body ∅).trunc.eval (G ∪ E_X))
    (hev : (approxAndRaw V p τ s r thresh children).eval (G ∪ E_X)) :
    ∀ S ∈ children, S.eval (G ∪ E_X) = true := by
  have hrPos : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) hr
  have hitems := andRawItems_valid (s := s) hp0 hγ0 hch
  obtain ⟨x, hx, hxG, hno⟩ := hev
  obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
  have hnot_items := cleanDiffAux_sound hp0 hp1 (by positivity) hτ0 hτ1 hrPos hth_anti hth_one
    hth_nn hitems hxB hxG hno
  intro S hS
  cases hpol : S.pol
  · have hdom_mem : S.body.dom ∈ andRawPosList children :=
      List.mem_map.mpr ⟨S, List.mem_filter.mpr ⟨hS, by simp [hpol]⟩, rfl⟩
    have hpos_ne : andRawPosList children ≠ [] := List.ne_nil_of_mem hdom_mem
    have hBx := (cleanDiffAux_nodes_props hp0 hp1 (by positivity) hτ0 hτ1 hrPos hth_anti hth_one
      hth_nn hitems (andRawD0_props hch hB).2 x
      (cleanDiffAux_accept_subset_nodes _ _ _ _ _ _ _ _ hxB)).1
    have hdom_ev : S.body.dom.eval (G ∪ E_X) := posBranch_sound_of_accept
      (by simpa only [andRawD0, hfalse', Bool.false_eq_true, ↓reduceIte, hpos_ne] using hB)
      (hBx.trans hxG) S.body.dom hdom_mem
    simp only [SignedPairDNF.eval, hpol, Bool.xor_false, decide_eq_true_eq]
    cases hneg : S.body.hasNeg
    · obtain ⟨A, hA, hAG⟩ := hdom_ev
      exact ⟨A, hA, hAG, PairDNF.hasNeg_eq_false_iff.mp hneg A hA ▸ PosDNF.eval_empty _⟩
    · by_contra hnotS
      rcases diffExpandToPairDNF_eval_complete (s := s) hdom_ev hnotS with
        ⟨x', hx', hx'G, hred⟩ | htr
      · exact hnot_items ⟨⟨x', reduceDNF x' S.body.dom⟩,
          List.mem_flatMap.mpr ⟨S, hS, by
            simp only [childDiffItems, hpol, Bool.false_eq_true, ↓reduceIte, hneg]
            exact List.mem_map.mpr ⟨x', mem_toList.mpr hx', rfl⟩⟩, hx'G, hred⟩
      · exact hdiff_trunc S hS hpol hneg htr
  · simp only [SignedPairDNF.eval, hpol, Bool.xor_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    rintro ⟨A, hA, hAG, hAn⟩
    exact hnot_items ⟨⟨A, S.body.neg A⟩,
      List.mem_flatMap.mpr ⟨S, hS, by simp [childDiffItems, hpol, hA]⟩, hAG, hAn⟩

/-- Soundness and completeness of `approxAndRaw` outside explicit truncation and batch events. -/
theorem approxAndRaw_eval_iff {V : Finset (Edge n)} {p γ τ : ℝ} {s r : ℕ}
    {thresh : ℕ → ℝ} {children : List (SignedPairDNF n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hr : 1 ≤ r)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < (s + 1) * r → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hch : ∀ S ∈ children, S.body.WellFormed V p γ r)
    {G E_X : Finset (Edge n)}
    (hdiff_trunc : ∀ S ∈ children, S.pol = false → S.body.hasNeg = true →
      ¬(diffExpand s S.body.dom S.body ∅).trunc.eval (G ∪ E_X))
    (hpos_trunc : andRawPosList children ≠ [] →
      ¬(posBranch s (andRawPosList children)).trunc.eval (G ∪ E_X))
    (hcd_trunc : ¬(approxAndRawOut V p τ s r thresh children).trunc.eval (G ∪ E_X))
    (hgood : ∀ x ∈ (approxAndRawOut V p τ s r thresh children).nodes,
      ∀ b ∈ (cleanAt V p τ ((s + 1) * r) thresh (andRawItems s children) x).batches,
        b.GoodOn G E_X) :
    (approxAndRaw V p τ s r thresh children).eval (G ∪ E_X) ↔
      ∀ S ∈ children, S.eval (G ∪ E_X) = true := by
  have hrPos : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) hr
  have hitems := andRawItems_valid (s := s) hp0 hγ0 hch
  by_cases hfalse : children.any (fun S => !S.pol && decide (S.body.dom = ∅)) = true
  · obtain ⟨S₀, hS₀, hS₀p⟩ := List.any_eq_true.mp hfalse
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hS₀p
    refine ⟨fun ⟨_, hx, _, _⟩ => by
        simp [approxAndRaw, cleanDiffToPairDNF, cleanDiff, andRawD0, hfalse] at hx,
      fun hall => by
        have := hall S₀ hS₀
        simp [SignedPairDNF.eval, hS₀p.1, PairDNF.eval, hS₀p.2] at this⟩
  have hfalse' : children.any (fun S => !S.pol && decide (S.body.dom = ∅)) = false :=
    Bool.eq_false_iff.mpr hfalse
  refine ⟨approxAndRaw_eval_sound hp0 hp1 hγ0 hτ0 hτ1 hr hth_anti hth_one hth_nn hch hfalse'
    hdiff_trunc, fun hall => ?_⟩
  have hD0_ev : (andRawD0 s children).eval (G ∪ E_X) := by
    unfold andRawD0
    simp only [hfalse', Bool.false_eq_true, ↓reduceIte]
    split_ifs with hne
    · exact ⟨∅, mem_singleton_self _, empty_subset _⟩
    · refine (posBranch_complete (s := s) fun D hD => ?_).resolve_right (hpos_trunc hne)
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hD
      obtain ⟨hSm, hpol⟩ := List.mem_filter.mp hS
      have hev := hall S hSm
      simp only [SignedPairDNF.eval, show S.pol = false by simpa using hpol, Bool.xor_false,
        decide_eq_true_eq] at hev
      obtain ⟨A, hA, hAG, _⟩ := hev
      exact ⟨A, hA, hAG⟩
  have hnot_items : ¬listPairEval (andRawItems s children) (G ∪ E_X) := by
    rintro ⟨it, hit, hitG, hnotD⟩
    obtain ⟨S, hS, hitS⟩ := List.mem_flatMap.mp hit
    have hev := hall S hS
    unfold childDiffItems at hitS
    split_ifs at hitS with hpol hneg
    · simp only [SignedPairDNF.eval, hpol, Bool.xor_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hev
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hitS
      exact hev ⟨A, mem_toList.mp hA, hitG, hnotD⟩
    · simp only [SignedPairDNF.eval, Bool.eq_false_iff.mpr hpol, Bool.xor_false,
        decide_eq_true_eq] at hev
      obtain ⟨E', hE', rfl⟩ := List.mem_map.mp hitS
      exact (diffExpandToPairDNF_eval_sound ⟨E', mem_toList.mp hE', hitG, hnotD⟩).2 hev
    · cases hitS
  obtain ⟨B, hB, hBG⟩ := hD0_ev
  rcases cleanDiffAux_complete hp0 hp1 (by positivity) hτ0 hτ1 hrPos hth_anti hth_one hth_nn
    hitems hBG hnot_items (fun x hx => hgood x (mem_biUnion.mpr ⟨B, hB, hx⟩)) with
    ⟨x, hx, hxG, hno⟩ | ⟨x, hx, hxG⟩
  · exact ⟨x, mem_biUnion.mpr ⟨B, hB, hx⟩, hxG, hno⟩
  · exact absurd ⟨x, mem_biUnion.mpr ⟨B, hB, hx⟩, hxG⟩ hcd_trunc

/-- `SmallOn` preservation for `approxAndRaw` outside high-potential witnesses on `diffExpand`,
`posBranch`, and `cleanDiff` nodes. -/
theorem approxAndRaw_smallOn {k : ℕ} (hk : 3 ≤ k)
    {V : Finset (Edge n)} {p γ τ : ℝ} {s r : ℕ}
    {thresh : ℕ → ℝ} {children : List (SignedPairDNF n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hr : 1 ≤ r)
    (hth_anti : Antitone thresh) (hth_one : ∀ t, t < (s + 1) * r → 1 ≤ thresh t)
    (hth_nn : ∀ t, 0 ≤ thresh t) (hch : ∀ S ∈ children, S.body.WellFormed V p γ r)
    {G E_X : Finset (Edge n)}
    (hch_sm : ∀ S ∈ children, ChildSmallOrLit k G E_X S)
    (hgood : ∀ x ∈ (approxAndRawOut V p τ s r thresh children).nodes,
      ∀ b ∈ (cleanAt V p τ ((s + 1) * r) thresh (andRawItems s children) x).batches,
        b.GoodOn G E_X)
    (hdiff_hp : ∀ S ∈ children, S.pol = false → S.body.hasNeg = true →
      ∀ y ∈ (diffExpand s S.body.dom S.body ∅).nodes, y ⊆ G ∪ E_X →
        potential k (y ∩ E_X) < ((k : ℝ) + 1) / 4)
    (hpos_hp : andRawPosList children ≠ [] →
      ∀ y ∈ (posBranch s (andRawPosList children)).nodes, y ⊆ G ∪ E_X →
        potential k (y ∩ E_X) < ((k : ℝ) + 1) / 4)
    (hcd_hp : ∀ y ∈ (approxAndRawOut V p τ s r thresh children).nodes, y ⊆ G ∪ E_X →
      potential k (y ∩ E_X) < ((k : ℝ) + 1) / 4) :
    (approxAndRaw V p τ s r thresh children).SmallOn k G E_X := by
  have hrPos : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) hr
  have hitems := andRawItems_valid (s := s) hp0 hγ0 hch
  have hitems_sm : ∀ item ∈ andRawItems s children, item.pos ⊆ G ∪ E_X →
      (RossmanClique.Small k (item.pos ∩ E_X) ∨ ∃ e : Edge n, item.pos = {e}) ∧
        ∀ B₀ ∈ item.neg, B₀ ⊆ G ∪ E_X → RossmanClique.Small k (B₀ ∩ E_X) := by
    intro it hit hitG
    obtain ⟨S, hS, hitS⟩ := List.mem_flatMap.mp hit
    unfold childDiffItems at hitS
    split_ifs at hitS with hpol hneg
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hitS
      have hAm := mem_toList.mp hA
      exact (hch_sm S hS).elim (fun hsm => ⟨Or.inl (hsm.1 A hAm hitG), hsm.2 A hAm hitG⟩)
        fun hlit => ⟨Or.inr (hlit A hAm).1,
          fun _ hB₀ _ => False.elim (notMem_empty _ ((hlit A hAm).2 ▸ hB₀))⟩
    · have hsm : S.body.SmallOn k G E_X := (hch_sm S hS).resolve_right fun hlit => by
        rw [PairDNF.hasNeg_eq_false_iff.mpr fun A hA => (hlit A hA).2] at hneg
        cases hneg
      obtain ⟨E', hE', rfl⟩ := List.mem_map.mp hitS
      refine ⟨Or.inl (by_contra fun hnot => ?_), fun B₀ hB₀ hB₀G => ?_⟩
      · obtain ⟨y, hy, hyG, hpot⟩ := diffExpand_exists_high_potential hk hsm.1 hsm
          (diffExpand_accept_subset_nodes s S.body.dom S.body ∅ (mem_toList.mp hE')) hitG hnot
        linarith [hdiff_hp S hS (Bool.eq_false_iff.mpr hpol) hneg y hy hyG]
      · obtain ⟨_, _, A, hAD, _, rfl⟩ := mem_reduceDNF_props hB₀
        exact (hsm.1 A hAD ((sdiff_le_iff.mp hB₀G).trans (union_subset hitG Subset.rfl))).mono
          (inter_subset_inter sdiff_subset Subset.rfl)
    · cases hitS
  have hD0_sm : ∀ B ∈ andRawD0 s children, B ⊆ G ∪ E_X →
      RossmanClique.Small k (B ∩ E_X) := by
    intro B hB hBG
    unfold andRawD0 at hB
    split_ifs at hB with h1 h2
    · cases hB
    · obtain rfl := mem_singleton.mp hB
      simpa using small_empty (by omega : 1 ≤ k)
    · by_contra hnot
      obtain ⟨y, hy, hyG, hpot⟩ := posBranch_exists_high_potential hk (fun D hD A hA hAG => by
          obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hD
          exact (hch_sm S (List.mem_filter.mp hS).1).imp
            (fun h => h.1 A hA hAG) fun h => (h A hA).1)
        (posBranch_accept_subset_nodes s _ hB) hBG hnot
      linarith [hpos_hp h2 y hy hyG]
  have hno_fail : ∀ x ∈ (approxAndRaw V p τ s r thresh children).dom, x ⊆ G ∪ E_X →
      ¬(¬RossmanClique.Small k (x ∩ E_X) ∨
        ∃ T ∈ cleanDiffNeg V p τ ((s + 1) * r) thresh (andRawItems s children) x,
          T ⊆ G ∪ E_X ∧ ¬RossmanClique.Small k (T ∩ E_X)) := fun x hx hxG hfail => by
    obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx
    have hBV := (andRawD0_props hch hB).2
    have hBx := (cleanDiffAux_nodes_props hp0 hp1 (by positivity) hτ0 hτ1 hrPos hth_anti hth_one
      hth_nn hitems hBV x (cleanDiffAux_accept_subset_nodes _ _ _ _ _ _ _ _ hxB)).1
    obtain ⟨y, hy, hyG, hpot⟩ := cleanDiffAux_exists_high_potential hk hp0 hp1 (by positivity)
      hτ0 hτ1 hrPos hth_anti hth_one hth_nn hitems hBV (hD0_sm B hB (hBx.trans hxG))
      (fun z hz => hgood z (mem_biUnion.mpr ⟨B, hB, hz⟩)) hitems_sm hxB hxG hfail
    linarith [hcd_hp y (mem_biUnion.mpr ⟨B, hB, hy⟩) hyG]
  exact ⟨fun x hx hxG => by_contra fun hnot => hno_fail x hx hxG (Or.inl hnot),
    fun x hx hxG T hT hTG => by_contra fun hnot => hno_fail x hx hxG (Or.inr ⟨T, hT, hTG, hnot⟩)⟩

/-- Weight bounds for `(approxAndRawOut ...).trunc` and `(approxAndRawOut ...).nodes`. -/
theorem approxAndRawOut_weights_le {V : Finset (Edge n)} {p γ τ : ℝ} {s r : ℕ}
    {thresh : ℕ → ℝ} {children : List (SignedPairDNF n)}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hr : 1 ≤ r) (hth_anti : Antitone thresh)
    (hth_one : ∀ t, t < (s + 1) * r → 1 ≤ thresh t) (hth_nn : ∀ t, 0 ≤ thresh t)
    (hch : ∀ S ∈ children, S.body.WellFormed V p γ r) :
    let rPos := (s + 1) * r
    let M := cleanSpreadBound rPos (thresh 0 + 1)
    let W := (1 + M) * (2 : ℝ) ^ (s * r + s * (rPos + r) + rPos) * γ * τ⁻¹ ^ rPos
    let D0W := 1 + γ * ((2 : ℝ) ^ (2 * s * r + 1)) ^ s
    weightSum p (approxAndRawOut V p τ s r thresh children).trunc ≤ D0W * W ^ s ∧
      weightSum p (approxAndRawOut V p τ s r thresh children).nodes ≤
        D0W * ((1 + M) * (1 + W) ^ s) := by
  intro rPos M W D0W
  have hrPos : 1 ≤ rPos := Nat.mul_pos (Nat.succ_pos s) hr
  have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos (by linarith [hth_nn 0])
  have hitems := andRawItems_valid (s := s) hp0 hγ0 hch
  have hD0_w : weightSum p (andRawD0 s children) ≤ D0W := by
    simpa only [weightSum, sdiff_empty, card_empty, pow_zero, one_mul, D0W] using
      sum_sdiff_all_le hp0 (andRawD0_isSpread hp0 hγ0 hγ1 hch) ∅
  have hW_step : ∀ B ∈ andRawD0 s children,
      (1 + M) * (2 : ℝ) ^ (B.card + s * (rPos + r)) * ((2 : ℝ) ^ rPos * γ) * τ⁻¹ ^ rPos ≤ W :=
    fun B hB =>
      (show (1 + M) * (2 : ℝ) ^ (B.card + s * (rPos + r)) * ((2 : ℝ) ^ rPos * γ) * τ⁻¹ ^ rPos =
          (1 + M) * (2 : ℝ) ^ (B.card + s * (rPos + r) + rPos) * γ * τ⁻¹ ^ rPos by
        rw [pow_add]
        ring).trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
            (Nat.add_le_add_right (Nat.add_le_add_right (andRawD0_props hch hB).1 _) _))
            (by linarith)) hγ0) (by positivity))
  have hbi : ∀ (f : Finset (Edge n) → PosDNF n) (R : ℝ), 0 ≤ R →
      (∀ B ∈ andRawD0 s children,
        f B ⊆ (cleanDiffAux V p τ rPos thresh (andRawItems s children) s B).nodes ∧
        ∑ x ∈ f B, p ^ (x \ B).card ≤ R) →
      weightSum p ((andRawD0 s children).biUnion f) ≤ D0W * R := fun f R hR hf => by
    refine (weightSum_biUnion_le_sum hp0 _ _).trans ?_
    refine (sum_le_sum fun B hB => ?_).trans
      ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hD0_w hR))
    rw [weightSum, sum_congr (g := fun x => p ^ B.card * p ^ (x \ B).card) rfl fun x hx => by
        have hBx := (cleanDiffAux_nodes_props hp0 hp1 (by positivity) hτ0 hτ1 hrPos hth_anti
          hth_one hth_nn hitems (andRawD0_props hch hB).2 x ((hf B hB).1 hx)).1
        rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hBx],
      ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hf B hB).2 (pow_nonneg hp0 _)
  exact ⟨hbi _ (W ^ s) (by positivity) fun B hB =>
      ⟨cleanDiffAux_trunc_subset_nodes _ _ _ _ _ _ _ _,
        (cleanDiffAux_trunc_weight_le hp0 hp1 (by positivity) hτ0 hτ1 hrPos hth_anti hth_one hth_nn
          hitems (andRawD0_props hch hB).2).trans
            (pow_le_pow_left₀ (by positivity) (hW_step B hB) s)⟩,
    hbi _ ((1 + M) * (1 + W) ^ s) (by positivity) fun B hB =>
      ⟨Subset.rfl, (cleanDiffAux_nodes_weight_le hp0 hp1 (by positivity) hτ0 hτ1 hrPos hth_anti
        hth_one hth_nn hitems (andRawD0_props hch hB).2).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (hW_step B hB)) s) (by linarith))⟩⟩

/-! ### Section 3: Vertex-subsampling restriction (`restrictRawPairDNF`) -/

/-- Surviving terms of a raw `PairDNF` under restriction to `(U', G_step)`. -/
@[expose] def restrictSurv (U' : Finset (Fin n)) (G_step : Finset (Edge n)) (F : PairDNF n) :
    PosDNF n :=
  F.dom.filter fun A => A \ cliqueEdges U' ⊆ G_step ∧ ¬(F.neg A).eval G_step

/-- Surviving terms whose restriction to `cliqueEdges U'` is empty (`A ⊆ G_step`). -/
@[expose] def restrictZeroA (U' : Finset (Fin n)) (G_step : Finset (Edge n)) (F : PairDNF n) :
    PosDNF n :=
  (restrictSurv U' G_step F).filter fun A => A ∩ cliqueEdges U' = ∅

/-- Distinct nonempty restricted positive terms `A' = A ∩ cliqueEdges U'`. -/
@[expose] def restrictPosDom (U' : Finset (Fin n)) (G_step : Finset (Edge n)) (F : PairDNF n) :
    PosDNF n :=
  ((restrictSurv U' G_step F).filter fun A => (A ∩ cliqueEdges U').Nonempty).image
    (· ∩ cliqueEdges U')

/-- List of restricted negative guards for the fiber of `A' ∈ restrictPosDom`. -/
@[expose] noncomputable def restrictFiber (U' : Finset (Fin n)) (G_step : Finset (Edge n))
    (F : PairDNF n) (A' : Finset (Edge n)) : List (PosDNF n) :=
  ((restrictSurv U' G_step F).filter fun A => A ∩ cliqueEdges U' = A').toList.map fun A =>
    restrictPosDNF U' G_step (F.neg A)

/-- List of restricted negative guards for `restrictZeroA`. -/
@[expose] noncomputable def restrictZeroList (U' : Finset (Fin n)) (G_step : Finset (Edge n))
    (F : PairDNF n) : List (PosDNF n) :=
  (restrictZeroA U' G_step F).toList.map fun A => restrictPosDNF U' G_step (F.neg A)

/-- Positive-part restricted `PairDNF` (nonempty terms only, fibers merged via `posBranch`). -/
@[expose] noncomputable def restrictPosPair (U' : Finset (Fin n)) (G_step : Finset (Edge n))
    (s : ℕ) (F : PairDNF n) : PairDNF n :=
  ⟨restrictPosDom U' G_step F, fun A' => (posBranch s (restrictFiber U' G_step F A')).accept⟩

/-- Positive DNF merging the `zeroA` guards via `posBranch`. -/
@[expose] noncomputable def restrictDZero (U' : Finset (Fin n)) (G_step : Finset (Edge n)) (s : ℕ)
    (F : PairDNF n) : PosDNF n :=
  (posBranch s (restrictZeroList U' G_step F)).accept

/-- Full vertex-subsampling restriction of a raw `PairDNF` into a strict `SignedPairDNF`. -/
noncomputable def restrictRawPairDNF (U' : Finset (Fin n)) (G_step : Finset (Edge n)) (s : ℕ)
    (F : PairDNF n) : SignedPairDNF n :=
  if restrictZeroA U' G_step F = ∅ then
    ⟨false, restrictPosPair U' G_step s F⟩
  else
    ⟨true, diffExpandToPairDNF s (restrictDZero U' G_step s F)
      (restrictPosPair U' G_step s F) ∅⟩

/-- Restrict a raw `SignedPairDNF` by restricting its body and XORing polarities. -/
@[expose] noncomputable def restrictRawSigned (U' : Finset (Fin n)) (G_step : Finset (Edge n))
    (s : ℕ) (S : SignedPairDNF n) : SignedPairDNF n :=
  let res := restrictRawPairDNF U' G_step s S.body
  ⟨res.pol ^^ S.pol, res.body⟩

/-- Shrink-success predicate on `(U', G_step)` for a raw `PairDNF` `F` with target spread `γ'`. -/
@[expose] def ShrinkGoodFor (U' : Finset (Fin n)) (G_step : Finset (Edge n)) (p γ' : ℝ)
    (F : PairDNF n) : Prop :=
  IsSpread p γ' (restrictPosDNF U' G_step F.dom) ∧
    ∀ A ∈ F.dom, IsSpread p γ' (restrictPosDNF U' G_step (F.neg A))

private theorem restrictSurv_neg_props {U U' : Finset (Fin n)} {G_step : Finset (Edge n)}
    {p M_dom M_neg γ' : ℝ} {r : ℕ} {F : PairDNF n}
    (hF : RawPairDNF.WellFormed (cliqueEdges U) p M_dom M_neg r F)
    (hsh : ShrinkGoodFor U' G_step p γ' F) {A : Finset (Edge n)}
    (hA : A ∈ restrictSurv U' G_step F) :
    (restrictPosDNF U' G_step (F.neg A)).BoundedIn (cliqueEdges U') r ∧
      IsSpread p γ' (restrictPosDNF U' G_step (F.neg A)) ∧
      ∀ B' ∈ restrictPosDNF U' G_step (F.neg A), Disjoint B' (A ∩ cliqueEdges U') := by
  simp only [restrictSurv, mem_filter] at hA
  have hAn := hF.2.2 A hA.1
  refine ⟨fun B' hB' => ?_, hsh.2 A hA.1, fun B' hB' => by
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
    exact (hAn.2.2 B (mem_filter.mp hB).1).mono inter_subset_left inter_subset_left⟩
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hB'
  obtain ⟨hBm, hBs⟩ := mem_filter.mp hB
  have hne : (B ∩ cliqueEdges U').Nonempty := by_contra fun hemp => hA.2.2 ⟨B, hBm, fun e he =>
    hBs (mem_sdiff.mpr ⟨he, fun hc => notMem_empty e
      (not_nonempty_iff_eq_empty.mp hemp ▸ mem_inter.mpr ⟨he, hc⟩)⟩)⟩
  exact ⟨hne, (card_le_card inter_subset_left).trans (hAn.1 B hBm).2.1, inter_subset_right⟩

private theorem restrictPosDom_subset_restrictPosDNF (U' : Finset (Fin n))
    (G_step : Finset (Edge n)) (F : PairDNF n) :
    restrictPosDom U' G_step F ⊆ restrictPosDNF U' G_step F.dom := fun _ hA' => by
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
  simp only [mem_filter, restrictSurv] at hA
  exact mem_image.mpr ⟨A, mem_filter.mpr ⟨hA.1.1, hA.1.2.1⟩, rfl⟩

private theorem restrictFiber_bnd {U U' : Finset (Fin n)} {G_step : Finset (Edge n)}
    {p M_dom M_neg γ' : ℝ} {r : ℕ} {F : PairDNF n}
    (hF : RawPairDNF.WellFormed (cliqueEdges U) p M_dom M_neg r F)
    (hsh : ShrinkGoodFor U' G_step p γ' F) (A' : Finset (Edge n))
    (D : PosDNF n) (hD : D ∈ restrictFiber U' G_step F A') :
    D.BoundedIn (cliqueEdges U') r ∧ IsSpread p γ' D ∧ ∀ B' ∈ D, Disjoint B' A' := by
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hD
  have hAf := mem_filter.mp (mem_toList.mp hA)
  have hb := restrictSurv_neg_props hF hsh hAf.1
  exact ⟨hb.1, hb.2.1, hAf.2 ▸ hb.2.2⟩

private theorem restrictDZero_boundedIn {U U' : Finset (Fin n)} {G_step : Finset (Edge n)}
    {p M_dom M_neg γ' : ℝ} {s r : ℕ} {F : PairDNF n}
    (hF : RawPairDNF.WellFormed (cliqueEdges U) p M_dom M_neg r F)
    (hsh : ShrinkGoodFor U' G_step p γ' F) (hz : restrictZeroA U' G_step F ≠ ∅) :
    (restrictDZero U' G_step s F).BoundedIn (cliqueEdges U') (s * r) := by
  have hz_bnd : ∀ D ∈ restrictZeroList U' G_step F, D.BoundedIn (cliqueEdges U') r := fun D hD => by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hD
    exact (restrictSurv_neg_props hF hsh (mem_filter.mp (mem_toList.mp hA)).1).1
  intro B hB
  have hp := posBranch_nodes_props (V := cliqueEdges U') (r := r)
    (fun D hD C hC => ⟨(hz_bnd D hD C hC).2.1, (hz_bnd D hD C hC).2.2⟩)
    B (posBranch_accept_subset_nodes s _ hB)
  exact ⟨posBranch_accept_nonempty (by simpa [restrictZeroList] using hz)
    (fun D hD C hC => (hz_bnd D hD C hC).1) B hB, hp.1, hp.2⟩

private theorem restrictPosPair_wellFormed {U U' : Finset (Fin n)} {G_step : Finset (Edge n)}
    {p M_dom M_neg γ' : ℝ} {s r : ℕ} {F : PairDNF n}
    (hp0 : 0 ≤ p) (hγ'0 : 0 ≤ γ') (hs : 1 ≤ s)
    (hγ'_sm : γ' * ((2 : ℝ) ^ (2 * s * r + 1)) ^ s ≤ 1)
    (hF : RawPairDNF.WellFormed (cliqueEdges U) p M_dom M_neg r F)
    (hsh : ShrinkGoodFor U' G_step p γ' F) :
    (restrictPosPair U' G_step s F).WellFormed (cliqueEdges U') p
      (γ' * ((2 : ℝ) ^ (2 * s * r + 1)) ^ s) (s * r) := by
  have hγ'1 : γ' ≤ 1 :=
    (le_mul_of_one_le_right hγ'0 (one_le_pow₀ (one_le_pow₀ (by norm_num)))).trans hγ'_sm
  refine ⟨fun A' hA' => ?_,
    (hsh.1.mono_set hp0 (restrictPosDom_subset_restrictPosDNF U' G_step F)).mono_gamma
      (le_mul_of_one_le_right hγ'0 (one_le_pow₀ (one_le_pow₀ (by norm_num)))),
    fun A' hA' => ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    simp only [mem_filter, restrictSurv] at hA
    exact ⟨hA.2, (card_le_card inter_subset_left).trans
      ((hF.1 A hA.1.1).1.trans (Nat.le_mul_of_pos_left r hs)), inter_subset_right⟩
  · obtain ⟨A₀, hA₀, hA₀eq⟩ := mem_image.mp hA'
    have hfib_ne : restrictFiber U' G_step F A' ≠ [] := List.ne_nil_of_mem
      (List.mem_map.mpr ⟨A₀, mem_toList.mpr (mem_filter.mpr ⟨(mem_filter.mp hA₀).1, hA₀eq⟩), rfl⟩)
    have hfib_bnd := restrictFiber_bnd hF hsh A'
    refine ⟨fun B hB => ?_,
      posBranch_isSpread hp0 hγ'0 hγ'1
        fun D hD => ⟨(hfib_bnd D hD).2.1, fun C hC => ((hfib_bnd D hD).1 C hC).2.1⟩,
      fun B hB => disjoint_of_subset_left (posBranch_nodes_props (V := cliqueEdges U' \ A') (r := r)
        (fun D hD C hC => ⟨((hfib_bnd D hD).1 C hC).2.1,
          subset_sdiff.mpr ⟨((hfib_bnd D hD).1 C hC).2.2, (hfib_bnd D hD).2.2 C hC⟩⟩)
        B (posBranch_accept_subset_nodes s _ hB)).2 disjoint_sdiff_self_left⟩
    have hp := posBranch_nodes_props (V := cliqueEdges U') (r := r)
      (fun D hD C hC => ⟨((hfib_bnd D hD).1 C hC).2.1, ((hfib_bnd D hD).1 C hC).2.2⟩)
      B (posBranch_accept_subset_nodes s _ hB)
    exact ⟨posBranch_accept_nonempty hfib_ne (fun D hD C hC => ((hfib_bnd D hD).1 C hC).1) B hB,
      hp.1, hp.2⟩

/-- Strict `PairDNF.WellFormed` for `restrictRawPairDNF` whenever `ShrinkGoodFor` holds. -/
theorem restrictRawPairDNF_wellFormed {U U' : Finset (Fin n)} {G_step : Finset (Edge n)}
    {p M_dom M_neg γ' : ℝ} {s r : ℕ} {F : PairDNF n}
    (hp0 : 0 ≤ p) (hγ'0 : 0 ≤ γ') (hs : 1 ≤ s)
    (hγ'_sm : γ' * ((2 : ℝ) ^ (2 * s * r + 1)) ^ s ≤ 1)
    (hF : RawPairDNF.WellFormed (cliqueEdges U) p M_dom M_neg r F)
    (hsh : ShrinkGoodFor U' G_step p γ' F) :
    (restrictRawPairDNF U' G_step s F).body.WellFormed (cliqueEdges U') p
      (γ' * ((2 : ℝ) ^ (2 * s * r + 1)) ^ s *
        ((2 : ℝ) ^ (2 * ((s + 1) * (s * r)) + 2)) ^ (s + 1))
      ((s + 1) * (s * r)) := by
  set γ₁ := γ' * ((2 : ℝ) ^ (2 * s * r + 1)) ^ s
  have hpos_wf := restrictPosPair_wellFormed hp0 hγ'0 hs hγ'_sm hF hsh
  unfold restrictRawPairDNF
  split_ifs with hz
  · have hγ1le2 : γ₁ ≤ γ₁ * ((2 : ℝ) ^ (2 * ((s + 1) * (s * r)) + 2)) ^ (s + 1) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    have hrle : s * r ≤ (s + 1) * (s * r) := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
    exact ⟨fun A' hA' => ⟨(hpos_wf.1 A' hA').1, (hpos_wf.1 A' hA').2.1.trans hrle,
        (hpos_wf.1 A' hA').2.2⟩,
      hpos_wf.2.1.mono_gamma hγ1le2,
      fun A' hA' => ⟨fun B hB => ⟨((hpos_wf.2.2 A' hA').1 B hB).1,
          ((hpos_wf.2.2 A' hA').1 B hB).2.1.trans hrle, ((hpos_wf.2.2 A' hA').1 B hB).2.2⟩,
        (hpos_wf.2.2 A' hA').2.1.mono_gamma hγ1le2, (hpos_wf.2.2 A' hA').2.2⟩⟩
  · have hγ'1 : γ' ≤ 1 :=
      (le_mul_of_one_le_right hγ'0 (one_le_pow₀ (one_le_pow₀ (by norm_num)))).trans hγ'_sm
    have hDz_sp : IsSpread p γ₁ (restrictDZero U' G_step s F) :=
      posBranch_isSpread hp0 hγ'0 hγ'1 fun D hD => by
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hD
        have hb := restrictSurv_neg_props hF hsh (mem_filter.mp (mem_toList.mp hA)).1
        exact ⟨hb.2.1, fun C hC => (hb.1 C hC).2.1⟩
    have hwf := PairDNF.wellFormed_diffExpandToPairDNF (s := s) (r₀ := s * r) (r := s * r)
      hp0 (by positivity) hγ'_sm (restrictDZero_boundedIn (s := s) hF hsh hz) hDz_sp hpos_wf
    rwa [show s * r + s * (s * r) = (s + 1) * (s * r) by ring,
      max_eq_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos s))] at hwf

/-- Decomposition of `F.eval (G_step ∪ G_in_X)` into empty-restriction and positive-restriction
parts for `restrictRawPairDNF_eval_eq`. -/
private theorem restrictRawPairDNF_eval_split {U' : Finset (Fin n)}
    {G_step G_in_X : Finset (Edge n)} {s : ℕ} {F : PairDNF n}
    (hGin : G_in_X ⊆ cliqueEdges U') (hdisj : Disjoint G_step (cliqueEdges U'))
    (hfib_tr : ∀ A' ∈ restrictPosDom U' G_step F, A' ⊆ G_in_X →
      ¬(posBranch s (restrictFiber U' G_step F A')).trunc.eval G_in_X) :
    F.eval (G_step ∪ G_in_X) ↔
      (∃ A ∈ restrictZeroA U' G_step F, ¬(restrictPosDNF U' G_step (F.neg A)).eval G_in_X) ∨
        (restrictPosPair U' G_step s F).eval G_in_X := by
  have hsub_iff : ∀ A : Finset (Edge n),
      A ⊆ G_step ∪ G_in_X ↔ A \ cliqueEdges U' ⊆ G_step ∧ A ∩ cliqueEdges U' ⊆ G_in_X := fun A =>
    ⟨fun h => ⟨fun e he => (mem_union.mp (h (mem_sdiff.mp he).1)).resolve_right
        fun hI => (mem_sdiff.mp he).2 (hGin hI),
      fun e he => (mem_union.mp (h (mem_inter.mp he).1)).resolve_left
        fun hG => disjoint_left.mp hdisj hG (mem_inter.mp he).2⟩,
    fun ⟨h1, h2⟩ e he =>
      if hc : e ∈ cliqueEdges U' then mem_union_right _ (h2 (mem_inter.mpr ⟨he, hc⟩))
      else mem_union_left _ (h1 (mem_sdiff.mpr ⟨he, hc⟩))⟩
  constructor
  · rintro ⟨A, hA, hAG, hAn⟩
    have hsp := (hsub_iff A).mp hAG
    have hAsurv : A ∈ restrictSurv U' G_step F :=
      mem_filter.mpr ⟨hA, hsp.1, fun h => hAn (PosDNF.eval_mono subset_union_left h)⟩
    have hAred : ¬(restrictPosDNF U' G_step (F.neg A)).eval G_in_X := by
      rwa [eval_restrictPosDNF_iff hGin hdisj]
    by_cases hne : (A ∩ cliqueEdges U').Nonempty
    · exact Or.inr ⟨A ∩ cliqueEdges U', mem_image.mpr ⟨A, mem_filter.mpr ⟨hAsurv, hne⟩, rfl⟩,
        hsp.2, fun ⟨B, hB, hBG⟩ => hAred (posBranch_sound_of_accept hB hBG _
          (List.mem_map.mpr ⟨A, mem_toList.mpr (mem_filter.mpr ⟨hAsurv, rfl⟩), rfl⟩))⟩
    · exact Or.inl ⟨A, mem_filter.mpr ⟨hAsurv, not_nonempty_iff_eq_empty.mp hne⟩, hAred⟩
  · rintro (⟨A, hA, hAred⟩ | ⟨A', hA', hA'G, hnotAcc⟩)
    · simp only [restrictZeroA, restrictSurv, mem_filter] at hA
      exact ⟨A, hA.1.1, (hsub_iff A).mpr ⟨hA.1.2.1, hA.2 ▸ empty_subset _⟩,
        mt (eval_restrictPosDNF_iff hGin hdisj).mpr hAred⟩
    · obtain ⟨D, hD, hDn⟩ : ∃ D ∈ restrictFiber U' G_step F A', ¬D.eval G_in_X := by
        by_contra hall
        push Not at hall
        exact (posBranch_complete (s := s) hall).elim hnotAcc (hfib_tr A' hA' hA'G)
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hD
      have hAf := mem_filter.mp (mem_toList.mp hA)
      have hAs := mem_filter.mp hAf.1
      exact ⟨A, hAs.1, (hsub_iff A).mpr ⟨hAs.2.1, hAf.2.symm ▸ hA'G⟩,
        mt (eval_restrictPosDNF_iff hGin hdisj).mpr hDn⟩

/-- Semantic agreement of `restrictRawPairDNF` on `G_in_X ⊆ cliqueEdges U'` outside its three
truncation events. -/
theorem restrictRawPairDNF_eval_eq {U' : Finset (Fin n)} {G_step G_in_X : Finset (Edge n)}
    {s : ℕ} {F : PairDNF n}
    (hGin : G_in_X ⊆ cliqueEdges U') (hdisj : Disjoint G_step (cliqueEdges U'))
    (hfib_tr : ∀ A' ∈ restrictPosDom U' G_step F, A' ⊆ G_in_X →
      ¬(posBranch s (restrictFiber U' G_step F A')).trunc.eval G_in_X)
    (hzero_tr : restrictZeroA U' G_step F ≠ ∅ →
      ¬(posBranch s (restrictZeroList U' G_step F)).trunc.eval G_in_X)
    (hdiff_tr : restrictZeroA U' G_step F ≠ ∅ →
      ¬(diffExpand s (restrictDZero U' G_step s F)
        (restrictPosPair U' G_step s F) ∅).trunc.eval G_in_X) :
    (restrictRawPairDNF U' G_step s F).eval G_in_X = decide (F.eval (G_step ∪ G_in_X)) := by
  have hF_iff := restrictRawPairDNF_eval_split (s := s) (F := F) hGin hdisj hfib_tr
  unfold restrictRawPairDNF
  split_ifs with hz
  · rw [SignedPairDNF.eval, Bool.xor_false, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
      hF_iff]
    simp [hz]
  · have hzero_iff : (∀ A ∈ restrictZeroA U' G_step F,
        (restrictPosDNF U' G_step (F.neg A)).eval G_in_X) ↔
        (restrictDZero U' G_step s F).eval G_in_X :=
      ⟨fun hall => (posBranch_complete (s := s) fun D hD => by
          obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hD
          exact hall A (mem_toList.mp hA)).resolve_right (hzero_tr hz),
        fun ⟨B, hB, hBG⟩ A hA =>
          posBranch_sound_of_accept hB hBG _ (List.mem_map.mpr ⟨A, mem_toList.mpr hA, rfl⟩)⟩
    have hdiff_iff : (diffExpandToPairDNF s (restrictDZero U' G_step s F)
        (restrictPosPair U' G_step s F) ∅).eval G_in_X ↔ ¬F.eval (G_step ∪ G_in_X) :=
      ⟨fun he => let ⟨hDz, hnotPos⟩ := diffExpandToPairDNF_eval_sound he
          mt hF_iff.mp (fun h =>
            h.elim (fun ⟨A, hA, hAn⟩ => hAn (hzero_iff.mpr hDz A hA)) hnotPos),
        fun hnotF => by
          rw [hF_iff] at hnotF
          push Not at hnotF
          exact (diffExpandToPairDNF_eval_complete (s := s) (hzero_iff.mp hnotF.1)
            hnotF.2).resolve_right (hdiff_tr hz)⟩
    rw [SignedPairDNF.eval, Bool.xor_true, Bool.eq_iff_iff, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_iff, hdiff_iff, not_not]

/-- Semantic agreement of `restrictRawSigned` on `G_in_X ⊆ cliqueEdges U'` outside the three
truncation events of `restrictRawPairDNF`. -/
theorem restrictRawSigned_eval_eq {U' : Finset (Fin n)} {G_step G_in_X : Finset (Edge n)}
    {s : ℕ} {S : SignedPairDNF n}
    (hGin : G_in_X ⊆ cliqueEdges U') (hdisj : Disjoint G_step (cliqueEdges U'))
    (hfib_tr : ∀ A' ∈ restrictPosDom U' G_step S.body, A' ⊆ G_in_X →
      ¬(posBranch s (restrictFiber U' G_step S.body A')).trunc.eval G_in_X)
    (hzero_tr : restrictZeroA U' G_step S.body ≠ ∅ →
      ¬(posBranch s (restrictZeroList U' G_step S.body)).trunc.eval G_in_X)
    (hdiff_tr : restrictZeroA U' G_step S.body ≠ ∅ →
      ¬(diffExpand s (restrictDZero U' G_step s S.body)
        (restrictPosPair U' G_step s S.body) ∅).trunc.eval G_in_X) :
    (restrictRawSigned U' G_step s S).eval G_in_X = S.eval (G_step ∪ G_in_X) := by
  have h := restrictRawPairDNF_eval_eq hGin hdisj hfib_tr hzero_tr hdiff_tr
  rw [restrictRawSigned]
  simp only [SignedPairDNF.eval] at h ⊢
  rw [← Bool.xor_assoc, h]

/-- Shifted fiber-node family `{A' ∪ B | A' ∈ posDom, B ∈ (posBranch s (fiber A')).nodes}` used
for `SmallOn` preservation inside `restrictRawPairDNF`. -/
@[expose] noncomputable def restrictFiberNodes (U' : Finset (Fin n)) (G_step : Finset (Edge n))
    (s : ℕ) (F : PairDNF n) : PosDNF n :=
  (restrictPosDom U' G_step F).biUnion fun A' =>
    (posBranch s (restrictFiber U' G_step F A')).nodes.image (A' ∪ ·)

/-- Shifted fiber-truncation family `{A' ∪ B | A' ∈ posDom, B ∈ (posBranch s (fiber A')).trunc}`. -/
@[expose] noncomputable def restrictFiberTrunc (U' : Finset (Fin n)) (G_step : Finset (Edge n))
    (s : ℕ) (F : PairDNF n) : PosDNF n :=
  (restrictPosDom U' G_step F).biUnion fun A' =>
    (posBranch s (restrictFiber U' G_step F A')).trunc.image (A' ∪ ·)

/-- `SmallOn` preservation for `restrictRawPairDNF` on `(G_in, E_X)`. -/
theorem restrictRawPairDNF_smallOn {k : ℕ} (hk : 3 ≤ k)
    {U' : Finset (Fin n)} {G_step G_in E_X : Finset (Edge n)} {s : ℕ} {F : PairDNF n}
    (hEX : E_X ⊆ cliqueEdges U')
    (hFsm : F.SmallOn k (G_step ∪ G_in) E_X)
    (hfib_hp : ∀ y ∈ restrictFiberNodes U' G_step s F, y ⊆ G_in ∪ E_X →
      potential k (y ∩ E_X) < ((k : ℝ) + 1) / 4)
    (hzero_hp : restrictZeroA U' G_step F ≠ ∅ →
      ∀ y ∈ (posBranch s (restrictZeroList U' G_step F)).nodes, y ⊆ G_in ∪ E_X →
        potential k (y ∩ E_X) < ((k : ℝ) + 1) / 4)
    (hdiff_hp : restrictZeroA U' G_step F ≠ ∅ →
      ∀ y ∈ (diffExpand s (restrictDZero U' G_step s F)
        (restrictPosPair U' G_step s F) ∅).nodes, y ⊆ G_in ∪ E_X →
        potential k (y ∩ E_X) < ((k : ℝ) + 1) / 4) :
    (restrictRawPairDNF U' G_step s F).body.SmallOn k G_in E_X := by
  have hinter_EX : ∀ A : Finset (Edge n), (A ∩ cliqueEdges U') ∩ E_X = A ∩ E_X := fun A =>
    inter_assoc A _ _ ▸ (inter_eq_right.mpr hEX).symm ▸ rfl
  have hlift_sub : ∀ A : Finset (Edge n),
      A \ cliqueEdges U' ⊆ G_step → A ∩ cliqueEdges U' ⊆ G_in ∪ E_X →
      A ⊆ (G_step ∪ G_in) ∪ E_X := fun A h1 h2 =>
    (sdiff_union_inter A (cliqueEdges U')).symm ▸ union_subset
      (h1.trans (subset_union_left.trans subset_union_left))
      (h2.trans (union_subset_union_left subset_union_right))
  have hneg_sm : ∀ A ∈ restrictSurv U' G_step F, A ∩ cliqueEdges U' ⊆ G_in ∪ E_X →
      SmallOn k G_in E_X (restrictPosDNF U' G_step (F.neg A)) := fun A hA hAG B' hB' hB'G => by
    have hAs := mem_filter.mp hA
    obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hB'
    have hB₀f := mem_filter.mp hB₀
    rw [hinter_EX]
    exact hFsm.2 A hAs.1 (hlift_sub A hAs.2.1 hAG) B₀ hB₀f.1 (hlift_sub B₀ hB₀f.2 hB'G)
  have hpos_dom_sm : SmallOn k G_in E_X (restrictPosDom U' G_step F) := fun A' hA' hA'G => by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    simp only [mem_filter, restrictSurv] at hA
    rw [hinter_EX]
    exact hFsm.1 A hA.1.1 (hlift_sub A hA.1.2.1 hA'G)
  have hpos_sm : (restrictPosPair U' G_step s F).SmallOn k G_in E_X := by
    refine ⟨hpos_dom_sm, fun A' hA' hA'G B hB hBG => by_contra fun hnot => ?_⟩
    obtain ⟨B', hB', hB'G, hpot⟩ := posBranch_shifted_exists_high_potential hk
      (hpos_dom_sm A' hA' hA'G) (fun D hD C hC hCG => by
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hD
        have hAf := mem_filter.mp (mem_toList.mp hA)
        exact Or.inl (hneg_sm A hAf.1 (hAf.2.symm ▸ hA'G) C hC hCG))
      (posBranch_accept_subset_nodes s _ hB) (union_subset hA'G hBG) fun hsm =>
        hnot (hsm.mono (inter_subset_inter subset_union_right Subset.rfl))
    linarith [hfib_hp (A' ∪ B') (mem_biUnion.mpr ⟨A', hA', mem_image.mpr ⟨B', hB', rfl⟩⟩) hB'G]
  unfold restrictRawPairDNF
  split_ifs with hz
  · exact hpos_sm
  · have hDz_sm : SmallOn k G_in E_X (restrictDZero U' G_step s F) := fun B hB hBG =>
      by_contra fun hnot => by
        obtain ⟨y, hy, hyG, hpot⟩ := posBranch_exists_high_potential hk (fun D hD C hC hCG => by
            obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hD
            have hAz := mem_filter.mp (mem_toList.mp hA)
            exact Or.inl (hneg_sm A hAz.1 (hAz.2 ▸ empty_subset _) C hC hCG))
          (posBranch_accept_subset_nodes s _ hB) hBG hnot
        linarith [hzero_hp hz y hy hyG]
    refine PairDNF.smallOn_diffExpandToPairDNF_of_nodes (fun x hx hxG => by_contra fun hnot => ?_)
      hpos_dom_sm
    obtain ⟨y, hy, hyG, hpot⟩ := diffExpand_exists_high_potential hk hDz_sm hpos_sm hx hxG hnot
    linarith [hdiff_hp hz y hy hyG]

/-- Weight bounds for all truncation and node families produced by `restrictRawPairDNF`. -/
theorem restrictRawPairDNF_weights_le {U U' : Finset (Fin n)} {G_step : Finset (Edge n)}
    {p M_dom M_neg γ' : ℝ} {s r : ℕ} {F : PairDNF n}
    (hp0 : 0 ≤ p) (hγ'0 : 0 ≤ γ') (hs : 1 ≤ s)
    (hγ'_sm : γ' * ((2 : ℝ) ^ (2 * s * r + 1)) ^ s ≤ 1)
    (hF : RawPairDNF.WellFormed (cliqueEdges U) p M_dom M_neg r F)
    (hsh : ShrinkGoodFor U' G_step p γ' F) :
    let γ₁ := γ' * ((2 : ℝ) ^ (2 * s * r + 1)) ^ s
    (weightSum p (restrictFiberTrunc U' G_step s F) ≤ γ' * ((2 : ℝ) ^ (s * r) * γ') ^ s ∧
     weightSum p (restrictFiberNodes U' G_step s F) ≤ γ' * (1 + (2 : ℝ) ^ (s * r) * γ') ^ s ∧
     weightSum p (posBranch s (restrictZeroList U' G_step F)).trunc ≤
       ((2 : ℝ) ^ (s * r) * γ') ^ s ∧
     weightSum p (posBranch s (restrictZeroList U' G_step F)).nodes ≤
       (1 + (2 : ℝ) ^ (s * r) * γ') ^ s) ∧
    (restrictZeroA U' G_step F ≠ ∅ →
      weightSum p (diffExpand s (restrictDZero U' G_step s F)
        (restrictPosPair U' G_step s F) ∅).trunc ≤
          γ₁ * ((2 : ℝ) ^ ((s + 1) * (s * r)) * γ₁) ^ s ∧
      weightSum p (diffExpand s (restrictDZero U' G_step s F)
        (restrictPosPair U' G_step s F) ∅).nodes ≤
          γ₁ * (1 + (2 : ℝ) ^ ((s + 1) * (s * r)) * γ₁) ^ s) := by
  intro γ₁
  have hγ'1 : γ' ≤ 1 :=
    (le_mul_of_one_le_right hγ'0 (one_le_pow₀ (one_le_pow₀ (by norm_num)))).trans hγ'_sm
  have hpos_wf := restrictPosPair_wellFormed hp0 hγ'0 hs hγ'_sm hF hsh
  have hposDom_w : weightSum p (restrictPosDom U' G_step F) ≤ γ' := weightSum_le_of_isSpread
    (fun A' hA' => (hpos_wf.1 A' hA').1)
    (hsh.1.mono_set hp0 (restrictPosDom_subset_restrictPosDNF U' G_step F))
  have hfib_props : ∀ A' ∈ restrictPosDom U' G_step F,
      (∀ D ∈ restrictFiber U' G_step F A', IsSpread p γ' D ∧ ∀ C ∈ D, C.card ≤ r) ∧
      ∀ B ∈ (posBranch s (restrictFiber U' G_step F A')).nodes, Disjoint B A' := fun A' _ =>
    let hfb := restrictFiber_bnd hF hsh A'
    ⟨fun D hD => ⟨(hfb D hD).2.1, fun C hC => ((hfb D hD).1 C hC).2.1⟩, fun B hB =>
      disjoint_of_subset_left (posBranch_nodes_props (V := cliqueEdges U' \ A') (r := r)
        (fun D hD C hC => ⟨((hfb D hD).1 C hC).2.1,
          subset_sdiff.mpr ⟨((hfb D hD).1 C hC).2.2, (hfb D hD).2.2 C hC⟩⟩) B hB).2
        disjoint_sdiff_self_left⟩
  have hzl_props : ∀ D ∈ restrictZeroList U' G_step F, IsSpread p γ' D ∧ ∀ C ∈ D, C.card ≤ r :=
    fun D hD => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hD
      have hb := restrictSurv_neg_props hF hsh (mem_filter.mp (mem_toList.mp hA)).1
      exact ⟨hb.2.1, fun C hC => (hb.1 C hC).2.1⟩
  have hfib_weight : ∀ (g : Finset (Edge n) → PosDNF n) (B : ℝ),
      (∀ A' ∈ restrictPosDom U' G_step F,
        (∀ C ∈ g A', Disjoint C A') ∧ weightSum p (g A') ≤ B) → 0 ≤ B →
      weightSum p ((restrictPosDom U' G_step F).biUnion fun A' => (g A').image (A' ∪ ·)) ≤
        γ' * B := fun g B hg hB => by
    refine (weightSum_biUnion_le_sum hp0 _ _).trans ?_
    refine (sum_le_sum fun A' hA' =>
        (sum_image_le_of_nonneg fun _ _ => pow_nonneg hp0 _).trans ?_).trans
      ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hposDom_w hB))
    rw [sum_congr (g := fun C => p ^ A'.card * p ^ C.card) rfl fun C hC => by
        rw [card_union_of_disjoint ((hg A' hA').1 C hC).symm, pow_add], ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hg A' hA').2 (pow_nonneg hp0 _)
  refine ⟨⟨hfib_weight _ _ (fun A' hA' =>
        ⟨fun C hC => (hfib_props A' hA').2 C (posBranch_trunc_subset_nodes s _ hC),
          posBranch_trunc_weight_le hp0 hγ'0 (hfib_props A' hA').1⟩) (by positivity),
      hfib_weight _ _ (fun A' hA' =>
        ⟨(hfib_props A' hA').2, posBranch_nodes_weight_le hp0 hγ'0 (hfib_props A' hA').1⟩)
        (by positivity),
      posBranch_trunc_weight_le hp0 hγ'0 hzl_props,
      posBranch_nodes_weight_le hp0 hγ'0 hzl_props⟩, fun hz => ?_⟩
  have hDz_bnd := restrictDZero_boundedIn (s := s) hF hsh hz
  have hDz_w : weightSum p (restrictDZero U' G_step s F) ≤ γ₁ := weightSum_le_of_isSpread
    (fun B hB => (hDz_bnd B hB).1) (posBranch_isSpread hp0 hγ'0 hγ'1 hzl_props)
  let hpos_hF := And.intro hpos_wf.2.1 (And.intro (fun A' hA' => (hpos_wf.1 A' hA').2.1)
    fun A' hA' => And.intro (hpos_wf.2.2 A' hA').2.1 fun C hC => ((hpos_wf.2.2 A' hA').1 C hC).2.1)
  have hmul_eq : s * r + s * (s * r) = (s + 1) * (s * r) := by ring
  exact ⟨(diffExpand_trunc_weight_le (s := s) (r₀ := s * r) (r := s * r) hp0 (by positivity)
      (fun B hB => (hDz_bnd B hB).2.1) hpos_hF).trans
      (hmul_eq ▸ mul_le_mul_of_nonneg_right hDz_w (by positivity)),
    (diffExpand_nodes_weight_le (s := s) (r₀ := s * r) (r := s * r) hp0 (by positivity)
      (fun B hB => (hDz_bnd B hB).2.1) hpos_hF).trans
      (hmul_eq ▸ mul_le_mul_of_nonneg_right hDz_w (by positivity))⟩

end Cslib.Circuits.Boolean.RossmanClique
