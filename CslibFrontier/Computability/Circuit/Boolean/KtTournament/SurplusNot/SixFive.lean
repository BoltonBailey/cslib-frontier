/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KtTournament.SurplusNot.Recurrence
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# `(6, 5)` joint-monotonicity ceiling and 4-level separation `14 < 16 < 17 < 38`

This module proves the unconditional `(6, 5)` joint-monotonicity ceiling
(`1 + trChain p X ≤ 14` for every De Morgan program with at most `6` negation gates and at most `5`
direct edges), the resulting `Δ = 2` zero-edge-savings rigidity at `t₀ = 4`
(`edgeCount_ge_choose_of_t0_four_delta_two`), the exact DAG ceiling `phiCap G ≤ 16` at `(6, 5)`,
and the kernel-checked witnesses establishing the strict 4-level separation `14 < 16 < 17 < 38`
between circuit transitions, DAG capacity `phiCap`, 1-D DP bound `phi1DStar`, and degree-only
bound `phiDegStar`.

All definitions, witnesses, and theorems in this module are original; background on
negation-limited Boolean circuit complexity appears in [Markov1958], [Fischer1975], and
[BealsNishinoTanaka1998].

## Main definitions

* `Cslib.Circuits.Boolean.KtTournament.witnessSixFive`: concrete `13`-input, `6`-NOT, `5`-edge
  circuit achieving `1 + trChain = 14`.
* `Cslib.Circuits.Boolean.KtTournament.grayCodeDAG`: concrete `6`-vertex, `5`-edge topological
  DAG with `phiCap = 16`.

## Main results

* `Cslib.Circuits.Boolean.KtTournament.phiCap_le_sixteen_of_six_five`: exact DAG upper bound
  `phiCap G ≤ 16` at `(6, 5)`.
* `Cslib.Circuits.Boolean.KtTournament.one_add_trChain_le_fourteen_of_six_five`: unconditional
  `1 + trChain p X ≤ 14` for all De Morgan programs with at most `6` negation gates and `≤ 5`
  direct edges.
* `Cslib.Circuits.Boolean.KtTournament.edgeCount_ge_choose_of_t0_four_delta_two`: `Δ = 2` saves
  `0` direct edges at `t₀ = 4` (for all circuits with at most `6` negation gates).
* `Cslib.Circuits.Boolean.KtTournament.four_level_separation_six_five`: exact 4-level separation
  `14 < 16 < 17 < 38` at `(6, 5)` with kernel-checked witnesses.

## Implementation notes

* The proof of `one_add_trChain_le_fourteen_of_six_five` splits cleanly into three stages:
  1. `phiCap_le_fourteen_or_deg_three` reduces `6`-vertex, `5`-edge DAGs to either `phiCap ≤ 14`
     or a `DegThreeSplit` vertex `v` of in-degree `3` with residual `capAt` sum `≤ 7`.
  2. `exists_chainTriple_of_drop_sum_ge_six` shows that if the predecessors of `v` have total drop
     count `≥ 6`, then `inNbrs v = {b, c, w}` with `inNbrs c = {b}` and `inDeg w = 0`.
  3. `card_minFlipSteps_le_six_of_chain` applies a 3-case pigeonhole argument on `(b, c)` across
     the `w = true` and `w = false` fibers to force `|minFlipSteps X v| ≤ 6`.
* To kernel-check `witnessSixFive`, `Program.evalVector` and `reachMonPass` evaluate wires and
  monotone reachability in a single linear pass over the 27-gate canonical program.

## References

* [R. Beals, T. Nishino, and K. Tanaka, *On the complexity of negation-limited Boolean
  networks*][BealsNishinoTanaka1998]
* [M. J. Fischer, *The complexity of negation-limited networks — a brief survey*][Fischer1975]
* [A. A. Markov, *On the inversion complexity of a system of functions* (J. ACM)][Markov1958]
-/

public section

namespace Cslib.Circuits.Boolean.KtTournament

open Finset

/-! ### `(6, 5)` DAG trichotomy and `phiCap ≤ 16` ceiling -/

/-- Exceptional `(6, 5)` DAG configuration: a vertex `v` of in-degree `3` whose remaining five
vertices have total in-degree `2` and total capacity `≤ 7`. -/
private structure DegThreeSplit {t : ℕ} (G : TopoDAG t) (v : Fin t) : Prop where
  inDeg_eq_three : G.inDeg v = 3
  sum_erase_inDeg : ∑ u ∈ Finset.univ.erase v, G.inDeg u = 2
  sum_erase_capAt : ∑ u ∈ Finset.univ.erase v, G.capAt u ≤ 7

/-- If the five vertices other than `v` in a `6`-vertex DAG have total in-degree `≤ 1`, then
`G.phiCap ≤ 14`. -/
private theorem phiCap_le_fourteen_of_erase_sum_le_one (G : TopoDAG 6) (v : Fin 6)
    (hsum1 : ∑ u ∈ Finset.univ.erase v, G.inDeg u ≤ 1) : G.phiCap ≤ 14 := by
  have hstep : ∀ u ∈ Finset.univ.erase v, G.capAt u ≤ 1 + G.inDeg u := by
    intro u hu
    have h1 := G.capAt_le_two_pow_inDeg u
    have h2 := le_trans (Finset.single_le_sum (f := G.inDeg) (fun _ _ => Nat.zero_le _) hu) hsum1
    interval_cases (G.inDeg u) <;> simp_all only [pow_zero, pow_one, add_zero, le_rfl]
  have hrest : ∑ u ∈ Finset.univ.erase v, G.capAt u ≤ 6 := by
    have hsum := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hsum
    omega
  have hanc_sub : G.ancFinset v ⊆ Finset.univ.erase v := fun u hu =>
    Finset.mem_erase.mpr ⟨fun h => lt_irrefl _ (h ▸ TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu)),
      Finset.mem_univ u⟩
  have hv_cap : G.capAt v ≤ 7 :=
    le_trans (G.capAt_le_one_add_sum_anc v)
      (Nat.add_le_add_left (le_trans (Finset.sum_le_sum_of_subset hanc_sub) hrest) 1)
  rw [TopoDAG.phiCap_eq_one_add_sum, ← Finset.add_sum_erase _ (G.capAt) (Finset.mem_univ v)]
  omega

/-- If every vertex of a `6`-vertex DAG with `≤ 5` edges has in-degree `≤ 2`, then
`G.phiCap ≤ 14`. -/
private theorem phiCap_le_fourteen_of_inDeg_le_two (G : TopoDAG 6)
    (hE : ∑ i : Fin 6, G.inDeg i ≤ 5) (hdeg : ∀ i : Fin 6, G.inDeg i ≤ 2) :
    G.phiCap ≤ 14 := by
  have hstep : ∀ i : Fin 6, 2 * G.capAt i ≤ 2 + 3 * G.inDeg i := by
    intro i
    have h1 := G.capAt_le_two_pow_inDeg i
    have h2 := hdeg i
    interval_cases (G.inDeg i) <;> omega
  have htot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    Finset.card_fin, ← Finset.mul_sum] at htot
  rw [TopoDAG.phiCap_eq_one_add_sum]
  omega

/-- Every `6`-vertex topological DAG with `≤ 5` edges either has `phiCap ≤ 14` directly or has a
vertex `v` satisfying `DegThreeSplit G v`. -/
private theorem phiCap_le_fourteen_or_deg_three {t : ℕ} (ht : t = 6) (G : TopoDAG t)
    (hE : G.edgeCount ≤ 5) :
    G.phiCap ≤ 14 ∨ ∃ v : Fin t, DegThreeSplit G v := by
  subst ht
  rw [TopoDAG.edgeCount_eq_sum_inDeg] at hE
  -- Case 1: some vertex has in-degree `≥ 4`.
  by_cases hex4 : ∃ v : Fin 6, 4 ≤ G.inDeg v
  · obtain ⟨v, hv4⟩ := hex4
    rw [← Finset.add_sum_erase _ (G.inDeg) (Finset.mem_univ v)] at hE
    exact Or.inl (phiCap_le_fourteen_of_erase_sum_le_one G v (by omega))
  · push Not at hex4
    -- Case 2: some vertex `v` has in-degree `3`.
    by_cases hex3 : ∃ v : Fin 6, G.inDeg v = 3
    · obtain ⟨v, hv3⟩ := hex3
      rw [← Finset.add_sum_erase _ (G.inDeg) (Finset.mem_univ v)] at hE
      have hsum2 : ∑ u ∈ Finset.univ.erase v, G.inDeg u ≤ 2 := by omega
      by_cases hsum_eq2 : ∑ u ∈ Finset.univ.erase v, G.inDeg u = 2
      · by_cases hex2 : ∃ w ∈ Finset.univ.erase v, G.inDeg w = 2
        · -- Subcase 2a: the residual `2` edges concentrate on a single vertex `w ≠ v`.
          obtain ⟨w, hw_mem, hw2⟩ := hex2
          have hother : ∀ u ∈ (Finset.univ.erase v).erase w, G.inDeg u = 0 := by
            intro u hu
            rw [← Finset.add_sum_erase _ (G.inDeg) hw_mem] at hsum_eq2
            have := Finset.single_le_sum (f := G.inDeg) (fun _ _ => Nat.zero_le _) hu
            omega
          have hrest4 : ∑ u ∈ (Finset.univ.erase v).erase w, G.capAt u ≤ 4 := by
            have h1 := Finset.sum_le_card_nsmul _ G.capAt 1 fun u hu => by
              have h := G.capAt_le_two_pow_inDeg u
              rwa [hother u hu, pow_zero] at h
            simpa only [smul_eq_mul, mul_one, Finset.card_erase_of_mem hw_mem,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] using h1
          by_cases hv_anc : v ∈ G.ancFinset w
          · left
            have hanc_v_sub : G.ancFinset v ⊆ (Finset.univ.erase v).erase w := fun u hu => by
              have huv : u.val < v.val := TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu)
              have hvw_lt : v.val < w.val := TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hv_anc)
              have huw : u ≠ w := Fin.ne_of_val_ne (by omega)
              have huv' : u ≠ v := Fin.ne_of_val_ne (by omega)
              exact Finset.mem_erase.mpr ⟨huw, Finset.mem_erase.mpr ⟨huv', Finset.mem_univ u⟩⟩
            have hcap_v : G.capAt v ≤ 5 :=
              le_trans (G.capAt_le_one_add_sum_anc v)
                (Nat.add_le_add_left (le_trans (Finset.sum_le_sum_of_subset hanc_v_sub) hrest4) 1)
            have hcap_w : G.capAt w ≤ 4 := by
              have h := G.capAt_le_two_pow_inDeg w
              rwa [hw2] at h
            rw [TopoDAG.phiCap_eq_one_add_sum,
              ← Finset.add_sum_erase _ (G.capAt) (Finset.mem_univ v),
              ← Finset.add_sum_erase _ (G.capAt) hw_mem]
            omega
          · right
            refine ⟨v, hv3, hsum_eq2, ?_⟩
            have hcap_w : G.capAt w ≤ 3 := G.capAt_le_three_of_inDeg_two w hw2 fun u hu =>
              hother u (Finset.mem_erase.mpr
                ⟨fun h => lt_irrefl _ (h ▸ TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu)),
                  Finset.mem_erase.mpr ⟨fun h => hv_anc (h ▸ hu), Finset.mem_univ u⟩⟩)
            rw [← Finset.add_sum_erase _ (G.capAt) hw_mem]
            omega
        · -- Subcase 2b: every vertex `u ≠ v` has in-degree `≤ 1`.
          right
          push Not at hex2
          refine ⟨v, hv3, hsum_eq2, ?_⟩
          have hstep : ∀ u ∈ Finset.univ.erase v, G.capAt u ≤ 1 + G.inDeg u := by
            intro u hu
            have h1 := G.capAt_le_two_pow_inDeg u
            have h2 := le_trans (Finset.single_le_sum (f := G.inDeg)
              (fun _ _ => Nat.zero_le _) hu) hsum2
            have hne := hex2 u hu
            have hle1 : G.inDeg u ≤ 1 := by omega
            interval_cases (G.inDeg u) <;> simp_all only [pow_zero, pow_one, add_zero, le_rfl]
          have htot := Finset.sum_le_sum hstep
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at htot
          omega
      · exact Or.inl (phiCap_le_fourteen_of_erase_sum_le_one G v (by omega))
    · -- Case 3: every vertex has in-degree `≤ 2`.
      push Not at hex3
      exact Or.inl (phiCap_le_fourteen_of_inDeg_le_two G hE fun i => by
        have hlt4 := hex4 i
        have hne3 := hex3 i
        omega)

/-- Exact upper bound `phiCap G ≤ 16` for every `6`-vertex topological DAG with `≤ 5` edges. -/
theorem phiCap_le_sixteen_of_six_five (G : TopoDAG 6) (hE : G.edgeCount ≤ 5) : G.phiCap ≤ 16 := by
  rcases phiCap_le_fourteen_or_deg_three rfl G hE with h14 | ⟨v, hsplit⟩
  · omega
  · rw [TopoDAG.phiCap_eq_one_add_sum,
      ← Finset.add_sum_erase _ (G.capAt) (Finset.mem_univ v)]
    have hv_cap : G.capAt v ≤ 8 := by
      have h := G.capAt_le_two_pow_inDeg v
      rwa [hsplit.inDeg_eq_three] at h
    have hrest := hsplit.sum_erase_capAt
    omega

/-- Every topological DAG on at most `5` vertices with at most `5` edges has `phiCap ≤ 14`. -/
private theorem phiCap_le_fourteen_of_le_five {t : ℕ} (ht : t ≤ 5) (G : TopoDAG t)
    (hE : G.edgeCount ≤ 5) : G.phiCap ≤ 14 := by
  by_cases ht3 : t ≤ 3
  · exact G.phiCap_le_two_pow.trans ((Nat.pow_le_pow_right (by omega) ht3).trans (by decide))
  · by_cases ht4 : t = 4
    · subst ht4
      have hc : Nat.choose 4 2 = 6 := by decide
      exact (G.phiCap_le_three_mul_pow_of_edgeCount_lt (by omega) (by omega)).trans (by decide)
    · -- Pad `G : TopoDAG 5` with an isolated vertex `5` to obtain `G' : TopoDAG 6`.
      have ht5 : t = 5 := by omega
      subst ht5
      let G' : TopoDAG 6 := {
        edge j i := if h : j.val < 5 ∧ i.val < 5 then G.edge ⟨j.val, h.1⟩ ⟨i.val, h.2⟩ else false
        edge_lt j i h := by
          split_ifs at h with hlt
          exact G.edge_lt _ _ h
      }
      have hres : G'.restrictPrefix 5 (by omega) = G := by
        ext j i
        simp [G', j.isLt, i.isLt]
      have hinDeg5 : G'.inDeg 5 = 0 := by
        rw [TopoDAG.inDeg_eq_card_inNbrs, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have h := TopoDAG.mem_inNbrs.mp hj
        dsimp only [G'] at h
        split_ifs at h with hlt
        omega
      have hcap5 : G'.capAt 5 = 1 := by
        rw [TopoDAG.capAt_eq, hinDeg5, pow_zero, min_eq_left (Nat.le_add_right 1 _)]
      have hE' : G'.edgeCount ≤ 5 := by
        have h := G'.edgeCount_restrictPrefix_succ (k := 5) (by omega)
        rw [TopoDAG.edgeCount_restrictPrefix_self, hres] at h
        change G'.edgeCount = G.edgeCount + G'.inDeg 5 at h
        omega
      have hlast5 : Fin.last 5 = (5 : Fin 6) := rfl
      have hphi_eq : G'.phiCap = G.phiCap + 1 := by
        rw [TopoDAG.phiCap_eq_one_add_sum, Fin.sum_univ_castSucc, TopoDAG.phiCap_eq_one_add_sum,
          Finset.sum_congr (f := fun i : Fin 5 => G'.capAt i.castSucc) rfl fun i _ =>
            (G'.capAt_restrictPrefix (by omega) i).symm.trans (congrArg (fun H => H.capAt i) hres),
          hlast5, hcap5]
        exact (Nat.add_assoc ..).symm
      rcases phiCap_le_fourteen_or_deg_three rfl G' hE' with h14 | ⟨v, hsplit⟩
      · omega
      · have hv_ne5 : v ≠ 5 := by
          intro h
          subst h
          have hv3 := hsplit.inDeg_eq_three
          omega
        have hanc_sub : G'.ancFinset v ⊆ (Finset.univ.erase v).erase 5 := fun u hu => by
          have huv := TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu)
          have hvLt := v.isLt
          have hv5 := Fin.val_ne_of_ne hv_ne5
          exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by omega),
            Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by omega), Finset.mem_univ u⟩⟩
        have h1 := Finset.sum_le_sum_of_subset (f := G'.capAt) hanc_sub
        have hv_cap := G'.capAt_le_one_add_sum_anc v
        have hsum5 := Finset.add_sum_erase _ G'.capAt
          (Finset.mem_erase.mpr ⟨hv_ne5.symm, Finset.mem_univ (5 : Fin 6)⟩)
        have hphi' := TopoDAG.phiCap_eq_one_add_sum G'
        have hsumv := Finset.add_sum_erase Finset.univ G'.capAt (Finset.mem_univ v)
        have hrest := hsplit.sum_erase_capAt
        omega

/-! ### Joint-monotonicity ceiling `1 + trChain C X ≤ 14` at `(6, 5)` -/

/-- Forced local predecessor structure around the degree-`3` vertex `v`: `inNbrs v = {b, c, w}`,
where `c` has unique direct predecessor `b` and `w` has in-degree `0`. -/
private structure ChainTriple {t : ℕ} (G : TopoDAG t) (v b c w : Fin t) : Prop where
  inNbrs_v : G.inNbrs v = {b, c, w}
  inNbrs_c : G.inNbrs c = {b}
  inDeg_w : G.inDeg w = 0

/-- Key 3-case pigeonhole lemma: if `v` sits atop a `ChainTriple`, then
`|minFlipSteps p X v| ≤ 6`. -/
private theorem card_minFlipSteps_le_six_of_chain {n g m : ℕ} (p : Program Boolean.signature n g)
    (X : MonoChain n m) {v b c w : Fin p.notCount}
    (htriple : ChainTriple (directNotDAG p) v b c w) :
    (minFlipSteps p X v).card ≤ 6 := by
  classical
  -- Phase 1: `b → c` antitone coupling on `X`.
  have hc_anti : ∀ {r₁ r₂ : Fin m}, r₁.val ≤ r₂.val →
      evalNot p (X.pts r₁.castSucc) b ≤ evalNot p (X.pts r₂.castSucc) b →
      evalNot p (X.pts r₂.castSucc) c ≤ evalNot p (X.pts r₁.castSucc) c := fun {r₁ r₂} hle hb =>
    evalNot_anti_of_inNbrs p (X.mono_le (a := r₁.castSucc) (b := r₂.castSucc) hle) fun u hu =>
      (Finset.mem_singleton.mp (show u ∈ ({b} : Finset _) from
        htriple.inNbrs_c ▸ TopoDAG.mem_inNbrs.mpr hu) : u = b) ▸ hb
  -- Phase 2: partition `minFlipSteps p X v` by `w`; all `w = true` steps precede `w = false`.
  let S := minFlipSteps p X v
  let fiber (val : Bool) := S.filter (fun r => evalNot p (X.pts r.castSucc) w = val)
  have hcard_split : (minFlipSteps p X v).card = (fiber true).card + (fiber false).card := by
    simpa only [fiber, Bool.not_eq_true] using
      (Finset.card_filter_add_card_filter_not (s := S)
        (p := fun r => evalNot p (X.pts r.castSucc) w = true)).symm
  have hlt_tf : ∀ r₁ ∈ fiber true, ∀ r₂ ∈ fiber false, r₁.val < r₂.val := by
    intro r₁ hr₁ r₂ hr₂
    by_contra hge
    have hle_step : r₂.castSucc.val ≤ r₁.castSucc.val := by
      simp only [Fin.val_castSucc]
      omega
    have hle := evalNot_anti_of_inNbrs p (X.mono_le hle_step) fun u hu => by
      have hNw := htriple.inDeg_w
      rw [TopoDAG.inDeg_eq_card_inNbrs, Finset.card_eq_zero] at hNw
      exact absurd (hNw ▸ TopoDAG.mem_inNbrs.mpr hu) (Finset.notMem_empty u)
    rw [(Finset.mem_filter.mp hr₁).2, (Finset.mem_filter.mp hr₂).2] at hle
    exact absurd (hle rfl) Bool.noConfusion
  -- Phase 3: `(b, c)` is injective on each `w`-fiber, yielding fiber cardinality bounds.
  let bc (r : Fin m) : Bool × Bool :=
    (evalNot p (X.pts r.castSucc) b, evalNot p (X.pts r.castSucc) c)
  have hinj_fiber (val : Bool) : Set.InjOn bc (fiber val : Set (Fin m)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    wlog hlt : r₁.val < r₂.val generalizing r₁ r₂
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt) with h | h
      · exact Fin.ext h.symm
      · exact (this hr₂ hr₁ heq.symm h).symm
    exact absurd (fun u hu => by
      have hum : u ∈ ({b, c, w} : Finset (Fin p.notCount)) :=
        htriple.inNbrs_v ▸ TopoDAG.mem_inNbrs.mpr hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hum
      rcases hum with rfl | rfl | rfl
      · exact le_of_eq (congrArg Prod.fst heq)
      · exact le_of_eq (congrArg Prod.snd heq)
      · exact le_of_eq ((Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm))
      (not_inNbrs_le_of_minFlipSteps_lt p X v (Finset.mem_filter.mp hr₁).1
        (Finset.mem_filter.mp hr₂).1 hlt)
  have hfiber_le (val : Bool) (T : Finset (Bool × Bool))
      (hsub : (fiber val).image bc ⊆ T) : (fiber val).card ≤ T.card :=
    (Finset.card_image_of_injOn (hinj_fiber val)).symm.trans_le (Finset.card_le_card hsub)
  have hfiber_le2 (val cval : Bool)
      (hc : ∀ r ∈ fiber val, evalNot p (X.pts r.castSucc) c = cval) : (fiber val).card ≤ 2 :=
    (hfiber_le val {(false, cval), (true, cval)} fun q hq => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      simp only [bc, hc r hr, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true]
      cases evalNot p (X.pts r.castSucc) b <;> simp).trans_eq
      (by cases cval <;> decide)
  have hle4 (val : Bool) : (fiber val).card ≤ 4 :=
    (hfiber_le val Finset.univ (Finset.subset_univ _)).trans_eq (by decide)
  -- Phase 4: 3-case pigeonhole on `(false, false)` (`w = true`) and `(true, true)` (`w = false`).
  by_cases hff : (false, false) ∈ (fiber true).image bc
  · obtain ⟨r₀, hr₀, hbc₀⟩ := Finset.mem_image.mp hff
    have ⟨hbr₀, hcr₀⟩ := Prod.mk.inj hbc₀
    have hfalse_le2 := hfiber_le2 false false fun r hr => Bool.eq_false_iff.mpr fun h =>
      Bool.noConfusion ((hcr₀ ▸ hc_anti (Nat.le_of_lt (hlt_tf r₀ hr₀ r hr))
        (hbr₀ ▸ Bool.false_le _)) h)
    have htrue_le4 := hle4 true
    omega
  · by_cases htt : (true, true) ∈ (fiber false).image bc
    · obtain ⟨r₀, hr₀, hbc₀⟩ := Finset.mem_image.mp htt
      have ⟨hbr₀, hcr₀⟩ := Prod.mk.inj hbc₀
      have htrue_le2 := hfiber_le2 true true fun r hr =>
        (hcr₀ ▸ hc_anti (Nat.le_of_lt (hlt_tf r hr r₀ hr₀)) (hbr₀ ▸ Bool.le_true _)) rfl
      have hfalse_le4 := hle4 false
      omega
    · have hle3 (val : Bool) (q : Bool × Bool) (hq : q ∉ (fiber val).image bc) :
          (fiber val).card ≤ 3 := by
        refine (hfiber_le val (Finset.univ.erase q)
          (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hq⟩)).trans_eq ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ q)]
        decide
      have htrue_le3 := hle3 true (false, false) hff
      have hfalse_le3 := hle3 false (true, true) htt
      omega

/-- Forced-structure lemma: if `v` is a `DegThreeSplit` vertex whose three direct predecessors
accumulate at least `6` drop steps along `X`, then `v` sits atop a `ChainTriple`. -/
private theorem exists_chainTriple_of_drop_sum_ge_six {n g m : ℕ}
    (p : Program Boolean.signature n g) (X : MonoChain n m) {v : Fin p.notCount}
    (hsplit : DegThreeSplit (directNotDAG p) v)
    (hdrop_ge : 6 ≤ ∑ u ∈ (directNotDAG p).inNbrs v, (dropSteps p X u).card) :
    ∃ b c w : Fin p.notCount, ChainTriple (directNotDAG p) v b c w := by
  let G := directNotDAG p
  let drop (u : Fin p.notCount) := (dropSteps p X u).card
  change 6 ≤ ∑ u ∈ G.inNbrs v, drop u at hdrop_ge
  have hdrop_rec (u : Fin p.notCount) : drop u ≤ 1 + ∑ q ∈ G.inNbrs u, drop q :=
    card_dropSteps_le_inNbrs p X u
  have hdrop0 (u : Fin p.notCount) (hu0 : G.inDeg u = 0) : drop u ≤ 1 := by
    rw [TopoDAG.inDeg_eq_card_inNbrs, Finset.card_eq_zero] at hu0
    simpa only [hu0, Finset.sum_empty, add_zero] using hdrop_rec u
  have hsum_zero (T : Finset (Fin p.notCount)) (h0 : ∀ z ∈ T, G.inDeg z = 0) :
      ∑ z ∈ T, drop z ≤ T.card :=
    (Finset.sum_le_card_nsmul T drop 1 fun z hz => hdrop0 z (h0 z hz)).trans_eq
      (by rw [smul_eq_mul, mul_one])
  have hNv_sub : G.inNbrs v ⊆ Finset.univ.erase v := fun u hu => Finset.mem_erase.mpr
    ⟨fun h => lt_irrefl _ (h ▸ G.edge_lt _ _ (TopoDAG.mem_inNbrs.mp hu)), Finset.mem_univ u⟩
  have hNv_card : (G.inNbrs v).card = 3 := by
    rw [← TopoDAG.inDeg_eq_card_inNbrs, hsplit.inDeg_eq_three]
  -- Phase 1: find a 2-step chain `b → c → v` with `drop b ≥ 2`.
  have hsum2 := hsplit.sum_erase_inDeg
  have hex_cb : ∃ c ∈ G.inNbrs v, ∃ b ∈ G.inNbrs c, 2 ≤ drop b := by
    have h3 : 3 ≤ ∑ u ∈ G.inNbrs v, ∑ q ∈ G.inNbrs u, drop q := by
      have h := Finset.sum_le_sum fun u (_ : u ∈ G.inNbrs v) => hdrop_rec u
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hNv_card] at h
      omega
    have h2 : ∑ u ∈ G.inNbrs v, ∑ _q ∈ G.inNbrs u, (1 : ℕ) ≤ 2 := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_one, ← TopoDAG.inDeg_eq_card_inNbrs]
        using (Finset.sum_le_sum_of_subset (f := G.inDeg) hNv_sub).trans_eq hsum2
    by_contra hall
    push Not at hall
    have hbound := Finset.sum_le_sum fun u hu =>
      Finset.sum_le_sum fun q hq => Nat.le_of_lt_succ (hall u hu q hq)
    omega
  obtain ⟨c, hc_mem, b, hb_mem, hb_drop2⟩ := hex_cb
  have hbc_lt := G.edge_lt _ _ (TopoDAG.mem_inNbrs.mp hb_mem)
  have hcv_lt := G.edge_lt _ _ (TopoDAG.mem_inNbrs.mp hc_mem)
  have hc_pos : 1 ≤ G.inDeg c :=
    TopoDAG.inDeg_eq_card_inNbrs G c ▸ Finset.card_pos.mpr ⟨b, hb_mem⟩
  have hb_pos : 1 ≤ G.inDeg b :=
    Nat.pos_of_ne_zero fun h0 => absurd (hdrop0 b h0) (by omega)
  -- Phase 2: `b` and `c` use both remaining edges, so every other vertex outside `v` has `inDeg 0`.
  rw [← Finset.add_sum_erase _ G.inDeg (hNv_sub hc_mem),
    ← Finset.add_sum_erase _ G.inDeg
      (Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (ne_of_lt hbc_lt),
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by omega), Finset.mem_univ b⟩⟩)] at hsum2
  have hother0 (u : Fin p.notCount) (huv : u ≠ v) (huc : u ≠ c) (hub : u ≠ b) :
      G.inDeg u = 0 := by
    have := Finset.single_le_sum (f := G.inDeg) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr
        ⟨hub, Finset.mem_erase.mpr ⟨huc, Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩⟩⟩)
    omega
  have hb_eq : G.inNbrs c = {b} := by
    have hc1 : G.inDeg c = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by rw [← TopoDAG.inDeg_eq_card_inNbrs, hc1])
    rw [hx] at hb_mem ⊢
    rw [Finset.mem_singleton.mp hb_mem]
  -- Phase 3: force `b ∈ inNbrs v` and extract the third isolated predecessor `w`.
  have hdc_le3 : drop c ≤ 3 := by
    have hb1 : G.inDeg b = 1 := by omega
    have hdb_le2 : drop b ≤ 2 :=
      (hdrop_rec b).trans (Nat.add_le_add_left ((hsum_zero (G.inNbrs b) fun q hq => by
        have hqb := G.edge_lt _ _ (TopoDAG.mem_inNbrs.mp hq)
        exact hother0 q (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
          (Fin.ne_of_val_ne (by omega))).trans
        (by rw [← TopoDAG.inDeg_eq_card_inNbrs, hb1])) 1)
    have h := hdrop_rec c
    rw [hb_eq, Finset.sum_singleton] at h
    omega
  have hb_mem_Nv : b ∈ G.inNbrs v := by
    by_contra hnot_b
    have hsplit_drop := Finset.add_sum_erase _ drop hc_mem
    have hrem := hsum_zero ((G.inNbrs v).erase c) fun u hu =>
      hother0 u (Finset.mem_erase.mp (hNv_sub (Finset.mem_erase.mp hu).2)).1
        (Finset.mem_erase.mp hu).1 fun h => hnot_b (h ▸ (Finset.mem_erase.mp hu).2)
    rw [Finset.card_erase_of_mem hc_mem, hNv_card] at hrem
    omega
  have hbc_mem : b ∈ (G.inNbrs v).erase c :=
    Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (ne_of_lt hbc_lt), hb_mem_Nv⟩
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem hbc_mem, Finset.card_erase_of_mem hc_mem, hNv_card])
  obtain ⟨hw_nb, hw_nc, hw_Nv⟩ : w ≠ b ∧ w ≠ c ∧ w ∈ G.inNbrs v := by
    simpa only [Finset.mem_erase] using
      (hw_eq ▸ Finset.mem_singleton_self w : w ∈ ((G.inNbrs v).erase c).erase b)
  refine ⟨b, c, w, ?_, hb_eq, hother0 w (Finset.mem_erase.mp (hNv_sub hw_Nv)).1 hw_nc hw_nb⟩
  rw [Finset.insert_comm, ← hw_eq, Finset.insert_erase hbc_mem, Finset.insert_erase hc_mem]

/-- **Unconditional `(6, 5)` joint-monotonicity ceiling.** Every De Morgan program `p` (on
any number of inputs and of arbitrary size) with at most `6` negation gates and at most `5` direct
edges satisfies `1 + trChain p X ≤ 14` on every monotone chain `X`. -/
theorem one_add_trChain_le_fourteen_of_six_five {n g m : ℕ} (p : Program Boolean.signature n g)
    (hnot : p.notCount ≤ 6) (hE : (directNotDAG p).edgeCount ≤ 5) (X : MonoChain n m) :
    1 + trChain p X ≤ 14 := by
  by_cases hnot6 : p.notCount = 6
  · rcases phiCap_le_fourteen_or_deg_three hnot6 (directNotDAG p) hE with h14 | ⟨v, hsplit⟩
    · exact le_trans (one_add_trChain_le_phiCap p X) h14
    · have hrest_flip : ∑ u ∈ Finset.univ.erase v, (minFlipSteps p X u).card ≤ 7 :=
        le_trans (Finset.sum_le_sum fun u _ => card_minFlipSteps_le_capAt p X u)
          hsplit.sum_erase_capAt
      suffices hv_flip : (minFlipSteps p X v).card ≤ 6 by
        have htr := trChain_le_sum_minFlipSteps p X
        have hsumv := Finset.add_sum_erase Finset.univ (fun i => (minFlipSteps p X i).card)
          (Finset.mem_univ v)
        omega
      by_cases hdrop5 : ∑ u ∈ (directNotDAG p).inNbrs v, (dropSteps p X u).card ≤ 5
      · exact (card_minFlipSteps_le_dropSteps p X v).trans
          ((card_dropSteps_le_inNbrs p X v).trans (by omega))
      · obtain ⟨b, c, w, htriple⟩ :=
          exists_chainTriple_of_drop_sum_ge_six p X hsplit (by omega)
        exact card_minFlipSteps_le_six_of_chain p X htriple
  · exact (one_add_trChain_le_phiCap p X).trans
      (phiCap_le_fourteen_of_le_five (by omega) (directNotDAG p) hE)

/-- Corollary: `Δ = 2` saves `0` direct edges at `t₀ = 4` (`2 ^ 4 = 16`). -/
theorem edgeCount_ge_choose_of_t0_four_delta_two {n g m : ℕ} (p : Program Boolean.signature n g)
    (hnot : p.notCount ≤ 6) (X : MonoChain n m) (hphi : 16 ≤ 1 + trChain p X) :
    Nat.choose 4 2 ≤ (directNotDAG p).edgeCount := by
  by_contra hlt
  have hc : Nat.choose 4 2 = 6 := by decide
  have h14 := one_add_trChain_le_fourteen_of_six_five p hnot (by omega) X
  omega

/-! ### Explicit kernel-checked witnesses for `14 < 16 < 17 < 38` at `(6, 5)` -/

/-- Explicit `13`-input, `27`-gate, `6`-NOT, `5`-edge bottom-heavy canonical De Morgan program
(`K_3` + `2`-LSB + `2` isolated `NOT`s) achieving `1 + trChain = 14` on `canonicalChain 13`. -/
@[expose] def witnessSixFive : Program Boolean.signature 13 27 :=
  (Program.empty : Program Boolean.signature 13 0)
    |>.gate ⟨.not, ![.input 7]⟩
    |>.gate ⟨.and, ![.input 3, .gate 0]⟩
    |>.gate ⟨.or, ![.gate 1, .input 9]⟩
    |>.gate ⟨.not, ![.gate 2]⟩
    |>.gate ⟨.and, ![.input 1, .gate 0]⟩
    |>.gate ⟨.and, ![.gate 4, .gate 3]⟩
    |>.gate ⟨.and, ![.input 5, .gate 0]⟩
    |>.gate ⟨.and, ![.input 8, .gate 3]⟩
    |>.gate ⟨.or, ![.gate 5, .gate 6]⟩
    |>.gate ⟨.or, ![.gate 8, .gate 7]⟩
    |>.gate ⟨.or, ![.gate 9, .input 10]⟩
    |>.gate ⟨.not, ![.gate 10]⟩
    |>.gate ⟨.and, ![.input 0, .gate 3]⟩
    |>.gate ⟨.and, ![.gate 12, .gate 11]⟩
    |>.gate ⟨.and, ![.input 2, .gate 3]⟩
    |>.gate ⟨.and, ![.input 4, .gate 11]⟩
    |>.gate ⟨.or, ![.gate 13, .gate 14]⟩
    |>.gate ⟨.or, ![.gate 16, .gate 15]⟩
    |>.gate ⟨.or, ![.gate 17, .input 6]⟩
    |>.gate ⟨.not, ![.gate 18]⟩
    |>.gate ⟨.not, ![.input 11]⟩
    |>.gate ⟨.not, ![.input 12]⟩
    |>.gate ⟨.or, ![.gate 0, .gate 3]⟩
    |>.gate ⟨.or, ![.gate 22, .gate 11]⟩
    |>.gate ⟨.or, ![.gate 23, .gate 19]⟩
    |>.gate ⟨.or, ![.gate 24, .gate 20]⟩
    |>.gate ⟨.or, ![.gate 25, .gate 21]⟩

/-- Computable step transition count along `canonicalChain n` using `Program.evalVector`. -/
private def trCanonicalList {n g : ℕ} (p : Program Boolean.signature n g) : ℕ :=
  ((List.finRange n).map fun r : Fin n =>
    let v0 := p.evalVector Boolean.interpretation ((canonicalChain n).pts r.castSucc)
    let v1 := p.evalVector Boolean.interpretation ((canonicalChain n).pts r.succ)
    if p.notList.any (fun k => v0[k] != v1[k]) then 1 else 0).sum

private theorem trCanonicalList_eq_trChain {n g : ℕ} (p : Program Boolean.signature n g) :
    trCanonicalList p = trChain p (canonicalChain n).toMonoChain := by
  unfold trCanonicalList
  have hiff : ∀ r : Fin n,
      p.notList.any (fun k =>
        (p.evalVector Boolean.interpretation ((canonicalChain n).pts r.castSucc))[k] !=
          (p.evalVector Boolean.interpretation ((canonicalChain n).pts r.succ))[k]) = true ↔
      nu p ((canonicalChain n).pts r.castSucc) ≠ nu p ((canonicalChain n).pts r.succ) := by
    intro r
    simp only [List.any_eq_true, bne_iff_ne]
    constructor
    · rintro ⟨k, hk, hne⟩ heq
      obtain ⟨i, rfl⟩ := p.exists_notGate_of_op_eq_not ((p.mem_notList_iff k).mp hk)
      exact hne (congrFun heq i)
    · intro hne
      by_contra hall
      push Not at hall
      exact hne (funext fun i => hall (p.notGate i) (List.getElem_mem _))
  rw [trChain_eq, Finset.card_filter, Fin.sum_univ_def]
  change ((List.finRange n).map _).sum = ((List.finRange n).map _).sum
  congr 1
  refine List.map_congr_left fun r _ => ?_
  change (if p.notList.any (fun k =>
      (p.evalVector Boolean.interpretation ((canonicalChain n).pts r.castSucc))[k] !=
        (p.evalVector Boolean.interpretation ((canonicalChain n).pts r.succ))[k]) = true
    then 1 else 0) = _
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((hiff r).mp h1) h2
  · exact absurd ((hiff r).mpr h2) h1
  · rfl

theorem witnessSixFive_notCount : witnessSixFive.notCount = 6 := by decide

theorem witnessSixFive_edgeCount : (directNotDAG witnessSixFive).edgeCount = 5 := by decide

theorem witnessSixFive_phi :
    1 + trChain witnessSixFive (canonicalChain 13).toMonoChain = 14 := by
  rw [← trCanonicalList_eq_trChain]
  decide

/-- `C_1 ⊔ C_2 ⊔ C_2` below `v_5`: `6`-vertex, `5`-edge topological DAG with `phiCap = 16`. -/
@[expose] def grayCodeDAG : TopoDAG 6 :=
  ofEdgeList 6 [(1, 2), (3, 4), (0, 5), (2, 5), (4, 5)]

theorem grayCodeDAG_edgeCount : grayCodeDAG.edgeCount = 5 := by decide

private theorem ancFinset_eq_empty_of_no_edge {t : ℕ} (G : TopoDAG t) (i : Fin t)
    (h : ∀ j : Fin t, G.edge j i = false) : G.ancFinset i = ∅ := by
  ext j
  simp only [TopoDAG.mem_ancFinset, Finset.notMem_empty, iff_false]
  intro hanc
  rcases TopoDAG.anc_iff.mp hanc with he | ⟨m, _, he, _⟩
  · rw [h j] at he
    exact Bool.noConfusion he
  · rw [h m] at he
    exact Bool.noConfusion he

private theorem ancFinset_eq_singleton_of_unique_edge {t : ℕ} (G : TopoDAG t) (i p : Fin t)
    (he : G.edge p i = true) (huniq : ∀ j : Fin t, G.edge j i = true → j = p)
    (hp : G.ancFinset p = ∅) : G.ancFinset i = {p} := by
  ext j
  simp only [TopoDAG.mem_ancFinset, Finset.mem_singleton]
  refine ⟨fun h => ?_, fun h => h ▸ TopoDAG.anc_of_edge he⟩
  rcases TopoDAG.anc_iff.mp h with hji | ⟨m, _, hmi, hjm⟩
  · exact huniq j hji
  · have hmem : j ∈ G.ancFinset p := huniq m hmi ▸ TopoDAG.mem_ancFinset.mpr hjm
    rw [hp] at hmem
    exact absurd hmem (Finset.notMem_empty _)

theorem grayCodeDAG_phiCap : grayCodeDAG.phiCap = 16 := by
  have hanc0 : grayCodeDAG.ancFinset 0 = ∅ := ancFinset_eq_empty_of_no_edge _ 0 (by decide)
  have hanc1 : grayCodeDAG.ancFinset 1 = ∅ := ancFinset_eq_empty_of_no_edge _ 1 (by decide)
  have hanc2 : grayCodeDAG.ancFinset 2 = {1} :=
    ancFinset_eq_singleton_of_unique_edge _ 2 1 (by decide) (by decide) hanc1
  have hanc3 : grayCodeDAG.ancFinset 3 = ∅ := ancFinset_eq_empty_of_no_edge _ 3 (by decide)
  have hanc4 : grayCodeDAG.ancFinset 4 = {3} :=
    ancFinset_eq_singleton_of_unique_edge _ 4 3 (by decide) (by decide) hanc3
  have hanc5 : grayCodeDAG.ancFinset 5 = Finset.univ.erase 5 := by
    ext j
    simp only [TopoDAG.mem_ancFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun h heq => lt_irrefl _ (heq ▸ TopoDAG.anc_lt h), fun hne => ?_⟩
    fin_cases j
    · exact TopoDAG.anc_of_edge (by decide)
    · exact TopoDAG.anc_trans (TopoDAG.anc_of_edge (j := 1) (i := 2) (by decide))
        (TopoDAG.anc_of_edge (by decide))
    · exact TopoDAG.anc_of_edge (by decide)
    · exact TopoDAG.anc_trans (TopoDAG.anc_of_edge (j := 3) (i := 4) (by decide))
        (TopoDAG.anc_of_edge (by decide))
    · exact TopoDAG.anc_of_edge (by decide)
    · exact absurd rfl hne
  have hcap_empty : ∀ i : Fin 6, grayCodeDAG.ancFinset i = ∅ → grayCodeDAG.inDeg i = 0 →
      grayCodeDAG.capAt i = 1 := fun i ha hd => by
    rw [TopoDAG.capAt_eq, ha, hd]
    decide
  have hc0 : grayCodeDAG.capAt 0 = 1 := hcap_empty 0 hanc0 (by decide)
  have hc1 : grayCodeDAG.capAt 1 = 1 := hcap_empty 1 hanc1 (by decide)
  have hc2 : grayCodeDAG.capAt 2 = 2 := by
    rw [TopoDAG.capAt_eq, hanc2, Finset.sum_singleton, hc1]
    decide
  have hc3 : grayCodeDAG.capAt 3 = 1 := hcap_empty 3 hanc3 (by decide)
  have hc4 : grayCodeDAG.capAt 4 = 2 := by
    rw [TopoDAG.capAt_eq, hanc4, Finset.sum_singleton, hc3]
    decide
  have hc5 : grayCodeDAG.capAt 5 = 8 := by
    rw [TopoDAG.capAt_eq, hanc5]
    have hsum : ∑ j ∈ Finset.univ.erase (5 : Fin 6), grayCodeDAG.capAt j = 7 := by
      have htot := Finset.add_sum_erase Finset.univ (fun j : Fin 6 => grayCodeDAG.capAt j)
        (Finset.mem_univ (5 : Fin 6))
      rw [Fin.sum_univ_six, hc0, hc1, hc2, hc3, hc4] at htot
      omega
    rw [hsum]
    decide
  rw [TopoDAG.phiCap_eq_one_add_sum, Fin.sum_univ_six, hc0, hc1, hc2, hc3, hc4, hc5]
  rfl

private theorem phiDegStar_six_five : phiDegStar 6 5 = 38 := by
  have htri : triCeil 10 = 5 :=
    triCeil_eq_of_bounds (by decide) (by decide) fun p hp1 hp2 => by interval_cases p <;> decide
  have hsub : Nat.choose 6 2 - 5 = 10 := by decide
  simp only [phiDegStar, hsub, htri]
  decide

/-- **Exact 4-level strict separation at `(t, E) = (6, 5)`: `14 < 16 < 17 < 38`.** -/
theorem four_level_separation_six_five :
    (1 + trChain witnessSixFive (canonicalChain 13).toMonoChain = 14) ∧
    (grayCodeDAG.phiCap = 16) ∧
    (phi1DStar 6 5 = 17) ∧
    (phiDegStar 6 5 = 38) ∧
    (14 < 16 ∧ 16 < 17 ∧ 17 < 38) :=
  ⟨witnessSixFive_phi, grayCodeDAG_phiCap, phi1DStar_six_five, phiDegStar_six_five, by decide⟩

end Cslib.Circuits.Boolean.KtTournament
