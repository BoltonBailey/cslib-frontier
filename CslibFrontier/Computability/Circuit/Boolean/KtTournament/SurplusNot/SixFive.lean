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

/-- Every topological DAG on at most `6` vertices with `≤ 5` edges either has `phiCap ≤ 14`
directly or has a vertex `v` satisfying `DegThreeSplit G v`. -/
private theorem phiCap_le_fourteen_or_deg_three {t : ℕ} (ht : t ≤ 6) (G : TopoDAG t)
    (hE : G.edgeCount ≤ 5) :
    G.phiCap ≤ 14 ∨ ∃ v : Fin t, DegThreeSplit G v := by
  rw [TopoDAG.edgeCount_eq_sum_inDeg] at hE
  by_cases hex3 : ∃ v : Fin t, 3 ≤ G.inDeg v
  · obtain ⟨v, hv3⟩ := hex3
    rw [← add_sum_erase _ G.inDeg (mem_univ v)] at hE
    have hanc_sub : G.ancFinset v ⊆ univ.erase v := fun u hu => mem_erase.mpr
      ⟨Fin.ne_of_val_ne (ne_of_lt (TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu))), mem_univ u⟩
    have hv_cap : G.capAt v ≤ 1 + ∑ u ∈ univ.erase v, G.capAt u :=
      (G.capAt_le_one_add_sum_anc v).trans (Nat.add_le_add_left (sum_le_sum_of_subset hanc_sub) 1)
    have hphi := TopoDAG.phiCap_eq_one_add_sum G
    rw [← add_sum_erase _ G.capAt (mem_univ v)] at hphi
    have hcard_v : (univ.erase v).card ≤ 5 := by
      rw [card_erase_of_mem (mem_univ v), card_fin]
      omega
    by_cases hex2 : ∃ w ∈ univ.erase v, G.inDeg w = 2
    · obtain ⟨w, hw_mem, hw2⟩ := hex2
      have hsum_deg := add_sum_erase _ G.inDeg hw_mem
      have hother : ∀ u ∈ (univ.erase v).erase w, G.inDeg u = 0 :=
        sum_eq_zero_iff.mp (by omega)
      have hrest4 : ∑ u ∈ (univ.erase v).erase w, G.capAt u ≤ 4 :=
        (sum_le_card_nsmul ((univ.erase v).erase w) G.capAt 1 fun u hu => by
          simpa only [hother u hu, pow_zero] using G.capAt_le_two_pow_inDeg u).trans (by
            rw [smul_eq_mul, mul_one, card_erase_of_mem hw_mem]
            omega)
      have hsum_w := add_sum_erase _ G.capAt hw_mem
      by_cases hv_anc : v ∈ G.ancFinset w
      · left
        have hsub : G.ancFinset v ⊆ (univ.erase v).erase w := fun u hu => by
          have := TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu)
          have := TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hv_anc)
          grind
        have hcv := (G.capAt_le_one_add_sum_anc v).trans
          (Nat.add_le_add_left ((sum_le_sum_of_subset hsub).trans hrest4) 1)
        have hcw : G.capAt w ≤ 2 ^ 2 := hw2 ▸ G.capAt_le_two_pow_inDeg w
        omega
      · right
        have hcw : G.capAt w ≤ 3 := G.capAt_le_three_of_inDeg_two w hw2 fun u hu =>
          hother u (by
            have := TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu)
            grind)
        exact ⟨v, by omega, by omega, by omega⟩
    · push Not at hex2
      have hrest := sum_le_sum (s := univ.erase v) fun u hu => show G.capAt u ≤ 1 + G.inDeg u by
        have h1 := G.capAt_le_two_pow_inDeg u
        have h2 := single_le_sum (f := G.inDeg) (fun _ _ => Nat.zero_le _) hu
        have h3 := hex2 u hu
        have hle1 : G.inDeg u ≤ 1 := by omega
        interval_cases G.inDeg u <;> omega
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hrest
      exact if h : ∑ u ∈ univ.erase v, G.inDeg u = 2 then Or.inr ⟨v, by omega, h, by omega⟩
        else Or.inl (by omega)
  · left
    push Not at hex3
    have htot := sum_le_sum (s := (univ : Finset (Fin t))) fun i _ =>
      show 2 * G.capAt i ≤ 2 + 3 * G.inDeg i by
        have h1 := G.capAt_le_two_pow_inDeg i
        have h2 := hex3 i
        interval_cases G.inDeg i <;> omega
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, card_fin, ← mul_sum] at htot
    rw [TopoDAG.phiCap_eq_one_add_sum]
    omega

/-- Exact upper bound `phiCap G ≤ 16` for every `6`-vertex topological DAG with `≤ 5` edges. -/
theorem phiCap_le_sixteen_of_six_five (G : TopoDAG 6) (hE : G.edgeCount ≤ 5) : G.phiCap ≤ 16 := by
  rcases phiCap_le_fourteen_or_deg_three le_rfl G hE with h14 | ⟨v, hsplit⟩
  · omega
  · have hphi := TopoDAG.phiCap_eq_one_add_sum G
    have hsum := add_sum_erase univ G.capAt (mem_univ v)
    have hv : G.capAt v ≤ 2 ^ 3 := hsplit.inDeg_eq_three ▸ G.capAt_le_two_pow_inDeg v
    have hrest := hsplit.sum_erase_capAt
    omega

/-! ### Joint-monotonicity ceiling `1 + trChain C X ≤ 14` at `(6, 5)` -/

/-- Forced local predecessor structure around the degree-`3` vertex `v`: `inNbrs v = {b, c, w}`,
where `c` has unique direct predecessor `b` and `w` has in-degree `0`. -/
private structure ChainTriple {t : ℕ} (G : TopoDAG t) (v b c w : Fin t) : Prop where
  inNbrs_v : G.inNbrs v = {b, c, w}
  inNbrs_c : G.inNbrs c = {b}
  inDeg_w : G.inDeg w = 0

/-- Key fiber double-counting lemma: if `v` sits atop a `ChainTriple`, then
`|minFlipSteps p X v| ≤ 6`. -/
private theorem card_minFlipSteps_le_six_of_chain {n g m : ℕ} (p : Program Boolean.signature n g)
    (X : MonoChain n m) {v b c w : Fin p.notCount}
    (htriple : ChainTriple (directNotDAG p) v b c w) :
    (minFlipSteps p X v).card ≤ 6 := by
  classical
  let fiber (val : Bool) :=
    (minFlipSteps p X v).filter (fun r => evalNot p (X.pts r.castSucc) w = val)
  let bc (r : Fin m) : Bool × Bool :=
    (evalNot p (X.pts r.castSucc) b, evalNot p (X.pts r.castSucc) c)
  have hcard_split : (minFlipSteps p X v).card = (fiber true).card + (fiber false).card := by
    simpa only [fiber, Bool.not_eq_true] using
      (card_filter_add_card_filter_not (s := minFlipSteps p X v)
        (p := fun r => evalNot p (X.pts r.castSucc) w = true)).symm
  have hlt_tf : ∀ r₁ ∈ fiber true, ∀ r₂ ∈ fiber false, r₁.val < r₂.val := fun r₁ hr₁ r₂ hr₂ => by
    by_contra hge
    have hle := evalNot_anti_of_inNbrs p
      (X.mono_le (a := r₂.castSucc) (b := r₁.castSucc) (Nat.le_of_not_lt hge)) fun u hu =>
        absurd ((card_eq_zero.mp (TopoDAG.inDeg_eq_card_inNbrs _ _ ▸ htriple.inDeg_w)) ▸
          TopoDAG.mem_inNbrs.mpr hu) (notMem_empty u)
    rw [(mem_filter.mp hr₁).2, (mem_filter.mp hr₂).2] at hle
    exact Bool.noConfusion (hle rfl)
  have hinj (val : Bool) : Set.InjOn bc (fiber val : Set (Fin m)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    wlog hlt : r₁.val < r₂.val generalizing r₁ r₂
    · exact (eq_or_lt_of_le (Nat.le_of_not_lt hlt)).elim (Fin.ext ·.symm)
        fun h => (this hr₂ hr₁ heq.symm h).symm
    obtain ⟨hr₁S, hw₁⟩ := mem_filter.mp hr₁
    obtain ⟨hr₂S, hw₂⟩ := mem_filter.mp hr₂
    obtain ⟨hb, hc⟩ := Prod.mk.inj heq
    refine absurd (fun u hu => ?_) (not_inNbrs_le_of_minFlipSteps_lt p X v hr₁S hr₂S hlt)
    have hum : u = b ∨ u = c ∨ u = w := by
      simpa only [htriple.inNbrs_v, mem_insert, mem_singleton] using TopoDAG.mem_inNbrs.mpr hu
    rcases hum with rfl | rfl | rfl <;> simp only [hb, hc, hw₁, hw₂, le_rfl]
  have hcard (val : Bool) : (fiber val).card = ∑ q : Bool × Bool,
      if q ∈ (fiber val).image bc then 1 else 0 := by
    rw [← card_image_of_injOn (hinj val), ← card_filter, filter_mem_eq_inter, univ_inter]
  rw [hcard_split, hcard true, hcard false, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← sum_add_distrib]
  refine (sum_le_sum fun bval _ => ?_).trans_eq (by decide : ∑ _ : Bool, 3 = 6)
  simp only [Fintype.sum_bool]
  split_ifs with _ h1 h2 _ <;> try omega
  obtain ⟨r₁, hr₁, hbc₁⟩ := mem_image.mp h1
  obtain ⟨r₂, hr₂, hbc₂⟩ := mem_image.mp h2
  have hle := evalNot_anti_of_inNbrs p (X.mono_le (a := r₁.castSucc) (b := r₂.castSucc)
      (Nat.le_of_lt (hlt_tf r₁ hr₁ r₂ hr₂))) fun u hu => by
    rw [(mem_singleton.mp (htriple.inNbrs_c ▸ TopoDAG.mem_inNbrs.mpr hu) : u = b),
      (Prod.mk.inj hbc₁).1, (Prod.mk.inj hbc₂).1]
  exact absurd (((Prod.mk.inj hbc₁).2 ▸ (Prod.mk.inj hbc₂).2 ▸ hle) rfl) Bool.noConfusion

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
  have hdrop0 (u : Fin p.notCount) (h0 : G.inDeg u = 0) : drop u ≤ 1 := by
    simpa only [card_eq_zero.mp (TopoDAG.inDeg_eq_card_inNbrs G u ▸ h0), sum_empty, add_zero]
      using hdrop_rec u
  have hsum_zero (T : Finset (Fin p.notCount)) (h0 : ∀ z ∈ T, G.inDeg z = 0) :
      ∑ z ∈ T, drop z ≤ T.card := by
    simpa only [smul_eq_mul, mul_one] using
      sum_le_card_nsmul T drop 1 fun z hz => hdrop0 z (h0 z hz)
  have hNv_sub : G.inNbrs v ⊆ univ.erase v := fun u hu => mem_erase.mpr
    ⟨Fin.ne_of_val_ne (ne_of_lt (G.edge_lt _ _ (TopoDAG.mem_inNbrs.mp hu))), mem_univ u⟩
  have hNv_card : (G.inNbrs v).card = 3 :=
    TopoDAG.inDeg_eq_card_inNbrs G v ▸ hsplit.inDeg_eq_three
  have hsum2 := hsplit.sum_erase_inDeg
  have hex_cb : ∃ c ∈ G.inNbrs v, ∃ b ∈ G.inNbrs c, 2 ≤ drop b := by
    by_contra hall
    push Not at hall
    have h1 := sum_le_sum fun u (_ : u ∈ G.inNbrs v) => hdrop_rec u
    have h2 := sum_le_sum fun u hu => sum_le_sum fun q hq => Nat.le_of_lt_succ (hall u hu q hq)
    have h3 := (sum_le_sum_of_subset (f := G.inDeg) hNv_sub).trans_eq hsum2
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hNv_card,
      ← TopoDAG.inDeg_eq_card_inNbrs] at h1 h2
    omega
  obtain ⟨c, hc_mem, b, hb_mem, hb_drop2⟩ := hex_cb
  have hbc_lt := G.edge_lt _ _ (TopoDAG.mem_inNbrs.mp hb_mem)
  have hcv_lt := G.edge_lt _ _ (TopoDAG.mem_inNbrs.mp hc_mem)
  have hc_pos : 1 ≤ G.inDeg c :=
    TopoDAG.inDeg_eq_card_inNbrs G c ▸ card_pos.mpr ⟨b, hb_mem⟩
  have hb_pos : 1 ≤ G.inDeg b :=
    Nat.pos_of_ne_zero fun h0 => absurd (hdrop0 b h0) (by omega)
  rw [← add_sum_erase _ G.inDeg (hNv_sub hc_mem),
    ← add_sum_erase ((univ.erase v).erase c) G.inDeg (a := b) (by grind)] at hsum2
  have hother0 : ∀ u ∈ ((univ.erase v).erase c).erase b, G.inDeg u = 0 :=
    sum_eq_zero_iff.mp (by omega)
  obtain ⟨x, hx⟩ := card_eq_one.mp (TopoDAG.inDeg_eq_card_inNbrs G c ▸ (by omega : G.inDeg c = 1))
  have hb_eq : G.inNbrs c = {b} := hx.trans (congrArg _ (mem_singleton.mp (hx ▸ hb_mem)).symm)
  have hb_mem_Nv : b ∈ G.inNbrs v := by
    by_contra hnot_b
    have hdb := (hdrop_rec b).trans (Nat.add_le_add_left ((hsum_zero (G.inNbrs b) fun q hq =>
      hother0 q (by
        have := G.edge_lt _ _ (TopoDAG.mem_inNbrs.mp hq)
        grind)).trans_eq (TopoDAG.inDeg_eq_card_inNbrs G b).symm) 1)
    have hdc := hdrop_rec c
    rw [hb_eq, sum_singleton] at hdc
    have hsplit_drop := add_sum_erase _ drop hc_mem
    have hrem := hsum_zero ((G.inNbrs v).erase c) fun u hu => hother0 u (by grind)
    rw [card_erase_of_mem hc_mem, hNv_card] at hrem
    omega
  have hbc_mem : b ∈ (G.inNbrs v).erase c := by grind
  obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by
    rw [card_erase_of_mem hbc_mem, card_erase_of_mem hc_mem, hNv_card])
  have hw_mem : w ∈ ((G.inNbrs v).erase c).erase b := hw_eq ▸ mem_singleton_self w
  refine ⟨b, c, w, ?_, hb_eq, hother0 w (by grind)⟩
  rw [insert_comm, ← hw_eq, insert_erase hbc_mem, insert_erase hc_mem]

/-- **Unconditional `(6, 5)` joint-monotonicity ceiling.** Every De Morgan program `p` (on
any number of inputs and of arbitrary size) with at most `6` negation gates and at most `5` direct
edges satisfies `1 + trChain p X ≤ 14` on every monotone chain `X`. -/
theorem one_add_trChain_le_fourteen_of_six_five {n g m : ℕ} (p : Program Boolean.signature n g)
    (hnot : p.notCount ≤ 6) (hE : (directNotDAG p).edgeCount ≤ 5) (X : MonoChain n m) :
    1 + trChain p X ≤ 14 := by
  rcases phiCap_le_fourteen_or_deg_three hnot (directNotDAG p) hE with h14 | ⟨v, hsplit⟩
  · exact (one_add_trChain_le_phiCap p X).trans h14
  · have hrest_flip := (sum_le_sum fun u (_ : u ∈ univ.erase v) =>
      card_minFlipSteps_le_capAt p X u).trans hsplit.sum_erase_capAt
    have hv_flip : (minFlipSteps p X v).card ≤ 6 := by
      by_cases hdrop5 : ∑ u ∈ (directNotDAG p).inNbrs v, (dropSteps p X u).card ≤ 5
      · exact (card_minFlipSteps_le_dropSteps p X v).trans
          ((card_dropSteps_le_inNbrs p X v).trans (by omega))
      · obtain ⟨b, c, w, htriple⟩ := exists_chainTriple_of_drop_sum_ge_six p X hsplit (by omega)
        exact card_minFlipSteps_le_six_of_chain p X htriple
    have htr := trChain_le_sum_minFlipSteps p X
    have hsumv := add_sum_erase univ (fun i => (minFlipSteps p X i).card) (mem_univ v)
    omega

/-- Corollary: `Δ = 2` saves `0` direct edges at `t₀ = 4` (`2 ^ 4 = 16`). -/
theorem edgeCount_ge_choose_of_t0_four_delta_two {n g m : ℕ} (p : Program Boolean.signature n g)
    (hnot : p.notCount ≤ 6) (X : MonoChain n m) (hphi : 16 ≤ 1 + trChain p X) :
    Nat.choose 4 2 ≤ (directNotDAG p).edgeCount := by
  by_contra hlt
  have h14 := one_add_trChain_le_fourteen_of_six_five p hnot (Nat.le_of_lt_succ
    (by simpa only [show Nat.choose 4 2 = 6 from rfl] using Nat.lt_of_not_ge hlt)) X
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
  rw [trCanonicalList, trChain_eq, card_filter, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun r _ => if_congr ?_ rfl rfl
  simp only [List.any_eq_true, bne_iff_ne]
  refine ⟨fun ⟨k, hk, hne⟩ heq => ?_, fun hne => ?_⟩
  · obtain ⟨i, rfl⟩ := p.exists_notGate_of_op_eq_not ((p.mem_notList_iff k).mp hk)
    exact hne (congrFun heq i)
  · by_contra hall
    push Not at hall
    exact hne (funext fun i => hall (p.notGate i) (List.getElem_mem _))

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

theorem grayCodeDAG_phiCap : grayCodeDAG.phiCap = 16 := by
  have hle := phiCap_le_sixteen_of_six_five grayCodeDAG grayCodeDAG_edgeCount.le
  have hcap_edge (j i : Fin 6) (hd : grayCodeDAG.inDeg i = 1) (he : grayCodeDAG.edge j i = true) :
      2 ≤ grayCodeDAG.capAt i := by
    rw [TopoDAG.capAt_eq, hd]
    have := single_le_sum (f := grayCodeDAG.capAt) (fun _ _ => Nat.zero_le _)
      (TopoDAG.mem_ancFinset.mpr (TopoDAG.anc_of_edge he))
    grind [TopoDAG.capAt_pos]
  have hc2 := hcap_edge 1 2 (by decide) (by decide)
  have hc4 := hcap_edge 3 4 (by decide) (by decide)
  have hsub5 : univ.erase (5 : Fin 6) ⊆ grayCodeDAG.ancFinset 5 := fun j hj =>
    TopoDAG.mem_ancFinset.mpr (match j with
      | 0 | 2 | 4 => TopoDAG.anc_of_edge (by decide)
      | 1 => TopoDAG.anc_trans (TopoDAG.anc_of_edge (i := 2) (by decide))
          (TopoDAG.anc_of_edge (by decide))
      | 3 => TopoDAG.anc_trans (TopoDAG.anc_of_edge (i := 4) (by decide))
          (TopoDAG.anc_of_edge (by decide))
      | 5 => absurd rfl (mem_erase.mp hj).1)
  have htot := add_sum_erase univ grayCodeDAG.capAt (mem_univ (5 : Fin 6))
  have hc5 := TopoDAG.capAt_eq grayCodeDAG 5
  have hsub := sum_le_sum_of_subset (f := grayCodeDAG.capAt) hsub5
  rw [show grayCodeDAG.inDeg 5 = 3 by decide] at hc5
  rw [Fin.sum_univ_six] at htot
  rw [TopoDAG.phiCap_eq_one_add_sum, Fin.sum_univ_six] at hle ⊢
  grind [TopoDAG.capAt_pos]

/-- **Exact 4-level strict separation at `(t, E) = (6, 5)`: `14 < 16 < 17 < 38`.** -/
theorem four_level_separation_six_five :
    (1 + trChain witnessSixFive (canonicalChain 13).toMonoChain = 14) ∧
    (grayCodeDAG.phiCap = 16) ∧
    (phi1DStar 6 5 = 17) ∧
    (phiDegStar 6 5 = 38) ∧
    (14 < 16 ∧ 16 < 17 ∧ 17 < 38) :=
  ⟨witnessSixFive_phi, grayCodeDAG_phiCap, phi1DStar_six_five, by
    simp only [phiDegStar, show Nat.choose 6 2 - 5 = 10 from rfl,
      triCeil_eq_of_bounds (m := 10) (q := 5) (by decide) (by decide)
        fun p _ _ => by interval_cases p <;> decide]
    decide, by decide⟩

end Cslib.Circuits.Boolean.KtTournament
