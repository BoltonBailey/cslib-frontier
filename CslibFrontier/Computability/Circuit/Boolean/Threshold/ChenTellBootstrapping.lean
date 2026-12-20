/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Foundations.Data.Nat.CeilDiv.Mul
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Depth–wire bootstrapping for finite-group word languages over unweighted threshold circuits

This module formalizes the geometric depth–wire bootstrapping framework of Chen and Tell
[ChenTell2019] (sharpening the self-reducibility amplification of [AllenderKoucky2010]) in the
library's unweighted-threshold (`Threshold.signature` / `TC0Wires`) and 1-bit finite-group word
language model (`groupWordLanguage enc`).

Model boundary: (a) the bootstrapping core treats 1-bit identity-product languages
`groupWordLanguage enc` over finite groups (matching [ChenTell2019] Section 2.1 for `S₅` and
finite groups); multi-bit functional word problems over general finite monoids (Theorem 19,
Corollary 21) are out of scope; (b) circuits use unweighted threshold gates plus negation
(`Threshold.signature`, matching `TC0Wires`) rather than arbitrary-weight linear threshold
functions (LTFs). In `TC0Wires_ssubset_NC_one_of_s5WordLanguage_wire_lower_bound`, an unweighted
`Threshold.signature` wire lower bound is a weaker hypothesis than a weighted-LTF wire lower bound
(via `WeightedThreshold.ofThreshold`), while the conclusion separates unweighted `TC0Wires ⊂ NC 1`;
for the upper-bound bootstrapping theorems, the input hypothesis assumes unweighted
`Threshold.signature` circuits and finite groups.

1. **Finite-group word-language bootstrapping (`exists_depth_wire_tradeoff_groupWordLanguage`):**
   for any group `G` with an injective `w`-bit block encoding `enc : G ↪ BitString w` (`w ≥ 1`), if
   `groupWordLanguage enc` has depth-`d₀` unweighted threshold circuits (`Threshold.signature`)
   with at most `C₀ * m ^ k` wires (`k ≥ 2`) at all sufficiently large input lengths `m`, then
   there is a constant `C > 0` (independent of `d` and `n`) such that for every `d ≥ 1` and all
   sufficiently large `n`, `(groupWordLanguage enc).slice n` is computed by an unweighted threshold
   circuit of depth at most `d * (d₀ + 2) + 2` and wire count at most
   `C * d * n ^ (1 + 1 / ((k / (k - 1)) ^ d - 1))`.
2. **Geometric-level construction:** setting `β = k / (k - 1)`, `γ = 1 / (β ^ d - 1)`, and
   `s_i = γ * β ^ i`, level `i < d` partitions `N_i` group elements into
   `N_{i+1} = ⌈N_i / m_i⌉` blocks of size `m_i = ⌈n ^ (s_i / (k - 1))⌉₊`. Using the exact ceiling
   composition `⌈⌈a / b⌉ / c⌉ = ⌈a / (b * c)⌉` and the telescoping identity
   `∑_{j < i} s_j / (k - 1) = s_i - γ`, we obtain `N_d = 1` and uniform per-level wire cost
   `O(n ^ (1 + γ))` with zero `2 ^ d` rounding accumulation.
3. **`S₅` word language and `TC0Wires` vs. `NC¹` separation form
   (`exists_depth_wire_tradeoff_s5WordLanguage`,
   `exists_depth_wire_tradeoff_s5WordLanguage_of_mem_TC0Wires`,
   `TC0Wires_ssubset_NC_one_of_s5WordLanguage_wire_lower_bound`):** instantiating at
   `Equiv.Perm (Fin 5)` with `encPermFive` shows that if for every `γ > 1` there are infinitely
   many depths `D` (`∃ᶠ D in atTop`) at which infinitely many lengths force more than
   `C * n ^ (1 + γ ^ (-D))` wires in depth-`≤ D` unweighted `Threshold.signature` circuits for
   `s5WordLanguage` (for every constant `C`), then `TC0Wires ⊂ NC 1`.
4. **Unconditional `parity` instantiation (`Threshold.exists_parity_depth_wire_tradeoff`):**
   instantiating at `Multiplicative (ZMod 2)` with `k = 2` via `Threshold.parityCircuit`
   unconditionally gives depth-`≤ 6 * d + 3` unweighted threshold circuits for `parity n` with
   `O(d * n ^ (1 + 1 / (2 ^ d - 1)))` wires for every `d ≥ 1`, witnessing non-vacuity of the
   general theorem.

## Main results

* `Cslib.Circuits.Boolean.exists_depth_wire_tradeoff_groupWordLanguage`: geometric depth–wire
  bootstrapping for any 1-bit finite-group word language `groupWordLanguage enc` over unweighted
  `Threshold.signature` circuits ([ChenTell2019] Section 2.1 specialization).
* `Cslib.Circuits.Boolean.exists_depth_wire_tradeoff_s5WordLanguage`: quantitative unweighted
  threshold bootstrapping for `s5WordLanguage`.
* `Cslib.Circuits.Boolean.exists_depth_wire_tradeoff_s5WordLanguage_of_mem_TC0Wires`: class form
  from `s5WordLanguage ∈ TC0Wires` (unweighted-`TC0Wires` form of [ChenTell2019] Theorem 2).
* `Cslib.Circuits.Boolean.TC0Wires_ssubset_NC_one_of_s5WordLanguage_wire_lower_bound`: conditional
  separation `TC0Wires ⊂ NC 1` from `Ω(n ^ (1 + γ ^ (-D)))` unweighted `Threshold.signature` wire
  lower bounds on `s5WordLanguage` at infinitely many depths `D` (unweighted-`TC0Wires` form of
  [ChenTell2019] Corollary 3).
* `Cslib.Circuits.Boolean.Threshold.exists_parity_depth_wire_tradeoff`: unconditional
  `O(d * n ^ (1 + 1 / (2 ^ d - 1)))` wire upper bound for depth-`O(d)` unweighted threshold
  circuits computing `parity`.

## References

* [E. Allender, M. Koucký, *Amplifying Lower Bounds by Means of Self-Reducibility*]
  [AllenderKoucky2010]
* [L. Chen, R. Tell, *Bootstrapping Results for Threshold Circuits "Just Beyond" Known Lower
  Bounds*][ChenTell2019]
-/

public section

namespace Cslib.Circuits.Boolean

open Filter Finset

/-! ### Block equality gadget over `Threshold.signature` -/

section ThresholdGadgets

/-- Depth-`≤ 2` threshold circuit testing equality of a `w`-bit block with a fixed `target`, using
at most `2 * w` wires. -/
private def eqBlockCircuit {w : ℕ} (target : BitString w) : Circuit Threshold.signature w 1 :=
  (Circuit.oneGate (σ := Threshold.signature) (.threshold w w) id).comp
    (Circuit.pi fun j : Fin w =>
      (Threshold.negIf (!target j)).comp (Circuit.wiring Threshold.signature fun _ => j))

private theorem eval_eqBlockCircuit {w : ℕ} (target x : BitString w) :
    (eqBlockCircuit target).eval Threshold.interpretation x 0 = decide (x = target) := by
  simp only [eqBlockCircuit, circuit_simps, Threshold.interpretation_threshold, threshold_self,
    id_eq, Threshold.eval_negIf]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, funext_iff]
  exact forall_congr' fun j => by cases target j <;> cases x j <;> decide

private theorem depth_eqBlockCircuit_le {w : ℕ} (target : BitString w) :
    (eqBlockCircuit target).depth ≤ 2 := by
  circuit_bound [eqBlockCircuit]

private theorem totalFanIn_eqBlockCircuit_le {w : ℕ} (target : BitString w) :
    (eqBlockCircuit target).totalFanIn ≤ 2 * w := by
  simp only [eqBlockCircuit, Circuit.totalFanIn_comp, Circuit.totalFanIn_oneGate,
    Circuit.totalFanIn_pi, Circuit.totalFanIn_wiring, Threshold.totalFanIn_negIf,
    Threshold.signature, Threshold.Op.arity, zero_add]
  have hsum : ∑ j : Fin w, (!target j).toNat ≤ w :=
    (sum_le_sum fun j _ => Bool.toNat_le _).trans_eq (by simp)
  omega

end ThresholdGadgets

/-! ### One block-contraction level for `groupWordLanguage enc` -/

section BlockContractionLevel

/-- Constant wire index inside `N * w + 2` holding `false` or `true`. -/
private def levelConstWire (N w : ℕ) (b : Bool) : Fin (N * w + 2) :=
  Fin.natAdd (N * w) (if b then 1 else 0)

/-- Wiring for the `(r, idx)` identity query in `contractLevelCircuit`: prepends `enc (eG idx)⁻¹`
before the `m` blocks starting at `r * m` (padded by `enc 1` past `N`). -/
private noncomputable def levelBlockQueryArgs {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (enc : G ↪ BitString w) (N m : ℕ)
    (r : Fin (N ⌈/⌉ m)) (idx : Fin (Fintype.card G)) (p : Fin ((m + 1) * w)) :
    Fin (N * w + 2) :=
  let ij := finProdFinEquiv.symm p
  ij.1.cases
    (levelConstWire N w (enc ((Fintype.equivFin G).symm idx)⁻¹ ij.2))
    fun col =>
      if hpos : r.val * m + col.val < N then
        Fin.castAdd 2 (finProdFinEquiv (⟨r.val * m + col.val, hpos⟩, ij.2))
      else
        levelConstWire N w (enc 1 ij.2)

/-- Decode bit `t` of block `r` from the indicator array `R * |G|` by a single unbounded `OR`. -/
private noncomputable def decodeGroupBitGate {G : Type*} [Fintype G] {w R : ℕ}
    (enc : G ↪ BitString w) (r : Fin R) (t : Fin w) :
    Circuit Threshold.signature (R * Fintype.card G) 1 :=
  let cG := Fintype.card G
  let L : List (Fin cG) := (List.finRange cG).filter fun idx =>
    enc ((Fintype.equivFin G).symm idx) t
  (Circuit.oneGate (σ := Threshold.signature) (.threshold L.length 1) id).comp
    (Circuit.wiring Threshold.signature fun i : Fin L.length =>
      finProdFinEquiv (r, L[i.val]'i.isLt))

@[local circuit_bound]
private theorem depth_decodeGroupBitGate_le {G : Type*} [Fintype G] {w R : ℕ}
    (enc : G ↪ BitString w) (r : Fin R) (t : Fin w) :
    (decodeGroupBitGate enc r t).depth ≤ 1 := by
  circuit_bound [decodeGroupBitGate]

/-- Appends shared `false` and `true` constant wires to `N * w` input bits. -/
private def levelWithConsts (N w : ℕ) :
    Circuit Threshold.signature (N * w) (N * w + 2) :=
  (Circuit.wiring Threshold.signature id).append
    (Circuit.pi fun i : Fin 2 =>
      Circuit.oneGate (σ := Threshold.signature) (.threshold 0 (1 - i.val)) Fin.elim0)

/-- Parallel indicator layer computing `blockProd r = eG idx` for every `(r, idx)`. -/
private noncomputable def levelAllInd {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (enc : G ↪ BitString w) (N : ℕ) {m : ℕ}
    (D : Circuit Threshold.signature ((m + 1) * w) 1) :
    Circuit Threshold.signature (N * w + 2) ((N ⌈/⌉ m) * Fintype.card G) :=
  Circuit.pi fun p : Fin ((N ⌈/⌉ m) * Fintype.card G) =>
    let rc := finProdFinEquiv.symm p
    D.comp (Circuit.wiring Threshold.signature (levelBlockQueryArgs enc N m rc.1 rc.2))

/-- Parallel bit-decoding layer outputting `R` encoded `w`-bit blocks. -/
private noncomputable def levelAllBits {G : Type*} [Fintype G]
    {w : ℕ} (enc : G ↪ BitString w) (R : ℕ) :
    Circuit Threshold.signature (R * Fintype.card G) (R * w) :=
  Circuit.pi fun p : Fin (R * w) =>
    let rt := finProdFinEquiv.symm p
    decodeGroupBitGate enc rt.1 rt.2

/-- Given an identity-test threshold circuit `D` for `m + 1` blocks of `w` bits (`m ≥ 1`), build a
single threshold circuit contracting `N` blocks of `w` bits into `R = ⌈N / m⌉` blocks of `w` bits,
preserving the total group product in depth `≤ D.depth + 2` and wire count
`≤ R * (|G| * D.totalFanIn + w * |G|)`. -/
private noncomputable def contractLevelCircuit {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (enc : G ↪ BitString w) (N : ℕ) {m : ℕ}
    (D : Circuit Threshold.signature ((m + 1) * w) 1) :
    Circuit Threshold.signature (N * w) ((N ⌈/⌉ m) * w) :=
  ((levelAllBits enc (N ⌈/⌉ m)).comp (levelAllInd enc N D)).comp (levelWithConsts N w)

private noncomputable def levelElemAt {G : Type*} [Group G] {w : ℕ} (enc : G ↪ BitString w)
    (N : ℕ) (x : BitString (N * w)) (pos : ℕ) : G :=
  if hpos : pos < N then
    decodeGroupBlock enc fun j : Fin w => x (finProdFinEquiv (⟨pos, hpos⟩, j))
  else 1

private noncomputable def levelBlockProd {G : Type*} [Group G] {w : ℕ} (enc : G ↪ BitString w)
    (N m : ℕ) (x : BitString (N * w)) (r : Fin (N ⌈/⌉ m)) : G :=
  (List.ofFn fun col : Fin m => levelElemAt enc N x (r.val * m + col.val)).prod

private theorem eval_levelWithConsts_in {N w : ℕ} (x : BitString (N * w)) (i : Fin (N * w)) :
    (levelWithConsts N w).eval Threshold.interpretation x (Fin.castAdd 2 i) = x i := by
  simp only [levelWithConsts, circuit_simps, id_eq]

private theorem eval_levelWithConsts_const {N w : ℕ} (x : BitString (N * w)) (b : Bool) :
    (levelWithConsts N w).eval Threshold.interpretation x (levelConstWire N w b) = b := by
  cases b <;>
    simp [levelWithConsts, levelConstWire, circuit_simps, threshold_zero_right,
      threshold_eq_false_of_lt]

private theorem eval_levelAllInd_cell {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) (N : ℕ) {m : ℕ}
    (D : Circuit Threshold.signature ((m + 1) * w) 1)
    (hD : D.Computes Threshold.interpretation
      (single ((groupWordLanguage enc).slice ((m + 1) * w))))
    (x : BitString (N * w)) (r : Fin (N ⌈/⌉ m)) (idx : Fin (Fintype.card G)) :
    (levelAllInd enc N D).eval Threshold.interpretation
        ((levelWithConsts N w).eval Threshold.interpretation x) (finProdFinEquiv (r, idx)) =
      decide (levelBlockProd enc N m x r = (Fintype.equivFin G).symm idx) := by
  simp only [levelAllInd, circuit_simps, Equiv.symm_apply_apply]
  rw [congrFun (hD _) 0, single_apply, Bool.eq_iff_iff, slice_groupWordLanguage_eq_true_iff,
    decide_eq_true_iff]
  suffices hblocks :
      (List.ofFn fun i : Fin (((m + 1) * w) / w) => _) =
      ((Fintype.equivFin G).symm idx)⁻¹ ::
        List.ofFn fun col : Fin m => levelElemAt enc N x (r.val * m + col.val) by
    rw [hblocks, List.prod_cons, inv_mul_eq_one, eq_comm]
    rfl
  refine List.ext_getElem (by simp [Nat.mul_div_cancel _ hw]) fun i _ h₂ => ?_
  rw [List.getElem_ofFn]
  dsimp only
  have hi : i < m + 1 := by simpa only [List.length_cons, List.length_ofFn] using h₂
  have hidx : ∀ (j : Fin w) (hj : i * w + j.val < (m + 1) * w),
      (⟨i * w + j.val, hj⟩ : Fin ((m + 1) * w)) = finProdFinEquiv (⟨i, hi⟩, j) := fun j _ =>
    Fin.ext <| by
      change i * w + j.val = j.val + w * i
      ac_rfl
  simp_rw [Function.comp_apply, hidx, levelBlockQueryArgs, Equiv.symm_apply_apply]
  rcases i with _ | col
  · simp only [List.getElem_cons_zero, Fin.mk_zero, Fin.cases_zero, eval_levelWithConsts_const,
      decodeGroupBlock_enc]
  · rw [List.getElem_cons_succ, List.getElem_ofFn]
    have hsucc : (⟨col + 1, hi⟩ : Fin (m + 1)) = Fin.succ ⟨col, Nat.lt_of_succ_lt_succ hi⟩ := rfl
    rw [hsucc]
    simp only [Fin.cases_succ, levelElemAt]
    by_cases hpos : r.val * m + col < N
    · simp only [dite_eq_left hpos, eval_levelWithConsts_in]
    · simp only [dite_eq_right hpos, eval_levelWithConsts_const, decodeGroupBlock_enc]

private theorem eval_contractLevelCircuit_block {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) (N : ℕ) {m : ℕ}
    (D : Circuit Threshold.signature ((m + 1) * w) 1)
    (hD : D.Computes Threshold.interpretation
      (single ((groupWordLanguage enc).slice ((m + 1) * w))))
    (x : BitString (N * w)) (r : Fin (N ⌈/⌉ m)) :
    (fun j : Fin w =>
      (contractLevelCircuit enc N D).eval Threshold.interpretation x (finProdFinEquiv (r, j))) =
      enc (levelBlockProd enc N m x r) := by
  classical
  funext j
  simp only [contractLevelCircuit, levelAllBits, circuit_simps, Equiv.symm_apply_apply]
  simp only [decodeGroupBitGate, circuit_simps, Threshold.interpretation_threshold, id_eq,
    threshold_one_right]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [eval_levelAllInd_cell hw enc N D hD x, decide_eq_true_iff]
  refine ⟨fun ⟨i, hi⟩ => hi ▸ (List.mem_filter.1 (List.getElem_mem i.isLt)).2, fun hbit => ?_⟩
  have hmem : (Fintype.equivFin G) (levelBlockProd enc N m x r) ∈
      (List.finRange (Fintype.card G)).filter
        (fun idx => enc ((Fintype.equivFin G).symm idx) j) :=
    List.mem_filter.2 ⟨List.mem_finRange _, by simpa only [Equiv.symm_apply_apply] using hbit⟩
  obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hmem
  exact ⟨⟨i, hi_lt⟩, by simp only [hi_eq, Equiv.symm_apply_apply]⟩

private theorem eval_contractLevelCircuit_prod {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) (N : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (D : Circuit Threshold.signature ((m + 1) * w) 1)
    (hD : D.Computes Threshold.interpretation
      (single ((groupWordLanguage enc).slice ((m + 1) * w))))
    (x : BitString (N * w)) :
    (List.ofFn fun r : Fin (N ⌈/⌉ m) =>
      decodeGroupBlock enc fun j : Fin w =>
        (contractLevelCircuit enc N D).eval Threshold.interpretation x
          (finProdFinEquiv (r, j))).prod =
      (List.ofFn fun i : Fin N =>
        decodeGroupBlock enc fun j : Fin w => x (finProdFinEquiv (i, j))).prod := by
  simp_rw [eval_contractLevelCircuit_block hw enc N D hD x, decodeGroupBlock_enc, levelBlockProd]
  rw [prod_ofFn_prod_ofFn (levelElemAt enc N x)]
  exact prod_ofFn_pad_ones (Nat.le_ceilDiv_mul hm) fun i hi =>
    decodeGroupBlock enc fun j : Fin w => x (finProdFinEquiv (⟨i, hi⟩, j))

private theorem depth_contractLevelCircuit_le {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (enc : G ↪ BitString w) (N : ℕ) {m : ℕ}
    (D : Circuit Threshold.signature ((m + 1) * w) 1) :
    (contractLevelCircuit enc N D).depth ≤ D.depth + 2 := by
  circuit_bound [contractLevelCircuit, levelWithConsts, levelAllInd, levelAllBits]

private theorem totalFanIn_contractLevelCircuit_le {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (enc : G ↪ BitString w) (N : ℕ) {m : ℕ}
    (D : Circuit Threshold.signature ((m + 1) * w) 1) :
    (contractLevelCircuit enc N D).totalFanIn ≤
      (N ⌈/⌉ m) * (Fintype.card G * D.totalFanIn + w * Fintype.card G) := by
  have hBits : (levelAllBits enc (N ⌈/⌉ m)).totalFanIn ≤ (N ⌈/⌉ m) * w * Fintype.card G := by
    simp only [levelAllBits, decodeGroupBitGate, Circuit.totalFanIn_pi, Circuit.totalFanIn_comp,
      Circuit.totalFanIn_wiring, Circuit.totalFanIn_oneGate, zero_add]
    exact (sum_le_sum fun _ _ => (List.length_filter_le _ _).trans_eq List.length_finRange).trans_eq
      (by simp)
  simp only [contractLevelCircuit, levelWithConsts, levelAllInd, Circuit.totalFanIn_comp,
    Circuit.totalFanIn_append, Circuit.totalFanIn_wiring, Circuit.totalFanIn_pi,
    Circuit.totalFanIn_oneGate, Threshold.signature, Threshold.Op.arity, sum_const_zero,
    zero_add, add_zero, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  nlinarith

end BlockContractionLevel

/-! ### Iterating `d` geometric contraction levels -/

section IteratedLevels

/-- Block count remaining after `i` levels of contraction with block sizes `m 0, ..., m (i - 1)`. -/
private def levelBlocks (N₀ : ℕ) (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => N₀
  | i + 1 => levelBlocks N₀ m i ⌈/⌉ m i

private theorem levelBlocks_eq_ceilDiv_prod (N₀ : ℕ) (m : ℕ → ℕ)
    (hm : ∀ j, 1 ≤ m j) :
    ∀ i : ℕ, levelBlocks N₀ m i = N₀ ⌈/⌉ ∏ j ∈ range i, m j
  | 0 => by simp [levelBlocks]
  | i + 1 => by
    rw [levelBlocks, levelBlocks_eq_ceilDiv_prod N₀ m hm i, prod_range_succ,
      Nat.ceilDiv_ceilDiv (Finset.prod_pos fun j _ => hm j) (hm i)]

/-- Compose `i` levels of `contractLevelCircuit` from `N₀ * w` inputs to `levelBlocks N₀ m i * w`
outputs. -/
private noncomputable def iteratedContractCircuit {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (enc : G ↪ BitString w)
    (N₀ : ℕ) (m : ℕ → ℕ)
    (D : ∀ j, Circuit Threshold.signature ((m j + 1) * w) 1) :
    (i : ℕ) → Circuit Threshold.signature (N₀ * w) (levelBlocks N₀ m i * w)
  | 0 => Circuit.wiring Threshold.signature id
  | i + 1 =>
    (contractLevelCircuit enc (levelBlocks N₀ m i) (D i)).comp
      (iteratedContractCircuit enc N₀ m D i)

private theorem eval_iteratedContractCircuit {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w)
    (N₀ : ℕ) (m : ℕ → ℕ) (hm : ∀ j, 1 ≤ m j)
    (D : ∀ j, Circuit Threshold.signature ((m j + 1) * w) 1)
    (hD : ∀ j, (D j).Computes Threshold.interpretation
      (single ((groupWordLanguage enc).slice ((m j + 1) * w))))
    (x : BitString (N₀ * w)) :
    ∀ i : ℕ,
      (List.ofFn fun r : Fin (levelBlocks N₀ m i) =>
        decodeGroupBlock enc fun j : Fin w =>
          (iteratedContractCircuit enc N₀ m D i).eval Threshold.interpretation x
            (finProdFinEquiv (r, j))).prod =
        (List.ofFn fun r : Fin N₀ =>
          decodeGroupBlock enc fun j : Fin w => x (finProdFinEquiv (r, j))).prod
  | 0 => by
    dsimp only [iteratedContractCircuit, levelBlocks]
    simp only [Circuit.eval_wiring, Function.comp_id]
    rfl
  | i + 1 => by
    simp only [iteratedContractCircuit, levelBlocks, Circuit.eval_comp]
    exact (eval_contractLevelCircuit_prod hw enc (levelBlocks N₀ m i) (hm i) (D i) (hD i) _).trans
      (eval_iteratedContractCircuit hw enc N₀ m hm D hD x i)

private theorem depth_iteratedContractCircuit_le {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (enc : G ↪ BitString w)
    (N₀ : ℕ) (m : ℕ → ℕ)
    (D : ∀ j, Circuit Threshold.signature ((m j + 1) * w) 1)
    {d₀ : ℕ} (hd : ∀ j, (D j).depth ≤ d₀) :
    ∀ i : ℕ, (iteratedContractCircuit enc N₀ m D i).depth ≤ i * (d₀ + 2)
  | 0 => by
    dsimp only [iteratedContractCircuit, levelBlocks]
    simp only [Circuit.depth_wiring, zero_mul, le_refl]
  | i + 1 => by
    have := depth_contractLevelCircuit_le enc (levelBlocks N₀ m i) (D i)
    have := depth_iteratedContractCircuit_le enc N₀ m D hd i
    have := hd i
    circuit_bound [iteratedContractCircuit, levelBlocks]

private theorem totalFanIn_iteratedContractCircuit_le {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (enc : G ↪ BitString w)
    (N₀ : ℕ) (m : ℕ → ℕ)
    (D : ∀ j, Circuit Threshold.signature ((m j + 1) * w) 1) :
    ∀ i : ℕ, (iteratedContractCircuit enc N₀ m D i).totalFanIn ≤
      ∑ j ∈ range i,
        levelBlocks N₀ m (j + 1) * (Fintype.card G * (D j).totalFanIn + w * Fintype.card G)
  | 0 => by
    dsimp only [iteratedContractCircuit, levelBlocks]
    simp only [Circuit.totalFanIn_wiring, range_zero, sum_empty, le_refl]
  | i + 1 => by
    rw [sum_range_succ]
    dsimp only [iteratedContractCircuit, levelBlocks]
    rw [Circuit.totalFanIn_comp]
    exact Nat.add_le_add (totalFanIn_iteratedContractCircuit_le enc N₀ m D i)
      (totalFanIn_contractLevelCircuit_le enc (levelBlocks N₀ m i) (D i))

/-- Final bootstrapped circuit for `groupWordLanguage enc` on `n` bits: truncates to `(n / w) * w`
bits, runs `d` contraction levels down to a single block (`hNd`), and tests equality with
`enc 1`. -/
private noncomputable def fullBootstrappedCircuit {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (enc : G ↪ BitString w) {n d : ℕ} (m : ℕ → ℕ)
    (D : ∀ j, Circuit Threshold.signature ((m j + 1) * w) 1)
    (hNd : levelBlocks (n / w) m d = 1) : Circuit Threshold.signature n 1 :=
  ((eqBlockCircuit (enc 1)).comp
    (Circuit.wiring Threshold.signature fun j : Fin w =>
      finProdFinEquiv (⟨0, Nat.lt_of_lt_of_eq Nat.zero_lt_one hNd.symm⟩, j))).comp
    ((iteratedContractCircuit enc (n / w) m D d).comp
      (Circuit.wiring Threshold.signature fun i : Fin ((n / w) * w) =>
        ⟨i.val, lt_of_lt_of_le i.isLt (Nat.mul_comm w (n / w) ▸ Nat.mul_div_le n w)⟩))

private theorem wrap_iteratedContractCircuit_computes {G : Type*} [Group G] [Fintype G]
    {w : ℕ} (hw : 1 ≤ w) (enc : G ↪ BitString w) {n d : ℕ} (hd : 1 ≤ d)
    (m : ℕ → ℕ) (hm : ∀ j, 1 ≤ m j)
    (D : ∀ j, Circuit Threshold.signature ((m j + 1) * w) 1)
    (hD : ∀ j, (D j).Computes Threshold.interpretation
      (single ((groupWordLanguage enc).slice ((m j + 1) * w))))
    (hNd : levelBlocks (n / w) m d = 1) :
    (fullBootstrappedCircuit enc m D hNd).Computes Threshold.interpretation
      (single ((groupWordLanguage enc).slice n)) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  intro x
  funext o
  rw [Subsingleton.elim o 0]
  simp only [fullBootstrappedCircuit, single_apply, circuit_simps, eval_eqBlockCircuit]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, slice_groupWordLanguage_eq_true_iff]
  set x' : BitString ((n / w) * w) := x ∘ fun i : Fin ((n / w) * w) =>
    ⟨i.val, lt_of_lt_of_le i.isLt (Nat.mul_comm w (n / w) ▸ Nat.mul_div_le n w)⟩
  set y : BitString (levelBlocks (n / w) m (d' + 1) * w) :=
    (iteratedContractCircuit enc (n / w) m D (d' + 1)).eval Threshold.interpretation x'
  have h0 : 0 < levelBlocks (n / w) m (d' + 1) := Nat.lt_of_lt_of_eq Nat.zero_lt_one hNd.symm
  have hcast_enc : (fun j : Fin w => y (finProdFinEquiv (⟨0, h0⟩, j))) =
      enc (levelBlockProd enc (levelBlocks (n / w) m d') (m d')
        ((iteratedContractCircuit enc (n / w) m D d').eval Threshold.interpretation x')
        ⟨0, h0⟩) := by
    simp only [y, iteratedContractCircuit, levelBlocks, Circuit.eval_comp]
    exact eval_contractLevelCircuit_block hw enc _ (D d') (hD d') _ ⟨0, h0⟩
  have hcore := eval_iteratedContractCircuit hw enc (n / w) m hm D hD x' (d' + 1)
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (by rw [List.length_ofFn, hNd] :
    (List.ofFn fun r : Fin (levelBlocks (n / w) m (d' + 1)) =>
      decodeGroupBlock enc fun j : Fin w => y (finProdFinEquiv (r, j))).length = 1)
  have ha_eq : a = decodeGroupBlock enc fun j : Fin w => y (finProdFinEquiv (⟨0, h0⟩, j)) := by
    have := congrArg (fun l : List G => l[0]?) ha
    simpa only [List.getElem?_ofFn, h0, ↓reduceDIte, List.getElem?_cons_zero,
      Option.some.injEq] using this.symm
  rw [ha, List.prod_singleton, ha_eq] at hcore
  change (fun j : Fin w => y (finProdFinEquiv (⟨0, h0⟩, j))) = enc 1 ↔ _
  rw [hcast_enc, decodeGroupBlock_enc] at hcore
  rw [hcast_enc, enc.apply_eq_iff_eq, hcore]
  refine (congrArg (fun l : List G => l.prod = 1) (congrArg List.ofFn (funext fun i =>
    congrArg (decodeGroupBlock enc) (funext fun j => congrArg x (Fin.ext ?_))))).to_iff
  change j.val + w * i.val = i.val * w + j.val
  ac_rfl

end IteratedLevels

/-! ### Geometric level schedule and wire-count bounds -/

section GeometricSchedule

private noncomputable def geomBlockSize (k d n j : ℕ) : ℕ :=
  let β : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  let γ : ℝ := 1 / (β ^ d - 1)
  Nat.ceil ((n : ℝ) ^ ((γ * β ^ j) / ((k : ℝ) - 1)))

private theorem geom_exp_props {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    let β : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    let γ : ℝ := 1 / (β ^ d - 1)
    let s : ℕ → ℝ := fun i => γ * β ^ i
    (0 < (k : ℝ) - 1) ∧ (1 < β) ∧ (0 < γ) ∧
      (∀ i, γ ≤ s i) ∧ (s d = 1 + γ) ∧ (∀ i ≤ d, s i ≤ 1 + γ) ∧
      (∀ i, (k : ℝ) * (s i / ((k : ℝ) - 1)) = s (i + 1)) := by
  intro β γ s
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith
  have hβ_gt1 : (1 : ℝ) < β := (one_lt_div hk1_pos).2 (by linarith)
  have hβd_gt1 : (1 : ℝ) < β ^ d := one_lt_pow₀ hβ_gt1 (by omega)
  have hγ_pos : 0 < γ := one_div_pos.2 (by linarith)
  have hs_d : s d = 1 + γ := by
    dsimp only [s, γ]
    have : β ^ d - 1 ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨hk1_pos, hβ_gt1, hγ_pos,
    fun i => le_mul_of_one_le_right hγ_pos.le (one_le_pow₀ hβ_gt1.le),
    hs_d,
    fun i hi => hs_d ▸ mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ_gt1.le hi) hγ_pos.le,
    fun i => by
      dsimp only [s, β]
      rw [pow_succ]
      ring⟩

private theorem geomBlockSize_bounds {k d n : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : 1 ≤ n) (j : ℕ) :
    let β : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    let γ : ℝ := 1 / (β ^ d - 1)
    let e : ℝ := (γ * β ^ j) / ((k : ℝ) - 1)
    (n : ℝ) ^ e ≤ (geomBlockSize k d n j : ℝ) ∧
      1 ≤ geomBlockSize k d n j ∧
      (geomBlockSize k d n j : ℝ) ≤ 2 * (n : ℝ) ^ e := by
  intro β γ e
  obtain ⟨hk1, hβ, hγ, -, -, -, -⟩ := geom_exp_props hk hd
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ e :=
    Real.one_le_rpow (Nat.one_le_cast.2 hn) (by positivity)
  have hge : (n : ℝ) ^ e ≤ (geomBlockSize k d n j : ℝ) := Nat.le_ceil _
  have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ e)
  refine ⟨hge, by exact_mod_cast h1.trans hge, ?_⟩
  dsimp only [geomBlockSize]
  linarith only [h1, hlt]

private theorem prod_geomBlockSize_ge {k d n : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : 1 ≤ n) (i : ℕ) :
    let β : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    let γ : ℝ := 1 / (β ^ d - 1)
    (n : ℝ) ^ (γ * β ^ i - γ) ≤ ((∏ j ∈ range i, geomBlockSize k d n j : ℕ) : ℝ) := by
  intro β γ
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith
  have hsum : ∑ j ∈ range i, (γ * β ^ j) / ((k : ℝ) - 1) = γ * β ^ i - γ := by
    have hβ1 : ((k : ℝ) - 1)⁻¹ = β - 1 := by
      dsimp only [β]
      field_simp
      ring
    simp_rw [div_eq_mul_inv, mul_assoc]
    rw [← mul_sum, ← sum_mul, hβ1, geom_sum_mul]
    ring
  rw [← hsum, Real.rpow_sum_of_pos (Nat.cast_pos.2 hn), Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ =>
    (geomBlockSize_bounds hk hd hn j).1

private theorem levelBlocks_geom_eq_one {w k d n : ℕ} (hw : 1 ≤ w) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hnw : w ≤ n) :
    levelBlocks (n / w) (geomBlockSize k d n) d = 1 := by
  have hn1 : 1 ≤ n := hw.trans hnw
  have hm_ge1 : ∀ j, 1 ≤ geomBlockSize k d n j := fun j => (geomBlockSize_bounds hk hd hn1 j).2.1
  have hprod_pos : 0 < ∏ j ∈ range d, geomBlockSize k d n j := Finset.prod_pos fun j _ => hm_ge1 j
  rw [levelBlocks_eq_ceilDiv_prod (n / w) _ hm_ge1 d]
  have hN₀ : 1 ≤ n / w := (Nat.le_div_iff_mul_le hw).2 (by omega)
  have hge1 : ¬ (n / w) ⌈/⌉ (∏ j ∈ range d, geomBlockSize k d n j) ≤ 0 :=
    (Nat.ceilDiv_le_iff hprod_pos).not.2 (by omega)
  have hprod_nat : n ≤ ∏ j ∈ range d, geomBlockSize k d n j := by
    have h := prod_geomBlockSize_ge hk hd hn1 d
    obtain ⟨-, -, -, -, hs_d, -, -⟩ := geom_exp_props hk hd
    dsimp only at h hs_d
    rw [sub_eq_of_eq_add hs_d, Real.rpow_one] at h
    exact_mod_cast h
  have hle1 : (n / w) ⌈/⌉ (∏ j ∈ range d, geomBlockSize k d n j) ≤ 1 :=
    (Nat.ceilDiv_le_iff hprod_pos).2 (by linarith only [Nat.div_le_self n w, hprod_nat])
  omega

private theorem levelBlocks_geom_le {w k d n j : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hj : j < d) :
    let β : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    let γ : ℝ := 1 / (β ^ d - 1)
    (levelBlocks (n / w) (geomBlockSize k d n) (j + 1) : ℝ) ≤
      2 * (n : ℝ) ^ (1 + γ - γ * β ^ (j + 1)) := by
  intro β γ
  obtain ⟨-, -, -, -, -, hs_le_sd, -⟩ := geom_exp_props hk hd
  have hm_ge1 : ∀ l, 1 ≤ geomBlockSize k d n l := fun l => (geomBlockSize_bounds hk hd hn l).2.1
  have hprod_pos : 0 < ∏ l ∈ range (j + 1), geomBlockSize k d n l :=
    Finset.prod_pos fun l _ => hm_ge1 l
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [levelBlocks_eq_ceilDiv_prod (n / w) _ hm_ge1 (j + 1), ← Nat.ceil_div_eq_ceilDiv _ hprod_pos]
  have hceil : (⌈((n / w : ℕ) : ℝ) / ((∏ l ∈ range (j + 1), geomBlockSize k d n l : ℕ) : ℝ)⌉₊ : ℝ) <
      ((n / w : ℕ) : ℝ) / ((∏ l ∈ range (j + 1), geomBlockSize k d n l : ℕ) : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hdiv_le : ((n / w : ℕ) : ℝ) / ((∏ l ∈ range (j + 1), geomBlockSize k d n l : ℕ) : ℝ) ≤
      (n : ℝ) / (n : ℝ) ^ (γ * β ^ (j + 1) - γ) :=
    div_le_div₀ (by positivity) (by exact_mod_cast Nat.div_le_self n w) (by positivity)
      (prod_geomBlockSize_ge hk hd hn (j + 1))
  rw [show (n : ℝ) / (n : ℝ) ^ (γ * β ^ (j + 1) - γ) =
      (n : ℝ) ^ (1 + γ - γ * β ^ (j + 1)) by real_log] at hdiv_le
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (1 + γ - γ * β ^ (j + 1)) :=
    Real.one_le_rpow (Nat.one_le_cast.2 hn) (by linarith only [hs_le_sd (j + 1) (by omega)])
  linarith only [hceil, hdiv_le, h1_le]

private theorem level_wire_bound_geom {w k d n j cG totalW : ℕ} {C₁ : ℝ}
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hn : 1 ≤ n) (hj : j < d) (hC₁ : 0 ≤ C₁)
    (hD : (totalW : ℝ) ≤ C₁ * (((geomBlockSize k d n j + 1) * w : ℕ) : ℝ) ^ k) :
    let β : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    let γ : ℝ := 1 / (β ^ d - 1)
    let C_blk : ℝ := (cG : ℝ) * C₁ * (4 * (w : ℝ)) ^ k + (w : ℝ) * (cG : ℝ)
    ((levelBlocks (n / w) (geomBlockSize k d n) (j + 1) * (cG * totalW + w * cG) : ℕ) : ℝ) ≤
      2 * C_blk * (n : ℝ) ^ (1 + γ) := by
  intro β γ C_blk
  obtain ⟨-, hβ_gt1, hγ_pos, -, -, -, hs_step⟩ := geom_exp_props hk hd
  obtain ⟨-, hm_ge1, hm_le2⟩ := geomBlockSize_bounds hk hd hn j
  have hm1 : (((geomBlockSize k d n j + 1) * w : ℕ) : ℝ) ≤
      4 * (w : ℝ) * (n : ℝ) ^ ((γ * β ^ j) / ((k : ℝ) - 1)) := by
    cast_nlinarith only [hm_ge1, hm_le2]
  have hpow_k : (((geomBlockSize k d n j + 1) * w : ℕ) : ℝ) ^ k ≤
      (4 * (w : ℝ)) ^ k * (n : ℝ) ^ (γ * β ^ (j + 1)) :=
    (pow_le_pow_left₀ (by positivity) hm1 k).trans_eq <| by
      rw [mul_pow, show ((n : ℝ) ^ ((γ * β ^ j) / ((k : ℝ) - 1))) ^ k =
        (n : ℝ) ^ (γ * β ^ (j + 1)) by real_log [hs_step j]]
  have hDj : (totalW : ℝ) ≤ C₁ * (4 * (w : ℝ)) ^ k * (n : ℝ) ^ (γ * β ^ (j + 1)) := by
    linarith only [hD.trans (mul_le_mul_of_nonneg_left hpow_k hC₁)]
  have h1_le_ns : (1 : ℝ) ≤ (n : ℝ) ^ (γ * β ^ (j + 1)) :=
    Real.one_le_rpow (Nat.one_le_cast.2 hn) (mul_nonneg hγ_pos.le (pow_nonneg (by linarith) _))
  have hD_le : ((cG * totalW + w * cG : ℕ) : ℝ) ≤ C_blk * (n : ℝ) ^ (γ * β ^ (j + 1)) := by
    have hwc : (0 : ℝ) ≤ (w : ℝ) * (cG : ℝ) := by positivity
    dsimp only [C_blk]
    cast_nlinarith only [hDj, h1_le_ns, hwc]
  push_cast at hD_le ⊢
  refine (mul_le_mul (levelBlocks_geom_le (w := w) hk hd hn hj) hD_le
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add (Nat.cast_pos.2 hn), sub_add_cancel]

private theorem geomBlockSize_ge_of_ge_Nmin {w k d M₀ n : ℕ} (hw : 1 ≤ w) (hk : 2 ≤ k)
    (hd : 1 ≤ d)
    (hn : max (max w 2) (Nat.ceil (((M₀ + 1 : ℕ) : ℝ) ^
      (((k : ℝ) - 1) / (1 / (((k : ℝ) / ((k : ℝ) - 1)) ^ d - 1)))) + 1) ≤ n) (j : ℕ) :
    M₀ ≤ (geomBlockSize k d n j + 1) * w := by
  obtain ⟨hk1, -, hγ, hs_ge_γ, -, -, -⟩ := geom_exp_props hk hd
  let γ : ℝ := 1 / (((k : ℝ) / ((k : ℝ) - 1)) ^ d - 1)
  have hγ' : 0 < γ := hγ
  have hn1 : 1 ≤ n := by omega
  have hceil : (((M₀ + 1 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / γ)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans <| Nat.cast_le.2 <| by
      dsimp only [γ]
      omega
  have h1 : ((M₀ + 1 : ℕ) : ℝ) ≤ (geomBlockSize k d n j : ℝ) :=
    (by real_log [hceil] : ((M₀ + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (γ / ((k : ℝ) - 1))).trans
      ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn1)
        (div_le_div_of_nonneg_right (hs_ge_γ j) hk1.le)).trans
        (geomBlockSize_bounds hk hd hn1 j).1)
  have : M₀ + 1 ≤ geomBlockSize k d n j := by exact_mod_cast h1
  nlinarith

end GeometricSchedule

/-! ### Main unweighted-threshold finite-group bootstrapping theorems -/

/-- **Unweighted-threshold finite-group depth–wire bootstrapping** (1-bit finite-group,
unweighted-`Threshold.signature` form after [ChenTell2019] Section 2.1, sharpening
[AllenderKoucky2010]; general finite monoids and weighted LTFs are out of scope): for any group
`G` with an injective `w`-bit block encoding `enc : G ↪ BitString w` (`w ≥ 1`), if
`groupWordLanguage enc` has depth-`d₀` unweighted threshold circuits with at most `C₀ * m ^ k`
wires (`k ≥ 2`) at all sufficiently large input lengths `m`, then there is a constant `C > 0`
(independent of `d` and `n`) such that for every `d ≥ 1` and all sufficiently large `n`,
`(groupWordLanguage enc).slice n` is computed by an unweighted threshold circuit of depth at most
`d * (d₀ + 2) + 2` and wire count at most `C * d * n ^ (1 + 1 / ((k / (k - 1)) ^ d - 1))`. -/
theorem exists_depth_wire_tradeoff_groupWordLanguage {G : Type*} [Group G] {w : ℕ} (hw : 1 ≤ w)
    (enc : G ↪ BitString w) {k d₀ : ℕ} {C₀ : ℝ} (hk : 2 ≤ k)
    (hC : ∀ᶠ m in atTop, ∃ D : Circuit Threshold.signature m 1,
      D.Computes Threshold.interpretation (single ((groupWordLanguage enc).slice m)) ∧
      D.depth ≤ d₀ ∧ (D.totalFanIn : ℝ) ≤ C₀ * (m : ℝ) ^ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ n in atTop,
      ∃ D : Circuit Threshold.signature n 1,
        D.Computes Threshold.interpretation (single ((groupWordLanguage enc).slice n)) ∧
        D.depth ≤ d * (d₀ + 2) + 2 ∧
        (D.totalFanIn : ℝ) ≤ C * d * (n : ℝ) ^ (1 + 1 / (((k : ℝ) / (k - 1)) ^ d - 1)) := by
  classical
  have : Fintype G := Fintype.ofInjective enc enc.injective
  let cG : ℕ := Fintype.card G
  let C₁ : ℝ := max C₀ 1
  let C_blk : ℝ := (cG : ℝ) * C₁ * (4 * (w : ℝ)) ^ k + (w : ℝ) * (cG : ℝ)
  let C : ℝ := 2 * C_blk + 2 * (w : ℝ)
  have : 0 < cG := Fintype.card_pos_iff.2 ⟨1⟩
  have : 0 < C₁ := lt_max_of_lt_right zero_lt_one
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hC
  refine ⟨C, by positivity, fun d hd => ?_⟩
  obtain ⟨-, -, hγ_pos, -, -, -, -⟩ := geom_exp_props hk hd
  let γ : ℝ := 1 / (((k : ℝ) / ((k : ℝ) - 1)) ^ d - 1)
  filter_upwards [eventually_ge_atTop (max (max w 2)
    (Nat.ceil (((M₀ + 1 : ℕ) : ℝ) ^ (((k : ℝ) - 1) / γ)) + 1))] with n hn
  have hnw : w ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  let m : ℕ → ℕ := geomBlockSize k d n
  have hm_ge1 : ∀ j, 1 ≤ m j := fun j => (geomBlockSize_bounds hk hd hn1 j).2.1
  choose D hD_comp hD_depth hD_wires using fun j =>
    hM₀ ((m j + 1) * w) (geomBlockSize_ge_of_ge_Nmin hw hk hd hn j)
  have hNd_eq1 : levelBlocks (n / w) m d = 1 := levelBlocks_geom_eq_one hw hk hd hnw
  refine ⟨fullBootstrappedCircuit enc m D hNd_eq1,
    wrap_iteratedContractCircuit_computes hw enc hd m hm_ge1 D hD_comp hNd_eq1,
    ?_, ?_⟩
  · have := depth_eqBlockCircuit_le (enc 1)
    have := depth_iteratedContractCircuit_le enc (n / w) m D hD_depth d
    circuit_bound [fullBootstrappedCircuit]
  · have hfull_R : ((fullBootstrappedCircuit enc m D hNd_eq1).totalFanIn : ℝ) ≤
        ((iteratedContractCircuit enc (n / w) m D d).totalFanIn : ℝ) + 2 * (w : ℝ) := by
      have := totalFanIn_eqBlockCircuit_le (enc 1)
      simp only [fullBootstrappedCircuit, Circuit.totalFanIn_comp, Circuit.totalFanIn_wiring,
        zero_add]
      cast_linarith
    have hsum_R : ((iteratedContractCircuit enc (n / w) m D d).totalFanIn : ℝ) ≤
        (d : ℝ) * (2 * C_blk * (n : ℝ) ^ (1 + γ)) :=
      (Nat.cast_le.2 (totalFanIn_iteratedContractCircuit_le enc (n / w) m D d)).trans <| by
        rw [Nat.cast_sum]
        exact (sum_le_sum fun j hj => level_wire_bound_geom hk hd hn1 (mem_range.1 hj)
          (zero_le_one.trans (le_max_right C₀ 1))
          ((hD_wires j).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1)
            (by positivity)))).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])
    have h1_le_ng : (1 : ℝ) ≤ (n : ℝ) ^ (1 + γ) :=
      Real.one_le_rpow (Nat.one_le_cast.2 hn1) (by linarith only [hγ_pos])
    have hdn : (1 : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ (1 + γ) := by cast_nlinarith only [hd, h1_le_ng]
    change ((fullBootstrappedCircuit enc m D hNd_eq1).totalFanIn : ℝ) ≤
      (2 * C_blk + 2 * (w : ℝ)) * (d : ℝ) * (n : ℝ) ^ (1 + γ)
    cast_nlinarith only [hfull_R, hsum_R, hdn]

/-- **Unweighted-threshold bootstrapping for `s5WordLanguage`** (unweighted `Threshold.signature`
form after [ChenTell2019] Section 2.1 and [AllenderKoucky2010]; arbitrary-weight LTF circuits are
out of scope): if `s5WordLanguage` has depth-`d₀` unweighted threshold circuits with at most
`C₀ * m ^ k` wires (`k ≥ 2`) at all sufficiently large input lengths `m`, then for every `d ≥ 1`
it has unweighted threshold circuits of depth `≤ d * (d₀ + 2) + 2` and at most
`C * d * n ^ (1 + 1 / ((k / (k - 1)) ^ d - 1))` wires at all sufficiently large lengths `n`. -/
theorem exists_depth_wire_tradeoff_s5WordLanguage
    {k d₀ : ℕ} {C₀ : ℝ} (hk : 2 ≤ k)
    (hC : ∀ᶠ m in atTop, ∃ D : Circuit Threshold.signature m 1,
      D.Computes Threshold.interpretation (single (s5WordLanguage.slice m)) ∧
      D.depth ≤ d₀ ∧ (D.totalFanIn : ℝ) ≤ C₀ * (m : ℝ) ^ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ n in atTop,
      ∃ D : Circuit Threshold.signature n 1,
        D.Computes Threshold.interpretation (single (s5WordLanguage.slice n)) ∧
        D.depth ≤ d * (d₀ + 2) + 2 ∧
        (D.totalFanIn : ℝ) ≤ C * d * (n : ℝ) ^ (1 + 1 / (((k : ℝ) / (k - 1)) ^ d - 1)) :=
  exists_depth_wire_tradeoff_groupWordLanguage (by decide) encPermFive hk hC

/-- **Unweighted-threshold bootstrapping for `s5WordLanguage`, `TC0Wires` class form**
(unweighted-`TC0Wires` form of [ChenTell2019] Theorem 2; arbitrary-weight LTF circuits are out of
scope): if `s5WordLanguage ∈ TC0Wires`, then there exist `β > 1`, `a : ℕ`, and `C > 0` such that
for every `d ≥ 1` and all sufficiently large `n`, `s5WordLanguage.slice n` has unweighted threshold
circuits of depth `≤ a * d + a` and wire count `≤ C * d * n ^ (1 + 1 / (β ^ d - 1))`. -/
theorem exists_depth_wire_tradeoff_s5WordLanguage_of_mem_TC0Wires
    (h : s5WordLanguage ∈ TC0Wires) :
    ∃ (β : ℝ) (a : ℕ) (C : ℝ), 1 < β ∧ 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ n in atTop,
      ∃ D : Circuit Threshold.signature n 1,
        D.Computes Threshold.interpretation (single (s5WordLanguage.slice n)) ∧
        D.depth ≤ a * d + a ∧
        (D.totalFanIn : ℝ) ≤ C * d * (n : ℝ) ^ (1 + 1 / (β ^ d - 1)) := by
  rw [TC0Wires_eq_constDepthWires_threshold] at h
  obtain ⟨d₀, s, hs, hS⟩ := h
  obtain ⟨c_s, k_s, hk_s⟩ := polynomiallyBounded_iff_le.1 hs
  let k : ℕ := max k_s 2
  have hk2 : 2 ≤ k := le_max_right k_s 2
  have hC : ∀ᶠ m in atTop, ∃ D : Circuit Threshold.signature m 1,
      D.Computes Threshold.interpretation (single (s5WordLanguage.slice m)) ∧
      D.depth ≤ d₀ ∧ (D.totalFanIn : ℝ) ≤ ((c_s * 2 ^ k : ℕ) : ℝ) * (m : ℝ) ^ k := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨D, hDc, hDd, _, hDw⟩ := hS m
    refine ⟨D, hDc, hDd, ?_⟩
    have hsm : D.totalFanIn ≤ c_s * 2 ^ k * m ^ k :=
      (hDw.trans (hk_s m)).trans <|
        (Nat.mul_le_mul_left c_s ((Nat.pow_le_pow_left (by omega : m + 1 ≤ 2 * m) k_s).trans
          (Nat.pow_le_pow_right (by omega) (le_max_left k_s 2)))).trans_eq <| by
            rw [Nat.mul_pow]
            ring
    exact_mod_cast hsm
  obtain ⟨C, hC_pos, htrade⟩ := exists_depth_wire_tradeoff_s5WordLanguage hk2 hC
  refine ⟨(k : ℝ) / ((k : ℝ) - 1), d₀ + 2, C,
    (one_lt_div (by cast_linarith)).2 (by cast_linarith), hC_pos, fun d hd => ?_⟩
  filter_upwards [htrade d hd] with n ⟨D, hDc, hDd, hDw⟩
  exact ⟨D, hDc, hDd.trans (by nlinarith), hDw⟩

private theorem eventually_depth_exponent_dominates {β : ℝ} (hβ : 1 < β) (a : ℕ) :
    let a' : ℕ := max a 1
    let γ : ℝ := β ^ (1 / (2 * (a' : ℝ)))
    ∀ᶠ D : ℕ in atTop,
      let d : ℕ := D / a' - 1
      1 ≤ d ∧ a * d + a ≤ D ∧ 1 / (β ^ d - 1) ≤ γ ^ (-(D : ℝ)) := by
  intro a' γ
  have ha'_ge1 : 1 ≤ a' := le_max_right a 1
  have hγ_gt1 : 1 < γ := Real.one_lt_rpow hβ (by positivity)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hγ_gt1).eventually_ge_atTop (2 * β ^ 2),
    eventually_ge_atTop (2 * a')] with D hγD hD2a
  have hdiv_ge2 : 2 ≤ D / a' := (Nat.le_div_iff_mul_le ha'_ge1).2 (by omega)
  set d : ℕ := D / a' - 1
  have hda : a * d + a ≤ D := by
    have : a * (d + 1) ≤ a' * (D / a') := Nat.mul_le_mul (le_max_left a 1) (by omega)
    nlinarith [Nat.mul_div_le D a']
  refine ⟨by omega, hda, ?_⟩
  have hD_lt : D < a' * (d + 2) := by
    have : d + 1 = D / a' := by omega
    nlinarith [Nat.mod_lt D ha'_ge1, Nat.div_add_mod D a']
  have hd_ge_div : (D : ℝ) / (a' : ℝ) - 2 ≤ (d : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.2 ha'_ge1)]
    cast_nlinarith only [hD_lt]
  have hsq_le : (γ ^ D) ^ 2 / β ^ 2 ≤ β ^ d := by real_log [γ, hd_ge_div]
  have hden_le : γ ^ D ≤ β ^ d - 1 := by
    have : γ ^ D + 1 ≤ (γ ^ D) ^ 2 / β ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans hβ))).2
        (by nlinarith [one_le_pow₀ hγ_gt1.le (n := D)])
    linarith
  rw [Real.rpow_neg (zero_lt_one.trans hγ_gt1).le, Real.rpow_natCast, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans hγ_gt1) D) hden_le

/-- **Unweighted-threshold `TC0Wires ⊂ NC 1` separation from depth-`D` wire lower bounds**
(unweighted-`TC0Wires` form of [ChenTell2019] ECCC TR18-199 Section 1.1.1, Corollary 3, p. 3; the
unweighted `Threshold.signature` hypothesis is weaker than a weighted-LTF lower bound via
`WeightedThreshold.ofThreshold`, while the conclusion separates unweighted `TC0Wires ⊂ NC 1`): if
for every `γ > 1` there are infinitely many depths `D` (`∃ᶠ D in atTop`) at which infinitely many
lengths force more than `C * n ^ (1 + γ ^ (-D))` wires in depth-`≤ D` unweighted
`Threshold.signature` circuits for `s5WordLanguage` (for every constant `C`), then
`TC0Wires ⊂ NC 1`. -/
theorem TC0Wires_ssubset_NC_one_of_s5WordLanguage_wire_lower_bound
    (hlb : ∀ γ : ℝ, 1 < γ → ∃ᶠ D in atTop, ∀ C : ℝ, ∃ᶠ n in atTop,
      ∀ E : Circuit Threshold.signature n 1,
        E.Computes Threshold.interpretation (single (s5WordLanguage.slice n)) → E.depth ≤ D →
          C * (n : ℝ) ^ (1 + γ ^ (-(D : ℝ))) < E.totalFanIn) :
    TC0Wires ⊂ NC 1 := by
  refine (Set.ssubset_iff_of_subset TC0Wires_subset_NC_one).2
    ⟨s5WordLanguage, s5WordLanguage_mem_NC_one, fun hmem => ?_⟩
  obtain ⟨β, a, C, hβ, hC_pos, htrade⟩ :=
    exists_depth_wire_tradeoff_s5WordLanguage_of_mem_TC0Wires hmem
  let γ : ℝ := β ^ (1 / (2 * ((max a 1 : ℕ) : ℝ)))
  obtain ⟨D, hD_low, hd1, ha_le, hexp_le⟩ :=
    ((hlb γ (Real.one_lt_rpow hβ (by positivity))).and_eventually
      (eventually_depth_exponent_dominates hβ a)).exists
  obtain ⟨n, hlow, ⟨E, hEc, hEd, hEw⟩, hn1⟩ :=
    ((hD_low (C * (D / max a 1 - 1 : ℕ))).and_eventually
      ((htrade _ hd1).and (eventually_ge_atTop 1))).exists
  have hle : (E.totalFanIn : ℝ) ≤ C * (D / max a 1 - 1 : ℕ) * (n : ℝ) ^ (1 + γ ^ (-(D : ℝ))) :=
    hEw.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn1) (by linarith)) (by positivity))
  exact not_lt_of_ge hle (hlow E hEc (hEd.trans ha_le))

/-! ### Unconditional non-vacuous instantiation on `parity` (`k = 2`) -/

section ParityInstantiation

private theorem exists_zModTwo_quad_threshold_circuit :
    ∀ᶠ m in atTop, ∃ D : Circuit Threshold.signature m 1,
      D.Computes Threshold.interpretation (single ((groupWordLanguage encZModTwo).slice m)) ∧
      D.depth ≤ 4 ∧ (D.totalFanIn : ℝ) ≤ (4 : ℝ) * (m : ℝ) ^ 2 := by
  filter_upwards [eventually_ge_atTop 1] with m hm
  refine ⟨(Threshold.negIf true).comp (Threshold.parityCircuit m), fun x => funext fun o => ?_,
    ?_, ?_⟩
  · simp only [circuit_simps, Threshold.eval_negIf, Bool.true_xor,
      congrFun (Threshold.computes_parityCircuit x) 0, single_apply,
      slice_groupWordLanguage_encZModTwo]
  · have := Threshold.depth_parityCircuit_le (n := m)
    circuit_bound
  · simp only [Circuit.totalFanIn_comp, Threshold.totalFanIn_negIf, Bool.toNat_true]
    cast_nlinarith [Threshold.totalFanIn_parityCircuit_le m]

/-- **Unconditional unweighted-threshold wire bound for `parity`** (instantiating
`exists_depth_wire_tradeoff_groupWordLanguage` on `Multiplicative (ZMod 2)` at `k = 2` via
`Threshold.parityCircuit`): there is a constant `C > 0` such that for every `d ≥ 1` and all
sufficiently large `n`, `parity n` is computed by an unweighted threshold circuit of depth
`≤ 6 * d + 3` and at most `C * d * n ^ (1 + 1 / (2 ^ d - 1))` wires. -/
theorem Threshold.exists_parity_depth_wire_tradeoff :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d → ∀ᶠ n in atTop,
      ∃ D : Circuit Threshold.signature n 1,
        D.Computes Threshold.interpretation (single (parity n)) ∧
        D.depth ≤ 6 * d + 3 ∧
        (D.totalFanIn : ℝ) ≤ C * d * (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d - 1)) := by
  obtain ⟨C, hC_pos, htrade⟩ := exists_depth_wire_tradeoff_groupWordLanguage le_rfl encZModTwo
    (k := 2) (d₀ := 4) le_rfl exists_zModTwo_quad_threshold_circuit
  refine ⟨C + 1, by linarith, fun d hd => ?_⟩
  filter_upwards [htrade d hd, eventually_ge_atTop 1] with n ⟨D, hDc, hDd, hDw⟩ hn1
  rw [show ((2 : ℕ) : ℝ) / ((2 : ℕ) - 1) = (2 : ℝ) by norm_num] at hDw
  refine ⟨(Threshold.negIf true).comp D, fun x => funext fun o => ?_, by circuit_bound, ?_⟩
  · simp only [circuit_simps, Threshold.eval_negIf, Bool.true_xor, congrFun (hDc x) 0,
      single_apply, slice_groupWordLanguage_encZModTwo, Bool.not_not]
  · simp only [Circuit.totalFanIn_comp, Threshold.totalFanIn_negIf, Bool.toNat_true, Nat.cast_add,
      Nat.cast_one]
    have h2d : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) (by omega)
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 + 1 / ((2 : ℝ) ^ d - 1)) :=
      Real.one_le_rpow (Nat.one_le_cast.2 hn1) (by positivity)
    cast_nlinarith [hDw, hpow]

end ParityInstantiation

end Cslib.Circuits.Boolean
