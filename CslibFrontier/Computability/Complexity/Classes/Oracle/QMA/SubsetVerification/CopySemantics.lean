/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.Defs
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.VerifierCircuit
import CslibFrontier.Tactic.SumRing

/-!
# Exact Single-Copy Semantics of the Subset-Preimage Verifier

Establishes the exact action of a single copy `copyInstructions n r` (`r < 4`) of the
forward-only subset-preimage verifier [Fefferman and Kimmel][FeffermanKimmel2018] on an arbitrary
(possibly entangled) `(10 * n + 18)`-qubit state `φ` satisfying `AncZero n r φ`:

* `coin = false` branch (`copyCircuit_branch_false`): squared norm with `out_r = true` equals
  `(1 / 2) ∑ ext, ∑ x ∈ halfZero n, ‖(slice ext)_x‖²`.
* `coin = true` branch (`copyCircuit_branch_true`): squared norm with `out_r = true` equals
  `(1 / 2) ∑ ext, |⟨preimageState σ, slice ext⟩|²`.

Combining the two orthogonal coin branches gives the exact single-copy acceptance norm identity
(`copyCircuit_accept_norm_sq`), yielding single-copy soundness `≤ (3 / 4) ‖φ‖²` on any NO
permutation (`copyCircuit_soundness_norm_sq`) and exact single-copy completeness `bitProj out_r
false = 0` on any YES permutation (`copyCircuit_completeness_bitProj`).

## Main results

* `Cslib.Quantum.copyCircuit_soundness_norm_sq`: single-copy soundness contraction by `3 / 4` on
  any NO permutation.
* `Cslib.Quantum.copyCircuit_completeness_bitProj`: single-copy exact completeness on any YES
  permutation when every witness slice is proportional to `preimageState σ`.

## Implementation notes

We express intermediate subcircuits via `copyStep12Eval`, `copyStep34Circuit`, and `copyTailEmb`,
and bundle the post-query ancilla support invariant into `CopyTrueBranchSupport`, eliminating all
inline `let`-bindings from theorem statements.

## References

* [B. Fefferman, S. Kimmel, *Quantum vs. Classical Proofs and Subset
  Verification*][FeffermanKimmel2018]
-/

public section

namespace Cslib.Quantum

open Finset Matrix

/-! ### Step 3–4 wire avoidance and step 5 coin/output invariance -/

/-- Embedding of the trailing `n - n / 2` witness qubits of copy `r` for the Hadamard layer. -/
private def copyTailEmb (n r : ℕ) (hn : 6 ≤ n) (hr : r < 4) :
    Fin (n - n / 2) ↪ Fin (10 * n + 18) :=
  blockEmb (n + r * n + n / 2) (by
    have : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
    omega)

private theorem copyCoin_val_ne_out (n r : ℕ) (hr : r < 4) :
    (copyCoinFin n r hr).val ≠ (copyOutFin n r hr).val := by
  simp only [copyCoinFin, copyOutFin]
  omega

private theorem copyWBase_val_ne_out (n r : ℕ) (hr : r < 4) :
    (copyWitnessBaseFin n r hr).val ≠ (copyOutFin n r hr).val := by
  have : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  simp only [copyWitnessBaseFin, copyOutFin, copyAncBase]
  omega

private theorem copyWBase_val_ne_coin (n r : ℕ) (hr : r < 4) :
    (copyWitnessBaseFin n r hr).val ≠ (copyCoinFin n r hr).val := by
  have : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  simp only [copyWitnessBaseFin, copyCoinFin, copyAncBase]
  omega

private theorem isClassical_copyHalfZero (n r : ℕ) (hr : r < 4) :
    GateCode.IsClassical (10 * n + 18)
      (copyHalfZeroTestCodes (copyWitnessBaseFin n r hr).val (copyCoinFin n r hr).val
        (copyOutFin n r hr).val) :=
  isClassical_copyHalfZeroTestCodes (copyWitnessBaseFin n r hr).isLt (copyCoinFin n r hr).isLt
    (copyOutFin n r hr).isLt (copyCoin_val_ne_out n r hr) (copyWBase_val_ne_out n r hr)
    (copyWBase_val_ne_coin n r hr).symm

private theorem copyWitnessEmb_ne_coin (n r : ℕ) (hr : r < 4) (i : Fin n) :
    copyWitnessEmb n r hr i ≠ copyCoinFin n r hr := fun h => by
  have : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hv := congrArg Fin.val h
  simp only [copyWitnessEmb, blockEmb_apply_val, copyCoinFin, copyAncBase] at hv
  omega

/-- Steps 3–4 (oracle query `P_σ` + Hadamard tail) of copy `r` avoid every ancilla wire
`j ≥ copyAncBase n r`. -/
private theorem copyStep34_avoid {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4) (U : UnitaryOracle)
    (j : Fin (10 * n + 18)) (hj : copyAncBase n r ≤ j.val) :
    ∀ g ∈ copyStep34Circuit n r U, ∀ i, g.wires i ≠ j := by
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  intro g hg i hi
  have hval := congrArg Fin.val hi
  rw [copyStep34Circuit, List.mem_append] at hg
  rcases hg with h3 | h4
  · simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?] at h3
    split_ifs at h3 with hwf
    · obtain rfl := List.mem_singleton.mp h3
      have hlen : (copyWitnessWires n r).length = n := by simp [copyWitnessWires]
      have hi : i.val < (copyWitnessWires n r).length := i.isLt
      have hwi : (((UnitaryOracleQueryCode.mk false none (copyWitnessWires n r)).toPlacedGate U
          hwf).wires i).val = (copyWitnessWires n r)[i.val]'hi := rfl
      rw [hwi] at hval
      simp only [copyWitnessWires, List.getElem_map, List.getElem_range, copyAncBase] at hval hj
      omega
    · cases h3
  · obtain ⟨gc, hgc, hpg⟩ := List.mem_filterMap.mp h4
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hgc
    rw [List.mem_range] at hk
    simp only [GateCode.toPlacedGate?] at hpg
    split_ifs at hpg
    cases hpg
    fin_cases i
    change n + r * n + n / 2 + k = j.val at hval
    simp only [copyAncBase] at hj
    omega

/-- The zero-test subcircuit of step 5 never writes to any wire in
`[n + r * n + n, copyAncBase n r + 2)`. -/
private theorem copyStep5_zeroTest_ne {n r q : ℕ} (hlo : n + r * n + n ≤ q)
    (hhi : q < copyAncBase n r + 2) :
    ∀ g ∈ GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2), g.target ≠ q := by
  intro g hg
  unfold GateCode.zeroTestCodes at hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    rw [List.mem_range] at hj
    dsimp only
    omega
  · rcases g with ⟨hb, t, cs⟩
    have ht := GateCode.target_mem_andCodes hb t cs hg
    dsimp only
    omega

/-- Step 5 (`copyZeroTestToOutCodes n r`) never writes to `coin`. -/
private theorem copyStep5_ne_coin (n r : ℕ) :
    ∀ g ∈ copyZeroTestToOutCodes n r, g.target ≠ copyAncBase n r := by
  intro g hg
  have : r * n ≤ r * (n + 3) := Nat.mul_le_mul_left r (by omega)
  rcases List.mem_append.mp hg with hg | hg
  · exact copyStep5_zeroTest_ne (by simp only [copyAncBase]; omega) (by omega) g hg
  · obtain rfl := List.mem_singleton.mp hg
    dsimp only
    omega

private theorem copyStep5_unrun_coin {n r : ℕ} (hr : r < 4)
    (y : Fin (10 * n + 18) → Bool) :
    GateCode.classicalUnrun (copyZeroTestToOutCodes n r) y (copyCoinFin n r hr) =
      y (copyCoinFin n r hr) := by
  have hcl5 := isClassical_copyZeroTestToOutCodes n hr
  have hcoin_lt : copyAncBase n r < 10 * n + 18 := (copyCoinFin n r hr).isLt
  have hrun := GateCode.readBit_classicalRun_of_forall_ne (copyStep5_ne_coin n r)
    (GateCode.classicalUnrun (copyZeroTestToOutCodes n r) y)
  rw [GateCode.classicalRun_classicalUnrun hcl5,
    readBit_of_lt _ hcoin_lt, readBit_of_lt _ hcoin_lt] at hrun
  exact hrun.symm

/-- Split `copyInstructions n r` into steps 1–2 (coin flip + half-zero test), steps 3–4 (oracle
query + Hadamard tail), and step 5 (zero test to output). -/
private theorem copyInstructions_toCircuit_split {n r : ℕ} (hr : r < 4) (U : UnitaryOracle) :
    UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r) =
      (Circuit.ofCodes (10 * n + 18) [⟨true, (copyCoinFin n r hr).val, []⟩] ++
          Circuit.ofCodes (10 * n + 18)
            (copyHalfZeroTestCodes (n + r * n) (copyCoinFin n r hr).val (copyOutFin n r hr).val)) ++
        (copyStep34Circuit n r U ++
          Circuit.ofCodes (10 * n + 18) (copyZeroTestToOutCodes n r)) := by
  unfold copyInstructions copyStep34Circuit
  simp only [UnitaryOracleCircuit.toCircuit_append, UnitaryOracleCircuit.toCircuit_map_gateCode,
    Circuit.ofCodes_append, List.append_assoc]
  rfl

/-- Exact action of step 5 on the `out` qubit in terms of `z coin`, `z out`, and the zero-test
flag `copyAncBase n r + 2`. -/
private theorem copyStep5_classicalRun_out {n r : ℕ} (hr : r < 4)
    (z : Fin (10 * n + 18) → Bool) :
    GateCode.classicalRun (copyZeroTestToOutCodes n r) z (copyOutFin n r hr) =
      (z (copyOutFin n r hr) ^^
        (z (copyCoinFin n r hr) &&
          readBit
            (GateCode.classicalRun
              (GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2)) z)
            (copyAncBase n r + 2))) := by
  have : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hcoin_lt : copyAncBase n r < 10 * n + 18 := (copyCoinFin n r hr).isLt
  have hout_lt : copyAncBase n r + 1 < 10 * n + 18 := (copyOutFin n r hr).isLt
  rw [copyZeroTestToOutCodes, GateCode.classicalRun_append, GateCode.classicalRun_cons,
    GateCode.classicalRun_nil]
  set u := GateCode.classicalRun
    (GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2)) z
  have hu_coin : readBit u (copyAncBase n r) = z (copyCoinFin n r hr) := by
    rw [GateCode.readBit_classicalRun_of_forall_ne
        (fun g hg => copyStep5_ne_coin n r g (List.mem_append_left _ hg)),
      readBit_of_lt _ hcoin_lt]
    rfl
  have hu_out : readBit u (copyAncBase n r + 1) = z (copyOutFin n r hr) := by
    rw [GateCode.readBit_classicalRun_of_forall_ne
        (copyStep5_zeroTest_ne (by simp only [copyAncBase]; omega) (by omega)),
      readBit_of_lt _ hout_lt]
    rfl
  have hstep := readBit_classicalStep_toffoli hout_lt u (copyAncBase n r + 1)
    (c1 := copyAncBase n r) (c2 := copyAncBase n r + 2)
  rw [readBit_of_lt _ hout_lt, ite_eq_left rfl, hu_coin, hu_out] at hstep
  exact hstep

/-- Step 5 commutes with projecting onto `coin = false` and `out = true`. -/
private theorem copyStep5_comm_bitProj_coin_false_out_true {n r : ℕ} (hr : r < 4)
    (v : Qubits (10 * n + 18)) :
    bitProj (copyCoinFin n r hr) false
      (bitProj (copyOutFin n r hr) true
        ((Circuit.ofCodes (10 * n + 18) (copyZeroTestToOutCodes n r)).eval v)) =
      (Circuit.ofCodes (10 * n + 18) (copyZeroTestToOutCodes n r)).eval
        (bitProj (copyCoinFin n r hr) false (bitProj (copyOutFin n r hr) true v)) := by
  have hcl5 := isClassical_copyZeroTestToOutCodes n hr
  ext y
  rw [bitProj_apply, bitProj_apply, Circuit.eval_ofCodes_apply hcl5,
    Circuit.eval_ofCodes_apply hcl5, bitProj_apply, bitProj_apply]
  set u := GateCode.classicalUnrun (copyZeroTestToOutCodes n r) y
  have huc : u (copyCoinFin n r hr) = y (copyCoinFin n r hr) := copyStep5_unrun_coin hr y
  by_cases hyc : y (copyCoinFin n r hr) = false
  · have huc' : u (copyCoinFin n r hr) = false := huc.trans hyc
    have huo : u (copyOutFin n r hr) = y (copyOutFin n r hr) := by
      have hrun := copyStep5_classicalRun_out hr u
      rw [GateCode.classicalRun_classicalUnrun hcl5, huc', Bool.false_and, Bool.xor_false] at hrun
      exact hrun.symm
    rw [ite_eq_left hyc, ite_eq_left huc', huo]
  · rw [ite_eq_right hyc, ite_eq_right (huc ▸ hyc)]

/-! ### `coin = false` branch: half-zero test -/

section BranchFalse

variable {n r : ℕ}

/-- Squared amplitude after steps 1–2 on the `coin = false`, `out = true` branch. -/
private theorem copyStep12_norm_sq_false (hr : r < 4)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) (y : Fin (10 * n + 18) → Bool)
    (hyc : y (copyCoinFin n r hr) = false) (hyo : y (copyOutFin n r hr) = true) :
    ‖(copyStep12Eval n r hr φ).ofLp y‖ ^ 2 =
      if y (copyWitnessBaseFin n r hr) = false then
        (1 / 2 : ℝ) * ‖φ.ofLp (Function.update y (copyOutFin n r hr) false)‖ ^ 2
      else 0 := by
  let coin := copyCoinFin n r hr
  let out := copyOutFin n r hr
  let wBaseFin := copyWitnessBaseFin n r hr
  have hcl2 := isClassical_copyHalfZero n r hr
  change ‖((Circuit.ofCodes (10 * n + 18)
      (copyHalfZeroTestCodes wBaseFin.val coin.val out.val)).eval
        ((Circuit.ofCodes (10 * n + 18) [⟨true, coin.val, []⟩]).eval φ)).ofLp y‖ ^ 2 = _
  rw [Circuit.eval_ofCodes_apply hcl2]
  set u := GateCode.classicalUnrun (copyHalfZeroTestCodes wBaseFin.val coin.val out.val) y
  have hrun_u : GateCode.classicalRun (copyHalfZeroTestCodes wBaseFin.val coin.val out.val) u = y :=
    GateCode.classicalRun_classicalUnrun hcl2 y
  obtain ⟨huo, hune⟩ := readBit_classicalRun_copyHalfZeroTestCodes wBaseFin.isLt coin.isLt out.isLt
    (copyCoin_val_ne_out n r hr) (copyWBase_val_ne_out n r hr)
    (copyWBase_val_ne_coin n r hr).symm u
  rw [hrun_u, readBit_of_lt _ out.isLt, readBit_of_lt _ out.isLt, readBit_of_lt _ coin.isLt,
    readBit_of_lt _ wBaseFin.isLt] at huo
  have hune_fin (q : Fin (10 * n + 18)) (hq : q ≠ out) : y q = u q := by
    have h := hune q.val (fun heq => hq (Fin.ext heq))
    rwa [hrun_u, readBit_of_lt _ q.isLt, readBit_of_lt _ q.isLt] at h
  have huc : u coin = false :=
    (hune_fin coin (fun h => copyCoin_val_ne_out n r hr (congrArg Fin.val h))).symm.trans hyc
  have huw : u wBaseFin = y wBaseFin :=
    (hune_fin wBaseFin (fun h => copyWBase_val_ne_out n r hr (congrArg Fin.val h))).symm
  rw [eval_singleHadamard_apply_false coin φ u huc,
    hφ _ coin (copyCoinFin_inCopyAnc n r hr) (Function.update_self ..), add_zero]
  change _ = if y wBaseFin = false then
    (1 / 2 : ℝ) * ‖φ.ofLp (Function.update y out false)‖ ^ 2 else 0
  cases hyw : y wBaseFin
  · have huo_f : u out = false := by
      rw [hyo, huc, huw, hyw] at huo
      cases h : u out <;> simp [h] at huo ⊢
    have hu_eq : u = Function.update y out false := funext fun j => by
      by_cases hjo : j = out
      · simp [hjo, huo_f]
      · rw [Function.update_of_ne hjo, ← hune_fin j hjo]
    simp only [↓reduceIte, hu_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  · have huo_t : u out = true := by
      rw [hyo, huc, huw, hyw] at huo
      cases h : u out <;> simp [h] at huo ⊢
    simp [hφ u out (copyOutFin_inCopyAnc n r hr) huo_t]

/-- Reindexing the `coin = false, out = true, wBase = false` sum by flipping `out` recovers
`(1 / 2) * ∑ z, if z wBase = false then ‖φ_z‖² else 0` whenever `AncZero n r φ`. -/
private theorem sum_coin_false_out_true_eq_half_sum (hr : r < 4)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    ∑ y : Fin (10 * n + 18) → Bool,
      (if y (copyCoinFin n r hr) = false ∧ y (copyOutFin n r hr) = true ∧
          y (copyWitnessBaseFin n r hr) = false then
        (1 / 2 : ℝ) * ‖φ.ofLp (Function.update y (copyOutFin n r hr) false)‖ ^ 2 else 0) =
    (1 / 2 : ℝ) * ∑ z : Fin (10 * n + 18) → Bool,
      if z (copyWitnessBaseFin n r hr) = false then ‖φ.ofLp z‖ ^ 2 else 0 := by
  let coin := copyCoinFin n r hr
  let out := copyOutFin n r hr
  let wBaseFin := copyWitnessBaseFin n r hr
  have hne_c : coin ≠ out := fun h => copyCoin_val_ne_out n r hr (congrArg Fin.val h)
  have hne_w : wBaseFin ≠ out := fun h => copyWBase_val_ne_out n r hr (congrArg Fin.val h)
  rw [Finset.mul_sum]
  have hflip_inv : Function.Involutive
      (fun y : Fin (10 * n + 18) → Bool => Function.update y out (!y out)) := fun y =>
    funext fun j => by by_cases h : j = out <;> simp [h]
  refine Fintype.sum_equiv (hflip_inv.toPerm _) _ _ fun y => ?_
  change (if y coin = false ∧ y out = true ∧ y wBaseFin = false then
      (1 / 2 : ℝ) * ‖φ.ofLp (Function.update y out false)‖ ^ 2 else 0) =
    (1 / 2 : ℝ) * (if Function.update y out (!y out) wBaseFin = false then
      ‖φ.ofLp (Function.update y out (!y out))‖ ^ 2 else 0)
  rw [Function.update_of_ne hne_w]
  cases hyo : y out
  · have hφ0 : φ.ofLp (Function.update y out true) = 0 :=
      hφ _ out (copyOutFin_inCopyAnc n r hr) (Function.update_self ..)
    simp [hφ0]
  · cases hyc : y coin
    · by_cases hyw : y wBaseFin = false <;> simp [hyw]
    · have hφ0 : φ.ofLp (Function.update y out false) = 0 :=
        hφ _ coin (copyCoinFin_inCopyAnc n r hr) (by rw [Function.update_of_ne hne_c, hyc])
      simp [hφ0]

/-- Evaluation split of `copyInstructions n r` into Steps 1–2, Steps 3–4, and Step 5. -/
private theorem copyInstructions_eval_split (hr : r < 4) (U : UnitaryOracle)
    (φ : Qubits (10 * n + 18)) :
    (UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ =
      (Circuit.ofCodes (10 * n + 18) (copyZeroTestToOutCodes n r)).eval
        ((copyStep34Circuit n r U).eval (copyStep12Eval n r hr φ)) := by
  rw [copyInstructions_toCircuit_split hr U, Circuit.eval_append, Circuit.eval_append]
  simp only [copyStep12Eval, Circuit.eval_append, copyCoinFin, copyOutFin]

/-- `coin = false` branch of a single copy: squared norm with `out = true` equals
`(1 / 2) * ∑ ext, ∑ x ∈ halfZero n, ‖(slice ext)_x‖²`. -/
private theorem copyCircuit_branch_false (hn : 6 ≤ n) (hr : r < 4) (U : UnitaryOracle)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    ‖bitProj (copyCoinFin n r hr) false (bitProj (copyOutFin n r hr) true
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ))‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ ext, ∑ x ∈ halfZero n, ‖(copyWitnessSlice hr φ ext).ofLp x‖ ^ 2 := by
  let coin := copyCoinFin n r hr
  let out := copyOutFin n r hr
  let wBaseFin := copyWitnessBaseFin n r hr
  let cStep34 := copyStep34Circuit n r U
  let cStep5 := Circuit.ofCodes (10 * n + 18) (copyZeroTestToOutCodes n r)
  set ψ₂ := copyStep12Eval n r hr φ
  have hstep_norm :
      ‖bitProj coin false (bitProj out true
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ))‖ ^ 2 =
      ‖bitProj coin false (bitProj out true ψ₂)‖ ^ 2 := by
    have hrew : bitProj coin false (bitProj out true
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ)) =
        (cStep34 ++ cStep5).eval (bitProj coin false (bitProj out true ψ₂)) := by
      rw [copyInstructions_eval_split hr U φ, copyStep5_comm_bitProj_coin_false_out_true hr,
        ← circuit_eval_bitProj cStep34 out true
          (copyStep34_avoid hn hr U out (by simp only [out, copyOutFin]; omega)),
        ← circuit_eval_bitProj cStep34 coin false
          (copyStep34_avoid hn hr U coin (by simp only [coin, copyCoinFin]; omega)),
        ← Circuit.eval_append]
    rw [hrew, LinearIsometryEquiv.norm_map]
  rw [hstep_norm, EuclideanSpace.norm_sq_eq]
  have hrew_sum :
      ∑ y : Fin (10 * n + 18) → Bool, ‖(bitProj coin false (bitProj out true ψ₂)).ofLp y‖ ^ 2 =
        ∑ y : Fin (10 * n + 18) → Bool,
          if y coin = false ∧ y out = true ∧ y wBaseFin = false then
            (1 / 2 : ℝ) * ‖φ.ofLp (Function.update y out false)‖ ^ 2
          else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [bitProj_apply]
    by_cases hyc : y coin = false
    · by_cases hyo : y out = true
      · rw [ite_eq_left hyc, ite_eq_left hyo, copyStep12_norm_sq_false hr hφ y hyc hyo]
        dsimp only [wBaseFin, out] at hyo ⊢
        by_cases hyw : y (copyWitnessBaseFin n r hr) = false <;> simp [hyc, hyo, hyw]
      · simp [hyc, hyo]
    · simp [hyc]
  rw [hrew_sum, sum_coin_false_out_true_eq_half_sum hr hφ]
  congr 1
  rw [← Fintype.sum_equiv (splitEquiv (copyWitnessEmb n r hr)).symm _
    (fun z : Fin (10 * n + 18) → Bool => if z wBaseFin = false then ‖φ.ofLp z‖ ^ 2 else 0)
    (fun _ => rfl), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ext _ => ?_
  have h0w : copyWitnessEmb n r hr ⟨0, by omega⟩ = wBaseFin :=
    Fin.ext (by simp [copyWitnessEmb, blockEmb_apply_val, wBaseFin, copyWitnessBaseFin])
  have hrew (x : Fin n → Bool) :
      ((splitEquiv (copyWitnessEmb n r hr)).symm (x, ext) wBaseFin = false) ↔
        x ∈ halfZero n := by
    rw [← h0w, splitEquiv_symm_apply_wire, halfZero, mem_filter]
    exact ⟨fun h => ⟨mem_univ _, fun _ => h⟩, fun h => h.2 (by omega)⟩
  simp_rw [copyWitnessSlice, hrew]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

end BranchFalse

/-! ### `coin = true` branch: oracle query, Hadamard tail, and zero test -/

section BranchTrue

variable {n r : ℕ}

/-- `coin = true` evaluation after steps 1–2 (`H` on `coin` and `copyHalfZeroTestCodes`). -/
private theorem copyStep12_apply_true (hr : r < 4)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) (z : Fin (10 * n + 18) → Bool)
    (hzc : z (copyCoinFin n r hr) = true) :
    (copyStep12Eval n r hr φ).ofLp z =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * φ.ofLp (Function.update z (copyCoinFin n r hr) false) := by
  let coin := copyCoinFin n r hr
  let out := copyOutFin n r hr
  let wBaseFin := copyWitnessBaseFin n r hr
  have hcl2 := isClassical_copyHalfZero n r hr
  have hfix :
      GateCode.classicalRun (copyHalfZeroTestCodes wBaseFin.val coin.val out.val) z = z := by
    obtain ⟨ho, hne⟩ := readBit_classicalRun_copyHalfZeroTestCodes wBaseFin.isLt coin.isLt out.isLt
      (copyCoin_val_ne_out n r hr) (copyWBase_val_ne_out n r hr)
      (copyWBase_val_ne_coin n r hr).symm z
    funext j
    by_cases hjo : j = out
    · subst hjo
      rw [readBit_of_lt _ out.isLt, readBit_of_lt _ out.isLt, readBit_of_lt _ coin.isLt, hzc] at ho
      simpa only [Bool.not_true, Bool.false_and, Bool.xor_false] using ho
    · have h := hne j.val (fun heq => hjo (Fin.ext heq))
      rwa [readBit_of_lt _ j.isLt, readBit_of_lt _ j.isLt] at h
  change ((Circuit.ofCodes (10 * n + 18)
      (copyHalfZeroTestCodes wBaseFin.val coin.val out.val)).eval
        ((Circuit.ofCodes (10 * n + 18) [⟨true, coin.val, []⟩]).eval φ)).ofLp z = _
  rw [Circuit.eval_ofCodes_apply hcl2,
    show GateCode.classicalUnrun (copyHalfZeroTestCodes wBaseFin.val coin.val out.val) z = z by
      conv_lhs => rw [← hfix]
      exact GateCode.classicalUnrun_classicalRun hcl2 z]
  set cStep1 := Circuit.ofCodes (10 * n + 18) [⟨true, coin.val, []⟩]
  set z0 := Function.update z coin false
  have hz0_c : z0 coin = false := Function.update_self ..
  have hz_eq : z = Function.update z0 coin true := funext fun j => by
    by_cases hj : j = coin <;> simp [z0, coin, hj, hzc]
  have hket_z : (cStep1.eval (ket z)).ofLp z0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have hne : z0 ≠ z := fun h => by
      have hc := congrFun h coin
      rw [hz0_c, hzc] at hc
      cases hc
    simpa only [cStep1, ket_apply, hne, ↓reduceIte, ← hz_eq, zero_add, mul_one] using
      eval_singleHadamard_apply_false coin (ket z) z0 hz0_c
  have hinner_eq : (cStep1.eval φ).ofLp z = inner ℂ (cStep1.eval (ket z)) φ := by
    have hrev := Circuit.eval_ofCodes_reverse (m := 10 * n + 18) (gs := [⟨true, coin.val, []⟩])
      (fun g hg => by rw [List.mem_singleton.mp hg]; exact ⟨coin.isLt, rfl⟩) φ
    rw [List.reverse_singleton] at hrev
    calc (cStep1.eval φ).ofLp z = inner ℂ (ket z) (cStep1.eval φ) := by
          simp [ket, EuclideanSpace.inner_single_left]
      _ = inner ℂ (cStep1.eval (ket z)) (cStep1.eval (cStep1.eval φ)) :=
          (LinearIsometryEquiv.inner_map_map _ _ _).symm
      _ = inner ℂ (cStep1.eval (ket z)) φ := by rw [hrev]
  rw [hinner_eq, PiLp.inner_apply, Finset.sum_eq_single z0]
  · simp only [RCLike.inner_apply', hket_z, Complex.conj_ofReal]
  · intro x _ hx
    by_cases hxc : x coin = false
    · have h1 : x ≠ z := fun h => by rw [h, hzc] at hxc; cases hxc
      have h2 : Function.update x coin true ≠ z := fun h => hx <| funext fun j => by
        by_cases hj : j = coin
        · simp [z0, hj, hxc]
        · simpa only [z0, Function.update_of_ne hj] using congrFun h j
      have hvan : (cStep1.eval (ket z)).ofLp x = 0 := by
        simp [cStep1, eval_singleHadamard_apply_false coin (ket z) x hxc, ket_apply, h1, h2]
      simp [hvan]
    · simp [hφ x coin (copyCoinFin_inCopyAnc n r hr) (Bool.eq_true_of_not_eq_false hxc)]
  · simp

/-- On any basis state with `coin = true` and zero post-coin ancillas, step 5 sets `out` to
`true` iff every witness bit of copy `r` is `false`. -/
private theorem copyStep5_classicalRun_out_iff_witness_zero (hr : r < 4)
    (z : Fin (10 * n + 18) → Bool) (hzc : z (copyCoinFin n r hr) = true)
    (hanc : ∀ j : Fin (10 * n + 18), copyAncBase n r + 1 ≤ j.val →
      j.val < copyAncBase n r + n + 3 → z j = false) :
    GateCode.classicalRun (copyZeroTestToOutCodes n r) z (copyOutFin n r hr) = true ↔
      ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false := by
  let W := 10 * n + 18
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hr2 : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
  have hzt := GateCode.readBit_classicalRun_zeroTestCodes
    (m := W) (cs := copyWitnessWires n r) (w := copyAncBase n r + 2)
    (List.nodup_range.map fun _ _ h => by omega)
    (fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (hc : c ∈ (List.range n).map (fun i => n + r * n + i))
      rw [List.mem_range] at hj
      simp only [copyAncBase]
      omega)
    (by simp only [copyWitnessWires, List.length_map, List.length_range, copyAncBase]; omega)
    z (fun q hq1 hq2 => by
      simp only [copyWitnessWires, List.length_map, List.length_range] at hq2
      have hqlt : q < W := by simp only [copyAncBase, W] at hq2 ⊢; omega
      rw [readBit_of_lt _ hqlt]
      exact hanc ⟨q, hqlt⟩ (by dsimp only; omega) (by dsimp only; omega))
  have hout_f : z (copyOutFin n r hr) = false :=
    hanc (copyOutFin n r hr) (by simp only [copyOutFin]; omega) (by simp only [copyOutFin]; omega)
  rw [copyStep5_classicalRun_out hr z, hout_f, hzc, Bool.true_and, Bool.false_xor, hzt,
    List.all_eq_true]
  constructor
  · intro hall i
    have h := hall _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
    rw [readBit_of_lt _ (by omega : n + r * n + i.val < W), Bool.not_eq_true'] at h
    exact (congrArg z (Fin.ext (by simp only [copyWitnessEmb, blockEmb_apply_val]; omega))).trans h
  · intro hall c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    rw [List.mem_range] at hj
    rw [readBit_of_lt _ (by omega : n + r * n + j < W), Bool.not_eq_true']
    exact (congrArg z (Fin.ext (by simp only [copyWitnessEmb, blockEmb_apply_val]; omega))).trans
      (hall ⟨j, hj⟩)

/-- Step 5 (`copyZeroTestToOutCodes`) projects any state satisfying `CopyTrueBranchSupport`
onto the all-zero witness subspace with `out = true`. -/
private theorem copyStep5_norm_sq_out_true (hr : r < 4)
    {ψ₄ : Qubits (10 * n + 18)} (hsupp : CopyTrueBranchSupport n r hr ψ₄) :
    ‖bitProj (copyOutFin n r hr) true
      ((Circuit.ofCodes (10 * n + 18) (copyZeroTestToOutCodes n r)).eval ψ₄)‖ ^ 2 =
      ∑ z : Fin (10 * n + 18) → Bool,
        if ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false then ‖ψ₄.ofLp z‖ ^ 2 else 0 := by
  let coin := copyCoinFin n r hr
  let out := copyOutFin n r hr
  have hcl5 := isClassical_copyZeroTestToOutCodes n hr
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [bitProj_apply, Circuit.eval_ofCodes_apply hcl5]
  refine (Fintype.sum_equiv
    ⟨GateCode.classicalRun (copyZeroTestToOutCodes n r),
     GateCode.classicalUnrun (copyZeroTestToOutCodes n r),
     GateCode.classicalUnrun_classicalRun hcl5,
     GateCode.classicalRun_classicalUnrun hcl5⟩
    (fun z => if ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false then ‖ψ₄.ofLp z‖ ^ 2 else 0)
    (fun y => ‖if y out = true then
      ψ₄.ofLp (GateCode.classicalUnrun (copyZeroTestToOutCodes n r) y) else 0‖ ^ 2)
    (fun z => ?_)).symm
  simp only [Equiv.coe_fn_mk, GateCode.classicalUnrun_classicalRun hcl5]
  by_cases hcond_z : z coin = true ∧
      ∀ j : Fin (10 * n + 18), copyAncBase n r + 1 ≤ j.val →
        j.val < copyAncBase n r + n + 3 → z j = false
  · have hiff := copyStep5_classicalRun_out_iff_witness_zero hr z hcond_z.1 hcond_z.2
    by_cases hcond : ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false <;>
      simp [out, hcond, hiff]
  · have hψ0 : ψ₄.ofLp z = 0 := by
      by_cases hzc : z coin = true
      · push Not at hcond_z
        obtain ⟨j, hj1, hj2, hzj⟩ := hcond_z hzc
        exact hsupp.postCoin_anc_eq_zero z j hj1 hj2 (Bool.eq_true_of_not_eq_false hzj)
      · exact hsupp.coin_false_eq_zero z (Bool.eq_false_iff.mpr hzc)
    rw [hψ0]
    split_ifs <;> simp

/-- Action of copy `r`'s arity-`n` forward permutation oracle query on an arbitrary state `v`. -/
private theorem copyStep3_eval_apply (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    (v : Qubits (10 * n + 18)) (y : Fin (10 * n + 18) → Bool) :
    ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U
        [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩]).eval v).ofLp y =
      v.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm
        (σ.symm (y ∘ copyWitnessEmb n r hr),
          (splitEquiv (copyWitnessEmb n r hr) y).2)) := by
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hwf3 : (UnitaryOracleQueryCode.mk false none (copyWitnessWires n r)).WellFormed
      (10 * n + 18) := by
    refine ⟨List.nodup_range.map (fun _ _ h => by omega), fun w hw => ?_, fun _ h => by cases h⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    rw [List.mem_range] at hj
    omega
  simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
    UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hwf3, Circuit.eval_cons, Circuit.eval_nil]
  have haux : ∀ (m : ℕ) (hm : n = m) (B : Fin m ↪ Fin (10 * n + 18))
      (_hB : B = (Fin.castOrderIso hm.symm).toEmbedding.trans (copyWitnessEmb n r hr)),
      (unitaryEquiv (place B (U m)) v).ofLp y =
        v.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm
          (σ.symm (y ∘ copyWitnessEmb n r hr), (splitEquiv (copyWitnessEmb n r hr) y).2)) := by
    rintro _ rfl B rfl
    rw [show (Fin.castOrderIso rfl).toEmbedding.trans (copyWitnessEmb n r hr) =
        copyWitnessEmb n r hr from by ext i; rfl, hUn, eval_place_ofPerm_apply]
  exact haux (copyWitnessWires n r).length (by simp [copyWitnessWires])
    (UnitaryOracleQueryCode.targetEmb hwf3) (by
      ext i
      change (copyWitnessWires n r)[i.val]'i.isLt = i.val + (n + r * n)
      simp only [copyWitnessWires, List.getElem_map, List.getElem_range]
      omega)

/-- Per-tail-index summand identity for steps 3–4 (`P_σ` followed by Hadamard tail) on a basis
state with zero witness block and `coin = true`. -/
private theorem copyStep34_hadamard_term (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) (z : Fin (10 * n + 18) → Bool)
    (hz_w : ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false)
    (hzc : z (copyCoinFin n r hr) = true) (v : Fin (n - n / 2) → Bool) :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n - n / 2) *
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U
          [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩]).eval
        (bitProj (copyCoinFin n r hr) true (copyStep12Eval n r hr φ))).ofLp
          (glue (copyTailEmb n r hn hr) v z) =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((((Real.sqrt ((2 : ℝ) ^ (n - n / 2)))⁻¹ : ℝ) : ℂ) *
        (copyWitnessSlice hr φ
          (splitEquiv (copyWitnessEmb n r hr)
            (Function.update z (copyCoinFin n r hr) false)).2).ofLp
          (σ.symm ((targetPrefixEquiv n).symm v).val)) := by
  let coin := copyCoinFin n r hr
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  let wBase := n + r * n
  have hsqrt_pow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n - n / 2) =
      (((Real.sqrt ((2 : ℝ) ^ (n - n / 2)))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, inv_pow,
      show Real.sqrt ((2 : ℝ) ^ (n - n / 2)) = (Real.sqrt 2) ^ (n - n / 2) from
        (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
          (by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by positivity)])]
  have hcoin_ne := copyWitnessEmb_ne_coin n r hr
  have hcoin_sub : ¬∃ i : Fin n, copyWitnessEmb n r hr i = coin := fun ⟨i, hi⟩ => hcoin_ne i hi
  set yv := glue (copyTailEmb n r hn hr) v z
  rw [copyStep3_eval_apply hr hUn, bitProj_apply]
  have hyv_coin : yv coin = true := by
    dsimp only [yv]
    rw [glue_of_not _ _ _ fun i h => by
      have hv := congrArg Fin.val h
      simp only [copyTailEmb, blockEmb_apply_val, coin, copyCoinFin, copyAncBase] at hv
      omega, hzc]
  have hpre_coin : (splitEquiv (copyWitnessEmb n r hr)).symm
      (σ.symm (yv ∘ copyWitnessEmb n r hr),
        (splitEquiv (copyWitnessEmb n r hr) yv).2) coin = true := by
    rw [splitEquiv_symm_apply_of_not _ _ _ coin hcoin_sub]
    exact hyv_coin
  rw [ite_eq_left hpre_coin, copyStep12_apply_true hr hφ _ hpre_coin, hsqrt_pow]
  have hyv_comp : yv ∘ copyWitnessEmb n r hr = ((targetPrefixEquiv n).symm v).val := by
    funext i
    simp only [Function.comp_apply, targetPrefixEquiv, Equiv.coe_fn_symm_mk, yv, copyTailEmb,
      glue_blockEmb_apply]
    have hvi : (copyWitnessEmb n r hr i).val = wBase + i.val := by
      simp only [copyWitnessEmb, blockEmb_apply_val, wBase]
      omega
    by_cases hi : i.val < n / 2
    · rw [dite_eq_right (by omega), dite_eq_left hi]
      exact hz_w i
    · rw [dite_eq_left (by omega), dite_eq_right hi]
      exact congrArg v (Fin.ext (by dsimp only; omega))
  have hupd_eq :
      Function.update ((splitEquiv (copyWitnessEmb n r hr)).symm
        (σ.symm (yv ∘ copyWitnessEmb n r hr),
          (splitEquiv (copyWitnessEmb n r hr) yv).2)) coin false =
      (splitEquiv (copyWitnessEmb n r hr)).symm
        (σ.symm ((targetPrefixEquiv n).symm v).val,
          (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2) := by
    apply (splitEquiv (copyWitnessEmb n r hr)).injective
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · rw [splitEquiv_apply_fst, Function.comp_apply, Function.update_of_ne (hcoin_ne i),
        splitEquiv_symm_apply_wire, splitEquiv_apply_fst, Function.comp_apply,
        splitEquiv_symm_apply_wire, hyv_comp]
    · simp only [splitEquiv_apply_snd, Equiv.apply_symm_apply]
      by_cases hjc : j.val = coin
      · rw [hjc, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hjc, Function.update_of_ne hjc,
          splitEquiv_symm_apply_of_not _ _ _ j.val j.property]
        refine glue_of_not _ _ _ fun i h => j.property ⟨⟨n / 2 + i.val, by omega⟩, Fin.ext (by
          have hv := congrArg Fin.val h
          simp only [copyTailEmb, copyWitnessEmb, blockEmb_apply_val] at hv ⊢
          omega)⟩
  rw [hupd_eq]
  change (((Real.sqrt ((2 : ℝ) ^ (n - n / 2)))⁻¹ : ℝ) : ℂ) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (copyWitnessSlice hr φ
          (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2).ofLp
          (σ.symm ((targetPrefixEquiv n).symm v).val)) = _
  ring

/-- Exact amplitude after steps 3–4 (`P_σ` + Hadamard tail) on a basis state whose witness block
is all `false` and whose `coin` bit is `true`. -/
private theorem copyStep34_apply_of_witness_zero (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) (z : Fin (10 * n + 18) → Bool)
    (hz_w : ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false)
    (hzc : z (copyCoinFin n r hr) = true) :
    ((copyStep34Circuit n r U).eval
        (bitProj (copyCoinFin n r hr) true (copyStep12Eval n r hr φ))).ofLp z =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        inner ℂ (preimageState σ)
          (copyWitnessSlice hr φ
            (splitEquiv (copyWitnessEmb n r hr)
              (Function.update z (copyCoinFin n r hr) false)).2) := by
  let coin := copyCoinFin n r hr
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  let wBase := n + r * n
  let cStep3 := UnitaryOracleCircuit.toCircuit (10 * n + 18) U
    [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩]
  rw [copyStep34Circuit, Circuit.eval_append,
    eval_hadamardTail_zero_apply (W := 10 * n + 18) (n := n) (o := wBase) (by omega) _ z
      (fun i => (congrArg z (Fin.ext (by
        simp only [copyWitnessEmb, blockEmb_apply_val, wBase]
        omega))).trans (hz_w i)),
    show blockEmb (wBase + n / 2) (by omega) = copyTailEmb n r hn hr from rfl,
    Finset.sum_congr rfl fun v _ => copyStep34_hadamard_term hn hr hUn hφ z hz_w hzc v,
    ← Finset.mul_sum]
  congr 1
  have hsum_pre :
      inner ℂ (preimageState σ)
        (copyWitnessSlice hr φ
          (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2) =
      ∑ x ∈ preimageSet σ, (((Real.sqrt ((2 : ℝ) ^ (n - n / 2)))⁻¹ : ℝ) : ℂ) *
        (copyWitnessSlice hr φ
          (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2).ofLp x := by
    rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ (preimageSet σ))
      (fun x _ hx => by simp [preimageState, subsetState_apply, hx])]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [RCLike.inner_apply', preimageState, subsetState_apply, ite_eq_left hx, card_preimageSet]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Complex.conj_ofReal]
  rw [hsum_pre, preimageSet, Finset.sum_map, ← Finset.sum_coe_sort (targetPrefix n)]
  exact Fintype.sum_equiv (targetPrefixEquiv n).symm _ _ fun _ => rfl

/-- On the `coin = true` branch, steps 3–4 preserve support on `coin = true` and zero post-coin
ancillas. -/
private theorem copyStep34_support_true (hn : 6 ≤ n) (hr : r < 4) (U : UnitaryOracle)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    CopyTrueBranchSupport n r hr
      ((copyStep34Circuit n r U).eval
        (bitProj (copyCoinFin n r hr) true (copyStep12Eval n r hr φ))) := by
  let coin := copyCoinFin n r hr
  let cStep34 := copyStep34Circuit n r U
  set ψ₂ := copyStep12Eval n r hr φ
  have hcomm_zero (q : Fin (10 * n + 18)) (b : Bool) (hq : copyAncBase n r ≤ q.val)
      (h0 : bitProj q b (bitProj coin true ψ₂) = 0) (z : Fin (10 * n + 18) → Bool)
      (hzq : z q = b) : (cStep34.eval (bitProj coin true ψ₂)).ofLp z = 0 := by
    have hcomm := circuit_eval_bitProj cStep34 q b (copyStep34_avoid hn hr U q hq)
      (bitProj coin true ψ₂)
    rw [h0, map_zero] at hcomm
    simpa only [cStep34, bitProj_apply, hzq, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply] using
      congrArg (fun v : Qubits (10 * n + 18) => v.ofLp z) hcomm.symm
  refine ⟨fun z hzc => hcomm_zero coin false (by simp only [coin, copyCoinFin]; omega) (by
      ext y
      simp only [bitProj_apply, WithLp.ofLp_zero, Pi.zero_apply]
      cases y coin <;> simp) z hzc,
    fun z j hj1 hj2 hzj => hcomm_zero j true (by omega) (by
      ext y
      simp only [bitProj_apply, WithLp.ofLp_zero, Pi.zero_apply]
      by_cases hyj : y j = true
      · by_cases hyc : y coin = true
        · rw [ite_eq_left hyj, ite_eq_left hyc, copyStep12_apply_true hr hφ y hyc,
            hφ _ j ⟨by omega, hj2⟩ (by
              rw [Function.update_of_ne fun h => by
                have := congrArg Fin.val h
                dsimp only [coin, copyCoinFin] at this
                omega]
              exact hyj),
            mul_zero]
        · simp [hyj, hyc]
      · simp [hyj]) z hzj⟩

/-- `coin = true` branch of a single copy: squared norm with `out = true` equals
`(1 / 2) * ∑ ext, ‖⟨preimageState σ, slice ext⟩‖²`. -/
private theorem copyCircuit_branch_true (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    ‖bitProj (copyCoinFin n r hr) true (bitProj (copyOutFin n r hr) true
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ))‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ ext, ‖inner ℂ (preimageState σ) (copyWitnessSlice hr φ ext)‖ ^ 2 := by
  let coin := copyCoinFin n r hr
  let cStep34 := copyStep34Circuit n r U
  let cStep5 := Circuit.ofCodes (10 * n + 18) (copyZeroTestToOutCodes n r)
  set ψ₂ := copyStep12Eval n r hr φ
  set ψ₄ := cStep34.eval (bitProj coin true ψ₂)
  have hsupp := copyStep34_support_true hn hr U hφ
  have hψ_end_true :
      bitProj coin true
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ) =
        cStep5.eval ψ₄ := by
    have hcl5 := isClassical_copyZeroTestToOutCodes n hr
    have hcomm5 : bitProj coin true (cStep5.eval (cStep34.eval ψ₂)) =
        cStep5.eval (bitProj coin true (cStep34.eval ψ₂)) := by
      ext y
      dsimp only [cStep5]
      rw [bitProj_apply, Circuit.eval_ofCodes_apply hcl5, Circuit.eval_ofCodes_apply hcl5,
        bitProj_apply, copyStep5_unrun_coin hr y]
    rw [copyInstructions_eval_split hr U φ, hcomm5,
      ← circuit_eval_bitProj cStep34 coin true
        (copyStep34_avoid hn hr U coin (by simp only [coin, copyCoinFin]; omega))]
  rw [bitProj_comm, hψ_end_true, copyStep5_norm_sq_out_true hr hsupp,
    ← Fintype.sum_equiv (splitEquiv (copyWitnessEmb n r hr)).symm _
      (fun z : Fin (10 * n + 18) → Bool =>
        if ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false then ‖ψ₄.ofLp z‖ ^ 2 else 0)
      (fun _ => rfl), Fintype.sum_prod_type_right]
  have hzero_only (ext : _) :
      ∑ x : Fin n → Bool,
        (if ∀ i : Fin n, (splitEquiv (copyWitnessEmb n r hr)).symm (x, ext)
            (copyWitnessEmb n r hr i) = false then
          ‖ψ₄.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm (x, ext))‖ ^ 2 else 0) =
      ‖ψ₄.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm (fun _ => false, ext))‖ ^ 2 := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [splitEquiv_symm_apply_wire]
    · intro x _ hx
      simp [splitEquiv_symm_apply_wire,
        show ¬∀ i : Fin n, x i = false from fun hall => hx (funext hall)]
    · simp
  simp_rw [hzero_only]
  have hcoin_sub : ¬∃ i : Fin n, copyWitnessEmb n r hr i = coin :=
    fun ⟨i, hi⟩ => copyWitnessEmb_ne_coin n r hr i hi
  let cIdx : {j : Fin (10 * n + 18) // ¬∃ i, copyWitnessEmb n r hr i = j} := ⟨coin, hcoin_sub⟩
  rw [Finset.mul_sum]
  have hflip_inv : Function.Involutive
      (fun ext : {j : Fin (10 * n + 18) // ¬∃ i, copyWitnessEmb n r hr i = j} → Bool =>
        Function.update ext cIdx (!ext cIdx)) := fun ext =>
    funext fun j => by by_cases h : j = cIdx <;> simp [h]
  refine Fintype.sum_equiv (hflip_inv.toPerm _) _ _ fun ext => ?_
  change ‖ψ₄.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm (fun _ => false, ext))‖ ^ 2 =
    (1 / 2 : ℝ) * ‖inner ℂ (preimageState σ)
      (copyWitnessSlice hr φ (Function.update ext cIdx (!ext cIdx)))‖ ^ 2
  set z := (splitEquiv (copyWitnessEmb n r hr)).symm (fun _ => false, ext)
  have hz_w : ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false :=
    splitEquiv_symm_apply_wire _ _ _
  have hzc : z coin = ext cIdx := splitEquiv_symm_apply_of_not _ _ _ coin hcoin_sub
  cases hec : ext cIdx
  · rw [hsupp.coin_false_eq_zero z (hzc.trans hec), norm_zero, zero_pow two_ne_zero]
    have hslice0 : copyWitnessSlice hr φ (Function.update ext cIdx true) = 0 := by
      ext x
      exact hφ _ coin (copyCoinFin_inCopyAnc n r hr) (by
        rw [splitEquiv_symm_apply_of_not _ _ _ coin hcoin_sub, Function.update_self])
    simp [hslice0]
  · rw [copyStep34_apply_of_witness_zero hn hr hUn hφ z hz_w (hzc.trans hec),
      Bool.not_true, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div,
      show (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2 =
          Function.update ext cIdx false from funext fun j => by
        simp only [splitEquiv_apply_snd]
        by_cases hj : j = cIdx
        · subst hj
          simp [cIdx]
        · rw [Function.update_of_ne (fun h => hj (Subtype.ext h)), Function.update_of_ne hj]
          exact splitEquiv_symm_apply_of_not _ _ _ j.val j.property]

end BranchTrue

/-! ### Exact single-copy identity, soundness, and completeness -/

section SingleCopyResults

variable {n r : ℕ}

/-- Exact single-copy acceptance norm identity: on any state `φ` with `AncZero n r φ` and any
oracle `U` with `U n = Gate.ofPerm σ`, the squared norm of `bitProj out_r true (copy_r φ)` equals
`∑ ext, (1/2) ∑_{x ∈ halfZero n} ‖(slice ext)_x‖² + (1/2) |⟨preimageState σ, slice ext⟩|²`. -/
private theorem copyCircuit_accept_norm_sq (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    ‖bitProj (copyOutFin n r hr) true
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ)‖ ^ 2 =
      ∑ ext,
        ((1 / 2 : ℝ) * (∑ x ∈ halfZero n, ‖(copyWitnessSlice hr φ ext).ofLp x‖ ^ 2) +
         (1 / 2 : ℝ) * ‖inner ℂ (preimageState σ) (copyWitnessSlice hr φ ext)‖ ^ 2) := by
  rw [← norm_sq_bitProj_add_compl (copyCoinFin n r hr),
    copyCircuit_branch_true hn hr hUn hφ, copyCircuit_branch_false hn hr U hφ]
  sum_ring

/-- Single-copy soundness on any NO permutation `σ`: applying copy `r` and projecting onto
`out_r = true` shrinks squared norm by at least `3 / 4`, for any `φ` with `AncZero n r φ`. -/
theorem copyCircuit_soundness_norm_sq (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    (hno : IsNoPreimagePerm σ) {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    ‖bitProj (copyOutFin n r hr) true
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ)‖ ^ 2 ≤
      (3 / 4 : ℝ) * ‖φ‖ ^ 2 := by
  rw [copyCircuit_accept_norm_sq hn hr hUn hφ]
  calc ∑ ext,
          ((1 / 2 : ℝ) * (∑ x ∈ halfZero n, ‖(copyWitnessSlice hr φ ext).ofLp x‖ ^ 2) +
           (1 / 2 : ℝ) * ‖inner ℂ (preimageState σ) (copyWitnessSlice hr φ ext)‖ ^ 2)
      ≤ ∑ ext, (3 / 4 : ℝ) * ‖copyWitnessSlice hr φ ext‖ ^ 2 :=
        Finset.sum_le_sum fun ext _ => singleCopy_soundness_bound hno _
    _ = (3 / 4 : ℝ) * ∑ ext, ‖copyWitnessSlice hr φ ext‖ ^ 2 := (Finset.mul_sum ..).symm
    _ = (3 / 4 : ℝ) * ‖φ‖ ^ 2 := by rw [sum_norm_sq_copyWitnessSlice]

/-- Single-copy completeness on any YES permutation `σ`: if every witness slice of `φ` on copy
`r` is a scalar multiple of `preimageState σ` (and `AncZero n r φ`), then copy `r` sets
`out_r = true` with probability `1`. -/
theorem copyCircuit_completeness_bitProj (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    (hyes : IsYesPreimagePerm σ) {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ)
    (hslice : ∀ ext, ∃ c : ℂ, copyWitnessSlice hr φ ext = c • preimageState σ) :
    bitProj (copyOutFin n r hr) false
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ) = 0 := by
  let out := copyOutFin n r hr
  set ψ := (UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ
  have hnorm_eq : ‖bitProj out true ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map, copyCircuit_accept_norm_sq hn hr hUn hφ,
      ← sum_norm_sq_copyWitnessSlice hr φ]
    refine Finset.sum_congr rfl fun ext _ => ?_
    obtain ⟨c, hc⟩ := hslice ext
    rw [hc]
    have hnorm_c : ‖c • preimageState σ‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [norm_smul, norm_preimageState, mul_one]
    have hinner : ‖inner ℂ (preimageState σ) (c • preimageState σ)‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_preimageState]
      simp
    have hhalf : ∑ x ∈ halfZero n, ‖(c • preimageState σ).ofLp x‖ ^ 2 = ‖c‖ ^ 2 := by
      have hcompl0 : ∑ x ∈ (halfZero n)ᶜ, ‖(c • preimageState σ).ofLp x‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hnot : x ∉ preimageSet σ := fun hmem =>
          (Finset.mem_compl.mp hx) (hyes hmem)
        simp [preimageState, subsetState_apply, hnot]
      have htot := Finset.sum_add_sum_compl (halfZero n)
        (fun x => ‖(c • preimageState σ).ofLp x‖ ^ 2)
      rw [hcompl0, add_zero, ← EuclideanSpace.norm_sq_eq, hnorm_c] at htot
      exact htot
    rw [hnorm_c, hinner, hhalf]
    ring
  have hzero_sq : ‖bitProj out false ψ‖ ^ 2 = 0 := by
    have hadd := norm_sq_bitProj_add_compl out ψ
    linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero_sq)

end SingleCopyResults

end Cslib.Quantum
