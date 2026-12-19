/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Compiler.Internal.Defs
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.SinglePrime
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Ring

/-!
# Signed-gate and single-gate bundle correctness for the Hofmeister compiler

Establishes the length (`length_hofEmitGateBundle`), well-formedness and fan-in bound
(`hofEmitGateBundle_wf_and_fanIn`), and dual-pair semantic sandwich (`eval_hofEmitGateBundle`) of
`hofEmitGateBundle` directly from `hofAtomicBundle` via `hofEmitDualGate`.
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold.Hofmeister.Internal

open Finset

private theorem decide_cutoff_eq (M : ℕ) (rhs : ℤ) {s : ℕ} (hs : s ≤ M) :
    decide ((if rhs ≤ 0 then 0 else if (M : ℤ) < rhs then M + 1 else rhs.toNat) ≤ s) =
      decide (rhs ≤ (s : ℤ)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  split_ifs with h1 h2
  · exact iff_of_true (Nat.zero_le _) (by omega)
  · constructor <;> intro h <;> omega
  · have : (rhs.toNat : ℤ) = rhs := Int.toNat_of_nonneg (by omega)
    omega

private theorem hofWireSum_le_length (ev : List Bool) (ws : List ℕ) :
    hofWireSum ev ws ≤ ws.length := by
  refine (List.sum_le_sum (g := fun _ => 1) fun w _ => ?_).trans_eq (by simp [List.map_const'])
  cases ev.getD w false <;> decide

private theorem length_hofAtomicBundle_gates (op : IntThreshold.Op) (B t : ℕ) :
    (hofAtomicBundle op B t).gates.length = 2 * hofBundleOff t op.arity B := by
  unfold hofAtomicBundle hofBlockGates hofBundleOff
  simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, smul_eq_mul, List.length_range, length_hofPrimePool]
  ring

/-- Length of a single-gate Hofmeister bundle equals `4 * hofBundleOff tCur op.arity B`. -/
theorem length_hofEmitGateBundle (ℓ B tCur tPrev errMargin : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) (op : IntThreshold.Op) (ws : List ℕ) :
    (hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws).length =
      4 * hofBundleOff tCur op.arity B := by
  unfold hofEmitGateBundle hofEmitDualGate
  simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, smul_eq_mul, length_hofAtomicBundle_gates]
  ring

private theorem mem_hofAtomicBundle_weight_le {op : IntThreshold.Op} {K B tCur : ℕ}
    (hop_K : op.arity ≤ K) {a : HofAtomicGate op.arity}
    (ha : a ∈ (hofAtomicBundle op B tCur).gates) :
    (∀ α ∈ List.ofFn a.weight, α.natAbs ≤ Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur)) ∧
    ((List.ofFn a.weight).map Int.natAbs).sum ≤
      K * Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur) := by
  unfold hofAtomicBundle hofBlockGates at ha
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha
  obtain ⟨p, hp, j, _, _, _, _, _, hgate⟩ := ha
  obtain ⟨hpr, _, hpU⟩ := mem_hofPrimePool_spec hp
  have hpf : hofPrimeFloor op.arity ≤ hofPrimeFloor K := Nat.mul_le_mul (by omega) (by omega)
  have hp_le : p ≤ Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur) :=
    hpU.trans (Nat.chebyshevPrimeBound_mono (Nat.add_le_add_right hpf tCur))
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hpr.pos
  have hmem : ∀ α ∈ List.ofFn a.weight,
      α.natAbs ≤ Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur) := fun α hα => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hα
    have := Int.emod_lt_of_pos
      (hofMixedCoeff op.arity (hofCoeffW op.arity (op.weight i)) j) hpZ_pos
    have := Int.emod_nonneg
      (hofMixedCoeff op.arity (hofCoeffW op.arity (op.weight i)) j) hpZ_pos.ne'
    rcases hgate with rfl | rfl <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> omega
  refine ⟨hmem, (List.sum_le_sum hmem).trans ?_⟩
  rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_ofFn]
  exact Nat.mul_le_mul_right _ hop_K

private def hofSigVal (ℓ tPrev : ℕ) (depthTab : List ℕ) (bundleTab : List (ℕ × ℕ))
    (ev orig : List Bool) (u : ℕ) : ℤ :=
  if 2 ≤ ℓ ∧ depthTab.getD u 0 = ℓ - 1 then
    let b := bundleTab.getD u (0, 0)
    (hofWireSum ev (hofPosLane b.fst b.snd) : ℤ) - (b.snd : ℤ)
  else (tPrev : ℤ) * ((orig.getD u false).toNat : ℤ)

section GateAndBundle

variable {n s K B E ℓ tCur tPrev errMargin accLen pMax : ℕ}
  {depthTab : List ℕ} {exactTab bundleTab : List (ℕ × ℕ)}
  {ws : List ℕ} {ev orig : List Bool}

private theorem hofEmitSignedGate_wf_and_fanIn {weights : List ℤ} {θ : ℤ}
    (htab : HofTableWf n s K B ℓ tPrev accLen depthTab exactTab bundleTab)
    (hws_len : ws.length = weights.length)
    (hws_lt : ∀ u ∈ ws, u < n + s) (hws_depth : ∀ u ∈ ws, depthTab.getD u 0 < ℓ)
    (hpMax : ∀ α ∈ weights, α.natAbs ≤ pMax) :
    let g := hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws weights θ
    g.2.length = Threshold.signature.Arity g.1 ∧ (∀ w ∈ g.2, w < n + accLen) ∧
    Threshold.thresholdCost g.1 = 1 ∧
    g.2.length ≤ ws.length * pMax * max tPrev (2 * hofBundleOff tPrev K B) := by
  dsimp only [hofEmitSignedGate]
  refine ⟨rfl, ?_, rfl, ?_⟩
  · intro w hw
    obtain ⟨p, hp, hw'⟩ := List.mem_flatMap.mp hw
    by_cases hbun : 2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1
    · simp only [hofSignedWireChunk, hbun, and_self, ↓reduceIte, List.mem_flatten,
        List.mem_replicate] at hw'
      obtain ⟨_, ⟨_, rfl⟩, hwl⟩ := hw'
      have hbu := (htab.bundle p.fst (hws_lt p.fst (List.of_mem_zip hp).1) hbun.1 hbun.2).1
      split_ifs at hwl
      · exact mem_hofPosLane_lt hbu hwl
      · exact mem_hofNegLane_lt hbu hwl
    · have hex := htab.exact p.fst (hws_lt p.fst (List.of_mem_zip hp).1)
        (by have := hws_depth p.fst (List.of_mem_zip hp).1; omega)
      simp only [hofSignedWireChunk, hbun, ↓reduceIte] at hw'
      split_ifs at hw'
      · rw [(List.mem_replicate.mp hw').2]
        exact hex.1
      · rw [(List.mem_replicate.mp hw').2]
        exact hex.2
  · rw [List.length_flatMap]
    refine (List.sum_le_sum (g := fun _ => pMax * max tPrev (2 * hofBundleOff tPrev K B))
      fun p hp => ?_).trans_eq (by simp [hws_len, List.map_const', mul_assoc])
    have hα := hpMax p.snd (List.of_mem_zip hp).2
    dsimp only [hofSignedWireChunk]
    by_cases hbun : 2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1
    · have hbu := (htab.bundle p.fst (hws_lt p.fst (List.of_mem_zip hp).1) hbun.1 hbun.2).2
      simp only [hbun, and_self, ↓reduceIte]
      split_ifs <;>
      · simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
          length_hofPosLane, length_hofNegLane]
        exact Nat.mul_le_mul hα ((Nat.mul_le_mul_left 2 hbu).trans (le_max_right _ _))
    · simp only [hbun, ↓reduceIte]
      split_ifs <;>
      · rw [List.length_replicate, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
        exact Nat.mul_le_mul hα (le_max_left _ _)

/-- Every gate in `hofEmitGateBundle` is well-formed with threshold cost `1` and bounded fan-in. -/
theorem hofEmitGateBundle_wf_and_fanIn {op : IntThreshold.Op}
    (htab : HofTableWf n s K B ℓ tPrev accLen depthTab exactTab bundleTab)
    (hws_len : ws.length = op.arity) (hop_K : op.arity ≤ K)
    (hws_lt : ∀ u ∈ ws, u < n + s) (hws_depth : ∀ u ∈ ws, depthTab.getD u 0 < ℓ) :
    ∀ g ∈ hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws,
      g.2.length = Threshold.signature.Arity g.1 ∧ (∀ w ∈ g.2, w < n + accLen) ∧
      Threshold.thresholdCost g.1 = 1 ∧
      g.2.length ≤ K * Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur) *
        max tPrev (2 * hofBundleOff tPrev K B) := by
  intro g hg
  obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hg
  have hpmem := (mem_hofAtomicBundle_weight_le hop_K ha).1
  have hstep (wL : List ℤ) (θ : ℤ) (hlen : wL.length = op.arity)
      (hbound : ∀ α ∈ wL, α.natAbs ≤ Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur)) :=
    let ⟨h1, h2, h3, h4⟩ := hofEmitSignedGate_wf_and_fanIn (errMargin := errMargin) (θ := θ)
      htab (hws_len.trans hlen.symm) hws_lt hws_depth hbound
    And.intro h1 (And.intro h2 (And.intro h3
      (h4.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hws_len ▸ hop_K))))))
  simp only [hofEmitDualGate, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact hstep _ a.threshold (by simp) hpmem
  · exact hstep _ (1 - a.threshold) (by simp) fun α hα => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hα
      simpa using hpmem r hr

private theorem hofSignedWireChunk_sub_adj
    (heval : HofTableEval n s E ℓ tPrev depthTab exactTab bundleTab ev orig)
    {p : ℕ × ℤ} (hp_lt : p.fst < n + s) (hp_dep : depthTab.getD p.fst 0 < ℓ) :
    (hofWireSum ev (hofSignedWireChunk ℓ tPrev depthTab exactTab bundleTab p) : ℤ) -
        hofSignedAdj ℓ tPrev depthTab bundleTab p =
      p.snd * hofSigVal ℓ tPrev depthTab bundleTab ev orig p.fst := by
  by_cases hbun : 2 ≤ ℓ ∧ depthTab.getD p.fst 0 = ℓ - 1
  · have hbu := heval.bundle p.fst hp_lt hbun.1 hbun.2
    set b := bundleTab.getD p.fst (0, 0)
    simp only [hofSignedWireChunk, hofSignedAdj, hofSigVal, hbun, and_self, ↓reduceIte]
    by_cases hα : 0 ≤ p.snd
    · simp only [hα, ↓reduceIte, hofWireSum, List.map_flatten, List.sum_flatten,
        List.map_replicate, List.sum_replicate, smul_eq_mul, Nat.cast_mul,
        Int.natAbs_of_nonneg hα]
      ring
    · have hnegSum := hofWireSum_neg_add_pos ev b.fst b.snd hbu.1
      have hnegZ : (hofWireSum ev (hofNegLane b.fst b.snd) : ℤ) =
          2 * (b.snd : ℤ) - (hofWireSum ev (hofPosLane b.fst b.snd) : ℤ) := by omega
      simp only [hα, ↓reduceIte, hofWireSum, List.map_flatten, List.sum_flatten,
        List.map_replicate, List.sum_replicate, smul_eq_mul, Nat.cast_mul,
        Int.ofNat_natAbs_of_nonpos (le_of_not_ge hα)]
      dsimp only [hofWireSum] at hnegZ
      rw [hnegZ]
      ring
  · have hex := heval.exact p.fst hp_lt (by omega)
    simp only [hofSignedWireChunk, hofSignedAdj, hofSigVal, hbun, ↓reduceIte]
    by_cases hw : 0 ≤ (tPrev : ℤ) * p.snd
    · simp only [hw, ↓reduceIte, hofWireSum, List.map_replicate, List.sum_replicate, smul_eq_mul,
        sub_zero, Nat.cast_mul, hex.1, Int.natAbs_of_nonneg hw]
      ring
    · simp only [hw, ↓reduceIte, hofWireSum, List.map_replicate, List.sum_replicate, smul_eq_mul,
        Nat.cast_mul, hex.2, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hw)]
      cases orig.getD p.fst false <;> simp
      ring

private theorem eval_hofEmitSignedGate {W : ℕ} {weights : List ℤ} {θ : ℤ}
    (heval : HofTableEval n s E ℓ tPrev depthTab exactTab bundleTab ev orig)
    (hws_len : ws.length = weights.length)
    (hws_lt : ∀ u ∈ ws, u < n + s) (hws_depth : ∀ u ∈ ws, depthTab.getD u 0 < ℓ)
    (hmargin : HofMarginOk E ℓ tPrev errMargin W) (hWsum : (weights.map Int.natAbs).sum ≤ W) :
    let g := hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws weights θ
    Threshold.interpretation g.1 (fun a => g.2[a.val]?.elim false (ev.getD · false)) =
      decide (θ ≤ ∑ i : Fin ws.length,
        weights.getD i.val 0 * ((orig.getD (ws.getD i.val 0) false).toNat : ℤ)) := by
  dsimp only [hofEmitSignedGate]
  set pairs := ws.zip weights
  set allWires := pairs.flatMap (hofSignedWireChunk ℓ tPrev depthTab exactTab bundleTab)
  rw [eval_threshold_rawGate, decide_cutoff_eq allWires.length _ (hofWireSum_le_length ev allWires)]
  have hws_mem (i : Fin ws.length) : ws.getD i.val 0 ∈ ws := by
    simp [List.getD_eq_getElem?_getD]
  have htotal : (hofWireSum ev allWires : ℤ) -
      (pairs.map (hofSignedAdj ℓ tPrev depthTab bundleTab)).sum =
      ∑ i : Fin ws.length,
        weights.getD i.val 0 * hofSigVal ℓ tPrev depthTab bundleTab ev orig (ws.getD i.val 0) := by
    have hmap_sum (f : ℕ × ℤ → ℤ) :
        (pairs.map f).sum = ∑ i : Fin ws.length, f (ws.getD i.val 0, weights.getD i.val 0) := by
      rw [← List.sum_ofFn]
      exact congrArg List.sum (List.ext_getElem (by simp [pairs, hws_len]) fun i _ h₂ => by
        have hi : i < ws.length := by simpa using h₂
        simp [pairs, List.getD_eq_getElem?_getD, hws_len ▸ hi])
    dsimp only [allWires, hofWireSum]
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, Nat.cast_list_sum,
      List.map_map, hmap_sum, hmap_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hofSignedWireChunk_sub_adj heval
      (hws_lt _ (hws_mem i)) (hws_depth _ (hws_mem i))
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
    show ((tPrev : ℤ) * θ - (errMargin : ℤ) +
        (pairs.map (hofSignedAdj ℓ tPrev depthTab bundleTab)).sum ≤ (hofWireSum ev allWires : ℤ)) ↔
      ((tPrev : ℤ) * θ - (errMargin : ℤ) ≤ ∑ i : Fin ws.length,
        weights.getD i.val 0 * hofSigVal ℓ tPrev depthTab bundleTab ev orig (ws.getD i.val 0)) by
      rw [← htotal]
      omega]
  rcases hmargin with ⟨rfl, rfl, rfl⟩ | ⟨hℓ2, rfl, htPrev⟩
  · simp [hofSigVal]
  · refine signed_perturbation_threshold_iff (k := ws.length) (t := tPrev) (W := W) (E := E)
      (α := fun i => weights.getD i.val 0) (θ := θ)
      (y := fun i => orig.getD (ws.getD i.val 0) false)
      (z := fun i => hofSigVal ℓ tPrev depthTab bundleTab ev orig (ws.getD i.val 0))
      (perturbed := fun i => decide (2 ≤ ℓ ∧ depthTab.getD (ws.getD i.val 0) 0 = ℓ - 1))
      htPrev ?_ fun i => ?_
    · refine (Finset.sum_le_sum (g := fun i : Fin ws.length => (weights.getD i.val 0).natAbs)
        fun _ _ => by split_ifs <;> omega).trans ?_
      rw [← List.sum_ofFn,
        show (List.ofFn fun i : Fin ws.length => (weights.getD i.val 0).natAbs) =
        weights.map Int.natAbs from List.ext_getElem (by simp [hws_len]) fun i _ h₂ => by
          simp [List.getD_eq_getElem?_getD, show i < weights.length by simpa using h₂]]
      exact hWsum
    · by_cases hp : 2 ≤ ℓ ∧ depthTab.getD (ws.getD i.val 0) 0 = ℓ - 1
      · have hbu := (heval.bundle (ws.getD i.val 0) (hws_lt _ (hws_mem i)) hp.1 hp.2).2
        simp only [↓reduceIte, hofSigVal, hp, and_self]
        exact ⟨by omega, by omega⟩
      · dsimp only [hofSigVal]
        rw [decide_eq_false hp]
        simp only [Bool.false_eq_true, ↓reduceIte, hp]

private theorem eval_hofEmitDualGate {k W : ℕ} (a : HofAtomicGate k)
    (heval : HofTableEval n s E ℓ tPrev depthTab exactTab bundleTab ev orig)
    (hws_len : ws.length = k) (hws_lt : ∀ u ∈ ws, u < n + s)
    (hws_depth : ∀ u ∈ ws, depthTab.getD u 0 < ℓ)
    (hmargin : HofMarginOk E ℓ tPrev errMargin W)
    (hsumW : ((List.ofFn a.weight).map Int.natAbs).sum ≤ W) :
    let x : BitString k := fun i => orig.getD (ws.getD i.val 0) false
    let evalG (g : Threshold.Op × List ℕ) : Bool :=
      Threshold.interpretation g.1 (fun j => g.2[j.val]?.elim false (ev.getD · false))
    let g0 := hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws
      (List.ofFn a.weight) a.threshold
    let g1 := hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws
      ((List.ofFn a.weight).map (-·)) (1 - a.threshold)
    evalG g0 = a.eval x ∧ evalG g1 = !evalG g0 := by
  intro x evalG g0 g1
  have hgate (uL : List ℤ) (t : ℤ) (hlu : uL.length = k)
      (hsu : (uL.map Int.natAbs).sum ≤ W) :
      evalG (hofEmitSignedGate ℓ tPrev errMargin depthTab exactTab bundleTab ws uL t) =
        decide (t ≤ ∑ i : Fin k, uL.getD i.val 0 * ((x i).toNat : ℤ)) := by
    dsimp only [evalG]
    rw [eval_hofEmitSignedGate heval (hws_len.trans hlu.symm) hws_lt hws_depth hmargin hsu]
    congr 2
    exact Finset.sum_equiv (Fin.castOrderIso hws_len).toEquiv (fun _ => by simp) fun _ _ => rfl
  have hg0 : evalG g0 = a.eval x := by
    rw [hgate (List.ofFn a.weight) a.threshold (by simp) hsumW, HofAtomicGate.eval]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by simp [List.getD_eq_getElem?_getD]
  have hg1 := hgate ((List.ofFn a.weight).map (-·)) (1 - a.threshold) (by simp)
    (by simpa [List.map_map, Function.comp_def] using hsumW)
  have hnegSum :
      (∑ i : Fin k, ((List.ofFn a.weight).map (-·)).getD i.val 0 * ((x i).toNat : ℤ)) =
      -(∑ i : Fin k, a.weight i * ((x i).toNat : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [List.getD_eq_getElem?_getD]
  refine ⟨hg0, ?_⟩
  rw [hg1, hg0, HofAtomicGate.eval, hnegSum, Bool.eq_iff_iff, decide_eq_true_iff,
    Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- Dual-pair semantic evaluation of a single-gate Hofmeister bundle. -/
theorem eval_hofEmitGateBundle {op : IntThreshold.Op}
    (heval : HofTableEval n s E ℓ tPrev depthTab exactTab bundleTab ev orig)
    (hws_len : ws.length = op.arity) (hop_K : op.arity ≤ K)
    (hop_B : intThresholdBitWidth op ≤ B) (hop_E : hofCollisionBound op.arity B ≤ E)
    (hws_lt : ∀ u ∈ ws, u < n + s) (hws_depth : ∀ u ∈ ws, depthTab.getD u 0 < ℓ)
    (hmargin : HofMarginOk E ℓ tPrev errMargin
      (K * Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur))) :
    let blk := hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws
    let off := hofBundleOff tCur op.arity B
    let x : BitString op.arity := fun a => orig.getD (ws.getD a.val 0) false
    let evalG (g : Threshold.Op × List ℕ) : Bool :=
      Threshold.interpretation g.1 (fun a => g.2[a.val]?.elim false (ev.getD · false))
    (∀ idx < 2 * off,
      evalG (blk.getD (2 * idx + 1) (.not, [])) = !evalG (blk.getD (2 * idx) (.not, []))) ∧
    (let rawSum := ((List.range (2 * off)).map fun idx =>
        (evalG (blk.getD (2 * idx) (.not, []))).toNat).sum
     off + tCur * (IntThreshold.interpretation op x).toNat ≤ rawSum ∧
     rawSum ≤ off + tCur * (IntThreshold.interpretation op x).toNat + E) := by
  intro blk off x evalG
  set L := (hofAtomicBundle op B tCur).gates
  have hLlen : L.length = 2 * off := length_hofAtomicBundle_gates op B tCur
  have hget {idx r : ℕ} (hidx : idx < 2 * off) (hr : r < 2) :
      blk.getD (2 * idx + r) (.not, []) =
        (hofEmitDualGate ℓ tPrev errMargin depthTab exactTab bundleTab ws
          (L[idx]'(hLlen.symm ▸ hidx)))[r]?.getD (.not, []) := by
    rw [List.getD_eq_getElem?_getD, Nat.mul_comm 2 idx]
    exact congrArg (·.getD (.not, [])) <|
      List.getElem?_flatMap_mul_add L
        (hofEmitDualGate ℓ tPrev errMargin depthTab exactTab bundleTab ws) 2
        (fun _ _ => rfl) (hLlen.symm ▸ hidx) hr
  have hdual (idx : ℕ) (hidx : idx < 2 * off) :=
    eval_hofEmitDualGate (L[idx]'(hLlen.symm ▸ hidx)) heval hws_len hws_lt hws_depth hmargin
      (mem_hofAtomicBundle_weight_le hop_K (List.getElem_mem (hLlen.symm ▸ hidx))).2
  refine ⟨fun idx hidx => ?_, ?_⟩
  · rw [hget hidx (r := 1) (by decide), ← Nat.add_zero (2 * idx), hget hidx (r := 0) (by decide)]
    exact (hdual idx hidx).2
  · have hmap : ((List.range (2 * off)).map fun idx =>
        (evalG (blk.getD (2 * idx) (.not, []))).toNat) =
        L.map fun a => (a.eval x).toNat := by
      refine List.ext_getElem (by simp [hLlen]) fun i hi₁ _ => ?_
      have hi : i < 2 * off := by simpa using hi₁
      simp only [List.getElem_map, List.getElem_range]
      rw [← Nat.add_zero (2 * i), hget hi (r := 0) (by decide)]
      exact congrArg Bool.toNat (hdual i hi).1
    dsimp only
    rw [hmap]
    obtain ⟨hlo, hhi⟩ := hitCount_hofAtomicBundle_bounds op hop_B tCur x
    exact ⟨hlo, hhi.trans (Nat.add_le_add_left hop_E _)⟩

end GateAndBundle

end Cslib.Circuits.Boolean.WeightedThreshold.Hofmeister.Internal
