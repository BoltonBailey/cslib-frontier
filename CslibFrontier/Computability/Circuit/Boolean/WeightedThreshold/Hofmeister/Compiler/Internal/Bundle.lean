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
      decide (rhs ≤ (s : ℤ)) :=
  decide_eq_decide.mpr <| by split_ifs <;> omega

private theorem hofWireSum_le_length (ev : List Bool) (ws : List ℕ) :
    hofWireSum ev ws ≤ ws.length :=
  (List.sum_le_sum (g := fun _ => 1) fun w _ => by cases ev.getD w false <;> decide).trans_eq
    (by simp [List.map_const'])

private theorem length_hofAtomicBundle_gates (op : IntThreshold.Op) (B t : ℕ) :
    (hofAtomicBundle op B t).gates.length = 2 * hofBundleOff t op.arity B := by
  simp only [hofAtomicBundle, hofBlockGates, hofBundleOff, List.length_flatMap, List.length_cons,
    List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range,
    length_hofPrimePool]; ring

/-- Length of a single-gate Hofmeister bundle equals `4 * hofBundleOff tCur op.arity B`. -/
theorem length_hofEmitGateBundle (ℓ B tCur tPrev errMargin : ℕ) (depthTab : List ℕ)
    (exactTab bundleTab : List (ℕ × ℕ)) (op : IntThreshold.Op) (ws : List ℕ) :
    (hofEmitGateBundle ℓ B tCur tPrev errMargin depthTab exactTab bundleTab op ws).length =
      4 * hofBundleOff tCur op.arity B := by
  simp only [hofEmitGateBundle, hofEmitDualGate, List.length_flatMap, List.length_cons,
    List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul,
    length_hofAtomicBundle_gates]; ring

private theorem mem_hofAtomicBundle_weight_le {op : IntThreshold.Op} {K B tCur : ℕ}
    (hop_K : op.arity ≤ K) {a : HofAtomicGate op.arity}
    (ha : a ∈ (hofAtomicBundle op B tCur).gates) :
    (∀ α ∈ List.ofFn a.weight, α.natAbs ≤ Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur)) ∧
    ((List.ofFn a.weight).map Int.natAbs).sum ≤
      K * Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur) := by
  simp only [hofAtomicBundle, hofBlockGates, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at ha
  obtain ⟨p, hp, j, _, _, _, _, _, hgate⟩ := ha
  obtain ⟨hpr, _, hpU⟩ := mem_hofPrimePool_spec hp
  have hmem : ∀ α ∈ List.ofFn a.weight,
      α.natAbs ≤ Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur) := by
    rintro _ hα
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hα
    have hlt := (Int.toNat_lt (Int.emod_nonneg _ (Nat.cast_pos.mpr hpr.pos).ne')).mpr
      (Int.emod_lt_of_pos (hofMixedCoeff op.arity (hofCoeffW op.arity (op.weight i)) j)
        (Nat.cast_pos.mpr hpr.pos))
    have hp_le : p ≤ Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur) := hpU.trans <|
      Nat.chebyshevPrimeBound_mono <|
        Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) tCur
    rcases hgate with rfl | rfl <;>
      simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hlt.le.trans hp_le
  exact ⟨hmem, (List.sum_le_sum hmem).trans <| by
    simpa only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_ofFn] using
      Nat.mul_le_mul_right _ hop_K⟩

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
  have hchunk {p : ℕ × ℤ} (hp : p ∈ ws.zip weights) :
      let ch := hofSignedWireChunk ℓ tPrev depthTab exactTab bundleTab p
      (∀ w ∈ ch, w < n + accLen) ∧ ch.length ≤ pMax * max tPrev (2 * hofBundleOff tPrev K B) := by
    dsimp only [hofSignedWireChunk]
    by_cases hbun : 2 ≤ ℓ ∧ depthTab.getD p.1 0 = ℓ - 1
    · have hbu := htab.bundle p.1 (hws_lt _ (List.of_mem_zip hp).1) hbun.1 hbun.2
      simp only [hbun, and_self, ↓reduceIte]
      split_ifs <;>
        exact ⟨fun _ hw => let ⟨_, hrep, hl⟩ := List.mem_flatten.mp hw
            by first | exact mem_hofPosLane_lt hbu.1 ((List.mem_replicate.mp hrep).2 ▸ hl)
                     | exact mem_hofNegLane_lt hbu.1 ((List.mem_replicate.mp hrep).2 ▸ hl),
          by simpa only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
              length_hofPosLane, length_hofNegLane] using
            Nat.mul_le_mul (hpMax _ (List.of_mem_zip hp).2)
              ((Nat.mul_le_mul_left 2 hbu.2).trans (le_max_right _ _))⟩
    · have hex := htab.exact p.1 (hws_lt _ (List.of_mem_zip hp).1)
        (by have := hws_depth _ (List.of_mem_zip hp).1; omega)
      simp only [hbun, ↓reduceIte]
      split_ifs <;>
        exact ⟨fun _ hw => (List.mem_replicate.mp hw).2 ▸ (by first | exact hex.1 | exact hex.2), by
          simpa only [List.length_replicate, Int.natAbs_mul, Int.natAbs_natCast, mul_comm] using
            Nat.mul_le_mul (hpMax _ (List.of_mem_zip hp).2) (le_max_left _ _)⟩
  exact ⟨rfl, fun w hw => (List.mem_flatMap.mp hw).elim fun _ h => (hchunk h.1).1 w h.2, rfl,
    (List.length_flatMap ..).trans_le <|
      (List.sum_le_sum (g := fun _ => pMax * max tPrev (2 * hofBundleOff tPrev K B))
        fun _ hp => (hchunk hp).2).trans_eq (by simp [hws_len, List.map_const', mul_assoc])⟩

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
  have hwf {weights : List ℤ} {θ : ℤ} (hlen : ws.length = weights.length)
      (hp : ∀ α ∈ weights, α.natAbs ≤ Nat.chebyshevPrimeBound (hofPrimeFloor K + tCur)) :=
    let h := hofEmitSignedGate_wf_and_fanIn (errMargin := errMargin) (θ := θ) htab
      hlen hws_lt hws_depth hp
    And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1
      (h.2.2.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hws_len ▸ hop_K))))))
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact hwf (by simp [hws_len]) (mem_hofAtomicBundle_weight_le hop_K ha).1
  · exact List.mem_singleton.mp hmem ▸ hwf (by simp [hws_len]) fun _ hα =>
      let ⟨r, hr, heq⟩ := List.mem_map.mp hα
      heq ▸ by simpa using (mem_hofAtomicBundle_weight_le hop_K ha).1 r hr

private theorem hofSignedWireChunk_sub_adj
    (heval : HofTableEval n s E ℓ tPrev depthTab exactTab bundleTab ev orig)
    {p : ℕ × ℤ} (hp_lt : p.fst < n + s) (hp_dep : depthTab.getD p.fst 0 < ℓ) :
    (hofWireSum ev (hofSignedWireChunk ℓ tPrev depthTab exactTab bundleTab p) : ℤ) -
        hofSignedAdj ℓ tPrev depthTab bundleTab p =
      p.snd * hofSigVal ℓ tPrev depthTab bundleTab ev orig p.fst := by
  dsimp only [hofSignedWireChunk, hofSignedAdj, hofSigVal]
  split_ifs with hbun hα hw <;>
    simp only [hofWireSum, List.map_flatten, List.sum_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul, Nat.cast_mul, sub_zero]
  · simp only [Int.natAbs_of_nonneg hα]; ring
  · set b := bundleTab.getD p.fst (0, 0)
    have hneg : ((List.map (fun w => (ev.getD w false).toNat) (hofNegLane b.1 b.2)).sum : ℤ) +
        (List.map (fun w => (ev.getD w false).toNat) (hofPosLane b.1 b.2)).sum = 2 * (b.2 : ℤ) := by
      exact_mod_cast hofWireSum_neg_add_pos ev b.1 b.2 (heval.bundle p.fst hp_lt hbun.1 hbun.2).1
    rw [Int.ofNat_natAbs_of_nonpos (le_of_not_ge hα), eq_sub_of_add_eq hneg]
    ring
  · simp only [(heval.exact p.fst hp_lt (by omega)).1, Int.natAbs_of_nonneg hw]; ring
  · rw [(heval.exact p.fst hp_lt (by omega)).2, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hw)]
    cases orig.getD p.fst false <;>
      (simp only [Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false,
        Nat.cast_one, Nat.cast_zero]; ring)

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
  have hws_mem (i : Fin ws.length) : ws.getD i.val 0 ∈ ws := by simp [List.getD_eq_getElem?_getD]
  have hzip_sum {α : Type} [AddCommMonoid α] (f : ℕ × ℤ → α) :
      (pairs.map f).sum = ∑ i : Fin ws.length, f (ws.getD i.val 0, weights.getD i.val 0) :=
    (congrArg List.sum (List.ext_getElem (by simp [pairs, hws_len]) fun i _ h₂ => by
      simp only [pairs, List.getElem_map, List.getElem_zip, List.getElem_ofFn,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.length_ofFn ▸ h₂),
        List.getElem?_eq_getElem (hws_len ▸ List.length_ofFn ▸ h₂), Option.getD_some])).trans
      List.sum_ofFn
  have htotal : (hofWireSum ev allWires : ℤ) -
      (pairs.map (hofSignedAdj ℓ tPrev depthTab bundleTab)).sum =
      ∑ i : Fin ws.length,
        weights.getD i.val 0 * hofSigVal ℓ tPrev depthTab bundleTab ev orig (ws.getD i.val 0) := by
    rw [hofWireSum, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
      Nat.cast_list_sum, List.map_map, hzip_sum, hzip_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      hofSignedWireChunk_sub_adj heval (hws_lt _ (hws_mem i)) (hws_depth _ (hws_mem i))
  rw [decide_eq_decide, sub_eq_iff_eq_add.mp htotal, add_le_add_iff_right]
  rcases hmargin with ⟨rfl, rfl, rfl⟩ | ⟨hℓ2, rfl, htPrev⟩
  · simp [hofSigVal]
  · refine signed_perturbation_threshold_iff
      (z := fun i => hofSigVal ℓ tPrev depthTab bundleTab ev orig (ws.getD i.val 0))
      (perturbed := fun i => decide (2 ≤ ℓ ∧ depthTab.getD (ws.getD i.val 0) 0 = ℓ - 1)) htPrev
      ((Finset.sum_le_sum (g := fun i : Fin ws.length => (weights.getD i.val 0).natAbs)
        fun _ _ => by split_ifs <;> omega).trans <| (hzip_sum fun p => p.2.natAbs).symm.trans_le <|
        (congrArg List.sum ((List.map_map (g := Int.natAbs) (f := Prod.snd) (l := pairs)).symm.trans
          (congrArg (List.map Int.natAbs) (List.map_snd_zip hws_len.ge)))).trans_le hWsum)
      fun i => ?_
    by_cases hp : 2 ≤ ℓ ∧ depthTab.getD (ws.getD i.val 0) 0 = ℓ - 1 <;>
      simp only [hofSigVal, hp, and_self, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
    have := (heval.bundle _ (hws_lt _ (hws_mem i)) hp.1 hp.2).2
    omega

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
  subst hws_len
  intro x evalG g0 g1
  have h0 : evalG g0 = a.eval x := (eval_hofEmitSignedGate (weights := List.ofFn a.weight)
      (θ := a.threshold) heval (by simp) hws_lt hws_depth hmargin hsumW).trans <|
    congrArg (fun s => decide (a.threshold ≤ s)) <|
      Finset.sum_congr rfl fun i _ => by simp [x, List.getD_eq_getElem?_getD]
  have h1 : evalG g1 =
      decide (1 - a.threshold ≤ -(∑ i : Fin ws.length, a.weight i * ((x i).toNat : ℤ))) :=
    (eval_hofEmitSignedGate (weights := (List.ofFn a.weight).map (-·)) (θ := 1 - a.threshold)
      heval (by simp) hws_lt hws_depth hmargin
      (by simpa only [List.map_map, Function.comp_def, Int.natAbs_neg] using hsumW)).trans <|
      congrArg (fun s => decide (1 - a.threshold ≤ s)) <| (Finset.sum_congr rfl fun i _ => by
        simp only [x, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn,
          i.isLt, ↓reduceDIte, Option.map_some, Option.getD_some, neg_mul]).trans
        (Finset.sum_neg_distrib (f := fun i : Fin ws.length => a.weight i * ((x i).toNat : ℤ)))
  exact ⟨h0, by
    rw [h1, h0, HofAtomicGate.eval, ← decide_not, decide_eq_decide]
    omega⟩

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
    exact congrArg (·.getD (.not, [])) <| List.getElem?_flatMap_mul_add L
      (hofEmitDualGate ℓ tPrev errMargin depthTab exactTab bundleTab ws) 2 (fun _ _ => rfl)
      (hLlen.symm ▸ hidx) hr
  have hdual (idx : ℕ) (hidx : idx < 2 * off) :=
    eval_hofEmitDualGate (L[idx]'(hLlen.symm ▸ hidx)) heval hws_len hws_lt hws_depth hmargin
      (mem_hofAtomicBundle_weight_le hop_K (List.getElem_mem (hLlen.symm ▸ hidx))).2
  have hmap : ((List.range (2 * off)).map fun idx =>
        (evalG (blk.getD (2 * idx) (.not, []))).toNat) = L.map fun a => (a.eval x).toNat :=
    List.ext_getElem (by simp [hLlen]) fun i hi₁ _ => by
      rw [List.getElem_map, List.getElem_range, List.getElem_map, ← Nat.add_zero (2 * i),
        hget (by simpa using hi₁) (r := 0) (by decide)]
      exact congrArg Bool.toNat (hdual i (by simpa using hi₁)).1
  obtain ⟨hlo, hhi⟩ := hitCount_hofAtomicBundle_bounds op hop_B tCur x
  exact ⟨fun idx hidx => by
      rw [hget hidx (r := 1) (by decide), ← Nat.add_zero (2 * idx), hget hidx (r := 0) (by decide)]
      exact (hdual idx hidx).2,
    hmap.symm ▸ hlo, (hmap.symm ▸ hhi).trans (Nat.add_le_add_left hop_E _)⟩

end GateAndBundle

end Cslib.Circuits.Boolean.WeightedThreshold.Hofmeister.Internal
