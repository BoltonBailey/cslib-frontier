/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.IdealSignCache
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap

/-!
# Single-Signature Ideal Simulation and Collision Bounds for Word-Level LSAG

This module proves that a single real word-level LSAG signing query (`lsagSignWord`) agrees with
the key-less ideal simulator (`lsagSignIdealFunc`) on collision-free coin draws (`IsGoodSimPoints`),
bounds the collision probability over a bounded random-oracle cache, and concludes the single-call
statistical closeness bound `closeTo_lsagSignWord_lsagSignIdealFunc`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.lsagSignIdealFunc`: functional-cache view of
  `lsagSignIdeal`.

## Main results

* `lsagSignIdeal_toFunc`: projection of `lsagSignIdeal` onto functional caches.
* `closeTo_lsagSignWord_lsagSignIdealFunc`: single-signature statistical closeness between
  `lsagSignWord` and `lsagSignIdealFunc`.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal Cslib.Probability.PMF

namespace DecodablePrimeOrderGroupFamily

/-- Canonical random-oracle query point `t ∈ Fin ctx.ring.length` for `(u, sVec, cIdeal)`.
At `t = π`, commit is `(u • g, u • h)`; elsewhere it uses `sVec t` and `cIdeal t`. -/
private def lsagSimPoint {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (π : Fin ctx.ring.length) (u : ZMod (F.order ctx.d))
    (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m) (t : Fin ctx.ring.length) : List Bool :=
  if t = π then
    lsagHashPointWord ctx.ring ctx.keyImage ctx.msg
      (F.smul (ctx.d, u.val, F.encode ctx.d (F.generator ctx.d)))
      (F.smul (ctx.d, u.val, ctx.hWord))
  else
    let commit := F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage
      (ctx.ring.getD t.val []) ((sVec t).val.bits) (List.ofFn (cIdeal t))
    lsagHashPointWord ctx.ring ctx.keyImage ctx.msg commit.1 commit.2

private def IsGoodSimPoints {k : ℕ} (cache : List Bool → Option (List Bool))
    (pts : Fin k → List Bool) : Prop :=
  (∀ t : Fin k, cache (pts t) = none) ∧ Function.Injective pts

private theorem lsagInsertFunc_eq_find_of_good :
    ∀ (entries : List (List Bool × List Bool)) (cache : List Bool → Option (List Bool)),
      (∀ p ∈ entries, cache p.1 = none) → (entries.map Prod.fst).Nodup →
      lsagInsertFunc entries cache = fun y =>
        match entries.find? (fun p => p.1 == y) with
        | some p => some p.2
        | none => cache y
  | [], _, _, _ => funext fun _ => rfl
  | (k, v) :: rest, cache, hmiss, hnodup => by
    have hk : cache k = none := hmiss (k, v) List.mem_cons_self
    have hnodup' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnodup).2
    have hnk : ∀ p ∈ rest, p.1 ≠ k := fun p hp heq =>
      (List.nodup_cons.mp hnodup).1 (List.mem_map.mpr ⟨p, hp, heq⟩)
    have hmiss' : ∀ p ∈ rest, Function.update cache k (some v) p.1 = none := fun p hp => by
      rw [Function.update_of_ne (hnk p hp)]
      exact hmiss p (List.mem_cons_of_mem _ hp)
    have ih := lsagInsertFunc_eq_find_of_good rest (Function.update cache k (some v)) hmiss' hnodup'
    dsimp only [lsagInsertFunc]
    rw [hk, ih]
    funext y
    by_cases hy : k = y
    · subst hy
      have hnone : rest.find? (fun p => p.1 == k) = none :=
        List.find?_eq_none.mpr fun p hp => by simp [hnk p hp]
      simp [hnone]
    · simp only [List.find?_cons, beq_false_of_ne hy]
      cases rest.find? (fun p => p.1 == y) with
      | some p => rfl
      | none => simp [Function.update_of_ne (Ne.symm hy)]

private theorem rotateChal_step_zero {m k : ℕ} [NeZero k] (π : Fin k) (c0 : BitString m)
    (cSeq : Fin (k - 1) → BitString m) :
    rotateChal π c0 cSeq (π + 1) = c0 := by
  simp [rotateChal]

private theorem rotateChal_step_succ {m k : ℕ} [NeZero k] (π : Fin k) (c0 : BitString m)
    (cSeq : Fin (k - 1) → BitString m) (t : Fin (k - 1)) :
    rotateChal π c0 cSeq
      ⟨(π.val + 1 + t.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ = cSeq t := by
  have heq : (⟨(π.val + 1 + t.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k) - (π + 1) =
      ⟨t.val + 1, by have := t.isLt; omega⟩ := by
    have h1 : (⟨(π.val + 1 + t.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k) =
        π + 1 + ⟨t.val + 1, by have := t.isLt; omega⟩ := by
      ext
      simp [Fin.add_def, Nat.add_assoc]
    rw [h1, add_sub_cancel_left]
  dsimp only [rotateChal]
  split_ifs with h
  · rw [heq] at h
    simp at h
  · congr 1
    exact Fin.ext (by simp [heq])

/-- Cache reached after inserting `π` and the next `j` ring positions in cyclic order,
characterized cleanly by cyclic distance `(t - π).val ≤ j`. -/
private noncomputable def stepCache (cache0 : List Bool → Option (List Bool)) {m k : ℕ} [NeZero k]
    (pts : Fin k → List Bool) (cIdeal : Fin k → BitString m) (π : Fin k)
    (j : ℕ) : List Bool → Option (List Bool) :=
  fun y =>
    if h : ∃ t : Fin k, pts t = y ∧ (t - π).val ≤ j
    then some (List.ofFn (cIdeal (h.choose + 1)))
    else cache0 y

private theorem stepCache_zero_eq {cache0 : List Bool → Option (List Bool)} {m k : ℕ}
    [NeZero k] (pts : Fin k → List Bool) (cIdeal : Fin k → BitString m) (π : Fin k) :
    Function.update cache0 (pts π) (some (List.ofFn (cIdeal (π + 1)))) =
      stepCache cache0 pts cIdeal π 0 := by
  funext y
  have hiff : ∀ t : Fin k, (t - π).val ≤ 0 ↔ t = π := fun t => by
    rw [Nat.le_zero, ← Fin.val_zero (n := k), Fin.val_inj, sub_eq_zero]
  by_cases hy : y = pts π
  · subst hy
    rw [Function.update_self]
    dsimp only [stepCache]
    split_ifs with h
    · rw [(hiff h.choose).mp h.choose_spec.2]
    · exact absurd ⟨π, rfl, (hiff π).mpr rfl⟩ h
  · rw [Function.update_of_ne hy]
    dsimp only [stepCache]
    split_ifs with h
    · exact absurd ((hiff h.choose).mp h.choose_spec.2 ▸ h.choose_spec.1.symm) hy
    · rfl

private theorem stepCache_eq_update {cache0 : List Bool → Option (List Bool)} {m k : ℕ}
    [NeZero k] {pts : Fin k → List Bool} (hgood : IsGoodSimPoints cache0 pts)
    (cIdeal : Fin k → BitString m) (π : Fin k) (j : ℕ) (hj : j < k - 1) :
    let t := (⟨(π.val + 1 + j) % k, Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k)
    stepCache cache0 pts cIdeal π j (pts t) = none ∧
      Function.update (stepCache cache0 pts cIdeal π j) (pts t)
        (some (List.ofFn (cIdeal (t + 1)))) =
      stepCache cache0 pts cIdeal π (j + 1) := by
  intro t
  have hsub : t - π = ⟨j + 1, by omega⟩ := by
    have htEq : t = π + ⟨j + 1, by omega⟩ := by
      ext
      simp [t, Fin.add_def, Nat.add_assoc, Nat.add_comm 1 j]
    rw [htEq, add_sub_cancel_left]
  refine ⟨?_, funext fun y => ?_⟩
  · dsimp only [stepCache]
    split_ifs with h
    · have hrt := hgood.2 h.choose_spec.1
      have hle := h.choose_spec.2
      rw [hrt, hsub] at hle
      simp at hle
    · exact hgood.1 t
  · by_cases hy : y = pts t
    · subst hy
      rw [Function.update_self]
      dsimp only [stepCache]
      split_ifs with h
      · rw [hgood.2 h.choose_spec.1]
      · exact absurd ⟨t, rfl, by rw [hsub]⟩ h
    · simp only [Function.update_of_ne hy, stepCache]
      split_ifs with h₁ h₂ h₂
      · rw [hgood.2 (h₁.choose_spec.1.trans h₂.choose_spec.1.symm)]
      · exact absurd ⟨h₁.choose, h₁.choose_spec.1, Nat.le_succ_of_le h₁.choose_spec.2⟩ h₂
      · rcases Nat.le_succ_iff.mp h₂.choose_spec.2 with hle | heq
        · exact absurd ⟨h₂.choose, h₂.choose_spec.1, hle⟩ h₁
        · have hsubEq : h₂.choose - π = t - π := Fin.ext (by rw [heq, hsub])
          have htEq : h₂.choose = t := sub_left_injective hsubEq
          exact absurd (htEq ▸ h₂.choose_spec.1.symm) hy
      · rfl

private theorem lsagSignDetLoop_c0_ite {m k : ℕ} [NeZero k] (π : Fin k)
    (cIdeal : Fin k → BitString m) (c0Acc : List Bool) (j : ℕ) (hjLt : j < k - 1) :
    let tFin : Fin k := ⟨(π.val + 1 + j) % k, Nat.mod_lt _ (NeZero.pos k)⟩
    (if ∃ i < k - 1, j + 1 ≤ i ∧ (π.val + 1 + i) % k = 0 then List.ofFn (cIdeal 0) else
      if ((π.val + 1 + j) % k == 0) = true then List.ofFn (cIdeal tFin) else c0Acc) =
      if ∃ i < k - 1, j ≤ i ∧ (π.val + 1 + i) % k = 0 then
        List.ofFn (cIdeal 0)
      else c0Acc := by
  intro tFin
  have hsplit : (∃ i < k - 1, j ≤ i ∧ (π.val + 1 + i) % k = 0) ↔
      ((π.val + 1 + j) % k = 0 ∨ ∃ i < k - 1, j + 1 ≤ i ∧ (π.val + 1 + i) % k = 0) :=
    ⟨fun ⟨i, hi2, hi1, hi0⟩ =>
      (Nat.eq_or_lt_of_le hi1).elim (fun h => Or.inl (h ▸ hi0)) fun h => Or.inr ⟨i, hi2, h, hi0⟩,
     fun h => h.elim (fun h0 => ⟨j, hjLt, le_rfl, h0⟩) fun ⟨i, hi2, hi1, hi0⟩ =>
      ⟨i, hi2, by omega, hi0⟩⟩
  by_cases h0 : (π.val + 1 + j) % k = 0
  · have ht0 : tFin = 0 := Fin.ext h0
    have hex : ∃ i < k - 1, j ≤ i ∧ (π.val + 1 + i) % k = 0 := ⟨j, hjLt, le_rfl, h0⟩
    simp [h0, ht0, hex]
  · have hiff : (∃ i < k - 1, j + 1 ≤ i ∧ (π.val + 1 + i) % k = 0) ↔
        (∃ i < k - 1, j ≤ i ∧ (π.val + 1 + i) % k = 0) := by
      rw [hsplit]
      simp [h0]
    rw [beq_false_of_ne h0]
    by_cases h1 : ∃ i < k - 1, j + 1 ≤ i ∧ (π.val + 1 + i) % k = 0
    · simp only [h1, ite_true, hiff.mp h1]
    · simp only [h1, ite_false, Bool.false_eq_true,
        show ¬∃ i < k - 1, j ≤ i ∧ (π.val + 1 + i) % k = 0 from fun h => h1 (hiff.mpr h)]

private theorem lsagSignDetLoop_step_eq {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    [NeZero ctx.ring.length] (π : Fin ctx.ring.length) (u : ZMod (F.order ctx.d))
    (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (c0 : BitString ctx.m) (cSeq : Fin (ctx.ring.length - 1) → BitString ctx.m)
    (cache0 : List Bool → Option (List Bool)) {steps j : ℕ}
    (hj : j + (steps + 1) = ctx.ring.length - 1) (c0Acc : List Bool)
    (hgood : IsGoodSimPoints cache0 (lsagSimPoint ctx π u sVec (rotateChal π c0 cSeq))) :
    let cIdeal := rotateChal π c0 cSeq
    let pts := lsagSimPoint ctx π u sVec cIdeal
    let tFin : Fin ctx.ring.length :=
      ⟨(π.val + 1 + j) % ctx.ring.length, Nat.mod_lt _ (NeZero.pos _)⟩
    lsagSignDetLoop ctx π.val (List.ofFn fun i => (sVec i).val.bits) (steps + 1)
      (fun t => cSeq ⟨j + t.val, by omega⟩) (j, List.ofFn (cIdeal tFin), c0Acc)
      (stepCache cache0 pts cIdeal π j) =
      lsagSignDetLoop ctx π.val (List.ofFn fun i => (sVec i).val.bits) steps
        (fun t => cSeq ⟨j + 1 + t.val, by omega⟩)
        (j + 1,
          List.ofFn (cIdeal ⟨(π.val + 1 + (j + 1)) % ctx.ring.length, Nat.mod_lt _ (NeZero.pos _)⟩),
          if ((π.val + 1 + j) % ctx.ring.length == 0) = true then
            List.ofFn (cIdeal tFin) else c0Acc)
        (stepCache cache0 pts cIdeal π (j + 1)) := by
  intro cIdeal pts tFin
  have hjLt : j < ctx.ring.length - 1 := by omega
  have hk := NeZero.pos ctx.ring.length
  have htNePi : tFin ≠ π := fun h => by
    have hsub : tFin - π = ⟨j + 1, by omega⟩ := by
      have htEq : tFin = π + ⟨j + 1, by omega⟩ := by
        ext
        simp [tFin, Fin.add_def, Nat.add_assoc, Nat.add_comm 1 j]
      rw [htEq, add_sub_cancel_left]
    rw [h, sub_self] at hsub
    have h0 := congrArg Fin.val hsub
    simp at h0
  have hxEq : lsagHashPointWord ctx.ring ctx.keyImage ctx.msg
      (F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage (ctx.ring.getD tFin.val [])
        ((List.ofFn fun i => (sVec i).val.bits).getD tFin.val []) (List.ofFn (cIdeal tFin))).1
      (F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage (ctx.ring.getD tFin.val [])
        ((List.ofFn fun i => (sVec i).val.bits).getD tFin.val []) (List.ofFn (cIdeal tFin))).2 =
      pts tFin := by
    simp [pts, lsagSimPoint, htNePi, List.getD_eq_getElem?_getD, tFin.isLt]
  obtain ⟨hmissJ, hupdJ⟩ := stepCache_eq_update hgood cIdeal π j hjLt
  have hid : (⟨(π.val + 1 + j + 1) % ctx.ring.length, Nat.mod_lt _ hk⟩ : Fin ctx.ring.length) =
      tFin + 1 := Fin.ext (by simp [tFin, Fin.add_def, Nat.add_assoc])
  have hansEq : List.ofFn (cSeq ⟨j, hjLt⟩) = List.ofFn (cIdeal (tFin + 1)) :=
    congrArg List.ofFn (hid ▸ rotateChal_step_succ π c0 cSeq ⟨j, hjLt⟩).symm
  have htake : (List.ofFn (cSeq ⟨j, hjLt⟩)).take ctx.m =
      List.ofFn (cIdeal ⟨(π.val + 1 + (j + 1)) % ctx.ring.length, Nat.mod_lt _ hk⟩) := by
    rw [hansEq, List.take_of_length_le (by simp)]
    exact congrArg (List.ofFn ∘ cIdeal) hid.symm
  have htail : (Fin.tail fun t : Fin (steps + 1) => cSeq ⟨j + t.val, by omega⟩) =
      fun t : Fin steps => cSeq ⟨j + 1 + t.val, by omega⟩ :=
    funext fun t => congrArg cSeq (Fin.ext (by dsimp [Fin.tail]; omega))
  dsimp only [lsagSignDetLoop]
  rw [show (π.val + 1 + j) % ctx.ring.length = tFin.val from rfl, hxEq, hmissJ]
  simp only [Fin.val_zero, Nat.add_zero]
  rw [htake, hansEq, hupdJ, htail]

private theorem lsagSignDetLoop_agree {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    [NeZero ctx.ring.length] (π : Fin ctx.ring.length) (u : ZMod (F.order ctx.d))
    (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (c0 : BitString ctx.m) (cSeq : Fin (ctx.ring.length - 1) → BitString ctx.m)
    (cache0 : List Bool → Option (List Bool)) :
    let cIdeal := rotateChal π c0 cSeq
    let pts := lsagSimPoint ctx π u sVec cIdeal
    IsGoodSimPoints cache0 pts →
    ∀ (steps j : ℕ) (hj : j + steps = ctx.ring.length - 1) (c0Acc : List Bool),
      let posJ : Fin ctx.ring.length :=
        ⟨(π.val + 1 + j) % ctx.ring.length, Nat.mod_lt _ (NeZero.pos _)⟩
      let c0Final := if ∃ i < ctx.ring.length - 1, j ≤ i ∧ (π.val + 1 + i) % ctx.ring.length = 0
        then List.ofFn (cIdeal 0) else c0Acc
      lsagSignDetLoop ctx π.val (List.ofFn fun i => (sVec i).val.bits) steps
        (fun t => cSeq ⟨j + t.val, by omega⟩) (j, List.ofFn (cIdeal posJ), c0Acc)
        (stepCache cache0 pts cIdeal π j) =
        ((ctx.ring.length - 1, List.ofFn (cIdeal π), c0Final),
          stepCache cache0 pts cIdeal π (ctx.ring.length - 1)) := by
  intro cIdeal pts hgood steps
  induction steps with
  | zero =>
    intro j hj c0Acc
    obtain rfl : j = ctx.ring.length - 1 := by omega
    have hpos := NeZero.pos ctx.ring.length
    have hpi : (⟨(π.val + 1 + (ctx.ring.length - 1)) % ctx.ring.length, Nat.mod_lt _ hpos⟩ :
        Fin ctx.ring.length) = π := Fin.ext (by
      have h : π.val + 1 + (ctx.ring.length - 1) = π.val + ctx.ring.length := by omega
      change (π.val + 1 + (ctx.ring.length - 1)) % ctx.ring.length = π.val
      rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt π.isLt])
    have hex : ¬∃ i < ctx.ring.length - 1, ctx.ring.length - 1 ≤ i ∧
        (π.val + 1 + i) % ctx.ring.length = 0 := by rintro ⟨i, hi2, hi1, -⟩; omega
    dsimp only [lsagSignDetLoop]
    rw [hpi]
    simp only [hex, ite_false]
  | succ steps ih =>
    intro j hj c0Acc
    dsimp only
    rw [lsagSignDetLoop_step_eq ctx π u sVec c0 cSeq cache0 hj c0Acc hgood, ih (j + 1) (by omega) _]
    exact congrArg (fun x => ((ctx.ring.length - 1, List.ofFn (cIdeal π), x), _))
      (lsagSignDetLoop_c0_ite π cIdeal c0Acc j (by omega))

private theorem lsagIdealEntry_eq_simPoint {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (h : F.Carrier ctx.d) (sk : ZMod (F.order ctx.d))
    (hh : ctx.hWord = F.encode ctx.d h) (hki : ctx.keyImage = F.encode ctx.d (sk • h))
    (π : Fin ctx.ring.length)
    (hpk : ctx.ring.getD π.val [] = F.encode ctx.d (sk • F.generator ctx.d))
    (u : ZMod (F.order ctx.d)) (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m) (t : Fin ctx.ring.length) :
    let sIdeal := Function.update sVec π
      (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order ctx.d)) * sk)
    let commit := F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage (ctx.ring.getD t.val [])
      ((List.ofFn fun i => (sIdeal i).val.bits).getD t.val [])
      ((List.ofFn fun i => List.ofFn (cIdeal i)).getD t.val [])
    lsagHashPointWord ctx.ring ctx.keyImage ctx.msg commit.1 commit.2 =
      lsagSimPoint ctx π u sVec cIdeal t := by
  intro sIdeal commit
  have hsGet : (List.ofFn fun i : Fin ctx.ring.length => (sIdeal i).val.bits).getD t.val [] =
      (sIdeal t).val.bits := by simp [List.getD_eq_getElem?_getD, t.isLt]
  have hcGet : (List.ofFn fun i : Fin ctx.ring.length => List.ofFn (cIdeal i)).getD t.val [] =
      List.ofFn (cIdeal t) := by simp [List.getD_eq_getElem?_getD, t.isLt]
  dsimp only [commit]
  rw [hsGet, hcGet]
  by_cases ht : t = π
  · subst ht
    have : NeZero (F.order ctx.d) := ⟨(F.prime_order ctx.d).ne_zero⟩
    simp only [lsagSimPoint, ite_true, sIdeal, Function.update_self, lsagStepCommitWord, hpk,
      ofBits_bits, ZMod.natCast_zmod_val, F.smul_encode, F.add_encode, hh, hki]
    congr 1 <;>
    · congr 1
      rw [← mul_smul, ← add_smul, sub_add_cancel]
  · simp only [lsagSimPoint, show (t = π) = False from eq_false ht, ite_false, sIdeal,
      Function.update_of_ne ht]

private theorem lsagIdealEntries_find_some {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (h : F.Carrier ctx.d) (sk : ZMod (F.order ctx.d))
    (hh : ctx.hWord = F.encode ctx.d h) (hki : ctx.keyImage = F.encode ctx.d (sk • h))
    [NeZero ctx.ring.length] (π : Fin ctx.ring.length)
    (hpk : ctx.ring.getD π.val [] = F.encode ctx.d (sk • F.generator ctx.d))
    (u : ZMod (F.order ctx.d)) (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m)
    (hinj : Function.Injective (lsagSimPoint ctx π u sVec cIdeal))
    (t0 : Fin ctx.ring.length) :
    let pts := lsagSimPoint ctx π u sVec cIdeal
    let sIdeal := Function.update sVec π
      (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order ctx.d)) * sk)
    let entries := F.lsagIdealEntries ctx.d ctx.hWord ctx.keyImage ctx.ring ctx.msg
      (List.ofFn fun i => (sIdeal i).val.bits) (List.ofFn fun i => List.ofFn (cIdeal i))
    entries.find? (fun p => p.1 == pts t0) = some (pts t0, List.ofFn (cIdeal (t0 + 1))) := by
  intro pts sIdeal entries
  have hk := NeZero.pos ctx.ring.length
  have hiLt : t0.val < entries.length := by simp [entries, t0.isLt]
  refine List.find?_eq_some_iff_getElem.mpr ⟨by simp, t0.val, hiLt, ?_, fun j hj => ?_⟩
  · have he := lsagIdealEntry_eq_simPoint ctx h sk hh hki π hpk u sVec cIdeal t0
    have hid : (⟨(t0.val + 1) % ctx.ring.length, Nat.mod_lt _ hk⟩ : Fin ctx.ring.length) = t0 + 1 :=
      Fin.ext (by simp [Fin.add_def])
    have hc : (List.ofFn fun i : Fin ctx.ring.length => List.ofFn (cIdeal i)).getD
        ((t0.val + 1) % ctx.ring.length) [] = List.ofFn (cIdeal (t0 + 1)) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.mod_lt _ hk,
        dite_true, Option.getD_some]
      exact congrArg (List.ofFn ∘ cIdeal) hid
    simp only [entries, lsagIdealEntries, List.getElem_map, List.getElem_range]
    dsimp only at he
    rw [he, hc]
  · have hjLt : j < ctx.ring.length := by simp [entries] at hiLt; omega
    have he := lsagIdealEntry_eq_simPoint ctx h sk hh hki π hpk u sVec cIdeal ⟨j, hjLt⟩
    simp only [entries, lsagIdealEntries, List.getElem_map, List.getElem_range]
    dsimp only at he
    rw [he]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
    intro hEq
    have hval := congrArg Fin.val (hinj hEq)
    simp at hval
    omega

private theorem lsagIdealEntries_to_stepCache {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (h : F.Carrier ctx.d) (sk : ZMod (F.order ctx.d))
    (hh : ctx.hWord = F.encode ctx.d h) (hki : ctx.keyImage = F.encode ctx.d (sk • h))
    [NeZero ctx.ring.length] (π : Fin ctx.ring.length)
    (hpk : ctx.ring.getD π.val [] = F.encode ctx.d (sk • F.generator ctx.d))
    (u : ZMod (F.order ctx.d)) (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m) (cache0 : List Bool → Option (List Bool)) :
    let pts := lsagSimPoint ctx π u sVec cIdeal
    let sIdeal := Function.update sVec π
      (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order ctx.d)) * sk)
    let entries := F.lsagIdealEntries ctx.d ctx.hWord ctx.keyImage ctx.ring ctx.msg
      (List.ofFn fun i => (sIdeal i).val.bits) (List.ofFn fun i => List.ofFn (cIdeal i))
    IsGoodSimPoints cache0 pts →
    lsagInsertFunc entries cache0 = stepCache cache0 pts cIdeal π (ctx.ring.length - 1) := by
  intro pts sIdeal entries hgood
  have hmap : entries.map Prod.fst = List.ofFn pts :=
    List.ext_getElem (by simp [entries]) fun i hi _ => by
      simp only [entries, lsagIdealEntries, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact lsagIdealEntry_eq_simPoint ctx h sk hh hki π hpk u sVec cIdeal
        ⟨i, by simpa [entries] using hi⟩
  have hnodup : (entries.map Prod.fst).Nodup := by rw [hmap, List.nodup_ofFn]; exact hgood.2
  have hmiss : ∀ p ∈ entries, cache0 p.1 = none := fun p hp => by
    obtain ⟨t, ht⟩ := List.mem_ofFn.mp (hmap ▸ List.mem_map_of_mem hp)
    exact ht ▸ hgood.1 t
  rw [lsagInsertFunc_eq_find_of_good entries cache0 hmiss hnodup]
  funext y
  by_cases hy : ∃ t : Fin ctx.ring.length, pts t = y
  · obtain ⟨t0, rfl⟩ := hy
    have hfind := lsagIdealEntries_find_some ctx h sk hh hki π hpk u sVec cIdeal hgood.2 t0
    dsimp only [stepCache]
    rw [hfind]
    split_ifs with h
    · rw [hgood.2 h.choose_spec.1]
    · exact absurd ⟨t0, rfl, Nat.le_sub_one_of_lt (t0 - π).isLt⟩ h
  · have hnone : entries.find? (fun p => p.1 == y) = none := List.find?_eq_none.mpr fun p hp => by
      obtain ⟨t, ht⟩ := List.mem_ofFn.mp (hmap ▸ List.mem_map_of_mem hp)
      simp only [beq_iff_eq]
      exact fun hEq => hy ⟨t, ht.trans hEq⟩
    rw [hnone]
    dsimp only [stepCache]
    split_ifs with h
    · exact absurd ⟨h.choose, h.choose_spec.1⟩ hy
    · rfl

/-- Deterministic functional-cache execution of `lsagSignWithCoinsFunc` taking all `k` challenge
coins `(c0, cSeq)`. -/
private def lsagSignDetAllCoins {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (signerIdx : ℕ) (skWord : List Bool) (u : ℕ) (sWords : List (List Bool))
    (c0 : BitString ctx.m) (cSeq : Fin (ctx.ring.length - 1) → BitString ctx.m)
    (cache : List Bool → Option (List Bool)) :
    WordLSAGSig × (List Bool → Option (List Bool)) :=
  let lhs0 := F.smul (ctx.d, u, F.encode ctx.d (F.generator ctx.d))
  let rhs0 := F.smul (ctx.d, u, ctx.hWord)
  let x0 := lsagHashPointWord ctx.ring ctx.keyImage ctx.msg lhs0 rhs0
  let (ans0, cache1) := match cache x0 with
    | some ans => (ans, cache)
    | none =>
      let ans := List.ofFn c0
      (ans, Function.update cache x0 (some ans))
  let cStart := ans0.take ctx.m
  let c0Init := if signerIdx + 1 == ctx.ring.length then cStart else []
  let ((_, cPi, c0Rest), cache') := lsagSignDetLoop ctx signerIdx sWords
    (ctx.ring.length - 1) cSeq (0, cStart, c0Init) cache1
  let c0Out := if signerIdx == 0 then cPi else c0Rest
  let sPi := ((u + F.order ctx.d -
    (ofBits cPi * ofBits skWord) % F.order ctx.d) % F.order ctx.d).bits
  (⟨ctx.keyImage, c0Out, sWords.take signerIdx ++ sPi :: sWords.drop (signerIdx + 1)⟩, cache')

private theorem lsagSignWithCoinsFunc_eq_detAll {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (signerIdx : ℕ) (skWord : List Bool) (u : ℕ)
    (sWords : List (List Bool)) (cache : List Bool → Option (List Bool)) :
    lsagSignWithCoinsFunc ctx signerIdx skWord u sWords cache =
      (PMF.uniformOfFintype (BitString ctx.m)).bind fun c0 =>
        (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) (ctx.ring.length - 1)).map fun cSeq =>
          lsagSignDetAllCoins ctx signerIdx skWord u sWords c0 cSeq cache := by
  dsimp only [lsagSignWithCoinsFunc, lsagSignDetAllCoins]
  cases hlu : cache (lsagHashPointWord ctx.ring ctx.keyImage ctx.msg
      (F.smul (ctx.d, u, F.encode ctx.d (F.generator ctx.d))) (F.smul (ctx.d, u, ctx.hWord))) <;>
    simp [lsagHashStepFunc, hlu, lsagSignFuncLoop_eq_iid, PMF.map_comp,
      Function.comp_def, PMF.bind_const, PMF.bind_map]

/-- Deterministic signing parameterized directly by an ideal `Fin ctx.ring.length → BitString ctx.m`
vector. -/
private def lsagSignFromIdealCoins {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    [NeZero ctx.ring.length] (π : Fin ctx.ring.length) (skWord : List Bool)
    (u : ZMod (F.order ctx.d)) (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m) (cache : List Bool → Option (List Bool)) :
    WordLSAGSig × (List Bool → Option (List Bool)) :=
  lsagSignDetAllCoins ctx π.val skWord u.val
    (List.ofFn fun i => (sVec i).val.bits) (cIdeal (π + 1))
    (fun t => cIdeal ⟨(π.val + 1 + t.val + 1) % ctx.ring.length, Nat.mod_lt _ (NeZero.pos _)⟩)
    cache

private theorem lsagSignWithCoinsFunc_eq_ideal_coins {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) [NeZero ctx.ring.length] (π : Fin ctx.ring.length) (skWord : List Bool)
    (u : ZMod (F.order ctx.d)) (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cache : List Bool → Option (List Bool)) :
    lsagSignWithCoinsFunc ctx π.val skWord u.val (List.ofFn fun i => (sVec i).val.bits) cache =
      (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) ctx.ring.length).map fun cIdeal =>
        lsagSignFromIdealCoins ctx π skWord u sVec cIdeal cache := by
  rw [lsagSignWithCoinsFunc_eq_detAll]
  have hconv : ∀ c0 (cSeq : Fin (ctx.ring.length - 1) → BitString ctx.m),
      lsagSignDetAllCoins ctx π.val skWord u.val (List.ofFn fun i => (sVec i).val.bits)
          c0 cSeq cache =
        lsagSignFromIdealCoins ctx π skWord u sVec (rotateChal π c0 cSeq) cache := fun c0 cSeq => by
    dsimp only [lsagSignFromIdealCoins]
    rw [rotateChal_step_zero]
    congr 1
    exact funext fun t => (rotateChal_step_succ π c0 cSeq t).symm
  simp only [PMF.map, Function.comp_def, hconv]
  exact bind_rotateChal_eq_iid ctx.m (NeZero.pos ctx.ring.length) π
    (fun cIdeal => PMF.pure (lsagSignFromIdealCoins ctx π skWord u sVec cIdeal cache))

private theorem c0Out_eq_ideal_zero {k m : ℕ} [NeZero k] (π : Fin k)
    (cIdeal : Fin k → BitString m) :
    let cStart := List.ofFn (cIdeal (π + 1))
    let c0Init := if π.val + 1 == k then cStart else []
    let c0Final :=
      if ∃ i < k - 1, 0 ≤ i ∧ (π.val + 1 + i) % k = 0 then List.ofFn (cIdeal 0) else c0Init
    (if π.val == 0 then List.ofFn (cIdeal π) else c0Final) = List.ofFn (cIdeal 0) := by
  intro cStart c0Init c0Final
  by_cases h0 : π.val = 0
  · have hp : π = 0 := Fin.ext h0
    simp [hp]
  · have hk : 2 ≤ k := by have := π.isLt; omega
    have hex : ∃ i < k - 1, 0 ≤ i ∧ (π.val + 1 + i) % k = 0 := by
      refine ⟨k - (π.val + 1), by omega, Nat.zero_le _, ?_⟩
      by_cases hwrap : π.val + 1 = k
      · simp [hwrap]
      · rw [show π.val + 1 + (k - (π.val + 1)) = k by omega, Nat.mod_self]
    dsimp only [c0Final]
    simp only [beq_false_of_ne h0, Bool.false_eq_true, ite_false, hex, ite_true]

private theorem sPi_eq_sub (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (u sk : ZMod (F.order d)) (cPi : List Bool) :
    ((u.val + F.order d - (ofBits cPi * ofBits sk.val.bits) % F.order d) % F.order d).bits =
      (u - (ofBits cPi : ZMod (F.order d)) * sk).val.bits := by
  congr 1
  have hlt : (ofBits cPi * sk.val) % F.order d < F.order d :=
    Nat.mod_lt _ (F.prime_order d).pos
  rw [ofBits_bits, ← ZMod.val_natCast (n := F.order d), Nat.cast_sub (by omega),
    Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero, ZMod.natCast_mod,
    Nat.cast_mul, ZMod.natCast_zmod_val]

private theorem rotateChal_self {m k : ℕ} [NeZero k] (π : Fin k) (cIdeal : Fin k → BitString m) :
    rotateChal π (cIdeal (π + 1))
      (fun t => cIdeal ⟨(π.val + 1 + t.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩) = cIdeal := by
  funext i
  dsimp only [rotateChal]
  split_ifs with hr
  · rw [sub_eq_zero.mp (Fin.ext hr)]
  · have hsum : (⟨(π.val + 1 + ((i - (π + 1)).val - 1) + 1) % k,
        Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k) = (π + 1) + (i - (π + 1)) := by
      apply Fin.ext
      dsimp only
      rw [Fin.val_add, Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Nat.mod_add_mod]
      congr 1
      omega
    rw [hsum, add_sub_cancel]

/-- Ideal simulation output from coins `x = (u, sVec, cIdeal)`. -/
private def lsagSimIdealOut {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    [NeZero ctx.ring.length] (π : Fin ctx.ring.length) (sk : ZMod (F.order ctx.d))
    (cache : List Bool → Option (List Bool))
    (x : LSAGSimCoins F ctx.d ctx.ring.length ctx.m) :
    WordLSAGSig × (List Bool → Option (List Bool)) :=
  let (u, sVec, cIdeal) := x
  let sIdeal := Function.update sVec π
    (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order ctx.d)) * sk)
  let entries := F.lsagIdealEntries ctx.d ctx.hWord ctx.keyImage ctx.ring ctx.msg
    (List.ofFn fun i => (sIdeal i).val.bits) (List.ofFn fun i => List.ofFn (cIdeal i))
  (⟨ctx.keyImage, List.ofFn (cIdeal 0), List.ofFn fun i => (sIdeal i).val.bits⟩,
    lsagInsertFunc entries cache)

private theorem lsagSignFromIdealCoins_agree_on_good {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (h : F.Carrier ctx.d) (sk : ZMod (F.order ctx.d))
    (hh : ctx.hWord = F.encode ctx.d h) (hki : ctx.keyImage = F.encode ctx.d (sk • h))
    [NeZero ctx.ring.length] (π : Fin ctx.ring.length)
    (hpk : ctx.ring.getD π.val [] = F.encode ctx.d (sk • F.generator ctx.d))
    (u : ZMod (F.order ctx.d)) (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m) (cache0 : List Bool → Option (List Bool))
    (hgood : IsGoodSimPoints cache0 (lsagSimPoint ctx π u sVec cIdeal)) :
    lsagSignFromIdealCoins ctx π sk.val.bits u sVec cIdeal cache0 =
      lsagSimIdealOut ctx π sk cache0 (u, sVec, cIdeal) := by
  have hrot := rotateChal_self π cIdeal
  have hx0 : lsagHashPointWord ctx.ring ctx.keyImage ctx.msg
      (F.smul (ctx.d, u.val, F.encode ctx.d (F.generator ctx.d)))
      (F.smul (ctx.d, u.val, ctx.hWord)) = lsagSimPoint ctx π u sVec cIdeal π := by
    simp [lsagSimPoint]
  have hloop := lsagSignDetLoop_agree ctx π u sVec (cIdeal (π + 1))
    (fun t => cIdeal ⟨(π.val + 1 + t.val + 1) % ctx.ring.length, Nat.mod_lt _ (NeZero.pos _)⟩)
    cache0 (by rwa [hrot]) (ctx.ring.length - 1) 0 (by simp)
    (if π.val + 1 == ctx.ring.length then (List.ofFn (cIdeal (π + 1))).take ctx.m else [])
  dsimp only at hloop
  rw [hrot] at hloop
  have hpos0 : (⟨(π.val + 1 + 0) % ctx.ring.length, Nat.mod_lt _ (NeZero.pos _)⟩ :
      Fin ctx.ring.length) = π + 1 := Fin.ext (by simp [Fin.add_def])
  rw [hpos0, ← stepCache_zero_eq _ cIdeal π] at hloop
  dsimp only [lsagSignFromIdealCoins, lsagSignDetAllCoins, lsagSimIdealOut]
  rw [hx0, hgood.1 π]
  dsimp only
  have htake : (List.ofFn (cIdeal (π + 1))).take ctx.m = List.ofFn (cIdeal (π + 1)) :=
    List.take_of_length_le (by simp)
  rw [htake]
  rw [htake, show (fun t : Fin (ctx.ring.length - 1) =>
      cIdeal ⟨(π.val + 1 + (0 + t.val) + 1) % ctx.ring.length, Nat.mod_lt _ (NeZero.pos _)⟩) =
      fun t : Fin (ctx.ring.length - 1) =>
        cIdeal ⟨(π.val + 1 + t.val + 1) % ctx.ring.length, Nat.mod_lt _ (NeZero.pos _)⟩ from
      funext fun t => by simp] at hloop
  rw [hloop]
  dsimp only
  have hresp :
      (List.ofFn fun i : Fin ctx.ring.length => (sVec i).val.bits).take π.val ++
        (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order ctx.d)) * sk).val.bits ::
          (List.ofFn fun i : Fin ctx.ring.length => (sVec i).val.bits).drop (π.val + 1) =
        List.ofFn fun i : Fin ctx.ring.length =>
          (Function.update sVec π
            (u - (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order ctx.d)) * sk) i).val.bits := by
    rw [← (List.set_eq_take_append_cons_drop ..).trans (ite_eq_left (by simp [π.isLt]))]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    by_cases h : i = π.val <;> simp [h, Fin.ext_iff, Ne.symm]
  rw [c0Out_eq_ideal_zero π cIdeal, sPi_eq_sub, hresp,
    lsagIdealEntries_to_stepCache ctx h sk hh hki π hpk u sVec cIdeal cache0 hgood]

/-! #### Collision-probability upper bound for `IsGoodSimPoints` -/

private theorem lsagSimPoint_inj_u {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (π : Fin ctx.ring.length) (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m) :
    Function.Injective fun u : ZMod (F.order ctx.d) => lsagSimPoint ctx π u sVec cIdeal π := by
  intro u₁ u₂ hEq
  simp only [lsagSimPoint, ite_true, lsagHashPointWord] at hEq
  have hlhs := congrArg WordLSAGHashQuery.lhs (encWordLSAGHashQuery.injective hEq)
  dsimp only at hlhs
  rw [F.smul_encode, F.smul_encode, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hlhs
  exact F.smul_generator_injective ctx.d (F.encode_injective ctx.d hlhs)

private theorem lsagSimPoint_inj_s {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (π t : Fin ctx.ring.length) (ht : t ≠ π)
    (hpkRing : ctx.ring.all (fun pk => F.isElem (ctx.d, pk)) = true)
    (u : ZMod (F.order ctx.d)) (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m) :
    Function.Injective fun s : ZMod (F.order ctx.d) =>
      lsagSimPoint ctx π u (Function.update sVec t s) cIdeal t := by
  intro s₁ s₂ hEq
  have hpkMem : F.isElem (ctx.d, ctx.ring.getD t.val []) = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt, Option.getD_some]
    exact List.all_eq_true.mp hpkRing _ (List.getElem_mem t.isLt)
  obtain ⟨y, hy⟩ := (F.isElem_eq_true_iff ctx.d _).mp hpkMem
  simp only [lsagSimPoint, show (t = π) = False from eq_false ht, ite_false,
    Function.update_self, lsagStepCommitWord, lsagHashPointWord] at hEq
  have hlhs := congrArg WordLSAGHashQuery.lhs (encWordLSAGHashQuery.injective hEq)
  dsimp only at hlhs
  simp only [← hy, ofBits_bits, F.smul_encode, F.add_encode, ZMod.natCast_zmod_val] at hlhs
  exact F.smul_generator_injective ctx.d (add_right_cancel (F.encode_injective ctx.d hlhs))

private theorem toOuterMeasure_uniform_mem_list_le {α β : Type} [Fintype α] [Nonempty α]
    {f : α → β} (hf : Function.Injective f) (L : List β) :
    (PMF.uniformOfFintype α).toOuterMeasure { a | f a ∈ L } ≤
      (L.length : ℝ≥0∞) / Fintype.card α := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  let S : Finset α := Finset.univ.filter fun a => f a ∈ L
  have hsum : (∑ a : α, Set.indicator { a | f a ∈ L } (PMF.uniformOfFintype α) a) =
      (S.card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    simp only [S, Set.indicator, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply,
      Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero]
  have hcard : S.card ≤ L.length :=
    (Finset.card_le_card_of_injOn f (fun a ha => by simpa [S] using ha) hf.injOn).trans
      (List.toFinset_card_le L)
  rw [hsum, div_eq_mul_inv]
  gcongr

private theorem toOuterMeasure_iid_coord_mem_list_le {α β : Type} [Fintype α] [Nonempty α]
    {k : ℕ} (t : Fin k) (g : (Fin k → α) → β) (L : (Fin k → α) → List β) {M : ℕ}
    (hLupd : ∀ v a, L (Function.update v t a) = L v)
    (hLlen : ∀ v, (L v).length ≤ M)
    (hg : ∀ v, Function.Injective fun a => g (Function.update v t a)) :
    (PMF.iid (PMF.uniformOfFintype α) k).toOuterMeasure { v | g v ∈ L v } ≤
      (M : ℝ≥0∞) / Fintype.card α := by
  classical
  rw [← PMF.iid_bind_update (PMF.uniformOfFintype α) t]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun v => ?_
  calc ((PMF.uniformOfFintype α).map (Function.update v t)).toOuterMeasure { w | g w ∈ L w }
      = (PMF.uniformOfFintype α).toOuterMeasure { y | g (Function.update v t y) ∈ L v } := by
          rw [PMF.toOuterMeasure_map_apply]
          congr 1 with y
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, hLupd v y]
    _ ≤ ((L v).length : ℝ≥0∞) / Fintype.card α := toOuterMeasure_uniform_mem_list_le (hg v) (L v)
    _ ≤ (M : ℝ≥0∞) / Fintype.card α := by gcongr; exact hLlen v

/-- Forbidden hash points before index `t`: previously cached `keys` plus prior ring points. -/
private def lsagSimPrevPts {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (keys : List (List Bool)) (t : Fin ctx.ring.length)
    (sVec : Fin ctx.ring.length → ZMod (F.order ctx.d))
    (cIdeal : Fin ctx.ring.length → BitString ctx.m) : List (List Bool) :=
  keys ++ (List.finRange t.val).map fun j =>
    let jFin : Fin ctx.ring.length := ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩
    let commit := F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage (ctx.ring.getD jFin.val [])
      (sVec jFin).val.bits (List.ofFn (cIdeal jFin))
    lsagHashPointWord ctx.ring ctx.keyImage ctx.msg commit.1 commit.2

private theorem toOuterMeasure_badPi_le {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    {b : ℕ} (π : Fin ctx.ring.length) (keys : List (List Bool)) (hkeys : keys.length ≤ b) :
    (lsagSimCoinsPMF F ctx.d ctx.ring.length ctx.m).toOuterMeasure
      { x | lsagSimPoint ctx π x.1 x.2.1 x.2.2 π ∈
        keys ++ ((List.finRange ctx.ring.length).filter (fun t => decide (t ≠ π))).map
          (lsagSimPoint ctx π x.1 x.2.1 x.2.2) } ≤
      ((b + ctx.ring.length : ℕ) : ℝ≥0∞) / F.order ctx.d := by
  have hswap : lsagSimCoinsPMF F ctx.d ctx.ring.length ctx.m =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order ctx.d))) ctx.ring.length).bind fun sVec =>
        (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) ctx.ring.length).bind fun cIdeal =>
          (PMF.uniformOfFintype (ZMod (F.order ctx.d))).map fun u => (u, sVec, cIdeal) := by
    simp only [lsagSimCoinsPMF, PMF.map, Function.comp_def]
    pmf_swap
  rw [hswap]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun sVec =>
    Probability.PMF.toOuterMeasure_bind_le _ _ _ fun cIdeal => ?_
  let L : List (List Bool) :=
    keys ++ ((List.finRange ctx.ring.length).filter (fun t => decide (t ≠ π))).map fun t =>
      let commit := F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage (ctx.ring.getD t.val [])
        (sVec t).val.bits (List.ofFn (cIdeal t))
      lsagHashPointWord ctx.ring ctx.keyImage ctx.msg commit.1 commit.2
  have hLlen : L.length ≤ b + ctx.ring.length := by
    simp only [L, List.length_append, List.length_map]
    have hfil := List.length_filter_le (fun t : Fin ctx.ring.length => decide (t ≠ π))
      (List.finRange ctx.ring.length)
    rw [List.length_finRange] at hfil
    omega
  have hpre :
      ((PMF.uniformOfFintype (ZMod (F.order ctx.d))).map fun u => (u, sVec, cIdeal)).toOuterMeasure
        { x | lsagSimPoint ctx π x.1 x.2.1 x.2.2 π ∈
          keys ++ ((List.finRange ctx.ring.length).filter (fun t => decide (t ≠ π))).map
            (lsagSimPoint ctx π x.1 x.2.1 x.2.2) } =
        (PMF.uniformOfFintype (ZMod (F.order ctx.d))).toOuterMeasure
          { u | lsagSimPoint ctx π u sVec cIdeal π ∈ L } := by
    rw [PMF.toOuterMeasure_map_apply]
    congr 1 with u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, L, List.mem_append, List.mem_map,
      List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor <;> rintro (h | ⟨t, ht, hpt⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, by simpa only [lsagSimPoint, ht, ite_false] using hpt⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, by simpa only [lsagSimPoint, ht, ite_false] using hpt⟩
  rw [hpre]
  calc (PMF.uniformOfFintype (ZMod (F.order ctx.d))).toOuterMeasure _
      ≤ (L.length : ℝ≥0∞) / Fintype.card (ZMod (F.order ctx.d)) :=
        toOuterMeasure_uniform_mem_list_le (lsagSimPoint_inj_u ctx π sVec cIdeal) L
    _ ≤ ((b + ctx.ring.length : ℕ) : ℝ≥0∞) / F.order ctx.d := by
        rw [ZMod.card]
        gcongr

private theorem toOuterMeasure_badOther_le {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) {b : ℕ} (π t : Fin ctx.ring.length) (hne : t ≠ π)
    (hpkRing : ctx.ring.all (fun pk => F.isElem (ctx.d, pk)) = true)
    (keys : List (List Bool)) (hkeys : keys.length ≤ b) :
    (lsagSimCoinsPMF F ctx.d ctx.ring.length ctx.m).toOuterMeasure
      { x | t ≠ π ∧ lsagSimPoint ctx π x.1 x.2.1 x.2.2 t ∈
        lsagSimPrevPts ctx keys t x.2.1 x.2.2 } ≤
      ((b + ctx.ring.length : ℕ) : ℝ≥0∞) / F.order ctx.d := by
  dsimp only [lsagSimCoinsPMF]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun u => ?_
  have hswap2 :
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order ctx.d))) ctx.ring.length).bind fun sVec =>
        (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) ctx.ring.length).map fun cIdeal =>
          (u, sVec, cIdeal)) =
        (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) ctx.ring.length).bind fun cIdeal =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (F.order ctx.d))) ctx.ring.length).map fun sVec =>
            (u, sVec, cIdeal) := by
    simp only [PMF.map, Function.comp_def]
    rw [PMF.bind_comm]
  rw [hswap2]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun cIdeal => ?_
  rw [PMF.toOuterMeasure_map_apply]
  have hset : ((fun sVec => (u, sVec, cIdeal)) ⁻¹'
      { x | t ≠ π ∧ lsagSimPoint ctx π x.1 x.2.1 x.2.2 t ∈
        lsagSimPrevPts ctx keys t x.2.1 x.2.2 }) =
      { sVec | lsagSimPoint ctx π u sVec cIdeal t ∈ lsagSimPrevPts ctx keys t sVec cIdeal } := by
    ext sVec
    simp [hne]
  rw [hset]
  calc (PMF.iid (PMF.uniformOfFintype (ZMod (F.order ctx.d))) ctx.ring.length).toOuterMeasure _
      ≤ ((b + ctx.ring.length : ℕ) : ℝ≥0∞) / Fintype.card (ZMod (F.order ctx.d)) :=
        toOuterMeasure_iid_coord_mem_list_le t
          (fun sVec => lsagSimPoint ctx π u sVec cIdeal t)
          (fun sVec => lsagSimPrevPts ctx keys t sVec cIdeal)
          (fun sVec a =>
            congrArg (keys ++ ·) (List.map_congr_left fun (j : Fin t.val) _ => by
              dsimp only
              rw [Function.update_of_ne (Fin.ne_of_val_ne j.isLt.ne)]))
          (fun sVec => by
            simp only [lsagSimPrevPts, List.length_append, List.length_map, List.length_finRange]
            have := t.isLt
            omega)
          (fun sVec => lsagSimPoint_inj_s ctx π t hne hpkRing u sVec cIdeal)
    _ = ((b + ctx.ring.length : ℕ) : ℝ≥0∞) / F.order ctx.d := by rw [ZMod.card]

private theorem lsag_mem_badSim_union {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (π : Fin ctx.ring.length) (keys : List (List Bool))
    {cache0 : List Bool → Option (List Bool)} (hmiss : ∀ x, x ∉ keys → cache0 x = none) :
    { x : LSAGSimCoins F ctx.d ctx.ring.length ctx.m |
      ¬IsGoodSimPoints cache0 (lsagSimPoint ctx π x.1 x.2.1 x.2.2) } ⊆
      { x | lsagSimPoint ctx π x.1 x.2.1 x.2.2 π ∈
        keys ++ ((List.finRange ctx.ring.length).filter (fun t => decide (t ≠ π))).map
          (lsagSimPoint ctx π x.1 x.2.1 x.2.2) } ∪
      ⋃ t ∈ Finset.univ.erase π,
        { x | t ≠ π ∧ lsagSimPoint ctx π x.1 x.2.1 x.2.2 t ∈
          lsagSimPrevPts ctx keys t x.2.1 x.2.2 } := by
  rintro ⟨u, sVec, cIdeal⟩ hx
  by_contra hnot
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    Finset.mem_erase, Finset.mem_univ, and_true] at hnot
  obtain ⟨hpi, hoth⟩ := hnot
  have hltOther : ∀ {a b : Fin ctx.ring.length}, a ≠ π → b ≠ π → a.val < b.val →
      lsagSimPoint ctx π u sVec cIdeal a = lsagSimPoint ctx π u sVec cIdeal b → False :=
    fun {a b} ha hb hlt hEq => by
    apply hoth b hb
    refine ⟨hb, List.mem_append_right _ (List.mem_map.mpr ⟨⟨a.val, hlt⟩, List.mem_finRange _, ?_⟩)⟩
    simpa only [lsagSimPoint, ha, ite_false] using hEq
  apply hx
  refine ⟨fun t => hmiss _ ?_, fun t₁ t₂ hEq => ?_⟩
  · by_cases ht : t = π
    · subst ht
      exact fun hmem => hpi (List.mem_append_left _ hmem)
    · exact fun hmem => hoth t ht ⟨ht, List.mem_append_left _ hmem⟩
  · by_cases h1 : t₁ = π <;> by_cases h2 : t₂ = π
    · exact h1.trans h2.symm
    · exact False.elim (hpi (List.mem_append_right _
        (List.mem_map.mpr ⟨t₂, by simp [h2], (h1 ▸ hEq).symm⟩)))
    · exact False.elim (hpi (List.mem_append_right _
        (List.mem_map.mpr ⟨t₁, by simp [h1], h2 ▸ hEq⟩)))
    · rcases lt_trichotomy t₁.val t₂.val with hlt | heq | hgt
      · exact False.elim (hltOther h1 h2 hlt hEq)
      · exact Fin.ext heq
      · exact False.elim (hltOther h2 h1 hgt hEq.symm)

private theorem toOuterMeasure_badSim_le {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    [NeZero ctx.ring.length] (π : Fin ctx.ring.length)
    (hpkRing : ctx.ring.all (fun pk => F.isElem (ctx.d, pk)) = true)
    {b : ℕ} {cache0 : List Bool → Option (List Bool)} (hc : IsBoundedCache b cache0) :
    (lsagSimCoinsPMF F ctx.d ctx.ring.length ctx.m).toOuterMeasure
      { x | ¬IsGoodSimPoints cache0 (lsagSimPoint ctx π x.1 x.2.1 x.2.2) } ≤
      (((ctx.ring.length * (b + ctx.ring.length) : ℕ) : ℝ≥0) / F.order ctx.d : ℝ≥0) := by
  rcases hc with ⟨keys, hkeys, hmiss⟩
  let μ := lsagSimCoinsPMF F ctx.d ctx.ring.length ctx.m
  let badPi : Set (LSAGSimCoins F ctx.d ctx.ring.length ctx.m) :=
    { x | lsagSimPoint ctx π x.1 x.2.1 x.2.2 π ∈
      keys ++ ((List.finRange ctx.ring.length).filter (fun t => decide (t ≠ π))).map
        (lsagSimPoint ctx π x.1 x.2.1 x.2.2) }
  let badOther (t : Fin ctx.ring.length) : Set (LSAGSimCoins F ctx.d ctx.ring.length ctx.m) :=
    { x | t ≠ π ∧ lsagSimPoint ctx π x.1 x.2.1 x.2.2 t ∈ lsagSimPrevPts ctx keys t x.2.1 x.2.2 }
  have hbi : μ.toOuterMeasure (badPi ∪ ⋃ t ∈ Finset.univ.erase π, badOther t) ≤
      μ.toOuterMeasure badPi + ∑ t ∈ Finset.univ.erase π, μ.toOuterMeasure (badOther t) :=
    le_trans (MeasureTheory.measure_union_le badPi _)
      (add_le_add le_rfl (MeasureTheory.measure_biUnion_finset_le (Finset.univ.erase π) badOther))
  refine (μ.toOuterMeasure.mono (lsag_mem_badSim_union ctx π keys hmiss)).trans (hbi.trans ?_)
  have hoth : ∑ t ∈ Finset.univ.erase π, μ.toOuterMeasure (badOther t) ≤
      ∑ _t ∈ Finset.univ.erase π, ((b + ctx.ring.length : ℕ) : ℝ≥0∞) / F.order ctx.d :=
    Finset.sum_le_sum fun t ht =>
      toOuterMeasure_badOther_le ctx π t (Finset.mem_erase.mp ht).1 hpkRing keys hkeys
  calc _ ≤ ((b + ctx.ring.length : ℕ) : ℝ≥0∞) / F.order ctx.d +
          ∑ _t ∈ Finset.univ.erase π, ((b + ctx.ring.length : ℕ) : ℝ≥0∞) / F.order ctx.d :=
        add_le_add (toOuterMeasure_badPi_le ctx π keys hkeys) hoth
    _ = ((1 + (ctx.ring.length - 1) : ℕ) : ℝ≥0∞) *
          (((b + ctx.ring.length : ℕ) : ℝ≥0∞) / F.order ctx.d) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ π), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ = (((ctx.ring.length * (b + ctx.ring.length) : ℕ) : ℝ≥0) / F.order ctx.d : ℝ≥0) := by
        have hk : 0 < ctx.ring.length := NeZero.pos ctx.ring.length
        rw [show 1 + (ctx.ring.length - 1) = ctx.ring.length by omega]
        push_cast
        rw [mul_div_assoc', mul_comm]

/-- Functional-cache view of `lsagSignIdeal`. -/
@[expose] noncomputable def lsagSignIdealFunc {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (cache : List Bool → Option (List Bool)) :
    PMF (WordLSAGSig × (List Bool → Option (List Bool))) := do
  let sVec ← PMF.iid (PMF.uniformOfFintype (ZMod (F.order ctx.d))) ctx.ring.length
  let cVec ← PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) ctx.ring.length
  let sWords := List.ofFn fun i => (sVec i).val.bits
  let cWords := List.ofFn fun i => List.ofFn (cVec i)
  let entries := F.lsagIdealEntries ctx.d ctx.hWord ctx.keyImage ctx.ring ctx.msg sWords cWords
  return (⟨ctx.keyImage, cWords.getD 0 [], sWords.take ctx.ring.length⟩,
    lsagInsertFunc entries cache)

/-- Mapping `lsagSignIdeal` to its lookup function yields `lsagSignIdealFunc`. -/
theorem lsagSignIdeal_toFunc {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (table : List (List Bool × List Bool)) :
    (F.lsagSignIdeal ctx.d ctx.m ctx.hWord ctx.keyImage ctx.ring ctx.msg table).map
        (Prod.map id fun tbl y => tbl.lookup y) =
      lsagSignIdealFunc ctx (fun y => table.lookup y) := by
  simp only [lsagSignIdeal, lsagSignIdealFunc, lsagSignIdealWithCoins, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun sVec => congrArg (PMF.bind _) (funext fun cVec => ?_))
  simp only [Prod.map, id_eq]
  congr 1
  congr 1
  exact funext (lookup_lsagInsertFreshTable _ _)

private theorem lsagSignIdealFromCoins_eq_func {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (sk : ZMod (F.order ctx.d)) [NeZero ctx.ring.length]
    (π : Fin ctx.ring.length) (cache : List Bool → Option (List Bool)) :
    (lsagSimCoinsPMF F ctx.d ctx.ring.length ctx.m).map (lsagSimIdealOut ctx π sk cache) =
      lsagSignIdealFunc ctx cache := by
  simp only [lsagSimCoinsPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hswap :
      ((PMF.uniformOfFintype (ZMod (F.order ctx.d))).bind fun u =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order ctx.d))) ctx.ring.length).bind fun sVec =>
          (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) ctx.ring.length).map fun cIdeal =>
            lsagSimIdealOut ctx π sk cache (u, sVec, cIdeal)) =
        (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) ctx.ring.length).bind fun cIdeal =>
          (PMF.iid (PMF.uniformOfFintype (ZMod (F.order ctx.d))) ctx.ring.length).bind fun sVec =>
            (PMF.uniformOfFintype (ZMod (F.order ctx.d))).map fun u =>
              lsagSimIdealOut ctx π sk cache (u, sVec, cIdeal) := by
    simp only [PMF.map, Function.comp_def]
    pmf_swap
  rw [hswap]
  conv_rhs =>
    simp only [lsagSignIdealFunc, pmf_norm]
    rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun cIdeal => ?_)
  let shift := (ofBits (List.ofFn (cIdeal π)) : ZMod (F.order ctx.d)) * sk
  have hget : (List.ofFn fun i : Fin ctx.ring.length => List.ofFn (cIdeal i)).getD 0 [] =
      List.ofFn (cIdeal 0) := by simp [NeZero.pos ctx.ring.length]
  conv_rhs =>
    rw [← PMF.iid_bind_update (PMF.uniformOfFintype (ZMod (F.order ctx.d))) π, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun sVec => ?_)
  rw [show ((PMF.uniformOfFintype (ZMod (F.order ctx.d))).map fun u =>
        lsagSimIdealOut ctx π sk cache (u, sVec, cIdeal)) =
      (PMF.uniformOfFintype (ZMod (F.order ctx.d))).map fun y =>
        lsagSimIdealOut ctx π sk cache (y + shift, sVec, cIdeal) from by
      simpa only [PMF.map, Function.comp_def, Equiv.coe_addRight] using
        (Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.addRight shift)
          (fun u => PMF.pure (lsagSimIdealOut ctx π sk cache (u, sVec, cIdeal)))).symm]
  simp only [pmf_norm, lsagSimIdealOut, shift, add_sub_cancel_right, hget]
  refine congrArg (PMF.bind _) (funext fun y => ?_)
  have htake : (List.ofFn fun i : Fin ctx.ring.length =>
      (Function.update sVec π y i).val.bits).take ctx.ring.length =
      List.ofFn fun i : Fin ctx.ring.length => (Function.update sVec π y i).val.bits :=
    List.take_of_length_le (by simp)
  simp only [Function.comp_apply, htake]

/-- Single-query statistical closeness between `lsagSignWord` and `lsagSignIdealFunc` on a
bounded cache. -/
theorem closeTo_lsagSignWord_lsagSignIdealFunc (F : DecodablePrimeOrderGroupFamily)
    {n m b : ℕ} {d : F.Desc} (h : F.Carrier d) (sk : ZMod (F.order d))
    (ring : List (List Bool)) (msg : List Bool) [NeZero ring.length] (π : Fin ring.length)
    (hpk : ring.getD π.val [] = F.encode d (sk • F.generator d))
    (hpre : F.lsagSignPrecheck d (F.encode d h) ring π.val = true)
    (table : List (List Bool × List Bool)) (hc : IsBoundedCache b (fun y => table.lookup y)) :
    CloseTo
      ((ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (F.lsagSignWord n d m (F.encode d h) ring msg π.val sk.val.bits) table).map
          (Prod.map id fun tbl y => tbl.lookup y))
      (lsagSignIdealFunc ⟨d, m, F.encode d h, F.encode d (sk • h), ring, msg⟩
        (fun y => table.lookup y))
      (((ring.length + 1 : ℕ) : ℝ≥0) / 2 ^ n +
        ((ring.length * (b + ring.length) : ℕ) : ℝ≥0) / F.order d : ℝ≥0) := by
  let ctx : LSAGSignCtx F := ⟨d, m, F.encode d h, F.encode d (sk • h), ring, msg⟩
  have hki : ctx.keyImage = F.lsagKeyImage d ctx.hWord sk.val.bits := by
    simp [lsagKeyImage, ctx, F.smul_encode]
  have hpkRing : ring.all (fun pk => F.isElem (d, pk)) = true :=
    (by simpa [lsagSignPrecheck] using hpre : _ ∧ _).2
  rw [lsagSignWord_toFunc ctx π.val sk.val.bits hki hpre table]
  let μ := lsagSimCoinsPMF F d ring.length m
  let fReal (x : LSAGSimCoins F d ring.length m) :=
    lsagSignFromIdealCoins ctx π sk.val.bits x.1 x.2.1 x.2.2 (fun y => table.lookup y)
  let fIdeal := lsagSimIdealOut ctx π sk (fun y => table.lookup y)
  have hcoins : CloseTo
      ((ProbComp.eval (F.lsagSignSampleCoins n d ring.length)).bind fun p =>
        lsagSignWithCoinsFunc ctx π.val sk.val.bits p.1 p.2 (fun y => table.lookup y))
      (μ.map fReal) (((ring.length + 1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
    have h1 := ((closeTo_lsagSignSampleCoins F n d ring.length).symm).bind_left
      fun p => lsagSignWithCoinsFunc ctx π.val sk.val.bits p.1 p.2 (fun y => table.lookup y)
    rw [PMF.bind_bind] at h1
    have hrealEq :
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (PMF.map (fun sVec => (a.val, List.ofFn fun i => (sVec i).val.bits))
            (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) ring.length)).bind fun p =>
              lsagSignWithCoinsFunc ctx π.val sk.val.bits p.1 p.2 (fun y => table.lookup y)) =
          μ.map fReal := by
      simp only [μ, lsagSimCoinsPMF, pmf_norm, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun u => congrArg (PMF.bind _) (funext fun sVec => ?_))
      exact lsagSignWithCoinsFunc_eq_ideal_coins ctx π sk.val.bits u sVec _
    rwa [hrealEq] at h1
  let bad := { x : LSAGSimCoins F d ring.length m |
    ¬IsGoodSimPoints (fun y => table.lookup y) (lsagSimPoint ctx π x.1 x.2.1 x.2.2) }
  have hbad0 : CloseTo (μ.map fReal) (μ.map fIdeal) (μ.toOuterMeasure bad) := by
    simpa only [PMF.bind_pure_comp] using Cslib.Interactive.CloseTo.bind_of_eq_on μ
      (PMF.pure ∘ fReal) (PMF.pure ∘ fIdeal) bad fun ⟨u, sVec, cIdeal⟩ _ hnot =>
        congrArg PMF.pure (lsagSignFromIdealCoins_agree_on_good ctx h sk rfl rfl π hpk u sVec
          cIdeal _ (not_not.mp hnot))
  have hbad := hbad0.mono (toOuterMeasure_badSim_le ctx π hpkRing hc)
  rw [← lsagSignIdealFromCoins_eq_func ctx sk π (fun y => table.lookup y)]
  simpa only [ENNReal.coe_add] using hcoins.trans hbad

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
