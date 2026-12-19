/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Foundations.Data.Finset.Update
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Horizon Public-Coin `FRPU` Noisy Binary-Search Walk

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
explicit finite-seed `T`-step FRPU noisy binary-search protocol for `UniversalRel (Fin n)`
[FeigeRaghavanPelegUpfal1994], together with its pure-`ℕ` exponential-potential supermartingale
analysis:

* `Cslib.Circuits.Boolean.frpuWalkProtocol`: explicit `T`-step noisy binary-search protocol over
  `Fin T` pairs of `4`-bit masked `𝔽₂`-parity equality checks.
* `Cslib.Circuits.Boolean.depth_frpuWalkProtocol_le`: worst-case depth bound `≤ 10 * T`.
* `Cslib.Circuits.Boolean.frpuWalkProtocol_fail_bound`: supermartingale tail bound for every
  horizon `T ≥ 2 * Nat.clog 2 n` and distinct pair `x ≠ y` in `BitString n`.

## References

* [U. Feige, P. Raghavan, D. Peleg, and E. Upfal, *Computing with noisy
  information*][FeigeRaghavanPelegUpfal1994]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Circuits.Boolean

open Cslib.BitString Cslib.Communication Finset

private def padBit {n : ℕ} (z : BitString n) (j : Fin (2 ^ Nat.clog 2 n)) : Bool :=
  if h : j.val < n then z ⟨j.val, h⟩ else false

private def parityHash1 {n : ℕ} (m : BitString (2 ^ Nat.clog 2 n))
    (lo len : ℕ) (z : BitString n) : Bool :=
  (univ.filter fun j : Fin (2 ^ Nat.clog 2 n) =>
    lo ≤ j.val ∧ j.val < lo + len ∧ m j = true ∧ padBit z j = true).card % 2 == 1

private def parityHash4 {n : ℕ} (masks : Fin 4 → BitString (2 ^ Nat.clog 2 n))
    (lo len : ℕ) (z : BitString n) : BitString 4 :=
  fun b => parityHash1 (masks b) lo len z

/-- Single `4`-bit masked `𝔽₂`-parity equality check on `[lo, lo + len)` (`5` bits total). -/
private def parityCheck4 {n : ℕ} (masks : Fin 4 → BitString (2 ^ Nat.clog 2 n))
    (lo len : ℕ) (kEq kNe : Protocol (BitString n) (BitString n) (Fin n)) :
    Protocol (BitString n) (BitString n) (Fin n) :=
  Protocol.aliceSend 4 (parityHash4 masks lo len) fun hA =>
    .bob (fun y => decide (parityHash4 masks lo len y = hA)) kNe kEq

private structure FRPUState where
  lvl : ℕ
  idx : ℕ
  conf : ℕ

private abbrev FRPUStepSeed (t : ℕ) : Type :=
  (Fin 4 → BitString (2 ^ t)) × (Fin 4 → BitString (2 ^ t))

private def FRPUState.len (t : ℕ) (st : FRPUState) : ℕ :=
  2 ^ (t - st.lvl)

private def FRPUState.lo (t : ℕ) (st : FRPUState) : ℕ :=
  st.idx * st.len t

private def FRPUState.back (t : ℕ) (st : FRPUState) : FRPUState :=
  if 0 < st.conf then ⟨t, st.idx, st.conf - 1⟩
  else if 0 < st.lvl then ⟨st.lvl - 1, st.idx / 2, 0⟩
  else ⟨0, 0, 0⟩

private abbrev FRPUState.leftChild (st : FRPUState) : FRPUState :=
  ⟨st.lvl + 1, 2 * st.idx, 0⟩

private abbrev FRPUState.rightChild (st : FRPUState) : FRPUState :=
  ⟨st.lvl + 1, 2 * st.idx + 1, 0⟩

private abbrev FRPUState.confSucc (t : ℕ) (st : FRPUState) : FRPUState :=
  ⟨t, st.idx, st.conf + 1⟩

/-- Recursive `rem`-step FRPU noisy binary-search tree walk with confirmation counter `conf`. -/
private def frpuWalk (n : ℕ) (hn : 1 ≤ n) :
    (rem : ℕ) → (Fin rem → FRPUStepSeed (Nat.clog 2 n)) → FRPUState →
      Protocol (BitString n) (BitString n) (Fin n)
  | 0, _, st => .output ⟨st.idx % n, Nat.mod_lt _ hn⟩
  | r + 1, s, st =>
    let t := Nat.clog 2 n
    let forward :=
      if st.lvl ≥ t then frpuWalk n hn r (Fin.tail s) (st.confSucc t)
      else
        parityCheck4 (s 0).2 (st.lo t) (st.len t / 2)
          (frpuWalk n hn r (Fin.tail s) st.rightChild)
          (frpuWalk n hn r (Fin.tail s) st.leftChild)
    parityCheck4 (s 0).1 (st.lo t) (st.len t)
      (frpuWalk n hn r (Fin.tail s) (st.back t)) forward

/-- **Explicit finite-seed `T`-step FRPU noisy binary-search protocol** for `UniversalRel (Fin n)`
(Feige, Raghavan, Peleg, and Upfal, 1994), using at most `10 * T` bits
(`depth_frpuWalkProtocol_le`) and obeying the supermartingale tail bound
`frpuWalkProtocol_fail_bound` for every horizon `T ≥ 2 * Nat.clog 2 n`. -/
def frpuWalkProtocol (n T : ℕ) (hn : 1 ≤ n)
    (seed : Fin T → (Fin 4 → BitString (2 ^ Nat.clog 2 n)) ×
      (Fin 4 → BitString (2 ^ Nat.clog 2 n))) :
    Protocol (BitString n) (BitString n) (Fin n) :=
  frpuWalk n hn T seed ⟨0, 0, 0⟩

private theorem depth_parityCheck4_le {n : ℕ}
    (masks : Fin 4 → BitString (2 ^ Nat.clog 2 n)) (lo len : ℕ)
    (kEq kNe : Protocol (BitString n) (BitString n) (Fin n)) :
    (parityCheck4 masks lo len kEq kNe).depth ≤ max kEq.depth kNe.depth + 5 := by
  have h := Protocol.depth_aliceSend_le (d := max kNe.depth kEq.depth + 1)
    (msg := parityHash4 masks lo len)
    (cont := fun hA =>
      Protocol.bob (fun y => decide (parityHash4 masks lo len y = hA)) kNe kEq)
    (fun _ => by simp)
  unfold parityCheck4
  omega

private theorem depth_frpuWalk_le {n : ℕ} (hn : 1 ≤ n) :
    ∀ (rem : ℕ) (s : Fin rem → FRPUStepSeed (Nat.clog 2 n)) (st : FRPUState),
      (frpuWalk n hn rem s st).depth ≤ 10 * rem
  | 0, _, _ => by simp [frpuWalk]
  | r + 1, s, st => by
    unfold frpuWalk
    dsimp only
    have hback := depth_frpuWalk_le hn r (Fin.tail s) (st.back (Nat.clog 2 n))
    have hfwd :
        (if st.lvl ≥ Nat.clog 2 n then
            frpuWalk n hn r (Fin.tail s) (st.confSucc (Nat.clog 2 n))
          else
            parityCheck4 (s 0).2 (st.lo (Nat.clog 2 n)) (st.len (Nat.clog 2 n) / 2)
              (frpuWalk n hn r (Fin.tail s) st.rightChild)
              (frpuWalk n hn r (Fin.tail s) st.leftChild)).depth ≤ 10 * r + 5 := by
      split_ifs
      · exact (depth_frpuWalk_le hn r (Fin.tail s) _).trans (by omega)
      · have h1 := depth_frpuWalk_le hn r (Fin.tail s) st.rightChild
        have h2 := depth_frpuWalk_le hn r (Fin.tail s) st.leftChild
        have h3 := depth_parityCheck4_le (s 0).2 (st.lo (Nat.clog 2 n)) (st.len (Nat.clog 2 n) / 2)
          (frpuWalk n hn r (Fin.tail s) st.rightChild)
          (frpuWalk n hn r (Fin.tail s) st.leftChild)
        omega
    refine (depth_parityCheck4_le _ _ _ _ _).trans ?_
    omega

private theorem run_parityCheck4 {n : ℕ}
    (masks : Fin 4 → BitString (2 ^ Nat.clog 2 n)) (lo len : ℕ)
    (kEq kNe : Protocol (BitString n) (BitString n) (Fin n)) (x y : BitString n) :
    (parityCheck4 masks lo len kEq kNe).run x y =
      if parityHash4 masks lo len x = parityHash4 masks lo len y then
        kEq.run x y
      else
        kNe.run x y := by
  rw [parityCheck4, Protocol.run_aliceSend, Protocol.run_bob]
  by_cases h : parityHash4 masks lo len x = parityHash4 masks lo len y
  · simp [h]
  · simp [h, Ne.symm h]

private def intervalDiffers {n : ℕ} (x y : BitString n) (lo len : ℕ) : Prop :=
  ∃ j : Fin (2 ^ Nat.clog 2 n), lo ≤ j.val ∧ j.val < lo + len ∧ padBit x j ≠ padBit y j

private instance instDecidableIntervalDiffers {n : ℕ} (x y : BitString n) (lo len : ℕ) :
    Decidable (intervalDiffers x y lo len) :=
  Fintype.decidableExistsFintype

private theorem parityHash4_eq_of_not_intervalDiffers {n : ℕ}
    (masks : Fin 4 → BitString (2 ^ Nat.clog 2 n)) (lo len : ℕ)
    {x y : BitString n} (h : ¬ intervalDiffers x y lo len) :
    parityHash4 masks lo len x = parityHash4 masks lo len y := by
  funext b
  simp only [parityHash4, parityHash1]
  congr 3
  ext j
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ => ?_, fun ⟨h1, h2, h3, h4⟩ => ?_⟩
  · have hxy : padBit x j = padBit y j := by
      by_contra hne
      exact h ⟨j, h1, h2, hne⟩
    exact ⟨h1, h2, h3, hxy ▸ h4⟩
  · have hxy : padBit x j = padBit y j := by
      by_contra hne
      exact h ⟨j, h1, h2, hne⟩
    exact ⟨h1, h2, h3, hxy.symm ▸ h4⟩

private theorem parityHash1_update_of_padBit_false {n : ℕ}
    (m : BitString (2 ^ Nat.clog 2 n)) (lo len : ℕ) (z : BitString n)
    {j₀ : Fin (2 ^ Nat.clog 2 n)} (hz : padBit z j₀ = false) :
    parityHash1 (Function.update m j₀ (!m j₀)) lo len z = parityHash1 m lo len z := by
  simp only [parityHash1]
  congr 3
  exact Finset.filter_apply_update_of_iff univ (i := j₀)
    (fun j b => lo ≤ j.val ∧ j.val < lo + len ∧ b = true ∧ padBit z j = true) m (!m j₀)
    (by simp [hz])

private theorem parityHash1_update_of_padBit_true {n : ℕ}
    (m : BitString (2 ^ Nat.clog 2 n)) (lo len : ℕ) (z : BitString n)
    {j₀ : Fin (2 ^ Nat.clog 2 n)} (hlo : lo ≤ j₀.val) (hhi : j₀.val < lo + len)
    (hz : padBit z j₀ = true) :
    parityHash1 (Function.update m j₀ (!m j₀)) lo len z = !(parityHash1 m lo len z) := by
  let P (j : Fin (2 ^ Nat.clog 2 n)) (b : Bool) : Prop :=
    lo ≤ j.val ∧ j.val < lo + len ∧ b = true ∧ padBit z j = true
  have hflip (c : ℕ) : ((c + 1) % 2 == 1) = !(c % 2 == 1) := by
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [Nat.add_mod, h]
  simp only [parityHash1]
  cases hm : m j₀
  · rw [Finset.filter_apply_update_of_pos (mem_univ j₀) P m (!false) ⟨hlo, hhi, rfl, hz⟩,
      card_insert_of_notMem (by simp [P, hm]), hflip]
  · rw [← Finset.card_filter_apply_update_of_neg_of_pos (mem_univ j₀) P m (!true)
      (by simp [P]) ⟨hlo, hhi, hm, hz⟩, hflip, Bool.not_not]

private theorem two_mul_card_parityHash1_eq {n : ℕ} (lo len : ℕ)
    {x y : BitString n} (hdiff : intervalDiffers x y lo len) :
    2 * (univ.filter fun m : BitString (2 ^ Nat.clog 2 n) =>
      parityHash1 m lo len x = parityHash1 m lo len y).card =
      Fintype.card (BitString (2 ^ Nat.clog 2 n)) := by
  obtain ⟨j₀, hlo, hhi, hne⟩ := hdiff
  let flip := flipOn ({j₀} : Finset (Fin (2 ^ Nat.clog 2 n)))
  have hflip_iff (m : BitString (2 ^ Nat.clog 2 n)) :
      (parityHash1 (flip m) lo len x = parityHash1 (flip m) lo len y) ↔
        parityHash1 m lo len x ≠ parityHash1 m lo len y := by
    rw [show flip m = Function.update m j₀ (!m j₀) from flipOn_singleton j₀ m]
    cases hx : padBit x j₀ <;> cases hy : padBit y j₀
    · exact absurd (hx.trans hy.symm) hne
    · rw [parityHash1_update_of_padBit_false m lo len x hx,
        parityHash1_update_of_padBit_true m lo len y hlo hhi hy]
      cases parityHash1 m lo len x <;> cases parityHash1 m lo len y <;> decide
    · rw [parityHash1_update_of_padBit_true m lo len x hlo hhi hx,
        parityHash1_update_of_padBit_false m lo len y hy]
      cases parityHash1 m lo len x <;> cases parityHash1 m lo len y <;> decide
    · exact absurd (hx.trans hy.symm) hne
  let P (m : BitString (2 ^ Nat.clog 2 n)) : Prop :=
    parityHash1 m lo len x = parityHash1 m lo len y
  have hcard_eq : (univ.filter P).card = (univ.filter fun m => ¬ P m).card :=
    Finset.card_bij (fun m _ => flip m)
      (fun m hm => mem_filter.mpr
        ⟨mem_univ _, mt (hflip_iff m).mp (not_not.mpr (mem_filter.mp hm).2)⟩)
      (fun _ _ _ _ h => (flipOn_involutive {j₀}).injective h)
      (fun m hm => ⟨flip m, mem_filter.mpr ⟨mem_univ _, (hflip_iff m).mpr (mem_filter.mp hm).2⟩,
        flipOn_flipOn {j₀} m⟩)
  have hsum := Finset.card_filter_add_card_filter_not (s := univ) (p := P)
  rw [card_univ] at hsum
  change 2 * (univ.filter P).card = _
  omega

private theorem sixteen_mul_card_parityHash4_eq {n : ℕ} (lo len : ℕ)
    {x y : BitString n} (hdiff : intervalDiffers x y lo len) :
    16 * (univ.filter fun masks : Fin 4 → BitString (2 ^ Nat.clog 2 n) =>
      parityHash4 masks lo len x = parityHash4 masks lo len y).card =
      Fintype.card (Fin 4 → BitString (2 ^ Nat.clog 2 n)) := by
  let S1 := univ.filter fun m : BitString (2 ^ Nat.clog 2 n) =>
    parityHash1 m lo len x = parityHash1 m lo len y
  have hpi :
      (univ.filter fun masks : Fin 4 → BitString (2 ^ Nat.clog 2 n) =>
        parityHash4 masks lo len x = parityHash4 masks lo len y) =
        Fintype.piFinset (fun _ : Fin 4 => S1) := by
    ext masks
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, S1, parityHash4, funext_iff]
  rw [hpi, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    Fintype.card_pi, prod_const, card_univ, Fintype.card_fin]
  calc
    16 * S1.card ^ 4 = (2 * S1.card) ^ 4 := by ring
    _ = Fintype.card (BitString (2 ^ Nat.clog 2 n)) ^ 4 := by
      rw [two_mul_card_parityHash1_eq lo len hdiff]

private def FRPUState.Valid (t T rem : ℕ) (st : FRPUState) : Prop :=
  st.lvl ≤ t ∧ st.idx < 2 ^ st.lvl ∧ (0 < st.conf → st.lvl = t) ∧
    st.lvl + st.conf + rem ≤ T

private def FRPUState.good {n : ℕ} (x y : BitString n) (st : FRPUState) : Prop :=
  intervalDiffers x y (st.lo (Nat.clog 2 n)) (st.len (Nat.clog 2 n))

private instance instDecidableFRPUStateGood {n : ℕ} (x y : BitString n) (st : FRPUState) :
    Decidable (st.good x y) :=
  instDecidableIntervalDiffers x y _ _

private theorem FRPUState.len_half {t : ℕ} {st : FRPUState} (hlt : st.lvl < t) :
    st.len t / 2 = st.leftChild.len t := by
  have h : t - st.lvl = (t - (st.lvl + 1)) + 1 := by omega
  simp only [FRPUState.len, h, pow_succ]
  exact Nat.mul_div_cancel _ (by decide)

private theorem FRPUState.lo_leftChild {t : ℕ} {st : FRPUState} (hlt : st.lvl < t) :
    st.lo t = st.leftChild.lo t := by
  have h : t - st.lvl = (t - (st.lvl + 1)) + 1 := by omega
  simp only [FRPUState.lo, FRPUState.len, h, pow_succ]
  ring

private def frpuStep {n : ℕ} (x y : BitString n)
    (u : FRPUStepSeed (Nat.clog 2 n)) (st : FRPUState) : FRPUState :=
  let t := Nat.clog 2 n
  if parityHash4 u.1 (st.lo t) (st.len t) x = parityHash4 u.1 (st.lo t) (st.len t) y then
    st.back t
  else if st.lvl ≥ t then
    st.confSucc t
  else if parityHash4 u.2 (st.lo t) (st.len t / 2) x =
      parityHash4 u.2 (st.lo t) (st.len t / 2) y then
    st.rightChild
  else
    st.leftChild

private def frpuFinalState {n : ℕ} (x y : BitString n) :
    (rem : ℕ) → (Fin rem → FRPUStepSeed (Nat.clog 2 n)) → FRPUState → FRPUState
  | 0, _, st => st
  | r + 1, s, st => frpuFinalState x y r (Fin.tail s) (frpuStep x y (s 0) st)

private theorem run_frpuWalk_eq_finalState {n : ℕ} (hn : 1 ≤ n) (x y : BitString n) :
    ∀ (rem : ℕ) (s : Fin rem → FRPUStepSeed (Nat.clog 2 n)) (st : FRPUState),
      (frpuWalk n hn rem s st).run x y =
        ⟨(frpuFinalState x y rem s st).idx % n, Nat.mod_lt _ hn⟩
  | 0, _, _ => rfl
  | r + 1, s, st => by
    unfold frpuWalk
    dsimp only
    rw [run_parityCheck4]
    simp only [frpuFinalState, frpuStep]
    by_cases h1 :
        parityHash4 (s 0).1 (st.lo (Nat.clog 2 n)) (st.len (Nat.clog 2 n)) x =
        parityHash4 (s 0).1 (st.lo (Nat.clog 2 n)) (st.len (Nat.clog 2 n)) y
    · simp only [h1, ↓reduceIte]
      exact run_frpuWalk_eq_finalState hn x y r (Fin.tail s) _
    · simp only [h1, ↓reduceIte]
      by_cases hge : st.lvl ≥ Nat.clog 2 n
      · simp only [hge, ↓reduceIte]
        exact run_frpuWalk_eq_finalState hn x y r (Fin.tail s) _
      · simp only [hge, ↓reduceIte, run_parityCheck4]
        split_ifs <;> exact run_frpuWalk_eq_finalState hn x y r (Fin.tail s) _

private theorem frpuStep_valid {n T r : ℕ} {x y : BitString n}
    (u : FRPUStepSeed (Nat.clog 2 n)) {st : FRPUState}
    (hv : st.Valid (Nat.clog 2 n) T (r + 1)) :
    (frpuStep x y u st).Valid (Nat.clog 2 n) T r := by
  obtain ⟨hlvl, hidx, hconf, hsum⟩ := hv
  unfold frpuStep
  dsimp only
  split_ifs with h1 hge h2
  · unfold FRPUState.back
    split_ifs with hc hpos <;> simp only [FRPUState.Valid]
    · have ht := hconf hc
      exact ⟨le_rfl, ht ▸ hidx, fun _ => trivial, by omega⟩
    · refine ⟨by omega, ?_, fun h => absurd h (Nat.lt_irrefl 0), by omega⟩
      have hpow : 2 ^ st.lvl = 2 * 2 ^ (st.lvl - 1) := by
        have h : st.lvl = (st.lvl - 1) + 1 := by omega
        conv_lhs => rw [h, pow_succ, mul_comm]
      omega
    · exact ⟨Nat.zero_le _, by simp, fun h => absurd h (Nat.lt_irrefl 0), by omega⟩
  · simp only [FRPUState.Valid]
    have ht : st.lvl = Nat.clog 2 n := by omega
    exact ⟨le_rfl, ht ▸ hidx, fun _ => trivial, by omega⟩
  all_goals
    simp only [FRPUState.Valid]
    have hc0 : st.conf = 0 := by
      by_contra hne
      exact hge (le_of_eq (hconf (Nat.pos_of_ne_zero hne)).symm)
    refine ⟨by omega, ?_, fun h => absurd h (Nat.lt_irrefl 0), by omega⟩
    rw [pow_succ, mul_comm]
    omega

private theorem frpuFinalState_valid {n T : ℕ} {x y : BitString n} :
    ∀ (rem : ℕ) (s : Fin rem → FRPUStepSeed (Nat.clog 2 n)) (st : FRPUState),
      st.Valid (Nat.clog 2 n) T rem → (frpuFinalState x y rem s st).Valid (Nat.clog 2 n) T 0
  | 0, _, _, hv => hv
  | r + 1, s, st, hv =>
    frpuFinalState_valid r (Fin.tail s) (frpuStep x y (s 0) st) (frpuStep_valid (s 0) hv)

private def deepestGood {n : ℕ} (x y : BitString n) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | lvl + 1, idx =>
    if intervalDiffers x y (idx * 2 ^ (Nat.clog 2 n - (lvl + 1)))
        (2 ^ (Nat.clog 2 n - (lvl + 1))) then
      lvl + 1
    else
      deepestGood x y lvl (idx / 2)

private theorem deepestGood_le {n : ℕ} (x y : BitString n) :
    ∀ lvl idx, deepestGood x y lvl idx ≤ lvl
  | 0, _ => le_rfl
  | lvl + 1, idx => by
    unfold deepestGood
    split_ifs
    · exact le_rfl
    · exact (deepestGood_le x y lvl (idx / 2)).trans (Nat.le_succ _)

private theorem deepestGood_eq_of_good {n : ℕ} {x y : BitString n} {st : FRPUState}
    (hg : st.good x y) : deepestGood x y st.lvl st.idx = st.lvl := by
  cases h : st.lvl with
  | zero => rfl
  | succ l =>
    unfold deepestGood
    have hg' : intervalDiffers x y (st.idx * 2 ^ (Nat.clog 2 n - (l + 1)))
        (2 ^ (Nat.clog 2 n - (l + 1))) := by
      simpa only [FRPUState.good, FRPUState.lo, FRPUState.len, h] using hg
    simp [hg']

private theorem root_good_of_ne {n : ℕ} {x y : BitString n} (hne : x ≠ y) :
    (FRPUState.mk 0 0 0).good x y := by
  have hex : ∃ i : Fin n, x i ≠ y i := by
    by_contra hall
    apply hne
    funext i
    by_contra hi
    exact hall ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hle⟩, by simp [FRPUState.lo], ?_, ?_⟩
  · simp [FRPUState.lo, FRPUState.len, lt_of_lt_of_le i.isLt hle]
  · simp [padBit, i.isLt, hi]

private theorem parent_good_of_good {n : ℕ} {x y : BitString n} {lvl idx : ℕ}
    (hlvl : lvl ≤ Nat.clog 2 n) (hpos : 0 < lvl)
    (hg : intervalDiffers x y (idx * 2 ^ (Nat.clog 2 n - lvl)) (2 ^ (Nat.clog 2 n - lvl))) :
    intervalDiffers x y
      ((idx / 2) * 2 ^ (Nat.clog 2 n - (lvl - 1))) (2 ^ (Nat.clog 2 n - (lvl - 1))) := by
  obtain ⟨j, hlo, hhi, hne⟩ := hg
  have hpow : 2 ^ (Nat.clog 2 n - (lvl - 1)) = 2 * 2 ^ (Nat.clog 2 n - lvl) := by
    have h : Nat.clog 2 n - (lvl - 1) = (Nat.clog 2 n - lvl) + 1 := by omega
    rw [h, pow_succ, mul_comm]
  refine ⟨j, ?_, ?_, hne⟩
  · rw [hpow, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self idx 2)).trans hlo
  · rw [hpow]
    have h2 : idx + 1 ≤ (idx / 2 + 1) * 2 := by omega
    have h3 : idx * 2 ^ (Nat.clog 2 n - lvl) + 2 ^ (Nat.clog 2 n - lvl) =
        (idx + 1) * 2 ^ (Nat.clog 2 n - lvl) := by ring
    have h4 : (idx / 2) * (2 * 2 ^ (Nat.clog 2 n - lvl)) + 2 * 2 ^ (Nat.clog 2 n - lvl) =
        (idx / 2 + 1) * 2 * 2 ^ (Nat.clog 2 n - lvl) := by ring
    rw [h3] at hhi
    rw [h4]
    exact lt_of_lt_of_le hhi (Nat.mul_le_mul_right _ h2)

private theorem right_child_good_of_left_bad {n : ℕ} {x y : BitString n} {st : FRPUState}
    (hlt : st.lvl < Nat.clog 2 n) (hg : st.good x y) (hleft : ¬ st.leftChild.good x y) :
    st.rightChild.good x y := by
  obtain ⟨j, hlo, hhi, hne⟩ := hg
  set half := 2 ^ (Nat.clog 2 n - (st.lvl + 1))
  have hpow : st.len (Nat.clog 2 n) = 2 * half := by
    have h : Nat.clog 2 n - st.lvl = (Nat.clog 2 n - (st.lvl + 1)) + 1 := by omega
    simp only [FRPUState.len, half, h, pow_succ, mul_comm]
  simp only [FRPUState.lo, hpow] at hlo hhi
  have hge : (2 * st.idx + 1) * half ≤ j.val := by
    by_contra hlt'
    apply hleft
    refine ⟨j, ?_, ?_, hne⟩
    · simp only [FRPUState.lo, FRPUState.len]
      change 2 * st.idx * half ≤ j.val
      have : 2 * st.idx * half = st.idx * (2 * half) := by ring
      omega
    · simp only [FRPUState.lo, FRPUState.len]
      change j.val < 2 * st.idx * half + half
      have : 2 * st.idx * half + half = (2 * st.idx + 1) * half := by ring
      omega
  refine ⟨j, hge, ?_, hne⟩
  simp only [FRPUState.lo, FRPUState.len]
  change j.val < (2 * st.idx + 1) * half + half
  have : (2 * st.idx + 1) * half + half = st.idx * (2 * half) + 2 * half := by ring
  omega

private def frpuDeficit {n : ℕ} (T : ℕ) (x y : BitString n) (st : FRPUState) : ℕ :=
  if st.good x y then
    T - st.lvl - st.conf
  else
    T - 2 * deepestGood x y st.lvl st.idx + st.lvl + st.conf

private theorem bad_lvl_pos_and_deepestGood_step {n : ℕ} {x y : BitString n}
    (hne : x ≠ y) {st : FRPUState} (hidx : st.idx < 2 ^ st.lvl) (hbad : ¬ st.good x y) :
    0 < st.lvl ∧ deepestGood x y st.lvl st.idx = deepestGood x y (st.lvl - 1) (st.idx / 2) := by
  have hpos : 0 < st.lvl := by
    by_contra h0
    have hl0 : st.lvl = 0 := by omega
    have hi0 : st.idx = 0 := by
      rw [hl0, pow_zero] at hidx
      omega
    exact hbad (by simpa only [FRPUState.good, FRPUState.lo, FRPUState.len, hl0, hi0] using
      root_good_of_ne hne)
  refine ⟨hpos, ?_⟩
  obtain ⟨l, hl⟩ : ∃ l, st.lvl = l + 1 := ⟨st.lvl - 1, by omega⟩
  have hbad' : ¬ intervalDiffers x y (st.idx * 2 ^ (Nat.clog 2 n - (l + 1)))
      (2 ^ (Nat.clog 2 n - (l + 1))) := by
    simpa only [FRPUState.good, FRPUState.lo, FRPUState.len, hl] using hbad
  simp only [hl, Nat.add_sub_cancel, deepestGood, hbad', ↓reduceIte]

private theorem frpuDeficit_pos {n T r : ℕ} {x y : BitString n} (hne : x ≠ y)
    {st : FRPUState} (hv : st.Valid (Nat.clog 2 n) T (r + 1)) :
    1 ≤ frpuDeficit T x y st := by
  obtain ⟨hlvl, hidx, _, hsum⟩ := hv
  unfold frpuDeficit
  split_ifs with hg
  · omega
  · have hpos := (bad_lvl_pos_and_deepestGood_step hne hidx hg).1
    have hdg := deepestGood_le x y st.lvl st.idx
    omega

private theorem frpuDeficit_back_of_good {n T r : ℕ} {x y : BitString n} (hne : x ≠ y)
    {st : FRPUState} (hv : st.Valid (Nat.clog 2 n) T (r + 1)) (hg : st.good x y) :
    frpuDeficit T x y (st.back (Nat.clog 2 n)) ≤ frpuDeficit T x y st + 1 := by
  obtain ⟨hlvl, _, hconf, hsum⟩ := hv
  unfold FRPUState.back
  split_ifs with hc hpos
  · have ht : st.lvl = Nat.clog 2 n := hconf hc
    have hg' : (FRPUState.mk (Nat.clog 2 n) st.idx (st.conf - 1)).good x y := by
      simpa only [FRPUState.good, FRPUState.lo, FRPUState.len, ht] using hg
    simp only [frpuDeficit, hg, hg', ↓reduceIte]
    omega
  · have hg' : (FRPUState.mk (st.lvl - 1) (st.idx / 2) 0).good x y :=
      parent_good_of_good hlvl hpos hg
    simp only [frpuDeficit, hg, hg', ↓reduceIte]
    omega
  · have hg' : (FRPUState.mk 0 0 0).good x y := root_good_of_ne hne
    simp only [frpuDeficit, hg, hg', ↓reduceIte]
    omega

private theorem frpuDeficit_back_of_bad {n T r : ℕ} {x y : BitString n} (hne : x ≠ y)
    (hT : 2 * Nat.clog 2 n ≤ T)
    {st : FRPUState} (hv : st.Valid (Nat.clog 2 n) T (r + 1)) (hbad : ¬ st.good x y) :
    frpuDeficit T x y (st.back (Nat.clog 2 n)) + 1 = frpuDeficit T x y st := by
  obtain ⟨hlvl, hidx, hconf, _⟩ := hv
  obtain ⟨hpos, hdg_step⟩ := bad_lvl_pos_and_deepestGood_step hne hidx hbad
  have hdg_le := deepestGood_le x y (st.lvl - 1) (st.idx / 2)
  unfold FRPUState.back
  by_cases hc : 0 < st.conf
  · have ht : st.lvl = Nat.clog 2 n := hconf hc
    have hbad' : ¬ (FRPUState.mk (Nat.clog 2 n) st.idx (st.conf - 1)).good x y := by
      simpa only [FRPUState.good, FRPUState.lo, FRPUState.len, ht] using hbad
    simp only [hc, ↓reduceIte, frpuDeficit, hbad, hbad', ht]
    omega
  · simp only [hc, hpos, ↓reduceIte]
    have hc0 : st.conf = 0 := by omega
    by_cases hpg : (FRPUState.mk (st.lvl - 1) (st.idx / 2) 0).good x y
    · have hdg_eq := deepestGood_eq_of_good hpg
      simp only [frpuDeficit, hbad, hpg, ↓reduceIte, hdg_step, hdg_eq, hc0]
      omega
    · simp only [frpuDeficit, hbad, hpg, ↓reduceIte, hdg_step, hc0]
      omega

private theorem frpuDeficit_child_of_good {n T r : ℕ} {x y : BitString n}
    (hT : 2 * Nat.clog 2 n ≤ T)
    {st : FRPUState} (hv : st.Valid (Nat.clog 2 n) T (r + 1)) (hg : st.good x y)
    (hlt : st.lvl < Nat.clog 2 n) {c : ℕ} (hc : c / 2 = st.idx) :
    ((FRPUState.mk (st.lvl + 1) c 0).good x y →
        frpuDeficit T x y ⟨st.lvl + 1, c, 0⟩ + 1 = frpuDeficit T x y st) ∧
      frpuDeficit T x y ⟨st.lvl + 1, c, 0⟩ ≤ frpuDeficit T x y st + 1 := by
  obtain ⟨hlvl, _, hconf, hsum⟩ := hv
  have hconf0 : st.conf = 0 := by
    by_contra hne
    have := hconf (Nat.pos_of_ne_zero hne)
    omega
  have hdg_st := deepestGood_eq_of_good hg
  constructor
  · intro hcg
    simp only [frpuDeficit, hg, hcg, ↓reduceIte, hconf0]
    omega
  · by_cases hcg : (FRPUState.mk (st.lvl + 1) c 0).good x y
    · simp only [frpuDeficit, hg, hcg, ↓reduceIte, hconf0]
      omega
    · have hdg_c : deepestGood x y (st.lvl + 1) c = st.lvl := by
        unfold deepestGood
        have hcg' : ¬ intervalDiffers x y (c * 2 ^ (Nat.clog 2 n - (st.lvl + 1)))
            (2 ^ (Nat.clog 2 n - (st.lvl + 1))) := hcg
        simp only [hcg', ↓reduceIte, hc, hdg_st]
      simp only [frpuDeficit, hg, hcg, ↓reduceIte, hdg_c, hconf0]
      omega

private theorem two_pow_succ_eq_four_mul {d : ℕ} (hd : 1 ≤ d) :
    2 ^ (d + 1) = 4 * 2 ^ (d - 1) := by
  have h : d + 1 = (d - 1) + 2 := by omega
  rw [h, pow_add]
  ring

/-- Weighted `1/16`–`15/16` sum bound over a `1/16`-fraction collision set `S`. -/
private theorem sixteen_mul_sum_le_of_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : 16 * S.card = Fintype.card α)
    (f : α → ℕ) (scale c₁ c₂ : ℕ)
    (h₁ : ∀ a ∈ S, scale * f a ≤ c₁) (h₂ : ∀ a ∈ Sᶜ, scale * f a ≤ c₂) :
    16 * (scale * ∑ a, f a) ≤ (c₁ + 15 * c₂) * Fintype.card α := by
  have hSc : 16 * Sᶜ.card = 15 * Fintype.card α := by
    have := card_add_card_compl S
    omega
  have hsum₁ : ∑ a ∈ S, scale * f a ≤ S.card * c₁ :=
    (sum_le_sum h₁).trans_eq (by rw [sum_const, smul_eq_mul])
  have hsum₂ : ∑ a ∈ Sᶜ, scale * f a ≤ Sᶜ.card * c₂ :=
    (sum_le_sum h₂).trans_eq (by rw [sum_const, smul_eq_mul])
  calc
    16 * (scale * ∑ a, f a)
      = 16 * (∑ a ∈ S, scale * f a) + 16 * (∑ a ∈ Sᶜ, scale * f a) := by
          rw [← sum_add_sum_compl S, mul_add, mul_sum, mul_sum, mul_add]
    _ ≤ 16 * (S.card * c₁) + 16 * (Sᶜ.card * c₂) :=
          Nat.add_le_add (Nat.mul_le_mul_left 16 hsum₁) (Nat.mul_le_mul_left 16 hsum₂)
    _ = (16 * S.card) * c₁ + (16 * Sᶜ.card) * c₂ := by ring
    _ = Fintype.card α * c₁ + (15 * Fintype.card α) * c₂ := by rw [hS, hSc]
    _ = (c₁ + 15 * c₂) * Fintype.card α := by ring

private theorem one_step_good_inner {n T r : ℕ} {x y : BitString n}
    (hne : x ≠ y) (hT : 2 * Nat.clog 2 n ≤ T) {st : FRPUState}
    (hv : st.Valid (Nat.clog 2 n) T (r + 1)) (hg : st.good x y)
    {m1 : Fin 4 → BitString (2 ^ Nat.clog 2 n)}
    (hne1 : parityHash4 m1 (st.lo (Nat.clog 2 n)) (st.len (Nat.clog 2 n)) x ≠
      parityHash4 m1 (st.lo (Nat.clog 2 n)) (st.len (Nat.clog 2 n)) y) :
    16 * ∑ m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n),
        2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st) ≤
      19 * Fintype.card (Fin 4 → BitString (2 ^ Nat.clog 2 n)) *
        2 ^ (frpuDeficit T x y st - 1) := by
  have hDpos := frpuDeficit_pos hne hv
  set E := frpuDeficit T x y st - 1
  set M4 := Fintype.card (Fin 4 → BitString (2 ^ Nat.clog 2 n))
  have hconst (h : ∀ m2, frpuDeficit T x y (frpuStep x y (m1, m2) st) = E) :
      16 * ∑ m2, 2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st) ≤ 19 * M4 * 2 ^ E := by
    rw [sum_congr rfl (g := fun _ => 2 ^ E) fun m2 _ => congrArg (2 ^ ·) (h m2),
      sum_const, card_univ, smul_eq_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  by_cases hge : st.lvl ≥ Nat.clog 2 n
  · have ht : st.lvl = Nat.clog 2 n := by
      have := hv.1
      omega
    have hgf : (st.confSucc (Nat.clog 2 n)).good x y := by
      simpa only [FRPUState.good, FRPUState.lo, FRPUState.len, ht] using hg
    have hdef : frpuDeficit T x y (st.confSucc (Nat.clog 2 n)) = E := by
      have := hv.2.2.2
      simp only [E, frpuDeficit, hg, hgf, ↓reduceIte, ht]
      omega
    exact hconst fun m2 => by simp only [frpuStep, hne1, hge, ↓reduceIte, hdef]
  · have hlt : st.lvl < Nat.clog 2 n := by omega
    have hright := frpuDeficit_child_of_good hT hv hg hlt (c := 2 * st.idx + 1) (by omega)
    by_cases hlg : st.leftChild.good x y
    · have hleft := frpuDeficit_child_of_good hT hv hg hlt (c := 2 * st.idx) (by omega)
      have hldef : frpuDeficit T x y st.leftChild = E := by
        have h := hleft.1 hlg
        change frpuDeficit T x y st.leftChild + 1 = frpuDeficit T x y st at h
        omega
      have hrdef : 2 ^ frpuDeficit T x y st.rightChild ≤ 4 * 2 ^ E :=
        two_pow_succ_eq_four_mul hDpos ▸ Nat.pow_le_pow_right (by decide) hright.2
      let S2 := univ.filter fun m2 : Fin 4 → BitString (2 ^ Nat.clog 2 n) =>
        parityHash4 m2 (st.lo (Nat.clog 2 n)) (st.len (Nat.clog 2 n) / 2) x =
        parityHash4 m2 (st.lo (Nat.clog 2 n)) (st.len (Nat.clog 2 n) / 2) y
      have hS2 : 16 * S2.card = M4 := sixteen_mul_card_parityHash4_eq _ _
        (by simpa only [FRPUState.good, st.lo_leftChild hlt, st.len_half hlt] using hlg)
      have hbound := sixteen_mul_sum_le_of_card_eq S2 hS2
        (fun m2 => 2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st)) 1 (4 * 2 ^ E) (2 ^ E)
        (fun m2 hm2 => by
          simp only [one_mul, frpuStep, hne1, hge, (mem_filter.mp hm2).2, ↓reduceIte]
          exact hrdef)
        (fun m2 hm2 => by
          have hne2 : parityHash4 m2 (st.lo (Nat.clog 2 n)) (st.len (Nat.clog 2 n) / 2) x ≠
              parityHash4 m2 (st.lo (Nat.clog 2 n)) (st.len (Nat.clog 2 n) / 2) y := by
            simpa only [S2, mem_compl, mem_filter, mem_univ, true_and] using hm2
          simp only [one_mul, frpuStep, hne1, hge, hne2, ↓reduceIte, hldef, le_rfl])
      simpa only [one_mul] using hbound.trans_eq (by ring)
    · have hrdef : frpuDeficit T x y st.rightChild = E := by
        have h := hright.1 (right_child_good_of_left_bad hlt hg hlg)
        change frpuDeficit T x y st.rightChild + 1 = frpuDeficit T x y st at h
        omega
      have hnot2 : ¬ intervalDiffers x y (st.lo (Nat.clog 2 n)) (st.len (Nat.clog 2 n) / 2) := by
        simpa only [FRPUState.good, st.lo_leftChild hlt, st.len_half hlt] using hlg
      exact hconst fun m2 => by
        have heq2 := parityHash4_eq_of_not_intervalDiffers m2 _ _ hnot2
        simp only [frpuStep, hne1, hge, heq2, ↓reduceIte, hrdef]

private theorem one_step_supermartingale {n T r : ℕ} {x y : BitString n}
    (hne : x ≠ y) (hT : 2 * Nat.clog 2 n ≤ T) {st : FRPUState}
    (hv : st.Valid (Nat.clog 2 n) T (r + 1)) :
    16 * ∑ u : FRPUStepSeed (Nat.clog 2 n), 2 ^ frpuDeficit T x y (frpuStep x y u st) ≤
      11 * 2 ^ frpuDeficit T x y st * Fintype.card (FRPUStepSeed (Nat.clog 2 n)) := by
  have hDpos := frpuDeficit_pos hne hv
  set E := frpuDeficit T x y st - 1
  have hpowD : 2 ^ frpuDeficit T x y st = 2 * 2 ^ E := by
    have h : frpuDeficit T x y st = E + 1 := by omega
    rw [h, pow_succ, mul_comm]
  by_cases hg : st.good x y
  · set M4 := Fintype.card (Fin 4 → BitString (2 ^ Nat.clog 2 n))
    have hback_le : 2 ^ frpuDeficit T x y (st.back (Nat.clog 2 n)) ≤ 4 * 2 ^ E :=
      two_pow_succ_eq_four_mul hDpos ▸
        Nat.pow_le_pow_right (by decide) (frpuDeficit_back_of_good hne hv hg)
    let S1 := univ.filter fun m1 : Fin 4 → BitString (2 ^ Nat.clog 2 n) =>
      parityHash4 m1 (st.lo (Nat.clog 2 n)) (st.len (Nat.clog 2 n)) x =
      parityHash4 m1 (st.lo (Nat.clog 2 n)) (st.len (Nat.clog 2 n)) y
    have hS1 : 16 * S1.card = M4 := sixteen_mul_card_parityHash4_eq _ _ hg
    have hbound := sixteen_mul_sum_le_of_card_eq S1 hS1
      (fun m1 => ∑ m2, 2 ^ frpuDeficit T x y (frpuStep x y (m1, m2) st))
      16 (16 * (M4 * (4 * 2 ^ E))) (19 * M4 * 2 ^ E)
      (fun m1 hm1 => Nat.mul_le_mul_left 16 <|
        (sum_le_sum fun m2 _ => by
          simp only [frpuStep, (mem_filter.mp hm1).2, ↓reduceIte]
          exact hback_le).trans_eq (by rw [sum_const, card_univ, smul_eq_mul]))
      (fun m1 hm1 => one_step_good_inner hne hT hv hg (by
        simpa only [S1, mem_compl, mem_filter, mem_univ, true_and] using hm1))
    rw [← Fintype.sum_prod_type (f := fun u : FRPUStepSeed (Nat.clog 2 n) =>
      2 ^ frpuDeficit T x y (frpuStep x y u st))] at hbound
    refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 16)
    calc
      16 * (16 * ∑ u, 2 ^ frpuDeficit T x y (frpuStep x y u st))
        ≤ (16 * (M4 * (4 * 2 ^ E)) + 15 * (19 * M4 * 2 ^ E)) * M4 := hbound
      _ = 349 * (M4 * M4 * 2 ^ E) := by ring
      _ ≤ 352 * (M4 * M4 * 2 ^ E) := Nat.mul_le_mul_right _ (by decide)
      _ = 16 * (11 * (2 * 2 ^ E) * (M4 * M4)) := by ring
      _ = 16 * (11 * 2 ^ frpuDeficit T x y st * Fintype.card (FRPUStepSeed (Nat.clog 2 n))) := by
          rw [hpowD, Fintype.card_prod]
  · have hback_eq : frpuDeficit T x y (st.back (Nat.clog 2 n)) = E := by
      have := frpuDeficit_back_of_bad hne hT hv hg
      omega
    have hsum_bad :
        ∑ u : FRPUStepSeed (Nat.clog 2 n), 2 ^ frpuDeficit T x y (frpuStep x y u st) =
          Fintype.card (FRPUStepSeed (Nat.clog 2 n)) * 2 ^ E := by
      rw [sum_congr rfl (g := fun _ => 2 ^ E) fun ⟨m1, m2⟩ _ => by
        have heq := parityHash4_eq_of_not_intervalDiffers m1 _ _ hg
        simp only [frpuStep, heq, ↓reduceIte, hback_eq], sum_const, card_univ, smul_eq_mul]
    rw [hsum_bad, hpowD]
    calc
      16 * (Fintype.card (FRPUStepSeed (Nat.clog 2 n)) * 2 ^ E)
        = 16 * (2 ^ E * Fintype.card (FRPUStepSeed (Nat.clog 2 n))) := by ring
      _ ≤ 22 * (2 ^ E * Fintype.card (FRPUStepSeed (Nat.clog 2 n))) :=
        Nat.mul_le_mul_right _ (by decide)
      _ = 11 * (2 * 2 ^ E) * Fintype.card (FRPUStepSeed (Nat.clog 2 n)) := by ring

private theorem multi_step_supermartingale {n T : ℕ} {x y : BitString n}
    (hne : x ≠ y) (hT : 2 * Nat.clog 2 n ≤ T) :
    ∀ (rem : ℕ) (st : FRPUState),
      st.Valid (Nat.clog 2 n) T rem →
      16 ^ rem * ∑ s : Fin rem → FRPUStepSeed (Nat.clog 2 n),
          2 ^ frpuDeficit T x y (frpuFinalState x y rem s st) ≤
        11 ^ rem * 2 ^ frpuDeficit T x y st *
          Fintype.card (Fin rem → FRPUStepSeed (Nat.clog 2 n))
  | 0, _, _ => by simp [frpuFinalState]
  | r + 1, st, hv => by
    set t := Nat.clog 2 n
    let e : FRPUStepSeed t × (Fin r → FRPUStepSeed t) ≃ (Fin (r + 1) → FRPUStepSeed t) :=
      Fin.consEquiv (fun _ => FRPUStepSeed t)
    have hsum_split :
        ∑ s : Fin (r + 1) → FRPUStepSeed t,
            2 ^ frpuDeficit T x y (frpuFinalState x y (r + 1) s st) =
          ∑ u : FRPUStepSeed t, ∑ s' : Fin r → FRPUStepSeed t,
            2 ^ frpuDeficit T x y (frpuFinalState x y r s' (frpuStep x y u st)) := by
      rw [← Fintype.sum_equiv e (fun p => 2 ^ frpuDeficit T x y
            (frpuFinalState x y r p.2 (frpuStep x y p.1 st)))
            (fun s => 2 ^ frpuDeficit T x y (frpuFinalState x y (r + 1) s st))
            (fun _ => by simp [e, frpuFinalState]),
          Fintype.sum_prod_type]
    have hcard_split :
        Fintype.card (Fin (r + 1) → FRPUStepSeed t) =
          Fintype.card (FRPUStepSeed t) * Fintype.card (Fin r → FRPUStepSeed t) := by
      rw [← Fintype.card_prod]
      exact (Fintype.card_congr e).symm
    rw [hsum_split, hcard_split, pow_succ, pow_succ]
    calc
      16 ^ r * 16 * ∑ u, ∑ s', 2 ^ frpuDeficit T x y (frpuFinalState x y r s' (frpuStep x y u st))
        = 16 * ∑ u, 16 ^ r * ∑ s',
            2 ^ frpuDeficit T x y (frpuFinalState x y r s' (frpuStep x y u st)) := by
            rw [mul_sum, mul_sum]
            exact sum_congr rfl fun _ _ => by ring
      _ ≤ 16 * ∑ u, 11 ^ r * 2 ^ frpuDeficit T x y (frpuStep x y u st) *
            Fintype.card (Fin r → FRPUStepSeed t) :=
            Nat.mul_le_mul_left 16 (sum_le_sum fun u _ =>
              multi_step_supermartingale hne hT r (frpuStep x y u st) (frpuStep_valid u hv))
      _ = 11 ^ r * Fintype.card (Fin r → FRPUStepSeed t) *
            (16 * ∑ u, 2 ^ frpuDeficit T x y (frpuStep x y u st)) := by
            rw [mul_sum, mul_sum, mul_sum]
            exact sum_congr rfl fun _ _ => by ring
      _ ≤ 11 ^ r * Fintype.card (Fin r → FRPUStepSeed t) *
            (11 * 2 ^ frpuDeficit T x y st * Fintype.card (FRPUStepSeed t)) :=
            Nat.mul_le_mul_left _ (one_step_supermartingale hne hT hv)
      _ = 11 ^ r * 11 * 2 ^ frpuDeficit T x y st *
            (Fintype.card (FRPUStepSeed t) * Fintype.card (Fin r → FRPUStepSeed t)) := by ring

private theorem deficit_ge_of_fail {n T : ℕ} (hn : 1 ≤ n) (hT : 2 * Nat.clog 2 n ≤ T)
    {x y : BitString n} (hne : x ≠ y) {st : FRPUState} (hv : st.Valid (Nat.clog 2 n) T 0)
    (hfail : x ⟨st.idx % n, Nat.mod_lt _ hn⟩ = y ⟨st.idx % n, Nat.mod_lt _ hn⟩) :
    T - Nat.clog 2 n + 1 ≤ frpuDeficit T x y st := by
  obtain ⟨hlvl, hidx, hconf, _⟩ := hv
  unfold frpuDeficit
  split_ifs with hg
  · have hlt : st.lvl < Nat.clog 2 n := by
      by_contra hge
      have ht : st.lvl = Nat.clog 2 n := by omega
      obtain ⟨j, hlo, hhi, hjne⟩ := hg
      have hj : j.val = st.idx := by
        simp only [FRPUState.lo, FRPUState.len, ht, Nat.sub_self, pow_zero, mul_one] at hlo hhi
        omega
      have hjn : j.val < n := by
        by_contra hge'
        exact hjne (by simp [padBit, hge'])
      have hmod : st.idx % n = st.idx := Nat.mod_eq_of_lt (hj ▸ hjn)
      have hfin : (⟨j.val, hjn⟩ : Fin n) = ⟨st.idx % n, Nat.mod_lt _ hn⟩ :=
        Fin.ext (hj.trans hmod.symm)
      exact hjne (by simpa only [padBit, hjn, ↓reduceDIte, hfin] using hfail)
    have hc0 : st.conf = 0 := by
      by_contra hc
      exact Nat.ne_of_lt hlt (hconf (Nat.pos_of_ne_zero hc))
    omega
  · obtain ⟨hpos, hstep⟩ := bad_lvl_pos_and_deepestGood_step hne hidx hg
    have hdg_le := deepestGood_le x y (st.lvl - 1) (st.idx / 2)
    omega

/-- **Worst-case depth bound for `frpuWalkProtocol`:** every `T`-step FRPU noisy binary-search
protocol has depth at most `10 * T` (at most `10` bits per tree-walk step). -/
theorem depth_frpuWalkProtocol_le {n T : ℕ} (hn : 1 ≤ n)
    (s : Fin T → (Fin 4 → BitString (2 ^ Nat.clog 2 n)) ×
      (Fin 4 → BitString (2 ^ Nat.clog 2 n))) :
    (frpuWalkProtocol n T hn s).depth ≤ 10 * T :=
  depth_frpuWalk_le hn T s ⟨0, 0, 0⟩

/-- **Supermartingale failure bound for `frpuWalkProtocol`:** for every horizon
`T ≥ 2 * Nat.clog 2 n` and distinct pair `x ≠ y` in `BitString n`, the failure count of
`frpuWalkProtocol n T hn` weighted by `16 ^ T * 2 ^ (T - Nat.clog 2 n + 1)` is bounded by
`11 ^ T * 2 ^ T` times the number of seeds. -/
theorem frpuWalkProtocol_fail_bound {n T : ℕ} (hn : 1 ≤ n) (hT : 2 * Nat.clog 2 n ≤ T)
    {x y : BitString n} (hne : x ≠ y) :
    16 ^ T * ((univ.filter fun s : Fin T →
      (Fin 4 → BitString (2 ^ Nat.clog 2 n)) × (Fin 4 → BitString (2 ^ Nat.clog 2 n)) =>
        let i := (frpuWalkProtocol n T hn s).run x y
        x i = y i).card * 2 ^ (T - Nat.clog 2 n + 1)) ≤
      11 ^ T * 2 ^ T * Fintype.card (Fin T →
        (Fin 4 → BitString (2 ^ Nat.clog 2 n)) × (Fin 4 → BitString (2 ^ Nat.clog 2 n))) := by
  have hv0 : (FRPUState.mk 0 0 0).Valid (Nat.clog 2 n) T T :=
    ⟨Nat.zero_le _, by simp, fun h => absurd h (Nat.lt_irrefl 0), by simp⟩
  have hmart := multi_step_supermartingale (T := T) hne hT T ⟨0, 0, 0⟩ hv0
  rw [show frpuDeficit T x y ⟨0, 0, 0⟩ = T by simp [frpuDeficit, root_good_of_ne hne]] at hmart
  let F := univ.filter fun s : Fin T → FRPUStepSeed (Nat.clog 2 n) =>
    let i := (frpuWalkProtocol n T hn s).run x y
    x i = y i
  have hmarkov : F.card * 2 ^ (T - Nat.clog 2 n + 1) ≤
      ∑ s : Fin T → FRPUStepSeed (Nat.clog 2 n),
        2 ^ frpuDeficit T x y (frpuFinalState x y T s ⟨0, 0, 0⟩) := by
    calc
      F.card * 2 ^ (T - Nat.clog 2 n + 1) = ∑ _s ∈ F, 2 ^ (T - Nat.clog 2 n + 1) := by simp
      _ ≤ ∑ s ∈ F, 2 ^ frpuDeficit T x y (frpuFinalState x y T s ⟨0, 0, 0⟩) := by
          refine sum_le_sum fun s hs => ?_
          have hfail : x ((frpuWalkProtocol n T hn s).run x y) =
              y ((frpuWalkProtocol n T hn s).run x y) := (mem_filter.mp hs).2
          rw [frpuWalkProtocol, run_frpuWalk_eq_finalState hn x y T s ⟨0, 0, 0⟩] at hfail
          exact Nat.pow_le_pow_right (by decide)
            (deficit_ge_of_fail hn hT hne (frpuFinalState_valid T s ⟨0, 0, 0⟩ hv0) hfail)
      _ ≤ ∑ s : Fin T → FRPUStepSeed (Nat.clog 2 n),
            2 ^ frpuDeficit T x y (frpuFinalState x y T s ⟨0, 0, 0⟩) :=
          sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  exact (Nat.mul_le_mul_left (16 ^ T) hmarkov).trans hmart

end Cslib.Circuits.Boolean
