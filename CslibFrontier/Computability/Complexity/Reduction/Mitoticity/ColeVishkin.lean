/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import Batteries.Data.Nat.Bitwise.Lemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.LogStar
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.Bitwise.CommonPrefix
import CslibFrontier.Foundations.Data.Nat.Power

/-!
# Polynomial-time Cole–Vishkin 9-coloring on equal-length orbits

Given a polynomial-time map `f : α → α`, this module colors every vertex `a : α` using at most nine
colors numbered `0`–`8` (`cvColor_lt_nine`) in `2 * Nat.logStar (n + 1) + 1` shifted Cole–Vishkin
rounds. Active vertices—those satisfying the two equal-length edge conditions
`(encA (f a)).length = (encA a).length` and `(encA (f (f a))).length = (encA (f a)).length`—receive
strictly positive colors `1`–`8`, while vertices failing either condition act as sinks with color
`0`. Whenever `f a ≠ a` at an active vertex `a`, `cvColor` assigns `a` and `f a` distinct colors
(`cvColor_ne`).

Shifting active colors by `+ 1` (`1`–`8` vs. sink `0`) adapts the Cole–Vishkin bit-reduction step
([Cole and Vishkin][ColeVishkin1986]) so equal-length sinks remain isolated from active vertices in
`CslibFrontier.Computability.Complexity.Reduction.Mitoticity`, following the coloring construction
of [Glaßer, Pavan, Selman and Zhang][GlasserPavanSelmanZhang2008] (using `cvColor_eq_zero_iff` for
the exact sink boundary).

## Main results

* `Cslib.Complexity.Mitoticity.cvColor`: polynomial-time coloring using at most nine colors numbered
  `0`–`8` (`1`–`8` on active equal-length vertices, `0` on sinks).
* `Cslib.Complexity.Mitoticity.cvColor_lt_nine`, `Cslib.Complexity.Mitoticity.cvColor_ne`:
  color bound `< 9` and edge-local properness whenever `f a ≠ a` at an active vertex.
* `Cslib.Complexity.Mitoticity.cvColor_eq_zero_iff`: exact characterization of sink color `0`.
* `Cslib.Complexity.Mitoticity.computableInPolyTime_cvColor`: polynomial-time computability.

## References

* [R. Cole and U. Vishkin, *Deterministic coin tossing with applications to optimal parallel list
  ranking*][ColeVishkin1986]
* [C. Gla{\ss}er, A. Pavan, A. L. Selman, L. Zhang, *Splitting NP-complete
  sets*][GlasserPavanSelmanZhang2008]
-/

public section

namespace Cslib.Complexity.Mitoticity

open Turing.MultiTapeTM

/-! ### Single-step Cole–Vishkin color reduction -/

/-- One shifted Cole–Vishkin color-reduction step using the highest differing bit
`Nat.log 2 (a ^^^ b)`. Adding `1` keeps outputs strictly positive (distinct from sink color `0`). -/
private def cvStep (a b : ℕ) : ℕ :=
  let i := Nat.log 2 (a ^^^ b)
  2 * i + (if a.testBit i then 1 else 0) + 1

private theorem testBit_log_xor_ne {a b : ℕ} (hab : a ≠ b) :
    a.testBit (Nat.log 2 (a ^^^ b)) ≠ b.testBit (Nat.log 2 (a ^^^ b)) := by
  have hxor : a ^^^ b ≠ 0 := mt Nat.xor_eq_zero_iff.mp hab
  have hbit : (a ^^^ b).testBit (Nat.log 2 (a ^^^ b)) = true := by
    rw [← Nat.log2_eq_log_two]
    exact Nat.testBit_log2 hxor
  rw [Nat.testBit_xor] at hbit
  exact fun heq => by simp [heq] at hbit

private theorem cvStep_ne_zero (a b : ℕ) : cvStep a b ≠ 0 :=
  Nat.succ_ne_zero _

private theorem cvStep_ne_of_ne {a b c : ℕ} (hab : a ≠ b) :
    cvStep a b ≠ cvStep b c := by
  have hto (p : Bool) : (if p = true then 1 else 0) = p.toNat := by cases p <;> rfl
  intro heq
  apply Cslib.ForMathlib.Nat.two_mul_add_testBit_ne (testBit_log_xor_ne hab)
  simpa only [cvStep, hto] using Nat.succ.inj heq

private theorem cvStep_lt_two_mul_add_one {a b m : ℕ} (hm : 0 < m)
    (ha : a < 2 ^ m) (hb : b < 2 ^ m) : cvStep a b < 2 * m + 1 := by
  dsimp only [cvStep]
  by_cases hxor : a ^^^ b = 0
  · rw [hxor, Nat.log_zero_right]
    cases a.testBit 0 <;> simp <;> omega
  · have hlt : a ^^^ b < 2 ^ m := Nat.xor_lt_two_pow ha hb
    have hlog : Nat.log 2 (a ^^^ b) < m := Nat.log_lt_of_lt_pow hxor hlt
    cases a.testBit (Nat.log 2 (a ^^^ b)) <;> simp <;> omega

private theorem cvStep_lt_stepBound {a b B : ℕ} (hB : 2 ≤ B) (ha : a < B) (hb : b < B) :
    cvStep a b < 2 * Nat.clog 2 B + 1 := by
  have hpos : 0 < Nat.clog 2 B := Nat.clog_pos Nat.one_lt_two (by omega)
  have hle : B ≤ 2 ^ Nat.clog 2 B := Nat.le_pow_clog Nat.one_lt_two B
  exact cvStep_lt_two_mul_add_one hpos (ha.trans_le hle) (hb.trans_le hle)

/-! ### Round-count bound via `Nat.logStar` -/

private def cvBound (B : ℕ) : ℕ := 2 * Nat.clog 2 B + 1

private theorem cvBound_mono : Monotone cvBound := fun _ _ h =>
  Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 h)) 1

private theorem cvBound_two_steps (k : ℕ) (hk : 3 ≤ k) :
    cvBound (cvBound (Nat.twoTower (k + 1))) ≤ Nat.twoTower k := by
  have h1 : cvBound (Nat.twoTower (k + 1)) = 2 * Nat.twoTower k + 1 := by
    simp only [cvBound, Nat.twoTower_succ, Nat.clog_pow _ _ Nat.one_lt_two]
  rw [h1]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h4 : 4 ≤ Nat.twoTower j :=
    le_trans (by decide : 4 ≤ Nat.twoTower 2) (Nat.twoTower_monotone (by omega))
  have hpow : 2 * Nat.twoTower (j + 1) + 1 ≤ 2 ^ (Nat.twoTower j + 2) := by
    rw [Nat.twoTower_succ, show Nat.twoTower j + 2 = (Nat.twoTower j + 1) + 1 by omega,
      pow_succ', pow_succ']
    have hpos : 0 < 2 ^ Nat.twoTower j := Nat.pow_pos Nat.two_pos
    omega
  have hclog : Nat.clog 2 (2 * Nat.twoTower (j + 1) + 1) ≤ Nat.twoTower j + 2 :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hpow
  have h5 : 2 * Nat.twoTower j + 5 ≤ Nat.twoTower (j + 1) := by
    rw [Nat.twoTower_succ]
    nlinarith [Nat.sq_le_two_pow h4]
  dsimp only [cvBound]
  omega

private theorem cvBound_iterate_twoTower (k : ℕ) :
    cvBound^[2 * k] (Nat.twoTower (k + 1)) ≤ 16 := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : 3 ≤ k + 1
    · have hstep : cvBound^[2 * (k + 1)] (Nat.twoTower (k + 2)) =
          cvBound^[2 * k] (cvBound (cvBound (Nat.twoTower (k + 2)))) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, Function.iterate_add_apply]
        rfl
      rw [hstep]
      exact (cvBound_mono.iterate (2 * k) (cvBound_two_steps (k + 1) hk)).trans ih
    · have hle : Nat.twoTower (k + 2) ≤ 16 :=
        (Nat.twoTower_monotone (by omega : k + 2 ≤ 3)).trans (by decide : Nat.twoTower 3 ≤ 16)
      have hiter : ∀ r, cvBound^[r] 16 ≤ 16 := fun r =>
        Nat.rec le_rfl (fun _ ihr => (cvBound_mono ihr).trans (by decide : cvBound 16 ≤ 16)) r
      exact (cvBound_mono.iterate _ hle).trans (hiter _)

private def cvRounds (n : ℕ) : ℕ := 2 * Nat.logStar (n + 1) + 1

private theorem cvRounds_succ_le (n : ℕ) : cvRounds n + 1 ≤ 2 * (n + 1) + 2 := by
  unfold cvRounds
  have := Nat.logStar_le_self (n + 1)
  omega

private theorem cvBound_iterate_cvRounds_le_nine (n : ℕ) :
    cvBound^[cvRounds n] (2 ^ (n + 1)) ≤ 9 := by
  have hle : 2 ^ (n + 1) ≤ Nat.twoTower (Nat.logStar (n + 1) + 1) := by
    rw [Nat.twoTower_succ]
    exact Nat.pow_le_pow_right Nat.two_pos (Nat.le_twoTower_logStar (n + 1))
  have hmid : cvBound^[2 * Nat.logStar (n + 1)] (2 ^ (n + 1)) ≤ 16 :=
    (cvBound_mono.iterate _ hle).trans (cvBound_iterate_twoTower _)
  rw [cvRounds, Nat.add_comm, Function.iterate_add_apply]
  exact (cvBound_mono.iterate 1 hmid).trans (by decide : cvBound^[1] 16 ≤ 9)

/-! ### Semantic Cole–Vishkin coloring on equal-length chains -/

section Coloring

variable {α : Type} (encA : α ↪ List Bool) (f : α → α)

private def cvInit (a : α) : ℕ :=
  if (encA (f a)).length = (encA a).length ∧ (encA (f (f a))).length = (encA (f a)).length then
    ofBits (encA a ++ [true])
  else 0

private theorem cvInit_ne_zero_of {a : α}
    (h1 : (encA (f a)).length = (encA a).length)
    (h2 : (encA (f (f a))).length = (encA (f a)).length) :
    cvInit encA f a ≠ 0 := by
  simp only [cvInit, h1, h2, and_self, ↓reduceIte]
  intro h0
  have hbits := bits_ofBits_append_true (encA a)
  rw [h0] at hbits
  exact List.append_ne_nil_of_right_ne_nil _ (by decide) hbits.symm

private theorem cvInit_lt_two_pow (a : α) : cvInit encA f a < 2 ^ ((encA a).length + 1) := by
  unfold cvInit
  split_ifs
  · simpa only [List.length_append, List.length_singleton] using
      ofBits_lt_two_pow (encA a ++ [true])
  · exact Nat.pow_pos Nat.two_pos

private theorem cvInit_ne {a : α} (hne : f a ≠ a)
    (h1 : (encA (f a)).length = (encA a).length)
    (h2 : (encA (f (f a))).length = (encA (f a)).length) :
    cvInit encA f a ≠ cvInit encA f (f a) := by
  by_cases h3 : (encA (f (f (f a)))).length = (encA (f (f a))).length
  · simp only [cvInit, h1, h2, h3, and_self, ↓reduceIte]
    intro heq
    have hbits := congrArg Nat.bits heq
    rw [bits_ofBits_append_true, bits_ofBits_append_true] at hbits
    exact hne (encA.injective (List.append_cancel_right hbits).symm)
  · have hzero : cvInit encA f (f a) = 0 := by simp [cvInit, h3]
    rw [hzero]
    exact cvInit_ne_zero_of encA f h1 h2

private def cvColorAux : ℕ → α → ℕ
  | 0, a => cvInit encA f a
  | r + 1, a =>
    let x := cvColorAux r a
    if x = 0 then 0 else cvStep x (cvColorAux r (f a))

private theorem cvColorAux_eq_zero_of_init_zero (r : ℕ) {a : α} (h0 : cvInit encA f a = 0) :
    cvColorAux encA f r a = 0 := by
  induction r with
  | zero => exact h0
  | succ r ih => simp [cvColorAux, ih]

private theorem cvColorAux_ne_zero (r : ℕ) {a : α}
    (h1 : (encA (f a)).length = (encA a).length)
    (h2 : (encA (f (f a))).length = (encA (f a)).length) :
    cvColorAux encA f r a ≠ 0 := by
  induction r generalizing a with
  | zero => exact cvInit_ne_zero_of encA f h1 h2
  | succ r ih =>
    simp only [cvColorAux, ih h1 h2, ↓reduceIte]
    exact cvStep_ne_zero _ _

private theorem cvColorAux_ne (r : ℕ) {a : α} (hne : f a ≠ a)
    (h1 : (encA (f a)).length = (encA a).length)
    (h2 : (encA (f (f a))).length = (encA (f a)).length) :
    cvColorAux encA f r a ≠ cvColorAux encA f r (f a) := by
  induction r with
  | zero => exact cvInit_ne encA f hne h1 h2
  | succ r ih =>
    have ha0 := cvColorAux_ne_zero encA f r h1 h2
    simp only [cvColorAux, ha0, ↓reduceIte]
    by_cases h3 : (encA (f (f (f a)))).length = (encA (f (f a))).length
    · have hfa0 := cvColorAux_ne_zero encA f r h2 h3
      simp only [hfa0, ↓reduceIte]
      exact cvStep_ne_of_ne ih
    · have hfz : cvColorAux encA f r (f a) = 0 :=
        cvColorAux_eq_zero_of_init_zero encA f r (by simp [cvInit, h3])
      simp only [hfz, ↓reduceIte]
      exact cvStep_ne_zero _ _

private theorem cvColorAux_lt_bound (r : ℕ) {a : α} :
    cvColorAux encA f r a < max 9 (cvBound^[r] (2 ^ ((encA a).length + 1))) := by
  induction r generalizing a with
  | zero => exact (cvInit_lt_two_pow encA f a).trans_le (le_max_right _ _)
  | succ r ih =>
    simp only [cvColorAux]
    split_ifs with h0
    · exact Nat.lt_of_lt_of_le (by decide : 0 < 9) (le_max_left _ _)
    · have hlen : (encA (f a)).length = (encA a).length := by
        by_contra hne
        exact h0 (cvColorAux_eq_zero_of_init_zero encA f r (by simp [cvInit, hne]))
      have hfa := hlen ▸ ih (a := f a)
      have hstep := cvStep_lt_stepBound (le_trans (by decide : 2 ≤ 9) (le_max_left _ _))
        (ih (a := a)) hfa
      rw [Function.iterate_succ_apply']
      refine hstep.trans_le ?_
      rcases le_total 9 (cvBound^[r] (2 ^ ((encA a).length + 1))) with hle | hle
      · rw [max_eq_right hle]
        exact le_max_right _ _
      · rw [max_eq_left hle]
        exact le_trans (by decide : 2 * Nat.clog 2 9 + 1 ≤ 9) (le_max_left _ _)

/-! ### Executable polynomial-time list computation -/

private def cvRowStep (st : α × List ℕ) : α × List ℕ :=
  if (encA (f st.1)).length = (encA st.1).length ∧
      (encA (f (f st.1))).length = (encA (f st.1)).length then
    (f st.1, ofBits (encA st.1 ++ [true]) :: st.2)
  else (st.1, 0 :: st.2)

private def cvRow0 (a : α) : List ℕ :=
  ((cvRowStep encA f)^[cvRounds (encA a).length + 1] (a, [])).2.reverse

private def cvRound (l : List ℕ) : List ℕ :=
  (List.range (l.length - 1)).map fun j =>
    let x := l.getD j 0
    if x = 0 then 0 else cvStep x (l.getD (j + 1) 0)

/-- Assigns each vertex a color numbered `0`–`8` via `2 * Nat.logStar (n + 1) + 1` shifted
Cole–Vishkin rounds: active vertices satisfying `(encA (f a)).length = (encA a).length` and
`(encA (f (f a))).length = (encA (f a)).length` receive positive colors `1`–`8`, while vertices
failing either condition act as sinks with color `0`. -/
def cvColor (a : α) : ℕ :=
  (cvRound^[cvRounds (encA a).length] (cvRow0 encA f a)).headD 0

private theorem cvRowStep_snd (st : α × List ℕ) :
    (cvRowStep encA f st).2 = cvInit encA f st.1 :: st.2 := by
  dsimp only [cvRowStep, cvInit]
  split_ifs <;> rfl

private theorem cvRowStep_basic (a : α) (m : ℕ) :
    let st := (cvRowStep encA f)^[m] (a, [])
    st.2.length = m ∧ (encA st.1).length = (encA a).length ∧
    (∀ x ∈ st.2, x < 2 ^ ((encA a).length + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hlen, hlenv, hlt⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [cvRowStep_snd, List.length_cons, hlen], ?_, fun x hx => ?_⟩
    · dsimp only [cvRowStep]
      split_ifs with h2
      · rw [h2.1, hlenv]
      · exact hlenv
    · rw [cvRowStep_snd] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [← hlenv]
        exact cvInit_lt_two_pow encA f _
      · exact hlt x hx

private theorem cvRowStep_pos (a : α) (m : ℕ)
    (hall : ∀ i < m, (encA (f^[i + 1] a)).length = (encA (f^[i] a)).length ∧
      (encA (f^[i + 2] a)).length = (encA (f^[i + 1] a)).length) :
    ((cvRowStep encA f)^[m] (a, [])).1 = f^[m] a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hvm := ih fun i hi => hall i (Nat.lt_succ_of_lt hi)
    rw [Function.iterate_succ_apply']
    dsimp only [cvRowStep]
    have hm : (encA (f ((cvRowStep encA f)^[m] (a, [])).1)).length =
        (encA ((cvRowStep encA f)^[m] (a, [])).1).length ∧
        (encA (f (f ((cvRowStep encA f)^[m] (a, [])).1))).length =
        (encA (f ((cvRowStep encA f)^[m] (a, [])).1)).length := by
      simpa only [Function.iterate_succ_apply', hvm] using hall m (Nat.lt_succ_self m)
    rw [ite_eq_left hm, hvm, Function.iterate_succ_apply']

private theorem cvRowStep_getD (a : α) (m : ℕ) :
    ∀ j < m,
      (∀ i < j, (encA (f^[i + 1] a)).length = (encA (f^[i] a)).length ∧
        (encA (f^[i + 2] a)).length = (encA (f^[i + 1] a)).length) →
      ((cvRowStep encA f)^[m] (a, [])).2.reverse.getD j 0 = cvInit encA f (f^[j] a) := by
  induction m with
  | zero =>
    intro j hj
    omega
  | succ m ih =>
    intro j hj hall
    have hlen := (cvRowStep_basic encA f a m).1
    rw [Function.iterate_succ_apply', cvRowStep_snd, List.reverse_cons]
    by_cases hjm : j < m
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hlen, hjm]),
        ← List.getD_eq_getElem?_getD]
      exact ih j hjm hall
    · rcases (by omega : j = m) with rfl
      rw [← cvRowStep_pos encA f a j hall]
      simp [List.getD_eq_getElem?_getD, hlen]

private theorem cvRound_length (l : List ℕ) : (cvRound l).length = l.length - 1 := by
  simp [cvRound]

private theorem cvRound_getD {l : List ℕ} {j : ℕ} (hj : j + 1 < l.length) :
    (cvRound l).getD j 0 =
      let x := l.getD j 0
      if x = 0 then 0 else cvStep x (l.getD (j + 1) 0) := by
  simp only [cvRound, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega : j < l.length - 1), Option.map_some, Option.getD_some]

private theorem cvRound_iterate_spec (a : α) (r : ℕ) (hr : r ≤ cvRounds (encA a).length) :
    (cvRound^[r] (cvRow0 encA f a)).length = cvRounds (encA a).length + 1 - r ∧
    ∀ j, j + r ≤ cvRounds (encA a).length →
      (∀ i < j, (encA (f^[i + 1] a)).length = (encA (f^[i] a)).length ∧
        (encA (f^[i + 2] a)).length = (encA (f^[i + 1] a)).length) →
      (cvRound^[r] (cvRow0 encA f a)).getD j 0 = cvColorAux encA f r (f^[j] a) := by
  induction r with
  | zero =>
    have hlen0 : (cvRow0 encA f a).length = cvRounds (encA a).length + 1 := by
      rw [cvRow0, List.length_reverse]
      exact (cvRowStep_basic encA f a (cvRounds (encA a).length + 1)).1
    refine ⟨by simpa using hlen0, fun j hj hall => ?_⟩
    exact cvRowStep_getD encA f a _ j (by omega) hall
  | succ r ih =>
    obtain ⟨hlen, hget⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    refine ⟨?_, fun j hj hall => ?_⟩
    · rw [cvRound_length, hlen]
      omega
    rw [cvRound_getD (by omega), hget j (by omega) hall]
    dsimp only [cvColorAux]
    split_ifs with h0
    · rfl
    · have hgoodj : (encA (f^[j + 1] a)).length = (encA (f^[j] a)).length ∧
          (encA (f^[j + 2] a)).length = (encA (f^[j + 1] a)).length := by
        by_contra hbad
        have hinit0 : cvInit encA f (f^[j] a) = 0 := by
          simpa only [cvInit, Function.iterate_succ_apply'] using ite_eq_right hbad
        exact h0 (cvColorAux_eq_zero_of_init_zero encA f r hinit0)
      have hall' : ∀ i < j + 1, (encA (f^[i + 1] a)).length = (encA (f^[i] a)).length ∧
          (encA (f^[i + 2] a)).length = (encA (f^[i + 1] a)).length := by
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact hall i hi
        · exact hgoodj
      rw [hget (j + 1) (by omega) hall', Function.iterate_succ_apply']

private theorem cvColor_eq (a : α) :
    cvColor encA f a = cvColorAux encA f (cvRounds (encA a).length) a := by
  have h := (cvRound_iterate_spec encA f a (cvRounds (encA a).length) le_rfl).2 0
    (by omega) (fun _ hi => by omega)
  have hhead (l : List ℕ) : l.headD 0 = l.getD 0 0 := by cases l <;> rfl
  simpa only [cvColor, hhead, Function.iterate_zero, id_eq] using h

/-- `cvColor` uses at most nine colors, numbered `0`–`8` (`cvColor encA f a < 9`). -/
theorem cvColor_lt_nine (a : α) : cvColor encA f a < 9 := by
  rw [cvColor_eq]
  have hlt := cvColorAux_lt_bound encA f (cvRounds (encA a).length) (a := a)
  have h9 := cvBound_iterate_cvRounds_le_nine (encA a).length
  omega

/-- Adjacent vertices on an equal-length edge receive distinct colors under `cvColor` whenever
`f a ≠ a` and `a` is active (`(encA (f a)).length = (encA a).length` and
`(encA (f (f a))).length = (encA (f a)).length`). -/
theorem cvColor_ne {a : α} (hne : f a ≠ a)
    (h1 : (encA (f a)).length = (encA a).length)
    (h2 : (encA (f (f a))).length = (encA (f a)).length) :
    cvColor encA f a ≠ cvColor encA f (f a) := by
  rw [cvColor_eq, cvColor_eq, h1]
  exact cvColorAux_ne encA f _ hne h1 h2

/-- `cvColor` assigns color `0` to `a` precisely when `a` is an equal-length sink, i.e., when
either `(encA (f a)).length ≠ (encA a).length` or
`(encA (f (f a))).length ≠ (encA (f a)).length`. -/
theorem cvColor_eq_zero_iff (a : α) :
    cvColor encA f a = 0 ↔
      (encA (f a)).length ≠ (encA a).length ∨
        (encA (f (f a))).length ≠ (encA (f a)).length := by
  rw [cvColor_eq]
  constructor
  · intro h0
    by_contra h
    push Not at h
    exact cvColorAux_ne_zero encA f _ h.1 h.2 h0
  · intro h
    refine cvColorAux_eq_zero_of_init_zero encA f _ ?_
    simp only [cvInit]
    split_ifs with hact
    · exact absurd hact (not_and_or.mpr h)
    · rfl

-- Concrete active-to-sink edge check on an orbit of successive bit lengths `2, 2, 2, 3`:
-- `[false, false] ↦ [false, true] ↦ [true, false] ↦ [true, true, true]`.
-- The first vertex gets a color in `1..8`, while the second gets sink color `0` even though its
-- own outgoing edge preserves length, and the active-to-sink edge is properly colored.
private example :
    let step : List Bool → List Bool
      | [false, false] => [false, true]
      | [false, true] => [true, false]
      | [true, false] => [true, true, true]
      | w => w
    0 < cvColor encBits step [false, false] ∧
      cvColor encBits step [false, false] < 9 ∧
      cvColor encBits step [false, true] = 0 ∧
      cvColor encBits step [false, false] ≠ cvColor encBits step (step [false, false]) := by
  intro step
  have h1 : (encBits (step [false, false])).length = (encBits [false, false]).length := rfl
  have h2 :
      (encBits (step (step [false, false]))).length = (encBits (step [false, false])).length := rfl
  have h3 :
      (encBits (step (step [false, true]))).length ≠ (encBits (step [false, true])).length := by
    dsimp only [step]
    decide
  have hne0 : cvColor encBits step [false, false] ≠ 0 :=
    mt (cvColor_eq_zero_iff encBits step [false, false]).mp
      (not_or.mpr ⟨not_not.mpr h1, not_not.mpr h2⟩)
  have hzero : cvColor encBits step [false, true] = 0 :=
    (cvColor_eq_zero_iff encBits step [false, true]).mpr (Or.inr h3)
  refine ⟨Nat.pos_of_ne_zero hne0, cvColor_lt_nine encBits step [false, false], hzero, ?_⟩
  have hne : step [false, false] ≠ [false, false] := by
    dsimp only [step]
    decide
  exact cvColor_ne encBits step hne h1 h2

/-! ### Polynomial-time certificate for `cvColor` -/

private theorem cvRound_lt_two_pow {m : ℕ} (hm : 3 ≤ m) {l : List ℕ}
    (hl : ∀ x ∈ l, x < 2 ^ m) : ∀ x ∈ cvRound l, x < 2 ^ m := by
  intro x hx
  simp only [cvRound, List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  split_ifs
  · exact Nat.pow_pos Nat.two_pos
  · have hmem (k : ℕ) (hk : k < l.length) : l.getD k 0 < 2 ^ m := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact hl _ (List.getElem_mem hk)
    exact Nat.lt_of_le_of_lt
      (Nat.le_of_lt_succ (cvStep_lt_two_mul_add_one (by omega) (hmem j (by omega))
        (hmem (j + 1) (by omega))))
      (Nat.two_mul_lt_two_pow hm)

private theorem computableInPolyTime_cvStep :
    ComputableInPolyTime (fun p : ℕ × ℕ => cvStep p.1 p.2) (encProd encNat encNat) encNat := by
  have hlog : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.log 2 (p.1 ^^^ p.2))
      (encProd encNat encNat) encUnary :=
    ComputableInPolyTime.binary_log_two.comp .binary_xor
  have hbit : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.testBit (Nat.log 2 (p.1 ^^^ p.2)))
      (encProd encNat encNat) encBool :=
    ComputableInPolyTime.binary_testBit (.fst encNat encNat) hlog
  have htwo : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * Nat.log 2 (p.1 ^^^ p.2))
      (encProd encNat encNat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' htwo (ComputableInPolyTime.ite hbit (.const 1) (.const 0)))
    (.const 1)

private theorem computableInPolyTime_cvRound :
    ComputableInPolyTime cvRound (encList encNat) (encList encNat) := by
  have hpair : ComputableInPolyTime
      (fun p : List ℕ × ℕ => cvStep (p.1.getD p.2 0) (p.1.getD (p.2 + 1) 0))
      (encProd (encList encNat) encUnary) encNat :=
    computableInPolyTime_cvStep.comp (by fun_prop : ComputableInPolyTime
      (fun p : List ℕ × ℕ => (p.1.getD p.2 0, p.1.getD (p.2 + 1) 0)) _ _)
  have hbody : ComputableInPolyTime (fun p : List ℕ × ℕ =>
      if p.1.getD p.2 0 = 0 then 0 else cvStep (p.1.getD p.2 0) (p.1.getD (p.2 + 1) 0))
      (encProd (encList encNat) encUnary) encNat := by fun_prop
  exact ComputableInPolyTime.mapWithInput (by fun_prop) hbody

private theorem computableInPolyTime_cvRounds :
    ComputableInPolyTime (fun a : α => cvRounds (encA a).length) encA encUnary := by
  have hlen : ComputableInPolyTime (fun a : α => (encA a).length + 1) encA encUnary := by
    have := ComputableInPolyTime.encoding_length encA
    fun_prop
  have hls : ComputableInPolyTime (fun a : α => Nat.logStar ((encA a).length + 1)) encA encUnary :=
    ComputableInPolyTime.binary_logStar.comp (ComputableInPolyTime.unary_to_binary.comp hlen)
  unfold cvRounds
  fun_prop

private theorem computableInPolyTime_cvRowStep (hf : ComputableInPolyTime f encA encA) :
    ComputableInPolyTime (cvRowStep encA f)
      (encProd encA (encList encNat)) (encProd encA (encList encNat)) := by
  have hlen : ComputableInPolyTime (fun a : α => (encA a).length) encA encUnary :=
    ComputableInPolyTime.encoding_length encA
  have hofBits : ComputableInPolyTime (fun a : α => ofBits (encA a ++ [true])) encA encNat := by
    have hbits : ComputableInPolyTime (fun a : α => encA a ++ [true]) encA encBits := by
      have : ComputableInPolyTime (fun a : α => encA a) encA encBits := .of_eq fun _ => rfl
      fun_prop
    exact hbits.of_enc_eq fun a => by simp [encNat_apply, bits_ofBits_append_true]
  unfold cvRowStep
  fun_prop

private theorem computableInPolyTime_cvRow0 (hf : ComputableInPolyTime f encA encA) :
    ComputableInPolyTime (cvRow0 encA f) encA (encList encNat) := by
  have hlen : ComputableInPolyTime (fun a : α => (encA a).length) encA encUnary :=
    ComputableInPolyTime.encoding_length encA
  have hrounds := computableInPolyTime_cvRounds encA
  have hbound := (by fun_prop : ComputableInPolyTime (fun a : α => 2 * (encA a).length + 1 +
      (2 * ((encA a).length + 1) + 2) * (2 * ((encA a).length + 1) + 1)) encA encUnary).polyBounded
  have hiter := ComputableInPolyTime.iterate (by fun_prop : ComputableInPolyTime
      (fun a : α => cvRounds (encA a).length + 1) encA encUnary)
    (ComputableInPolyTime.id'.prod (.const []))
    (computableInPolyTime_cvRowStep encA f hf) hbound fun a i hi => by
      have hinv := cvRowStep_basic encA f a i
      have hls := cvRounds_succ_le (encA a).length
      have hlist_len : (encList encNat ((cvRowStep encA f)^[i] (a, [])).2).length ≤
          (2 * ((encA a).length + 1) + 2) * (2 * ((encA a).length + 1) + 1) :=
        length_encList_le_mul encNat (by omega) fun x hx =>
          length_encNat_le_of_lt_two_pow (hinv.2.2 x hx)
      simp only [length_encProd, hinv.2.1]
      omega
  unfold cvRow0
  fun_prop

/-- **`cvColor` is computable in polynomial time.** -/
theorem computableInPolyTime_cvColor (hf : ComputableInPolyTime f encA encA) :
    ComputableInPolyTime (cvColor encA f) encA encNat := by
  have hrow0 := computableInPolyTime_cvRow0 encA f hf
  have hlen : ComputableInPolyTime (fun a : α => (encA a).length) encA encUnary :=
    ComputableInPolyTime.encoding_length encA
  have hbound := (by fun_prop : ComputableInPolyTime (fun a : α =>
      (2 * ((encA a).length + 1) + 2) * (2 * ((encA a).length + 3) + 1)) encA encUnary).polyBounded
  have hiter := ComputableInPolyTime.iterate (computableInPolyTime_cvRounds encA) hrow0
    computableInPolyTime_cvRound hbound fun a i hi => by
      have hlt : ∀ x ∈ cvRound^[i] (cvRow0 encA f a), x < 2 ^ ((encA a).length + 3) := by
        clear hi
        induction i with
        | zero =>
          intro x hx
          exact ((cvRowStep_basic encA f a _).2.2 x (List.mem_reverse.mp hx)).trans_le
            (Nat.pow_le_pow_right Nat.two_pos (by omega))
        | succ i ihi =>
          rw [Function.iterate_succ_apply']
          exact cvRound_lt_two_pow (by omega) ihi
      have hspec := (cvRound_iterate_spec encA f a i hi).1
      have hls := cvRounds_succ_le (encA a).length
      exact length_encList_le_mul encNat (by omega) fun x hx =>
        length_encNat_le_of_lt_two_pow (hlt x hx)
  unfold cvColor
  fun_prop

end Coloring

end Cslib.Complexity.Mitoticity
