/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.QPMA
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Verifier
public import CslibFrontier.Computability.MCSP.Basic
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.DerandomizerAgree
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.HardTable
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.ArthurTestSize
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.DerandomizerSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import CslibFrontier.Tactic.EncLen

/-!
# Derandomizing quasi-polynomial Merlin–Arthur with a guessed hard witness

A step after the easy-witness lemma for `NQuasiP`
[Murray and Williams, 2018][MurrayWilliams2018], Lemma 4.1, not that lemma: its derandomization,
after [Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002]. Suppose that
every language in `NQuasiP` has circuits of size `2 ^ (c (log₂ n + 1) ^ κ)` for some `c`, and let
`M` be a quasi-polynomial Merlin–Arthur protocol with advice
(`Cslib.Complexity.EasyWitness.QuasiPoly.QPMA`) and `s₂` a length map with
`n ≤ s₂ n ≤ 2 ^ (log₂ n + 1) ^ k`. There is an exponent `K`, fixed by `M` and `k`, with the
following property. Let `V` be a verifier of a language in `NQuasiP`
(`Cslib.Complexity.EasyWitness.QuasiPolyVerifier`), with witnesses of length `ℓ x`. If for every
`c` some instance `x` has an accepted witness, but none that is the truth table of a function with
at most `2 ^ (c (log₂ |x| + 1) ^ K)` gates, then the language of `M` has circuits of size
`2 ^ (O ((log N) ^ κ))` at both the lengths `N = n` and `N = s₂ n`, for unboundedly many `n`.

A hard `x` of length `m` fixes `n = m + 2`. The language of the derandomizer
`Cslib.Complexity.EasyWitness.QuasiPoly.derandomizer` agrees with the protocol at all lengths `n'`
between `n` and `s₂ n`: Arthur's tests there have `2 ^ (log₂ n' + 1) ^ K₂` gates
(`Cslib.Complexity.EasyWitness.QuasiPoly.exists_test_le`) and at most `2 ^ (log₂ n' + 1) ^ M.k`
coins, with `log₂ n' + 1 ≤ (log₂ m + 2) ^ k + 1`, so the generator needs hardness
`2 ^ ((log₂ m + 1) ^ K)` for an exponent `K` fixed by `M` and `k`, and every table that the check
accepts has it. The language is in `NQuasiP`, hence has circuits of that
size, and fixing the prefix `delimit x ++ delimit (M.advice n')` gives circuits for the
protocol.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.exists_frequently_small_pair_of_hardWitnesses`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time
  vs. probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

open Turing Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Crypto.PRG.NisanWigderson Finset

public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

/-- A polynomially bounded function is at most a power of its argument at every `τ ≥ 2`. -/
private theorem exists_le_pow_of_polynomiallyBounded {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ e : ℕ, ∀ τ : ℕ, 2 ≤ τ → f τ ≤ τ ^ e := by
  obtain ⟨C, d, h⟩ := polynomiallyBounded_iff_le.mp hf
  refine ⟨C + 2 * d, fun τ hτ => (h τ).trans ?_⟩
  calc C * (τ + 1) ^ d ≤ τ ^ C * (τ ^ 2) ^ d :=
        Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hτ C))
          (Nat.pow_le_pow_left (by nlinarith) d)
    _ = τ ^ (C + 2 * d) := by rw [← pow_mul, ← pow_add]

/-- **The seed length is polynomial in `u`.** If the tables have inputs of at most `u ^ B` bits,
the tests have at most `2 ^ u ^ K₂` gates and there are at most `2 ^ u ^ kM` coins, then the seed
length of the generator is at most `u ^ e` for a fixed exponent `e` and all `u ≥ 2`. -/
private theorem exists_seed_exponent (B K₂ kM : ℕ) :
    ∃ e : ℕ, ∀ u : ℕ, 2 ≤ u → ∀ b ℓ m : ℕ, b ≤ u ^ B → ℓ ≤ u ^ K₂ → m ≤ 2 ^ u ^ kM →
      tableSeedLength b (2 ^ ℓ) m ≤ u ^ e := by
  obtain ⟨c₀, hsl⟩ := tableSeedLength_le
  obtain ⟨E, hE⟩ := exists_le_pow_of_polynomiallyBounded
    (f := fun u => c₀ * (u ^ B + (u ^ B + u ^ K₂ + u ^ kM + 2) + 1) ^ 2) (by fun_prop)
  refine ⟨E, fun u hu b ℓ m hb hl hm => (hsl b _ m).trans (le_trans ?_ (hE u hu))⟩
  have hlog : Nat.log 2 (b + 2 ^ ℓ + m + 1) < b + ℓ + u ^ kM + 2 := by
    refine Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) ?_
    have h1 := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right two_pos (show b ≤ b + ℓ + u ^ kM by omega))
    have h2 := Nat.pow_le_pow_right two_pos (show ℓ ≤ b + ℓ + u ^ kM by omega)
    have h3 := hm.trans (Nat.pow_le_pow_right two_pos (show u ^ kM ≤ b + ℓ + u ^ kM by omega))
    rw [pow_add]
    omega
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

/-- **The hardness that the generator needs is at most `2 ^ τ ^ e`** at a length `n` with
`log₂ n + 1 ≤ (τ + 1) ^ k + 1`, for tables on `b ≤ 2 ^ τ` inputs and tests of
`2 ^ (log₂ n + 1) ^ K₂` gates, when `e` bounds the exponent that this costs. -/
private theorem hardness_le (M : QPMA) {cG K₂ k e b τ n : ℕ}
    (hF : ∀ τ : ℕ, 2 ≤ τ →
      cG + (τ + ((τ + 1) ^ k + 1) ^ K₂ + ((τ + 1) ^ k + 1) ^ M.k + 2) * cG ≤ τ ^ e)
    (hτ : 2 ≤ τ) (hb : b ≤ 2 ^ τ) (hn : Nat.log 2 n + 1 ≤ (τ + 1) ^ k + 1) :
    cG * (b + 2 ^ (Nat.log 2 n + 1) ^ K₂ + M.coinLen n + 1) ^ cG ≤ 2 ^ τ ^ e := by
  set E := τ + ((τ + 1) ^ k + 1) ^ K₂ + ((τ + 1) ^ k + 1) ^ M.k
  have h1 := Nat.pow_le_pow_right two_pos ((Nat.pow_le_pow_left hn K₂).trans (by omega : _ ≤ E))
  have h2 := ((Nat.le_add_left _ _).trans (M.len_le n)).trans (Nat.pow_le_pow_right two_pos
    ((Nat.pow_le_pow_left hn M.k).trans (by omega : _ ≤ E)))
  have h3 := hb.trans (Nat.pow_le_pow_right two_pos (by omega : τ ≤ E))
  have hbase : b + 2 ^ (Nat.log 2 n + 1) ^ K₂ + M.coinLen n + 1 ≤ 2 ^ (E + 2) := by
    rw [pow_add]
    have := Nat.one_le_two_pow (n := E)
    omega
  exact (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hbase cG)).trans
    ((by rw [← pow_mul, ← pow_add] : 2 ^ cG * (2 ^ (E + 2)) ^ cG = _).trans_le
      (Nat.pow_le_pow_right two_pos (hF τ hτ)))

/-- **Agreement from `|x| + 2` to `s₂ (|x| + 2)`.** With the budgets of the proof, a long enough
instance `x` of `V` with an accepted witness, but none that is the truth table of a function hard
enough for the generator, makes the derandomizing language agree with `M` on every
`z` with `|x| + 2 ≤ |z| ≤ s₂ (|x| + 2)`, given the advice for `|z|`. -/
private theorem mem_language_iff_of_hardInstance {cG : ℕ} (hfool : TableGeneratorFools cG)
    (M : QPMA) (V : QuasiPolyVerifier) {s₂ : ℕ → ℕ} {k K₂ e eP eΛ B : ℕ}
    (hs₂ : ∀ n, s₂ n ≤ 2 ^ (Nat.log 2 n + 1) ^ k)
    (hTest : ∀ (z : List Bool) (π : Fin (M.proofLen z.length) → Bool), 2 ≤ z.length →
      complexity interpretation (single fun r : BitString (M.coinLen z.length) =>
        M.arthur ⟨z, M.advice z.length, List.ofFn π, List.ofFn r⟩) ≤
        2 ^ (Nat.log 2 z.length + 1) ^ K₂)
    (hF : ∀ τ : ℕ, 2 ≤ τ →
      cG + (τ + ((τ + 1) ^ k + 1) ^ K₂ + ((τ + 1) ^ k + 1) ^ M.k + 2) * cG ≤ τ ^ e)
    (hP : ∀ u : ℕ, 2 ≤ u → ∀ b ℓ m : ℕ, b ≤ u ^ B → ℓ ≤ u ^ K₂ → m ≤ 2 ^ u ^ M.k →
      tableSeedLength b (2 ^ ℓ) m ≤ u ^ eP)
    (heΛ : eP ≤ eΛ) {x y₀ z : List Bool}
    (hB : V.witnessLen x + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) ^ B)
    (hx : 2 ≤ x.length) (hxB : 2 ^ (4 * (B + 1) ^ 2) ≤ x.length)
    (hy₀ : y₀.length = V.witnessLen x) (hVy₀ : V.verify (x, y₀) = true)
    (hxhard : ∀ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
      complexity interpretation (single f) ≤ 2 ^ (Nat.log 2 x.length + 1) ^ e →
      ¬ V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) = true)
    (hz : x.length + 2 ≤ z.length) (hz' : z.length ≤ s₂ (x.length + 2)) :
    Derandomizer.word x (M.advice z.length) z ∈ (derandomizer M V
      (fun n => (Nat.log 2 n + 1) ^ K₂) (fun n => (Nat.log 2 n + 1) ^ eΛ)).language ↔
      z ∈ M.language := by
  -- the lengths: `τ = log₂ |x| + 1 ≤ log₂ |z| + 1 ≤ (τ + 1) ^ k + 1`
  set τ := Nat.log 2 x.length + 1
  have hτ2 : 2 ≤ τ := Nat.succ_le_succ (Nat.le_log_of_pow_le one_lt_two (by omega))
  have hτB : 4 * (B + 1) ^ 2 ≤ τ := (Nat.le_log_of_pow_le one_lt_two hxB).trans (Nat.le_succ _)
  have hclog : Nat.clog 2 (V.witnessLen x) ≤ τ ^ B := Nat.clog_le_of_le_pow (by omega)
  have hτz : τ ≤ Nat.log 2 z.length + 1 := Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hlogz : Nat.log 2 z.length + 1 ≤ (τ + 1) ^ k + 1 :=
    Nat.add_le_add_right ((Nat.log_mono_right (b := 2) (hz'.trans ((hs₂ _).trans
      (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left
        (Nat.add_le_add_right (log_add_two_le x.length) 1) k))))).trans
      (Nat.log_pow one_lt_two _).le) 1
  -- the derandomizer on the word `w` of `z`
  obtain ⟨w, hw⟩ : ∃ w, w = Derandomizer.word x (M.advice z.length) z := ⟨_, rfl⟩
  have hw3 : Derandomizer.adviceOf w = M.advice z.length := by rw [hw, Derandomizer.adviceOf_word]
  have hw1 : undelimit w = x := by rw [hw, Derandomizer.undelimit_word]
  have hw2 : Derandomizer.instOf w = z := by rw [hw, Derandomizer.instOf_word]
  rw [← hw]
  subst hw1 hw2
  set A := derandomizer M V (fun n => (Nat.log 2 n + 1) ^ K₂) (fun n => (Nat.log 2 n + 1) ^ eΛ)
  have htest (π : BitString (A.proofLen w)) (r : BitString (A.coinLen w)) :
      A.test w (List.ofFn π) (List.ofFn r) = M.arthur ⟨Derandomizer.instOf w,
        M.advice (Derandomizer.instOf w).length, List.ofFn π, List.ofFn r⟩ := by
    rw [← hw3]
    rfl
  refine A.mem_language_iff hfool (decide_eq_true hz) ?_ (fun π => ?_)
    (fun T hT hchk => lt_complexity_tableFunction_of_take
      (P := fun t => V.verify (undelimit w, t) = true) (fun f hf => hxhard f (hf.trans ?_)) hT hchk)
    ?_ (fun hzK => ?_) (fun hzK π => ?_)
  · exact (hP _ (hτ2.trans hτz) _ _ _ (hclog.trans (Nat.pow_le_pow_left hτz B)) le_rfl
      ((Nat.le_add_left _ _).trans (M.len_le _))).trans (Nat.pow_le_pow_right (by omega) heΛ)
  · simp only [htest]
    exact hTest _ π (by omega)
  · exact hardness_le M hF hτ2 (hclog.trans ((Nat.pow_le_pow_right (by omega)
      (Nat.le_succ B)).trans (Nat.pow_le_two_pow (by omega) hτB))) hlogz
  · obtain ⟨T, hT, hTy⟩ := exists_take_eq hy₀
    refine ⟨T, hT, ?_⟩
    change V.verify (undelimit w, T.take (V.witnessLen (undelimit w))) = true
    rwa [hTy]
  · obtain ⟨π, hπ⟩ := (M.mem_language_iff _).1 hzK
    exact ⟨π, by simp [Finset.filter_true_of_mem fun r _ => (htest π r).trans (hπ r)]⟩
  · simp only [htest]
    exact M.card_le_of_notMem_language hzK π

/-- Fixing a prefix of at most `5 (n + 1) ^ K'` bits, together with the input, in circuits of size
`2 ^ (c (log₂ N + 1) ^ κ)` leaves circuits of the same shape at length `n`. -/
private theorem complexity_slice_le_two_pow_of_prefix {L M : Language Bool} (pre : List Bool)
    {n c κ K' : ℕ} (h : ∀ x : List Bool, x.length = n → (x ∈ L ↔ pre ++ x ∈ M))
    (hM : M ∈ SIZE fun N => 2 ^ (c * (Nat.log 2 N + 1) ^ κ))
    (hpre : pre.length + n ≤ 5 * (n + 1) ^ K') :
    complexity interpretation (single (L.slice n)) ≤
      2 ^ ((c * (K' + 4) ^ κ + 3) * (Nat.log 2 n + 1) ^ κ) := by
  have h1 := complexity_le_of_append_take M pre le_rfl (f := L.slice n) fun r => by
    rw [Language.slice_eq_true_iff, List.take_of_length_le (by rw [List.length_ofFn])]
    exact h _ List.length_ofFn
  have hlen : pre.length + n ≤ 2 ^ (3 + (Nat.log 2 n + 1) * K') :=
    hpre.trans ((Nat.mul_le_mul (by decide : 5 ≤ 2 ^ 3)
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n) K')).trans_eq
      (by rw [pow_add, pow_mul]))
  have hlog := (Nat.log_mono_right (b := 2) hlen).trans (Nat.log_pow one_lt_two _).le
  have h2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show Nat.log 2 (pre.length + n) + 1 ≤
    (K' + 4) * (Nat.log 2 n + 1) by nlinarith) κ)
  rw [mul_pow, ← mul_assoc] at h2
  have hk := Nat.one_le_pow κ _ (Nat.succ_pos (Nat.log 2 n))
  exact h1.trans (Nat.add_le_two_pow_add_add_one_mul hk
    ((hM _).trans (Nat.pow_le_pow_right two_pos h2)) (Nat.le_two_pow_mul 2 _ hk))

/-- **Derandomizing quasi-polynomial Merlin–Arthur with a guessed hard witness**, a step after
[Murray and Williams, 2018][MurrayWilliams2018], Lemma 4.1, in the manner of
[Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002]. Suppose that every
language in `NQuasiP` has circuits of size `2 ^ (c (log₂ n + 1) ^ κ)` for some `c`. Then for every
quasi-polynomial Merlin–Arthur protocol `M` with advice and every length map `s₂` with
`n ≤ s₂ n ≤ 2 ^ (log₂ n + 1) ^ k` there is an exponent `K` such that the following holds for every
verifier `V` of a language in `NQuasiP`, with witnesses of length `ℓ x`. If for every `c` some `x`
has an accepted witness but no accepted witness that is (the first `ℓ x` bits of) the truth table
of a function with at most `2 ^ (c (log₂ |x| + 1) ^ K)` gates, then for some `C` the language of `M`
has circuits of size `2 ^ (C (log₂ N + 1) ^ κ)` at both the lengths `N = n` and `N = s₂ n`, for
unboundedly many `n`. -/
theorem exists_frequently_small_pair_of_hardWitnesses {κ : ℕ}
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits →
      ∃ c : ℕ, L ∈ SIZE fun n => 2 ^ (c * (Nat.log 2 n + 1) ^ κ))
    (M : QPMA) {s₂ : ℕ → ℕ} {k : ℕ}
    (hs₂ : ∀ n, n ≤ s₂ n ∧ s₂ n ≤ 2 ^ (Nat.log 2 n + 1) ^ k) :
    ∃ K : ℕ, ∀ V : QuasiPolyVerifier,
      (∀ c : ℕ, ∃ x y : List Bool, y.length = V.witnessLen x ∧ V.verify (x, y) = true ∧
        ∀ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
          complexity interpretation (single f) ≤ 2 ^ (c * (Nat.log 2 x.length + 1) ^ K) →
          V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) ≠ true) →
      ∃ C : ℕ, ∀ N₀ : ℕ, ∃ n ≥ N₀,
        complexity interpretation (single (M.language.slice n)) ≤
          2 ^ (C * (Nat.log 2 n + 1) ^ κ) ∧
        complexity interpretation (single (M.language.slice (s₂ n))) ≤
          2 ^ (C * (Nat.log 2 (s₂ n) + 1) ^ κ) := by
  classical
  obtain ⟨K₂, hTest⟩ := exists_test_le M
  obtain ⟨cG, hfool⟩ := exists_tableGenerator_fools
  obtain ⟨e₀, hF⟩ := exists_le_pow_of_polynomiallyBounded (f := fun τ =>
    cG + (τ + ((τ + 1) ^ k + 1) ^ K₂ + ((τ + 1) ^ k + 1) ^ M.k + 2) * cG) (by fun_prop)
  refine ⟨e₀, fun V hfail => ?_⟩
  obtain ⟨B, hB⟩ := V.witnessLen_lt
  obtain ⟨eP, hP⟩ := exists_seed_exponent B K₂ M.k
  set eΛ := eP + K₂ + M.k
  have hlog (e : ℕ) : ComputableInPolyTime (fun n => (Nat.log 2 n + 1) ^ e) encUnary encUnary := by
    have := ComputableInPolyTime.unary_log_two
    fun_prop
  obtain ⟨c', hC'⟩ := hN _ (Derandomizer.language_mem_NQuasiP M V _ _ (hlog K₂) (hlog eΛ)
    (fun _ => Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
    (fun n => ((Nat.le_add_left _ _).trans (M.len_le n)).trans
      (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))))
    (cΛ := 1) fun _ => (one_mul _).ge)
  set K' := max M.k 1
  refine ⟨c' * (K' + 4) ^ κ + 3, fun N₀ => ?_⟩
  obtain ⟨x, ⟨y₀, hy₀, hVy₀⟩, hxlen, hxhard⟩ := V.exists_large_hard
    (s := fun c x => 2 ^ (c * (Nat.log 2 x.length + 1) ^ e₀))
    (fun c x => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))))
    (fun _ _ _ hc => Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hc))
    hfail 1 (max (max N₀ 2) (2 ^ (4 * (B + 1) ^ 2)))
  obtain ⟨⟨hN₀x, hx2⟩, hxB⟩ := max_le_iff.1 hxlen |>.imp max_le_iff.1 id
  have hmain (n : ℕ) (hn : x.length + 2 ≤ n) (hns : n ≤ s₂ (x.length + 2)) :
      complexity interpretation (single (M.language.slice n)) ≤
        2 ^ ((c' * (K' + 4) ^ κ + 3) * (Nat.log 2 n + 1) ^ κ) := by
    have hadv : (M.advice n).length ≤ (n + 1) ^ K' :=
      (M.advice_le n).trans ((Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.log_le_self 2 n) 1) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
    have hn1 : n + 1 ≤ (n + 1) ^ K' := Nat.le_self_pow (by omega) _
    refine complexity_slice_le_two_pow_of_prefix (delimit x ++ delimit (M.advice n))
      (fun z hz => ?_) hC' (by enc_len)
    subst hz
    rw [List.append_assoc]
    exact (mem_language_iff_of_hardInstance hfool M V (fun n => (hs₂ n).2) hTest hF hP
      (by omega) (hB x) hx2 hxB hy₀ hVy₀ (fun f hf => hxhard f (by rwa [one_mul])) hn hns).symm
  exact ⟨x.length + 2, by omega, hmain _ le_rfl (hs₂ _).1, hmain _ (hs₂ _).1 le_rfl⟩

end Cslib.Complexity.EasyWitness.QuasiPoly
