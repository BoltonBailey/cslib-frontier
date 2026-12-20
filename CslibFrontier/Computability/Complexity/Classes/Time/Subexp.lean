/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Reduction.TruthTableVariants
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Rpow
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Set.Finite.List

/-!
# Closure properties of `NSUBEXP`

Subexponential nondeterministic time (`Cslib.Complexity.NSUBEXP`) is defined as the intersection
`⋂_{ε > 0} NTIME enc (fun n => 2 ^ ⌈n ^ ε⌉)`. Computing the exact certificate length
`2 ^ (⌈n ^ (p / q)⌉ + K)` in unary for a rational exponent `p / q < ε` via
`Turing.MultiTapeTM.ComputableInPolyTime.unary_ceil_rpow` and
`Turing.MultiTapeTM.ComputableInOWithOutput.unary_two_pow`, and running a polynomial-time verifier
on the
guessed certificate, stays within time `2 ^ ⌈n ^ ε⌉` eventually and therefore places the verified
problem in `NTIME enc (fun n => 2 ^ ⌈n ^ ε⌉)`.

Combining this with the linear-time verifier of `Cslib.Complexity.exists_verifier_of_mem_NTIME`
yields the basic closure rules for `NSUBEXP` mirroring those for `NP`:

* `Cslib.Complexity.mem_NSUBEXP_of_guard`: guarding a problem in `NSUBEXP` by a polynomial-time
  Boolean test.
* `Cslib.Complexity.PolyTimeCTTReducible.mem_NSUBEXP` and
  `Cslib.Complexity.PolyTimeReducible.mem_NSUBEXP`: closure under polynomial-time
  conjunctive truth-table and many-one reductions.
* `Cslib.Complexity.mem_NSUBEXP_setOf_exists_mem`: closure under polynomially bounded existential
  quantification over a decoded witness type.
* `Cslib.Complexity.mem_NSUBEXP_of_NP_subexp_witness`: projecting an `NP` witness relation whose
  members admit subexponentially short decoded witnesses places the target problem in `NSUBEXP`.
* `Cslib.Complexity.mem_NSUBEXP_image` and `Cslib.Complexity.compl_image_mem_NSUBEXP`: images and
  complements of images of `NSUBEXP` problems under decoded encodings lie in `NSUBEXP encBits`.

## Main results

* `Cslib.Complexity.eventually_mul_ceil_rpow_add_le_ceil_rpow`: affine bounds on `⌈n ^ α⌉₊` are
  eventually dominated by `⌈n ^ ε⌉₊` for `α < ε` and `0 < ε`.
* `Cslib.Complexity.mem_NSUBEXP_of_guard`: guarded `NSUBEXP` membership.
* `Cslib.Complexity.PolyTimeCTTReducible.mem_NSUBEXP` and
  `Cslib.Complexity.PolyTimeReducible.mem_NSUBEXP`: `NSUBEXP` is closed under polynomial-time
  conjunctive truth-table and many-one reductions.
* `Cslib.Complexity.mem_NSUBEXP_setOf_exists_mem`: `NSUBEXP` is closed under polynomially bounded
  existential quantification.
* `Cslib.Complexity.mem_NSUBEXP_of_NP_subexp_witness`: `NP` relations with subexponential decoded
  witnesses define problems in `NSUBEXP`.
* `Cslib.Complexity.mem_NSUBEXP_image`: images of `NSUBEXP` problems under decoded encodings.
* `Cslib.Complexity.compl_image_mem_NSUBEXP`: complements of images of `NSUBEXP` problems under
  decoded encodings.
-/

public section

namespace Cslib.Complexity

open Filter Turing.MultiTapeTM ComputableInPolyTime

private theorem mul_two_pow_le (k e : ℕ) : k * 2 ^ e ≤ 2 ^ (e + k) := calc
  k * 2 ^ e ≤ 2 ^ k * 2 ^ e := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  _ = 2 ^ (e + k) := by rw [← pow_add, add_comm]

/-- For `α < ε` with `0 < ε`, any affine multiple `M * ⌈n ^ α⌉₊ + K` is eventually at most
`⌈n ^ ε⌉₊`. -/
theorem eventually_mul_ceil_rpow_add_le_ceil_rpow
    {α ε : ℝ} (hαε : α < ε) (hε : 0 < ε) (M K : ℕ) :
    ∀ᶠ n : ℕ in atTop, M * ⌈(n : ℝ) ^ α⌉₊ + K ≤ ⌈(n : ℝ) ^ ε⌉₊ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (Real.eventually_mul_rpow_add_le_rpow hαε hε (M : ℝ) ((M : ℝ) + K))] with n hn
  have hceil := (Nat.ceil_lt_add_one (Real.rpow_nonneg n.cast_nonneg α)).le
  have hle := Nat.le_ceil ((n : ℝ) ^ ε)
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  exact_mod_cast (by nlinarith : (M : ℝ) * ⌈(n : ℝ) ^ α⌉₊ + K ≤ ⌈(n : ℝ) ^ ε⌉₊)

private theorem eventually_poly_mul_two_pow_le_two_pow_ceil_rpow
    {α ε : ℝ} (hα : 0 < α) (hαε : α < ε) (C d M K : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n + 1) ^ d * 2 ^ (M * ⌈(n : ℝ) ^ α⌉₊ + K) ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := by
  filter_upwards [(show PolynomiallyBounded fun n => C * (n + 1) ^ d by
      fun_prop).eventually_le_two_pow_ceil_rpow hα,
    eventually_mul_ceil_rpow_add_le_ceil_rpow hαε (hα.trans hαε) (M + 1) K] with n hpoly hexp
  exact ((Nat.mul_le_mul_right _ hpoly).trans_eq (by
    rw [← pow_add]
    congr 1
    ring)).trans (Nat.pow_le_pow_right two_pos hexp)

/-- Guess-and-verify with certificate length `2 ^ (⌈n ^ (p / q)⌉ + K)` for a rational exponent
`0 < p / q < ε` and a polynomial-time verifier `V`. -/
private theorem setOf_exists_two_pow_ceil_rpow_mem_NTIME
    {α : Type} {enc : α ↪ List Bool} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    {p q : ℕ} (hp : 0 < p) (hq : q ≠ 0) (K : ℕ) {ε : ℝ}
    (hε : (p : ℝ) / q < ε) :
    {a | ∃ w : List Bool,
      w.length = 2 ^ (⌈((enc a).length : ℝ) ^ ((p : ℝ) / q)⌉₊ + K) ∧ V (a, w) = true} ∈
      NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := by
  have hα : (0 : ℝ) < (p : ℝ) / q := by positivity
  let L : α → ℕ := fun a => ⌈((enc a).length : ℝ) ^ ((p : ℝ) / q)⌉₊ + K
  have hL : ComputableInPolyTime L enc encUnary := by
    have _ := (unary_ceil_rpow p q hq).comp (encoding_length enc)
    polytime [L]
  obtain ⟨TL, SL, hTL, -, hLO⟩ := hL.exists_computableInO
  obtain ⟨TV, SV, hTV, -, hVO⟩ := hV.exists_computableInO
  obtain ⟨c₁, d₁, hc₁⟩ := hTL.exists_le
  obtain ⟨c₂, d₂, hc₂⟩ := hTV.exists_le
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((((show PolynomiallyBounded fun n => n + 1 by fun_prop).eventually_le_two_pow_ceil_rpow hα).and
      ((show PolynomiallyBounded fun n => c₁ * (n + 1) ^ d₁ by
        fun_prop).eventually_le_two_pow_ceil_rpow hα)).and
      (eventually_mul_ceil_rpow_add_le_ceil_rpow hε (hα.trans hε)
        (d₂ + 2) ((d₂ + 2) * K + 2 * d₂ + (c₂ + 3))))
  refine setOf_exists_mem_NTIME_of_eventually (M₀ := M₀) (C₀ := 1)
    (ComputableInOWithOutput.unary_two_pow.comp hLO) hVO fun a w hbig hw => ?_
  obtain ⟨⟨hn1, hTL_le⟩, hexp⟩ := hM₀ (enc a).length hbig
  set n := (enc a).length
  set E := L a
  have hpowK : 2 ^ ⌈(n : ℝ) ^ ((p : ℝ) / q)⌉₊ ≤ 2 ^ E :=
    Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have hnE : n + 1 ≤ 2 ^ E := hn1.trans hpowK
  have hdouble : (E + 1) * 2 ^ E ≤ 2 ^ (2 * E) :=
    (Nat.mul_le_mul_right _ E.lt_two_pow_self).trans_eq (by rw [← pow_add, ← two_mul])
  have harg : (encProd enc encBits (a, w)).length + 1 ≤ 2 ^ (E + 2) := by
    have hlen : (encProd enc encBits (a, w)).length + 1 = 2 * (n + 1) + 2 ^ E := by
      enc_len [hw, n, E, L]
    rw [hlen, Nat.pow_add 2 E 2]
    omega
  set B := (d₂ + 2) * E + 2 * d₂
  have hle1 : 2 ^ E ≤ 2 ^ B := Nat.pow_le_pow_right two_pos (by dsimp only [B]; nlinarith)
  have hle2 : 2 ^ (2 * E) ≤ 2 ^ B := Nat.pow_le_pow_right two_pos (by dsimp only [B]; nlinarith)
  have hle3 : 2 ^ (d₂ * (E + 2)) ≤ 2 ^ B :=
    Nat.pow_le_pow_right two_pos (by dsimp only [B]; nlinarith)
  have hTVa : TV (a, w) ≤ c₂ * 2 ^ B :=
    ((hc₂ (a, w)).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left harg d₂).trans_eq (by rw [← pow_mul, mul_comm])))).trans
        (Nat.mul_le_mul_left c₂ hle3)
  have hTLa : TL a ≤ 2 ^ B := ((hc₁ a).trans (hTL_le.trans hpowK)).trans hle1
  have hsum : n + (TL a + (E + 1) * 2 ^ E) + TV (a, w) ≤ (c₂ + 3) * 2 ^ B := by
    have := hdouble.trans hle2
    nlinarith
  have hB_le : B + (c₂ + 3) ≤ ⌈(n : ℝ) ^ ε⌉₊ := by
    dsimp only [B, E, L]
    linarith
  exact ((hsum.trans (mul_two_pow_le (c₂ + 3) B)).trans (Nat.pow_le_pow_right two_pos hB_le)).trans
    (by omega)

/-- Subexponential witness verification with a polynomial-time check over a decoded witness type. -/
private theorem mem_NTIME_two_pow_ceil_rpow_of_check
    {α β : Type} {enc : α ↪ List Bool} {encW : β ↪ List Bool} {A : Set α}
    (D : Decoder encW) {check : α × β → Bool}
    (hcheck : ComputableInPolyTime check (encProd enc encW) encBool)
    (sound : ∀ a b, check (a, b) = true → a ∈ A)
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    (complete_ev : ∃ N₀ : ℕ, ∀ a ∈ A, N₀ ≤ (enc a).length →
      ∃ b, check (a, b) = true ∧ (encW b).length ≤ 2 ^ ⌈((enc a).length : ℝ) ^ δ⌉₊) :
    A ∈ NTIME enc fun n => 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := by
  classical
  obtain ⟨r, hδr, hrε⟩ := exists_rat_btwn hδε
  have hnum_pos : (0 : ℤ) < r.num := Rat.num_pos.mpr (by exact_mod_cast hδ.trans hδr)
  have hpq : ((r.num.toNat : ℝ) / r.den) = (r : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
  obtain ⟨N₀, hN₀⟩ := complete_ev
  have hfin : {a ∈ A | (enc a).length < N₀}.Finite :=
    ((List.finite_length_lt Bool N₀).preimage enc.injective.injOn).subset fun _ ha => ha.2
  obtain ⟨f, hf, hfspec⟩ := mem_P.mp hfin.mem_P
  let V' : α × List Bool → Bool := fun x =>
    if decide ((enc x.1).length < N₀) then f x.1 else witnessVerifier D check x
  have hV' : ComputableInPolyTime V' (encProd enc encBits) encBool := by
    have _ : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
        (encProd enc encBits) encUnary :=
      (encoding_length enc).comp (by polytime)
    polytime [V']
  convert setOf_exists_two_pow_ceil_rpow_mem_NTIME hV' (by omega) r.den_nz 2 (hpq ▸ hrε) using 1
  ext a
  by_cases hbig : N₀ ≤ (enc a).length
  · simp only [V', decide_eq_false (Nat.not_lt.mpr hbig), Bool.false_eq_true, ↓reduceIte,
      Set.mem_ofPred_eq]
    refine ⟨fun ha => ?_, fun ⟨_, _, hw⟩ =>
      let ⟨b, _, _, hcb⟩ := witnessVerifier_eq_true_iff.mp hw; sound a b hcb⟩
    obtain ⟨b, hcb, hlen⟩ := hN₀ a ha hbig
    have hceil : ⌈((enc a).length : ℝ) ^ δ⌉₊ ≤
        ⌈((enc a).length : ℝ) ^ ((r.num.toNat : ℝ) / r.den)⌉₊ := by
      rcases Nat.eq_zero_or_pos (enc a).length with hz | hpos
      · simp [hz, Real.zero_rpow hδ.ne', Real.zero_rpow (hpq.symm ▸ (hδ.trans hδr)).ne']
      · exact Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast hpos) (hpq ▸ hδr.le))
    have hpow : 4 * 2 ^ ⌈((enc a).length : ℝ) ^ δ⌉₊ ≤
        2 ^ (⌈((enc a).length : ℝ) ^ ((r.num.toNat : ℝ) / r.den)⌉₊ + 2) := by
      rw [Nat.pow_add]
      have := Nat.pow_le_pow_right two_pos hceil
      omega
    have hlen' : (delimit (encW b)).length ≤
        2 ^ (⌈((enc a).length : ℝ) ^ ((r.num.toNat : ℝ) / r.den)⌉₊ + 2) := by
      have := Nat.one_le_two_pow (n := ⌈((enc a).length : ℝ) ^ δ⌉₊)
      enc_len
    exact ⟨delimit (encW b) ++
      List.replicate (2 ^ (⌈((enc a).length : ℝ) ^ ((r.num.toNat : ℝ) / r.den)⌉₊ + 2) -
        (delimit (encW b)).length) false,
      by rw [List.length_append, List.length_replicate, Nat.add_sub_cancel' hlen'],
      by simp only [witnessVerifier_delimit_append, hcb]⟩
  · have hlt : (enc a).length < N₀ := Nat.lt_of_not_ge hbig
    simp only [V', decide_eq_true hlt, ↓reduceIte, Set.mem_ofPred_eq]
    exact ⟨fun ha => ⟨List.replicate _ false, List.length_replicate, (hfspec a).mp ⟨ha, hlt⟩⟩,
      fun ⟨_, _, hw⟩ => ((hfspec a).mpr hw).1⟩

/-- Given `B ∈ NSUBEXP encB`, a polynomial size envelope `C * (n + 1) ^ D`, and target `ε > 0`,
produces a rational exponent `1 / q < ε / 2`, an offset `K`, and a polynomial-time verifier `V`
such that every length `L ≥ 2 ^ (⌈n ^ (1 / q)⌉ + K)` verifies every `b` with
`(encB b).length ≤ C * (n + 1) ^ D`. -/
private theorem exists_subexp_verifier_of_poly_bound {β : Type} {encB : β ↪ List Bool}
    {B : Set β} (hB : B ∈ NSUBEXP encB) (C D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q K : ℕ) (_ : q ≠ 0) (V : β × List Bool → Bool),
      ((1 : ℕ) : ℝ) / q < ε / 2 ∧
      ComputableInPolyTime V (encProd encB encBits) encBool ∧
      ∀ b n L, (encB b).length ≤ C * (n + 1) ^ D →
        2 ^ (⌈(n : ℝ) ^ (((1 : ℕ) : ℝ) / q)⌉₊ + K) ≤ L →
        (b ∈ B ↔ ∃ u : List Bool, u.length = L ∧ V (b, u) = true) := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  let q : ℕ := m + 1
  have hq : q ≠ 0 := Nat.succ_ne_zero m
  let δ : ℝ := 1 / (2 * (q : ℝ) * ((D + 1 : ℕ) : ℝ))
  have hδ : 0 < δ := by positivity
  have hDδ : (D : ℝ) * δ < ((1 : ℕ) : ℝ) / q := by
    have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    dsimp only [δ]
    rw [Nat.cast_one, mul_one_div, div_lt_div_iff₀ (by positivity) hq']
    cast_nlinarith
  obtain ⟨V, c, hVO, hVspec⟩ := exists_verifier_of_mem_NTIME (mem_NSUBEXP_iff.mp hB δ hδ)
  let A : ℝ := ((C * 2 ^ D : ℕ) : ℝ) ^ δ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop.eventually
      (Real.eventually_mul_rpow_add_le_rpow hDδ (by positivity) A (1 + (2 * c : ℕ)))).and
      (eventually_ge_atTop 1))
  let K : ℕ := (Finset.range N₀).sup fun n => c * 2 ^ ⌈((C * (n + 1) ^ D : ℕ) : ℝ) ^ δ⌉₊ + c
  have hK (n : ℕ) : c * 2 ^ ⌈((C * (n + 1) ^ D : ℕ) : ℝ) ^ δ⌉₊ + c ≤
      2 ^ (⌈(n : ℝ) ^ (((1 : ℕ) : ℝ) / q)⌉₊ + K) := by
    by_cases hn : N₀ ≤ n
    · obtain ⟨hdom, hn1⟩ := hN₀ n hn
      have hrpow : ((C * (n + 1) ^ D : ℕ) : ℝ) ^ δ ≤ A * (n : ℝ) ^ ((D : ℝ) * δ) := by
        have hbase : ((C * (n + 1) ^ D : ℕ) : ℝ) ≤ ((C * 2 ^ D : ℕ) : ℝ) * (n : ℝ) ^ (D : ℝ) := by
          rw [Real.rpow_natCast]
          have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by cast_linarith
          push_cast
          calc (C : ℝ) * ((n : ℝ) + 1) ^ D ≤ C * (2 * (n : ℝ)) ^ D := by gcongr
            _ = C * 2 ^ D * (n : ℝ) ^ D := by ring
        calc ((C * (n + 1) ^ D : ℕ) : ℝ) ^ δ
            ≤ (((C * 2 ^ D : ℕ) : ℝ) * (n : ℝ) ^ (D : ℝ)) ^ δ := by gcongr
          _ = A * (n : ℝ) ^ ((D : ℝ) * δ) := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul n.cast_nonneg]
      have hexp : ⌈((C * (n + 1) ^ D : ℕ) : ℝ) ^ δ⌉₊ + 2 * c ≤
          ⌈(n : ℝ) ^ (((1 : ℕ) : ℝ) / q)⌉₊ := by
        have hceil :=
          (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg (C * (n + 1) ^ D)) δ)).le
        have hle := Nat.le_ceil ((n : ℝ) ^ (((1 : ℕ) : ℝ) / q))
        exact_mod_cast (by cast_linarith :
          ((⌈((C * (n + 1) ^ D : ℕ) : ℝ) ^ δ⌉₊ + 2 * c : ℕ) : ℝ) ≤
            (⌈(n : ℝ) ^ (((1 : ℕ) : ℝ) / q)⌉₊ : ℝ))
      have h1 : c * 2 ^ ⌈((C * (n + 1) ^ D : ℕ) : ℝ) ^ δ⌉₊ + c ≤
          2 * c * 2 ^ ⌈((C * (n + 1) ^ D : ℕ) : ℝ) ^ δ⌉₊ := by
        nlinarith [Nat.one_le_two_pow (n := ⌈((C * (n + 1) ^ D : ℕ) : ℝ) ^ δ⌉₊)]
      exact (h1.trans (mul_two_pow_le (2 * c) _)).trans
        (Nat.pow_le_pow_right two_pos (hexp.trans (Nat.le_add_right _ _)))
    · have hle : c * 2 ^ ⌈((C * (n + 1) ^ D : ℕ) : ℝ) ^ δ⌉₊ + c ≤ K :=
        Finset.le_sup (f := fun n => c * 2 ^ ⌈((C * (n + 1) ^ D : ℕ) : ℝ) ^ δ⌉₊ + c)
          (Finset.mem_range.mpr (by omega))
      exact (hle.trans Nat.lt_two_pow_self.le).trans
        (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  refine ⟨q, K, hq, V, by simpa [q] using hm,
    hVO.computableInPolyTime (by growth_poly) (by growth_poly), fun b n L hb hL => hVspec b L ?_⟩
  have hceil : ⌈((encB b).length : ℝ) ^ δ⌉₊ ≤ ⌈((C * (n + 1) ^ D : ℕ) : ℝ) ^ δ⌉₊ := by gcongr
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left c (Nat.pow_le_pow_right two_pos hceil)) c).trans
    ((hK n).trans hL)

/-- **Guarded `NSUBEXP` membership.** The members of a problem in `NSUBEXP` that pass a
polynomial-time Boolean test form a problem in `NSUBEXP`. -/
theorem mem_NSUBEXP_of_guard {α : Type} {enc : α ↪ List Bool} {L A : Set α} {c : α → Bool}
    (hc : ComputableInPolyTime c enc encBool) (hA : A ∈ NSUBEXP enc)
    (h : ∀ a, a ∈ L ↔ c a = true ∧ a ∈ A) : L ∈ NSUBEXP enc := by
  rw [mem_NSUBEXP_iff]
  intro ε hε
  obtain ⟨q, K, hq, V, hqε, hV, hVspec⟩ := exists_subexp_verifier_of_poly_bound hA 1 1 hε
  have hV' : ComputableInPolyTime (fun x : α × List Bool => c x.1 && V x)
      (encProd enc encBits) encBool := by fun_prop
  convert setOf_exists_two_pow_ceil_rpow_mem_NTIME (enc := enc) hV' Nat.one_pos hq K
    (hqε.trans (half_lt_self hε)) using 1
  ext a
  simp only [h a, Set.mem_ofPred_eq, Bool.and_eq_true,
    hVspec a (enc a).length _ (by simp) le_rfl]
  exact ⟨fun ⟨hca, u, hu, hVu⟩ => ⟨u, hu, hca, hVu⟩, fun ⟨u, hu, hca, hVu⟩ => ⟨hca, u, hu, hVu⟩⟩

/-- **`NSUBEXP` is closed under polynomial-time conjunctive truth-table reductions.** A certificate
lists one `B`-witness for every query, each of length at least the shared subexponential threshold
for the instance. -/
theorem PolyTimeCTTReducible.mem_NSUBEXP {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {L : Set α} {B : Set β} (h : PolyTimeCTTReducible encA encB L B) (hB : B ∈ NSUBEXP encB) :
    L ∈ NSUBEXP encA := by
  classical
  rw [mem_NSUBEXP_iff]
  intro ε hε
  obtain ⟨r, query, ⟨hr, hquery⟩, hL⟩ := h
  obtain ⟨Cr, Dr, hCr⟩ := hr.polyBounded.exists_le
  obtain ⟨Cq, Dq, hCq⟩ := hquery.polyBounded_length.exists_le
  obtain ⟨CQ, DQ, hCQ⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n => Cq * (2 * n + 1 + Cr * (n + 1) ^ Dr + 1) ^ Dq by fun_prop)
  have hqlen (a : α) (i : ℕ) (hi : i < r a) :
      (encB (query (a, i))).length ≤ CQ * ((encA a).length + 1) ^ DQ :=
    (hCq (a, i)).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by have := hCr a; enc_len) _)).trans (hCQ _))
  obtain ⟨m, K, hm, V, hmε, hV, hVspec⟩ := exists_subexp_verifier_of_poly_bound hB CQ DQ hε
  let E : α → ℕ := fun a => ⌈((encA a).length : ℝ) ^ (((1 : ℕ) : ℝ) / m)⌉₊ + K
  let check : α × List (List Bool) → Bool := fun p =>
    (List.range (r p.1)).all fun i =>
      decide (E p.1 < (p.2.getD i []).length.size) && V (query (p.1, i), p.2.getD i [])
  have hcheck : ComputableInPolyTime check (encProd encA (encList encBits)) encBool := by
    have hE : ComputableInPolyTime E encA encUnary :=
      unary_add' ((unary_ceil_rpow 1 m hm).comp (encoding_length encA)) (.const K)
    have hwi : ComputableInPolyTime (fun p : (α × List (List Bool)) × ℕ => p.1.2.getD p.2 [])
        (encProd (encProd encA (encList encBits)) encUnary) encBits :=
      listGetDWithInput (by polytime) (by polytime) []
    have hsize := binary_size.comp (unary_to_binary.comp ((encoding_length encBits).comp hwi))
    exact allWithInput (by polytime)
      (bool_and' (unary_lt' (hE.comp (by polytime)) hsize) (by polytime))
  have hsound (a : α) (ws : List (List Bool)) (hws : check (a, ws) = true) : a ∈ L :=
    (hL a).mpr fun i hi => by
      simp only [check, List.all_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq] at hws
      exact (hVspec _ _ _ (hqlen a i hi) (Nat.lt_size.mp (hws i hi).1)).mpr ⟨_, rfl, (hws i hi).2⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_poly_mul_two_pow_le_two_pow_ceil_rpow (by positivity) hmε (3 * Cr) Dr 1 K)
  refine mem_NTIME_two_pow_ceil_rpow_of_check (Decoder.list Decoder.bits) hcheck hsound
    (half_pos hε) (half_lt_self hε) ⟨N₀, fun a ha hbig => ?_⟩
  have hall : ∀ i < r a, ∃ u : List Bool, u.length = 2 ^ E a ∧ V (query (a, i), u) = true :=
    fun i hi => (hVspec _ _ _ (hqlen a i hi) le_rfl).mp ((hL a).mp ha i hi)
  let ws := (List.range (r a)).map fun i => if h : i < r a then (hall i h).choose else []
  have hws_len : (encList encBits ws).length ≤ r a * (2 * 2 ^ E a + 1) :=
    length_encList_le_mul encBits (n := r a) (by simp [ws]) fun e he => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      simpa [List.mem_range.mp hi] using (hall i (List.mem_range.mp hi)).choose_spec.1.le
  refine ⟨ws, ?_, ?_⟩
  · simp only [check, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    intro i hi
    obtain ⟨hu, hVu⟩ := (hall i hi).choose_spec
    rw [show ws.getD i [] = (hall i hi).choose by simp [ws, List.getD_eq_getElem?_getD, hi], hu]
    exact ⟨Nat.lt_size.mpr le_rfl, hVu⟩
  · have := Nat.one_le_two_pow (n := E a)
    have hmul : r a * (2 * 2 ^ E a + 1) ≤ 3 * Cr * ((encA a).length + 1) ^ Dr * 2 ^ E a := by
      have := hCr a
      nlinarith
    exact (hws_len.trans hmul).trans (by simpa only [one_mul, E] using hN₀ (encA a).length hbig)

/-- **`NSUBEXP` is closed under polynomially bounded existential quantification.** If
`B ∈ NSUBEXP (encProd enc encW)` and witnesses are parsed by a decoder, the instances `a` with some
`b` of encoded length at most `p (enc a).length` such that `(a, b) ∈ B` form a problem in
`NSUBEXP enc`. -/
theorem mem_NSUBEXP_setOf_exists_mem {α β : Type} {enc : α ↪ List Bool} {encW : β ↪ List Bool}
    (D : Decoder encW) {B : Set (α × β)} (hB : B ∈ NSUBEXP (encProd enc encW))
    (p : Polynomial ℕ) :
    {a | ∃ b, (encW b).length ≤ p.eval (enc a).length ∧ (a, b) ∈ B} ∈ NSUBEXP enc := by
  rw [mem_NSUBEXP_iff]
  intro ε hε
  obtain ⟨C, d, hCd⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n => 2 * n + 1 + p.eval n by fun_prop)
  obtain ⟨m, K, hm, V, hmε, hV, hVspec⟩ := exists_subexp_verifier_of_poly_bound hB C d hε
  let E : α → ℕ := fun a => ⌈((enc a).length : ℝ) ^ (((1 : ℕ) : ℝ) / m)⌉₊ + K
  let check : α × (β × List Bool) → Bool := fun y =>
    decide ((encW y.2.1).length ≤ p.eval (enc y.1).length) &&
      (decide (E y.1 < y.2.2.length.size) && V ((y.1, y.2.1), y.2.2))
  have hcheck : ComputableInPolyTime check (encProd enc (encProd encW encBits)) encBool := by
    have hE : ComputableInPolyTime E enc encUnary := by
      have _ := (unary_ceil_rpow 1 m hm).comp (encoding_length enc)
      polytime [E]
    have hsize : ComputableInPolyTime (fun y : α × (β × List Bool) => y.2.2.length.size)
        (encProd enc (encProd encW encBits)) encUnary :=
      binary_size.comp (unary_to_binary.comp ((encoding_length encBits).comp (by polytime)))
    have _ : ComputableInPolyTime (fun y : α × (β × List Bool) => (encW y.2.1).length)
        (encProd enc (encProd encW encBits)) encUnary :=
      (encoding_length encW).comp (by polytime)
    exact bool_and' (by polytime)
      (bool_and' (unary_lt' (hE.comp (by polytime)) hsize) (by polytime))
  have hpair_le (a : α) (b : β) (hb : (encW b).length ≤ p.eval (enc a).length) :
      (encProd enc encW (a, b)).length ≤ C * ((enc a).length + 1) ^ d :=
    le_trans (by enc_len) (hCd _)
  have hsound (a : α) (y : β × List Bool) (hy : check (a, y) = true) :
      ∃ b, (encW b).length ≤ p.eval (enc a).length ∧ (a, b) ∈ B := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hy
    exact ⟨y.1, hy.1, (hVspec _ _ _ (hpair_le a y.1 hy.1) (Nat.lt_size.mp hy.2.1)).mpr
      ⟨y.2, rfl, hy.2.2⟩⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_poly_mul_two_pow_le_two_pow_ceil_rpow (by positivity) hmε (2 * C + 1) d 1 K)
  refine mem_NTIME_two_pow_ceil_rpow_of_check (D.pair Decoder.bits) hcheck hsound
    (half_pos hε) (half_lt_self hε) ⟨N₀, fun a ⟨b, hb, hB'⟩ hbig => ?_⟩
  obtain ⟨u, hu, hVu⟩ := (hVspec _ _ _ (hpair_le a b hb) le_rfl).mp hB'
  refine ⟨(b, u), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, hu]
    exact ⟨hb, Nat.lt_size.mpr le_rfl, hVu⟩
  · have hlen : (encProd encW encBits (b, u)).length ≤ 2 * p.eval (enc a).length + 1 + 2 ^ E a := by
      enc_len [hu, E]
    have h1 : 2 * p.eval (enc a).length + 1 + 2 ^ E a ≤
        (2 * C + 1) * ((enc a).length + 1) ^ d * 2 ^ E a := by
      have := hCd (enc a).length
      have := Nat.one_le_two_pow (n := E a)
      have : 1 ≤ ((enc a).length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    exact (hlen.trans h1).trans (by simpa only [one_mul, E] using hN₀ (enc a).length hbig)

/-- **`NSUBEXP` projection of an `NP` relation with subexponential witnesses.** If
`B ∈ NP (encProd enc encW)` and witnesses are parsed by a decoder, then `A ∈ NSUBEXP enc` whenever
every witness in `B` certifies membership in `A`, and for every `δ > 0` every sufficiently long
member of `A` has a witness in `B` of encoded length at most `2 ^ ⌈|enc a| ^ δ⌉`. -/
theorem mem_NSUBEXP_of_NP_subexp_witness
    {α β : Type} {enc : α ↪ List Bool} {encW : β ↪ List Bool} {A : Set α}
    (D : Decoder encW) {B : Set (α × β)} (hB : B ∈ NP (encProd enc encW))
    (sound : ∀ a b, (a, b) ∈ B → a ∈ A)
    (complete_ev : ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ a ∈ A, N₀ ≤ (enc a).length →
      ∃ b, (a, b) ∈ B ∧ (encW b).length ≤ 2 ^ ⌈((enc a).length : ℝ) ^ δ⌉₊) :
    A ∈ NSUBEXP enc := by
  rw [mem_NSUBEXP_iff]
  intro ε hε
  obtain ⟨q, V, hV, hspec⟩ := mem_NP.mp hB
  obtain ⟨Cq, dq, hCq⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval q)
  let check : α × (β × List Bool) → Bool := fun y =>
    decide (y.2.2.length = q.eval (encProd enc encW (y.1, y.2.1)).length) && V ((y.1, y.2.1), y.2.2)
  have hcheck : ComputableInPolyTime check (encProd enc (encProd encW encBits)) encBool := by
    have _ : ComputableInPolyTime (fun y : α × (β × List Bool) => y.2.2.length)
        (encProd enc (encProd encW encBits)) encUnary :=
      (encoding_length encBits).comp (by polytime)
    have _ : ComputableInPolyTime (fun y : α × (β × List Bool) =>
        (encProd enc encW (y.1, y.2.1)).length)
        (encProd enc (encProd encW encBits)) encUnary :=
      (encoding_length (encProd enc encW)).comp (by polytime)
    polytime [check]
  have hsound (a : α) (y : β × List Bool) (hy : check (a, y) = true) : a ∈ A := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hy
    exact sound a y.1 ((hspec (a, y.1)).mpr ⟨y.2, hy⟩)
  obtain ⟨N₁, hN₁⟩ := complete_ev (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (((show PolynomiallyBounded fun n => 2 * (n + 1) by
        fun_prop).eventually_le_two_pow_ceil_rpow (ε := ε / 4) (by positivity)).and
      (eventually_mul_ceil_rpow_add_le_ceil_rpow (α := ε / 4) (ε := ε / 2)
        (by linarith) (half_pos hε) (dq + 1) (2 * dq + Cq + 5)))
  refine mem_NTIME_two_pow_ceil_rpow_of_check (D.pair Decoder.bits) hcheck hsound
    (half_pos hε) (half_lt_self hε) ⟨max N₁ N₂, fun a ha hbig => ?_⟩
  obtain ⟨b, hb, hblen⟩ := hN₁ a ha ((le_max_left _ _).trans hbig)
  obtain ⟨u, hu, hVu⟩ := (hspec (a, b)).mp hb
  refine ⟨(b, u), by simp [check, hu, hVu], ?_⟩
  obtain ⟨hn2', hexp⟩ := hN₂ (enc a).length ((le_max_right _ _).trans hbig)
  set E := ⌈((enc a).length : ℝ) ^ (ε / 4)⌉₊
  have hpair : (encProd enc encW (a, b)).length + 1 ≤ 2 ^ (E + 1) := by
    rw [pow_succ]
    enc_len
  have hu_le : u.length ≤ Cq * 2 ^ (dq * (E + 1) + E) :=
    (hu ▸ (hCq _).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left hpair dq).trans_eq (by rw [← pow_mul, mul_comm])))).trans
      (Nat.mul_le_mul_left Cq (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))
  have htot : (encProd encW encBits (b, u)).length ≤ (Cq + 3) * 2 ^ (dq * (E + 1) + E) := by
    have := Nat.one_le_two_pow (n := E)
    have : 2 ^ E ≤ 2 ^ (dq * (E + 1) + E) := Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _)
    rw [length_encProd, encBits_apply]
    nlinarith
  exact htot.trans ((mul_two_pow_le (Cq + 3) _).trans
    (Nat.pow_le_pow_right two_pos
      ((by nlinarith : _ ≤ (dq + 1) * E + (2 * dq + Cq + 5)).trans hexp)))

/-- Unified image and complement-image verifier for `NSUBEXP`: when `pos = true`, accepts valid
encodings of members of `B`; when `pos = false`, accepts non-canonical words immediately and valid
encodings of members of `Bᶜ`. -/
private theorem image_mem_NSUBEXP_aux {β : Type} {encB : β ↪ List Bool} (D : Decoder encB)
    {B : Set β} (pos : Bool) (hB : (if pos then B else Bᶜ) ∈ NSUBEXP encB) :
    (if pos then encB '' B else (encB '' B)ᶜ) ∈ NSUBEXP encBits := by
  rw [mem_NSUBEXP_iff]
  intro ε hε
  obtain ⟨q, K, hq, V, hqε, hV, hVspec⟩ := exists_subexp_verifier_of_poly_bound hB 1 1 hε
  have _ : ComputableInPolyTime (fun x : List Bool × List Bool => D.decode x.1)
      (encProd encBits encBits) encB := D.computableInPolyTime.comp (.fst _ _)
  have _ : ComputableInPolyTime (fun b => encB b) encB encBits := .of_eq fun _ => rfl
  let V' : List Bool × List Bool → Bool := fun x =>
    if pos then decide (encB (D.decode x.1) = x.1) && V (D.decode x.1, x.2)
    else !decide (encB (D.decode x.1) = x.1) || V (D.decode x.1, x.2)
  have hV' : ComputableInPolyTime V' (encProd encBits encBits) encBool := by
    cases pos <;> dsimp only [V'] <;> polytime
  convert setOf_exists_two_pow_ceil_rpow_mem_NTIME (enc := encBits) hV' Nat.one_pos hq K
    (hqε.trans (half_lt_self hε)) using 1
  cases pos <;> ext w
  · simp only [V', Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff, Set.mem_image,
      Set.mem_ofPred_eq, encBits_apply, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_exists, not_and]
    constructor
    · intro hw
      by_cases hcan : encB (D.decode w) = w
      · obtain ⟨u, hu, hVu⟩ := (hVspec (D.decode w) w.length _ (by rw [hcan]; simp) le_rfl).mp
          fun hb => hw (D.decode w) hb hcan
        exact ⟨u, hu, Or.inr hVu⟩
      · exact ⟨List.replicate _ false, List.length_replicate, Or.inl hcan⟩
    · rintro ⟨u, hu, hne | hVu⟩ b hb rfl
      · exact hne (congrArg encB (D.decode_enc b))
      · exact (hVspec b (encB b).length _ (by simp) le_rfl).mpr
          ⟨u, hu, by simpa only [D.decode_enc] using hVu⟩ hb
  · simp only [V', ↓reduceIte, Set.mem_image, Set.mem_ofPred_eq, encBits_apply, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨u, hu, hVu⟩ := (hVspec b (encB b).length _ (by simp) le_rfl).mp hb
      exact ⟨u, hu, congrArg encB (D.decode_enc b), by simpa only [D.decode_enc] using hVu⟩
    · rintro ⟨u, hu, hw, hVu⟩
      exact ⟨D.decode w, (hVspec _ w.length _ (by rw [hw]; simp) le_rfl).mpr ⟨u, hu, hVu⟩, hw⟩

/-- **Images of problems in `NSUBEXP`.** The encodings of the members of a problem in `NSUBEXP`
form a problem in `NSUBEXP` on raw bitstrings, when the encoding has a decoder. -/
theorem mem_NSUBEXP_image {β : Type} {encB : β ↪ List Bool} (D : Decoder encB) {B : Set β}
    (hB : B ∈ NSUBEXP encB) : encB '' B ∈ NSUBEXP encBits :=
  image_mem_NSUBEXP_aux D true hB

/-- **Complements of images of problems in `NSUBEXP`.** If `Bᶜ ∈ NSUBEXP encB` and `encB` has a
decoder, then `(encB '' B)ᶜ ∈ NSUBEXP encBits`: non-canonical words outside the encoding image are
accepted immediately, and valid encodings are checked with the verifier for `Bᶜ`. -/
theorem compl_image_mem_NSUBEXP {β : Type} {encB : β ↪ List Bool} (D : Decoder encB) {B : Set β}
    (hB : Bᶜ ∈ NSUBEXP encB) : (encB '' B)ᶜ ∈ NSUBEXP encBits :=
  image_mem_NSUBEXP_aux D false hB

/-- **`NSUBEXP` is closed under polynomial-time many-one reductions.** -/
theorem PolyTimeReducible.mem_NSUBEXP {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {L : Set α} {B : Set β} (h : PolyTimeReducible encA encB L B)
    (hB : B ∈ NSUBEXP encB) : L ∈ NSUBEXP encA :=
  h.polyTimeCTTReducible.mem_NSUBEXP hB

end Cslib.Complexity
