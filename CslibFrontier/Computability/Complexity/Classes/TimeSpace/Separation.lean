/-
Copyright (c) 2026 Karn Seth, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicPolynomial
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Slowdown
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Speedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Input
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential `MultiTapeTM` time–space lower bounds for nondeterministic linear time

Combines the virtual-run alternating speedup (`Cslib.Complexity.mem_SigmaTwoTIME_of_virtualRun`),
the `Σ₂TIME` slowdown (`Cslib.Complexity.SigmaTwoTIME_succ_pow_subset_NTIME_succ_pow`), and the
polynomial `NTIME` hierarchy (`Cslib.Complexity.NTIME_succ_pow_ssubset_NTIME_succ_pow`) as an
intermediate sequential binary multi-tape Turing machine (`Cslib.Complexity.TISP`) step toward
the random-access TM time–space lower bounds of [AroraBarak09] §5.4, [Fortnow2000], and
[LiptonViglas1999] (whose random-access `TISP` objective remains open in #2896):

**Model scope & literature comparison (`MultiTapeTM` vs. random-access `TISP`):** The cited
time–space lower bounds ([AroraBarak09] §5.4, [Fortnow2000], [LiptonViglas1999],
[FortnowLiptonVanMelkebeekViglas2005]) are proved on **random-access** Turing machines (indexed
input access). Here `Cslib.Complexity.TISP` models sequential binary **multi-tape Turing
machines** (`MultiTapeTM`) with a single-head sequential read-only input tape, for which sequential
time–space is a strictly weaker lower-bound model, so a `MultiTapeTM` lower bound does not imply
the random-access lower bound (which remains open in #2896).
Moreover, for sequential single-head read-only input tapes (`MultiTapeTM`), elementary
crossing-sequence arguments (Cobham; e.g., on `PALINDROME ∈ DTIME(n) ⊆ NTIME(n)`) already yield
`T · S = Ω(n²)` (subsuming all exponents `< 2`), so the `(6/5, 1/5)` and `√2 - ε` corollaries
below are formalized as intermediate sequential `MultiTapeTM` alternation-trading steps rather
than the cited random-access TM theorems or frontier sequential-input lower bounds.

1. **Virtual-padding speedup (`NTIME_succ_pow_subset_SigmaTwoTIME_of_NTIME_id_subset_TISP`):**
   if `NTIME(n) ⊆ TISP(t, s)` with `t(m) = O(m ^ (p / q))` and `s(m) = O(m ^ (r / q))`, any
   `A ∈ NTIME((n + 1) ^ k)` reduces via its padded-certificate language `B_A ∈ NTIME(n)` to a
   virtual run on `frame y ++ replicate (c * (|y| + 1) ^ k + c) false` without materializing the
   padding, giving `NTIME((n + 1) ^ k) ⊆ Σ₂TIME((n + 1) ^ a)` whenever
   `k * p + 2 * max (k * r) (2 * q) ≤ 2 * q * a`.
2. **Polynomial & real-exponent tradeoffs (`NTIME_id_not_subset_TISP_of_mul_add_lt`,
   `NTIME_id_not_subset_TISP_rpow`):** whenever `α + 2 * β < 2` and `α * (α + 2 * β) < 2` (`β ≥ 0`),
   composing virtual-padding speedup with `Σ₂TIME` slowdown collapses `NTIME((n + 1) ^ k)` into a
   strictly smaller degree `b < k`, yielding `NTIME(n) ⊄ TISP(⌊n ^ α⌋₊, ⌊n ^ β⌋₊)`.
3. **Sequential `MultiTapeTM` alternation-trading steps (not the random-access TM theorems;
   #2896):** `NTIME(n) ⊄ TISP(n^{6/5}, n^{1/5})` (a step after [AroraBarak09], §5.4;
   [Fortnow2000]) and `NTIME(n) ⊄ TISP(n^{√2 - ε}, s(n))` for small polynomial or arbitrary
   polylogarithmic space (steps after [LiptonViglas1999]), on sequential `MultiTapeTM` rather than
   random-access TMs.

**Exponent region note:** Because `Speedup` proves
`TISP(t, s) ⊆ Σ₂TIME(√t · (s + n log² n + log² t))` rather than `√(t · s)`, the general tradeoff
here is `α + 2 * β < 2 ∧ α * (α + 2 * β) < 2` rather than the golden-ratio bound `φ ≈ 1.618` of
[FortnowLiptonVanMelkebeekViglas2005]; both `(6/5, 1/5)` and `√2 - ε` lie strictly inside this
region.

## Main results

* `Cslib.Complexity.NTIME_succ_pow_subset_SigmaTwoTIME_of_NTIME_id_subset_TISP`: virtual-padding
  time–space speedup from `NTIME(n) ⊆ TISP(t, s)`.
* `Cslib.Complexity.NTIME_id_not_subset_DTIME_of_speedup`: a speedup of padded nondeterministic
  time rules out a fast deterministic simulation of nondeterministic linear time.
* `Cslib.Complexity.NTIME_id_not_subset_TISP_of_mul_add_lt`: general rational-exponent time–space
  lower bound for `NTIME encBits id`.
* `Cslib.Complexity.exists_nat_bounds_of_rpow`: real exponents of the region reduce to rational
  ones.
* `Cslib.Complexity.NTIME_id_not_subset_TISP_rpow`: real-exponent form for `α * (α + 2 * β) < 2`.
* `Cslib.Complexity.NTIME_id_not_subset_TISP_sequentialMultiTape_six_fifths`: sequential
  `MultiTapeTM` step (`NTIME(n) ⊄ TISP(n^{1.2}, n^{0.2})`, after [AroraBarak09] §5.4 /
  [Fortnow2000]; not the random-access TM theorem, #2896).
* `Cslib.Complexity.NTIME_id_not_subset_TISP_sequentialMultiTape_sqrt_two_sub`,
  `Cslib.Complexity.NTIME_id_not_subset_TISP_sequentialMultiTape_sqrt_two_sub_polylog`: sequential
  `MultiTapeTM` steps (`n^(√2 - ε)` with small polynomial and polylogarithmic space, after
  [LiptonViglas1999]; not the random-access TM theorems, #2896).

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 5.4][AroraBarak09]
* [L. Fortnow, *Time-space tradeoffs for satisfiability*][Fortnow2000]
* [L. Fortnow, R. Lipton, D. van Melkebeek, A. Viglas, *Time-space lower bounds for
  satisfiability*][FortnowLiptonVanMelkebeekViglas2005]
* [R. J. Lipton, A. Viglas, *On the complexity of SAT*][LiptonViglas1999]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal Filter

/-! ### Virtual padding oracle and arithmetic helpers -/

/-- Parameter `(mapped frame y, (|frame y|, |frame y| + padLen))` for a virtually padded word. -/
private abbrev VPadParam := List ℕ × (ℕ × ℕ)

private abbrev encVPadParam : VPadParam ↪ List Bool :=
  encProd (encList encUnary) (encProd encNat encNat)

/-- Virtual input oracle for `frame y ++ List.replicate padLen false`. -/
private def vPadLook (x : VPadParam × ℕ) : Option ℕ :=
  if decide (x.2 ≤ x.1.2.1) then
    inputSymbol x.1.1 x.2
  else if decide (x.2 ≤ x.1.2.2) then
    some (eBit false)
  else
    none

private lemma vPadLook_eq_inputSymbol (y : List Bool) (padLen q : ℕ) :
    vPadLook (((delimit y).map eBit, ((delimit y).length, (delimit y).length + padLen)), q) =
      inputSymbol ((delimit y ++ List.replicate padLen false).map eBit) q := by
  rcases q with _ | q
  · simp [vPadLook, inputSymbol]
  · simp only [vPadLook, inputSymbol, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      List.map_append, List.map_replicate, List.head?_drop, List.getElem?_append,
      List.length_map, List.getElem?_replicate, decide_eq_true_eq]
    split_ifs <;> first | rfl | omega

/-- `ComputableInOWithOutput` certificate for the virtual-padding oracle `vPadLook`. -/
private theorem vPadLook_inO :
    ComputableInOWithOutput vPadLook (encProd encVPadParam encNat) eSym
      (fun x => ((encList encUnary x.1.1).length + 1) * ((encNat x.2).length + 1) ^ 2 +
        (encProd encVPadParam encNat x).length)
      (fun x => (encProd encVPadParam encNat x).length) := by
  let L (x : VPadParam × ℕ) := (encProd encVPadParam encNat x).length
  have hfst := ComputableInOWithOutput.fst encVPadParam encNat
  have hsnd := ComputableInOWithOutput.snd encVPadParam encNat
  let hle {f} (hf : ComputableInOWithOutput f (encProd encVPadParam encNat) encNat L L) :
      ComputableInOWithOutput (fun x => decide (x.2 ≤ f x))
        (encProd encVPadParam encNat) encBool L L :=
    ((ComputableInOWithOutput.of_linear ComputableInDegree.natLe).comp_linear
      (hsnd.prod hf)).mono 8 (fun _ => by enc_len [L]) (fun _ => by enc_len [L])
  have hsym : ComputableInOWithOutput (fun x : VPadParam × ℕ => inputSymbol x.1.1 x.2)
      (encProd encVPadParam encNat) eSym
      (fun x => ((encList encUnary x.1.1).length + 1) * ((encNat x.2).length + 1) ^ 2 + L x) L :=
    (inputSymbol_stream_inO.comp (hfst.fst'.prod hsnd)).mono 8
      (fun _ => by dsimp only [L]; omega) (fun _ => by enc_len [L])
  refine ((((hle hfst.snd'.fst').ite hsym
    ((hle hfst.snd'.snd').ite (.const (some (eBit false))) (.const none))).mono 8
    (fun _ => ?_) (fun _ => ?_))).of_enc_eq fun _ => rfl
  all_goals
    dsimp only [L]
    split_ifs <;> omega

/-- `n ↦ (2 * n + 1) + c * (n + 1) ^ k + c` is binary polynomial-time computable. -/
private theorem computableInPolyTime_padTotalLen (c k : ℕ) :
    ComputableInPolyTime (fun n : ℕ => (2 * n + 1) + c * (n + 1) ^ k + c) encNat encNat := by
  open ComputableInPolyTime in
  have hpow (j : ℕ) : ComputableInPolyTime (fun n : ℕ => (n + 1) ^ j) encNat encNat := by
    induction j with
    | zero => simpa only [pow_zero] using const 1
    | succ j ih => simpa only [pow_succ] using ih.binary_mul' (id'.binary_add' (const 1))
  exact ((((const 2).binary_mul' id').binary_add' (const 1)).binary_add'
    ((const c).binary_mul' (hpow k))).binary_add' (const c)

/-- Computing `P y` in linear time and space `O(|y|)`. -/
private theorem vPadParam_inO (c k : ℕ) :
    ComputableInOWithOutput
      (fun y : List Bool =>
        ((delimit y).map eBit,
          ((delimit y).length, (delimit y).length + (c * (y.length + 1) ^ k + c))))
      encBits encVPadParam (fun y => y.length) (fun y => y.length) := by
  have hfr : ComputableInOWithOutput delimit encBits encBits
      (fun y => y.length) (fun y => y.length) :=
    (fun hb => (ComputableInOWithOutput.delimit' (.of_eq fun _ => rfl)).mono 4 hb hb) fun _ => by
      simp only [encBits_apply]; omega
  have hfy : ComputableInOWithOutput (fun y => (delimit y).map eBit) encBits (encList encUnary)
      (fun y => y.length) (fun y => y.length) :=
    (computableInO_map_eBit.comp_linear hfr).mono 4 (fun _ => by omega) (fun _ => by omega)
  let hlen c' k' : ComputableInOWithOutput
      (fun y : List Bool => (2 * y.length + 1) + c' * (y.length + 1) ^ k' + c')
      encBits encNat (fun y => y.length) (fun y => y.length) :=
    ((computableInPolyTime_padTotalLen c' k').nat_inO.comp .lengthNat).mono 4
      (fun _ => by omega) (fun _ => by omega)
  exact (hfy.prod (((hlen 0 0).of_enc_eq fun _ => by simp [length_delimit]).prod
    ((hlen c k).of_enc_eq fun _ => by simp [length_delimit, Nat.add_assoc]))).mono 4
    (fun _ => by omega) (fun _ => by omega)

/-- `(x + y) ^ m ≤ 2 ^ m * (x ^ m + y ^ m)`. -/
theorem add_pow_le_two_pow_mul (x y m : ℕ) : (x + y) ^ m ≤ 2 ^ m * (x ^ m + y ^ m) := by
  rcases le_total x y with hxy | hyx
  · exact ((Nat.pow_le_pow_left (by omega : x + y ≤ 2 * y) m).trans_eq (mul_pow 2 y m)).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · exact ((Nat.pow_le_pow_left (by omega : x + y ≤ 2 * x) m).trans_eq (mul_pow 2 x m)).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

/-- If `x ^ m ≤ C * B ^ m` for `m > 0`, then `x ≤ (C + 1) * B`. -/
theorem le_of_pow_le_mul_pow {x B C m : ℕ} (hm : 0 < m) (h : x ^ m ≤ C * B ^ m) :
    x ≤ (C + 1) * B :=
  (Nat.pow_le_pow_iff_left hm.ne').mp <|
    (h.trans (Nat.mul_le_mul_right _ ((Nat.le_succ C).trans (Nat.le_self_pow hm.ne' _)))).trans_eq
      (mul_pow _ _ _).symm

/-- `f y ^ q ≤ C * (y.length + 1) ^ e` for a constant `C` independent of `y`. -/
private def PowBound (f : List Bool → ℕ) (q e : ℕ) : Prop :=
  ∃ C, ∀ y : List Bool, f y ^ q ≤ C * (y.length + 1) ^ e

private theorem PowBound.mono_exp {f : List Bool → ℕ} {q e₁ e₂ : ℕ}
    (he : e₁ ≤ e₂) (hf : PowBound f q e₁) : PowBound f q e₂ :=
  let ⟨C, hC⟩ := hf
  ⟨C, fun y => (hC y).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.succ_pos _) he))⟩

private theorem PowBound.of_le_pow {f : List Bool → ℕ} {q d C : ℕ}
    (hf : ∀ y, f y ≤ C * (y.length + 1) ^ d) : PowBound f q (d * q) :=
  ⟨C ^ q, fun y =>
    (Nat.pow_le_pow_left (hf y) q).trans_eq (by rw [mul_pow, ← pow_mul])⟩

private theorem PowBound.add {f g : List Bool → ℕ} {q e₁ e₂ : ℕ}
    (hf : PowBound f q e₁) (hg : PowBound g q e₂) :
    PowBound (fun y => f y + g y) q (max e₁ e₂) := by
  obtain ⟨Cf, hCf⟩ := hf.mono_exp (le_max_left e₁ e₂)
  obtain ⟨Cg, hCg⟩ := hg.mono_exp (le_max_right e₁ e₂)
  exact ⟨2 ^ q * (Cf + Cg), fun y => (add_pow_le_two_pow_mul _ _ q).trans <|
    (Nat.mul_le_mul_left _ (Nat.add_le_add (hCf y) (hCg y))).trans_eq (by ring)⟩

private theorem PowBound.mul {f g : List Bool → ℕ} {q e₁ e₂ : ℕ}
    (hf : PowBound f q e₁) (hg : PowBound g q e₂) :
    PowBound (fun y => f y * g y) q (e₁ + e₂) := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  exact ⟨Cf * Cg, fun y => (mul_pow ..).le.trans <|
    (Nat.mul_le_mul (hCf y) (hCg y)).trans_eq (by rw [Nat.mul_mul_mul_comm, ← pow_add])⟩

private theorem PowBound.double {f : List Bool → ℕ} {q e : ℕ}
    (hf : PowBound f q e) : PowBound f (2 * q) (2 * e) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C ^ 2, fun y => by
    rw [Nat.mul_comm 2 q, pow_mul, Nat.mul_comm 2 e, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (hC y) 2⟩

private theorem PowBound.sqrt_succ {f : List Bool → ℕ} {q e : ℕ}
    (hf : PowBound f q e) : PowBound (fun y => (f y).sqrt + 1) (2 * q) e := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨6 ^ q * C + 2 ^ q, fun y => ?_⟩
  have hsq : ((f y).sqrt + 1) ^ 2 ≤ 3 * f y + 1 := by
    nlinarith [Nat.sqrt_le (f y), Nat.sqrt_le_self (f y)]
  have h1 : ((f y).sqrt + 1) ^ (2 * q) ≤ 6 ^ q * f y ^ q + 2 ^ q := by
    rw [pow_mul]
    refine (Nat.pow_le_pow_left hsq q).trans <| (add_pow_le_two_pow_mul _ 1 q).trans_eq ?_
    rw [one_pow, mul_pow, mul_add, mul_one, ← mul_assoc, ← mul_pow]
    norm_num
  have h1le := Nat.one_le_pow e (y.length + 1) (Nat.succ_pos _)
  nlinarith [Nat.mul_le_mul_left (6 ^ q) (hC y), Nat.mul_le_mul_left (2 ^ q) h1le]

private theorem PowBound.of_comp_succ {g : ℕ → ℕ} {mF : List Bool → ℕ}
    {q e C cM K₁ k : ℕ}
    (hg : ∀ m, g m ^ q ≤ C * (m + 1) ^ e)
    (hm : ∀ y, mF y + 1 ≤ K₁ * (y.length + 1) ^ k) :
    PowBound (fun y => cM * (g (mF y) + 1)) q (k * e) := by
  refine ⟨(2 * cM) ^ q * (C * K₁ ^ e + 1), fun y => ?_⟩
  have h1 : g (mF y) ^ q ≤ C * K₁ ^ e * (y.length + 1) ^ (k * e) :=
    (hg _).trans <| (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hm y) e)).trans_eq
      (by rw [mul_pow, ← pow_mul, ← Nat.mul_assoc])
  have h2 : (cM * (g (mF y) + 1)) ^ q ≤ (2 * cM) ^ q * (g (mF y) ^ q + 1) := by
    rw [mul_pow, mul_pow, mul_comm (2 ^ q), mul_assoc]
    exact Nat.mul_le_mul_left _ <|
      (add_pow_le_two_pow_mul (g (mF y)) 1 q).trans_eq (by rw [one_pow])
  have h1le := Nat.one_le_pow (k * e) (y.length + 1) (Nat.succ_pos _)
  nlinarith [Nat.mul_le_mul_left ((2 * cM) ^ q) (Nat.add_le_add h1 h1le)]

private lemma size_succ_le_of_le_mul_pow {m K d n : ℕ} (h : m ≤ K * (n + 1) ^ d) :
    m.size + 1 ≤ (2 * K + d + 2) * (n.size + 1) :=
  (Nat.add_le_add_right (Nat.size_le_size (h.trans (Nat.le_add_right _ _))) 1).trans
    (size_mul_pow_add_le K d n)

/-! ### Virtual-padding speedup from `NTIME(n) ⊆ TISP(t, s)` -/

/-- **Virtual-padding time–space speedup:** if `NTIME(n) ⊆ TISP(t, s)` with
`t(m) ^ q ≤ C * (m + 1) ^ p` and `s(m) ^ q ≤ C * (m + 1) ^ r` (`q > 0`), then for any `k ≥ 1` and
`a` with `k * p + 2 * max (k * r) (2 * q) ≤ 2 * q * a`,
`NTIME((n + 1) ^ k) ⊆ Σ₂TIME((n + 1) ^ a)`. -/
theorem NTIME_succ_pow_subset_SigmaTwoTIME_of_NTIME_id_subset_TISP
    {t s : ℕ → ℕ} {p r q k a C : ℕ}
    (hN : NTIME encBits id ⊆ TISP encBits t s)
    (ht : ∀ m, t m ^ q ≤ C * (m + 1) ^ p)
    (hs : ∀ m, s m ^ q ≤ C * (m + 1) ^ r)
    (hq : 0 < q) (hk : 1 ≤ k)
    (ha : k * p + 2 * max (k * r) (2 * q) ≤ 2 * q * a) :
    NTIME encBits (fun n => (n + 1) ^ k) ⊆ SigmaTwoTIME encBits (fun n => (n + 1) ^ a) := by
  intro A hA
  obtain ⟨V, c, hV, hc⟩ := exists_verifier_of_mem_NTIME hA
  let BA : Set (List Bool) := {x | ∃ w : List Bool, w.length = x.length ∧ V (undelimit x, w) = true}
  have hBA_NTIME : BA ∈ NTIME encBits id :=
    setOf_exists_mem_NTIME (t := id) (C := 10) ComputableInOWithOutput.lengthUnary
      (hV.comp_linear ((ComputableInOWithOutput.undelimit' (.fst encBits encBits)).prod
        (.snd encBits encBits)))
      fun x w hw => by
        have := length_undelimit_le x
        enc_len [id_eq] at hw ⊢
  obtain ⟨cM, ⟨numTapes, State, hfin, M, hM⟩, -⟩ := mem_TISP_iff_computableInO.mp (hN hBA_NTIME)
  let padLen (y : List Bool) : ℕ := c * (y.length + 1) ^ k + c
  let ι (y : List Bool) : List Bool := delimit y ++ List.replicate (padLen y) false
  have hιLen (y : List Bool) : (ι y).length = (delimit y).length + padLen y := by
    simp only [ι, List.length_append, List.length_replicate]
  have hind (y : List Bool) : indicator BA (ι y) = indicator A y := by
    rw [Bool.eq_iff_iff, ← indicator_eq_iff.mp rfl, ← indicator_eq_iff.mp rfl]
    simpa only [BA, Set.mem_ofPred_eq, ι, undelimit_delimit_append] using
      (hc y _ (by enc_len [padLen])).symm
  rw [show A = {y | indicator A y = true} from Set.ext (indicator_eq_iff.mp rfl)]
  let Kι : ℕ := 2 * c + 3
  have hι_le (y : List Bool) : (ι y).length + 1 ≤ Kι * (y.length + 1) ^ k := by
    rw [hιLen, length_delimit]
    dsimp only [padLen, Kι]
    nlinarith [Nat.le_self_pow (by omega : k ≠ 0) (y.length + 1),
      Nat.one_le_pow k (y.length + 1) (Nat.succ_pos _)]
  let P (y : List Bool) : VPadParam :=
    ((delimit y).map eBit, ((delimit y).length, (delimit y).length + padLen y))
  let D_sz : ℕ := 2 * Kι + k + 2
  have hpos_sz (y : List Bool) (pos : ℕ) (hpos : pos ≤ (ι y).length + 1) :
      (encNat pos).length + 1 ≤ D_sz * (y.length.size + 1) :=
    (length_encNat_eq_size pos).symm ▸ size_succ_le_of_le_mul_pow (hpos.trans (hι_le y))
  have hpos_lin (y : List Bool) (pos : ℕ) (hpos : pos ≤ (ι y).length + 1) :
      (encNat pos).length ≤ D_sz * (y.length + 1) := by
    nlinarith [hpos_sz y pos hpos, Nat.size_le_self y.length]
  have hP_len (y : List Bool) :
      (encVPadParam (P y)).length ≤ (16 + 4 * D_sz) * (y.length + 1) := by
    simp only [encVPadParam, P, length_encProd]
    linarith [length_encList_map_eBit_le (delimit y),
      (length_encNat_eq_size (delimit y).length).le.trans (Nat.size_le_self _),
      hpos_lin y ((delimit y).length + padLen y) (hιLen y ▸ Nat.le_succ _), length_delimit y]
  let KL : ℕ := 48 * D_sz ^ 2 + 20 * D_sz + 80
  let L (y : List Bool) : ℕ := KL * (y.length + 1) ^ 2
  have hL_bound (y : List Bool) (pos : ℕ) (hpos : pos ≤ (ι y).length + 1) :
      (((encList encUnary (P y).1).length + 1) * ((encNat pos).length + 1) ^ 2 +
        (encProd encVPadParam encNat (P y, pos)).length) +
        (encProd encVPadParam encNat (P y, pos)).length ≤ L y := by
    have hprod := Nat.mul_le_mul
      (show (encList encUnary (P y).1).length + 1 ≤ 6 * (y.length + 1) by
        dsimp only [P]
        linarith [length_encList_map_eBit_le (delimit y), length_delimit y])
      (sq_le_eight_mul_of_le_mul_size_succ (hpos_sz y pos hpos))
    rw [length_encProd]
    dsimp only [L, KL]
    nlinarith [hP_len y, hpos_lin y pos hpos, Nat.le_self_pow two_ne_zero (y.length + 1)]
  refine mem_SigmaTwoTIME_of_virtualRun (ι := ι) (g := indicator A) (M := M)
    (T := fun y => cM * (t (ι y).length + 1)) (S := fun y => cM * (s (ι y).length + 1))
    (fun y => (hind y).symm ▸ hM (ι y)) (vPadParam_inO c k) vPadLook_inO
    (fun y pos _ => vPadLook_eq_inputSymbol y (padLen y) pos)
    (L := L) hL_bound ?_
  have hT_pow : PowBound (fun y => cM * (t (ι y).length + 1)) q (k * p) :=
    PowBound.of_comp_succ ht hι_le
  have hS_pow : PowBound (fun y => cM * (s (ι y).length + 1)) q (k * r) :=
    PowBound.of_comp_succ hs hι_le
  have ⟨M_T, hT_crude⟩ := hT_pow
  have hother : PowBound (fun y => (encVPadParam (P y)).length + L y +
        ((ι y).length.size + 1) ^ 2 + ((cM * (t (ι y).length + 1)).size + 1) ^ 2)
      (2 * q) (2 * (2 * q)) := by
    let D_T : ℕ := 2 * (M_T + 1) + k * p + 2
    refine PowBound.of_le_pow (C := (16 + 4 * D_sz) + KL + 8 * D_sz ^ 2 + 8 * D_T ^ 2) fun y => ?_
    have hT_lin : cM * (t (ι y).length + 1) ≤ (M_T + 1) * (y.length + 1) ^ (k * p) :=
      le_of_pow_le_mul_pow hq <|
        (hT_crude y).trans (Nat.mul_le_mul_left M_T (Nat.le_self_pow hq.ne' _))
    have h1 := Nat.mul_le_mul_left (16 + 4 * D_sz + 8 * D_sz ^ 2 + 8 * D_T ^ 2)
      (Nat.le_self_pow two_ne_zero (y.length + 1))
    dsimp only [L]
    linarith [hP_len y,
      (sq_le_eight_mul_of_le_mul_size_succ (size_succ_le_of_le_mul_pow hT_lin) :
        _ ≤ 8 * D_T ^ 2 * (y.length + 1)),
      (sq_le_eight_mul_of_le_mul_size_succ
        (size_succ_le_of_le_mul_pow ((Nat.le_succ _).trans (hι_le y))) :
        _ ≤ 8 * D_sz ^ 2 * (y.length + 1))]
  obtain ⟨K_p, hK_p⟩ := (hT_pow.sqrt_succ.mul
    (by simpa only [Nat.mul_max_mul_left] using hS_pow.double.add hother)).mono_exp ha
  refine ⟨K_p + 1, fun y => ?_⟩
  simp only [encBits_apply]
  exact (le_of_pow_le_mul_pow (by omega : 0 < 2 * q) (by
    simpa only [Nat.add_assoc, ← pow_mul, Nat.mul_comm a (2 * q)] using hK_p y)).trans
    (Nat.le_add_right _ _)

/-! ### Master polynomial time–space lower bound for `NTIME(n)` -/

/-- **A speedup rules out a fast deterministic simulation.** Let `t(n) ^ q ≤ C (n + 1) ^ u` with
`q ≤ u` and `u (p + 2 r) < 2 q ^ 2`, and let nondeterministic time `O(n ^ (2 q m))` be in
`Σ₂TIME(n ^ (m p + 2 m r + D))` for every `m > 0`. Then nondeterministic linear time is not in
`DTIME t`: under such a simulation the slowdown brings the `Σ₂` machine back to nondeterministic
time with a smaller exponent, against the nondeterministic time hierarchy. -/
theorem NTIME_id_not_subset_DTIME_of_speedup {t : ℕ → ℕ} {p r q u C D : ℕ}
    (ht : ∀ n, t n ^ q ≤ C * (n + 1) ^ u) (hqu : q ≤ u) (hgap : u * (p + 2 * r) < 2 * q ^ 2)
    (speedup : ∀ m, 0 < m → NTIME encBits (fun n => (n + 1) ^ (2 * q * m)) ⊆
      SigmaTwoTIME encBits (fun n => (n + 1) ^ (m * p + 2 * m * r + D))) :
    ¬ NTIME encBits id ⊆ DTIME encBits t := by
  intro hN
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hgap
  let m := (D + 1) * u + q
  let a := m * p + 2 * m * r + (D + 1)
  have hbound : a * u ≤ (2 * q * m - 1) * q := by
    have hroom : a * u + q ≤ 2 * q * m * q :=
      (by dsimp only [a, m]; ring : a * u + q = m * (u * (p + 2 * r) + 1)).trans_le <|
        (Nat.mul_le_mul_left m hgap).trans_eq (by ring)
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  have hab : a ≤ 2 * q * m - 1 :=
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left a hqu).trans hbound) hq
  have h2qm : 0 < 2 * q * m := by positivity
  exact (NTIME_succ_pow_ssubset_NTIME_succ_pow (by omega)
      (by omega : 2 * q * m - 1 < 2 * q * m)).2 <|
    (speedup m (by omega)).trans <| (SigmaTwoTIME_mono fun n =>
      Nat.pow_le_pow_right (Nat.succ_pos n) (by omega : m * p + 2 * m * r + D ≤ a)).trans
      (SigmaTwoTIME_succ_pow_subset_NTIME_succ_pow hN ht hq (by omega) hab hbound)

/-- **Master polynomial `MultiTapeTM` time–space lower bound for `NTIME(n)`**
(sequential single-head read-only `MultiTapeTM` specialization after [Fortnow2000],
[LiptonViglas1999], and [AroraBarak09], §5.4, which work on random-access machines; see module
doc for the sequential `MultiTapeTM` vs. random-access scope caveat):
if `t(m) ^ q ≤ C * (m + 1) ^ p` and `s(m) ^ q ≤ C * (m + 1) ^ r` satisfy
`p + 2 * r < 2 * q` and `p * (p + 2 * r) < 2 * q ^ 2`, then
`NTIME encBits id ⊄ TISP encBits t s`. -/
theorem NTIME_id_not_subset_TISP_of_mul_add_lt {t s : ℕ → ℕ} {p r q C : ℕ}
    (ht : ∀ m, t m ^ q ≤ C * (m + 1) ^ p)
    (hs : ∀ m, s m ^ q ≤ C * (m + 1) ^ r)
    (hlin : p + 2 * r < 2 * q) (hquad : p * (p + 2 * r) < 2 * q ^ 2) :
    ¬ NTIME encBits id ⊆ TISP encBits t s := by
  intro hN
  have hq : 0 < q := by omega
  have hgap : max p q * (p + 2 * r) < 2 * q ^ 2 := by
    rcases le_total p q with h | h <;> simp only [h, max_eq_right, max_eq_left] <;> nlinarith
  refine NTIME_id_not_subset_DTIME_of_speedup (u := max p q) (D := 2)
    (fun m => (ht m).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left p q))))
    (le_max_right p q) hgap (fun m hm => ?_) (hN.trans TISP_subset_DTIME)
  refine NTIME_succ_pow_subset_SigmaTwoTIME_of_NTIME_id_subset_TISP hN ht hs hq (by nlinarith) ?_
  have : 2 * q * (m * p + 2 * m * r + 2) = 2 * q * m * p + 2 * (2 * q * m * r) + 2 * (2 * q) := by
    ring
  omega

/-! ### Real-exponent, Arora–Barak §5.4 (`n^{1.2}, n^{0.2}`), and Lipton–Viglas bounds -/

/-- For `α ≤ 0`, `⌊n ^ α⌋₊ ≤ 1` for every natural `n`. -/
theorem floor_rpow_le_one_of_nonpos {α : ℝ} (hα : α ≤ 0) (n : ℕ) :
    ⌊(n : ℝ) ^ α⌋₊ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases h0 : α = 0 <;> simp [h0, Real.zero_rpow]
  · exact Nat.floor_le_of_le <| by
      simpa using (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hα).trans_eq
        (Real.rpow_zero _)

/-- For `α * q ≤ p`, `⌊n ^ α⌋₊ ^ q ≤ (n + 1) ^ p`. -/
theorem floor_rpow_pow_le_succ_pow {α : ℝ} {p q : ℕ}
    (hα : α * q ≤ p) (n : ℕ) :
    ⌊(n : ℝ) ^ α⌋₊ ^ q ≤ (n + 1) ^ p := by
  rcases le_or_gt α 0 with hα0 | hα0
  · exact ((Nat.pow_le_pow_left (floor_rpow_le_one_of_nonpos hα0 n) q).trans_eq
      (one_pow q)).trans (Nat.one_le_pow _ _ (Nat.succ_pos n))
  · suffices ((⌊(n : ℝ) ^ α⌋₊ ^ q : ℕ) : ℝ) ≤ (((n + 1) ^ p : ℕ) : ℝ) from mod_cast this
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    rw [Nat.cast_pow, Nat.cast_pow]
    calc (⌊(n : ℝ) ^ α⌋₊ : ℝ) ^ q
        ≤ (((n + 1 : ℕ) : ℝ) ^ α) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _)
          ((Nat.floor_le (by positivity)).trans
            (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast Nat.le_succ n) hα0.le)) q
      _ = ((n + 1 : ℕ) : ℝ) ^ (α * q) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ (p : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hα
      _ = ((n + 1 : ℕ) : ℝ) ^ p := Real.rpow_natCast _ _

/-- Rational upper-approximation for `α + 2 * β < 2 ∧ α * (α + 2 * β) < 2`. -/
theorem exists_rat_of_mul_add_lt_two {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hlin : α + 2 * β < 2) (hquad : α * (α + 2 * β) < 2) :
    ∃ p r q : ℕ, 0 < q ∧ α * q ≤ p ∧ β * q ≤ r ∧ p + 2 * r < 2 * q ∧
      p * (p + 2 * r) < 2 * q ^ 2 := by
  obtain ⟨q, hq⟩ := exists_nat_gt <| max (max 1 (3 / (2 - (α + 2 * β))))
    ((4 * α + 2 * β + 3) / (2 - α * (α + 2 * β)))
  have hq1 : (1 : ℝ) < q := (le_max_left _ _ |>.trans (le_max_left _ _)).trans_lt hq
  have hq_lin : 3 < q * (2 - (α + 2 * β)) :=
    (div_lt_iff₀ (by linarith)).mp <| (le_max_right _ _ |>.trans (le_max_left _ _)).trans_lt hq
  have hq_quad : 4 * α + 2 * β + 3 < q * (2 - α * (α + 2 * β)) :=
    (div_lt_iff₀ (by linarith)).mp <| (le_max_right _ _).trans_lt hq
  let p : ℕ := ⌊α * q⌋₊ + 1
  let r : ℕ := ⌊β * q⌋₊ + 1
  have hfl {x : ℝ} (hx : 0 ≤ x) : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ x + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using add_le_add (Nat.floor_le hx) le_rfl
  have hp_hi : (p : ℝ) ≤ α * q + 1 := hfl (by positivity)
  have hr_hi : (r : ℝ) ≤ β * q + 1 := hfl (by positivity)
  refine ⟨p, r, q, by exact_mod_cast (by linarith : (0 : ℝ) < q),
    mod_cast (Nat.lt_floor_add_one (α * q)).le, mod_cast (Nat.lt_floor_add_one (β * q)).le, ?_, ?_⟩
  · exact_mod_cast (by linarith : (p : ℝ) + 2 * r < 2 * q)
  · have hmul : (p : ℝ) * (p + 2 * r) ≤ (α * q + 1) * ((α + 2 * β) * q + 3) :=
      mul_le_mul hp_hi (by linarith) (by positivity) (by positivity)
    exact_mod_cast (by nlinarith : (p : ℝ) * (p + 2 * r) < 2 * (q : ℝ) ^ 2)

/-- Small polynomial space exponent `δ > 0` placing `(√2 - ε, δ)` inside `α * (α + 2 * δ) < 2`. -/
theorem exists_delta_sqrt_two_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (Real.sqrt 2 - ε) + 2 * δ < 2 ∧
      (Real.sqrt 2 - ε) * ((Real.sqrt 2 - ε) + 2 * δ) < 2 := by
  set α : ℝ := Real.sqrt 2 - ε
  rcases le_or_gt α 0 with hα0 | hα0
  · exact ⟨(1 - α) / 2, by linarith, by linarith, by nlinarith⟩
  · have hα_sq : α ^ 2 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        mul_pos hε (by linarith [Real.sqrt_nonneg 2] : 0 < Real.sqrt 2 + α)]
    refine ⟨min ((2 - α) / 4) ((2 - α ^ 2) / (4 * α)),
      lt_min (by nlinarith) (div_pos (by linarith) (by linarith)), ?_, ?_⟩
    · nlinarith [min_le_left ((2 - α) / 4) ((2 - α ^ 2) / (4 * α))]
    · have := (le_div_iff₀ (by linarith : 0 < 4 * α)).mp
        (min_le_right ((2 - α) / 4) ((2 - α ^ 2) / (4 * α)))
      nlinarith

/-- Polylogarithmic space `(⌊log₂ n⌋ + 1) ^ d` lies inside `⌊n ^ δ⌋₊` space for every `δ > 0`. -/
theorem TISP_polylog_subset_rpow {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ}
    {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    TISP enc t (fun n => (Nat.log2 n + 1) ^ d) ⊆ TISP enc t (fun n => ⌊(n : ℝ) ^ δ⌋₊) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 0 1 d one_pos hδ
  let C : ℕ := (Nat.log2 N₀ + 1) ^ d + 1
  have hC : 1 ≤ C := Nat.succ_pos _
  refine TISP_mono_of_le_mul_add (C := C) (fun n => by nlinarith) fun n => ?_
  by_cases hn : N₀ ≤ n
  · have hreal : (((Nat.log2 n + 1) ^ d : ℕ) : ℝ) ≤ (n : ℝ) ^ δ := by
      simpa [Nat.log2_eq_log_two] using hN₀ n hn
    nlinarith [Nat.le_floor hreal]
  · have hpow : (Nat.log2 n + 1) ^ d ≤ (Nat.log2 N₀ + 1) ^ d := by
      simp only [Nat.log2_eq_log_two]
      exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1) d
    dsimp only [C]
    omega

/-- Real exponents of the region reduce to rational ones: time `n ^ α` with space `n ^ β` lies
within bounds `t`, `s` whose exponents `p / q`, `r / q` are rationals of the same region. -/
theorem exists_nat_bounds_of_rpow {α β : ℝ} (hβ : 0 ≤ β) (hlin : α + 2 * β < 2)
    (hquad : α * (α + 2 * β) < 2) :
    ∃ (t s : ℕ → ℕ) (p r q : ℕ), (∀ m, t m ^ q ≤ 1 * (m + 1) ^ p) ∧
      (∀ m, s m ^ q ≤ 1 * (m + 1) ^ r) ∧ 0 < q ∧ p + 2 * r < 2 * q ∧
      p * (p + 2 * r) < 2 * q ^ 2 ∧ ∀ {γ : Type} (enc : γ ↪ List Bool),
        TISP enc (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊) ⊆ TISP enc t s := by
  rcases le_or_gt α 0 with hα | hα
  · refine ⟨fun _ => 1, fun _ => 1, 0, 0, 1, fun _ => by simp, fun _ => by simp, by decide,
      by decide, by decide, fun _ => ?_⟩
    exact (TISP_subset_DTIME.trans (DTIME_mono (floor_rpow_le_one_of_nonpos hα))).trans
      DTIME_subset_TISP
  · obtain ⟨p, r, q, hq, hp, hr, hlin', hquad'⟩ := exists_rat_of_mul_add_lt_two hα.le hβ hlin hquad
    exact ⟨fun n => ⌊(n : ℝ) ^ α⌋₊, fun n => ⌊(n : ℝ) ^ β⌋₊, p, r, q,
      fun m => (floor_rpow_pow_le_succ_pow hp m).trans_eq (Nat.one_mul _).symm,
      fun m => (floor_rpow_pow_le_succ_pow hr m).trans_eq (Nat.one_mul _).symm,
      hq, hlin', hquad', fun _ => subset_rfl⟩

/-- **Real-exponent sequential `MultiTapeTM` time–space lower bound for `NTIME(n)`:** for `0 ≤ β`,
`α + 2 * β < 2`, and `α * (α + 2 * β) < 2`,
`NTIME encBits id ⊄ TISP encBits (⌊n ^ α⌋₊) (⌊n ^ β⌋₊)` on sequential single-head read-only binary
multi-tape Turing machines (not the random-access TM model, which remains open in #2896; on
sequential multi-tape TMs, Cobham's crossing-sequence argument already yields `T · S = Ω(n²)` even
for `DTIME(n)`). -/
theorem NTIME_id_not_subset_TISP_rpow {α β : ℝ} (hβ : 0 ≤ β)
    (hlin : α + 2 * β < 2) (hquad : α * (α + 2 * β) < 2) :
    ¬ NTIME encBits id ⊆
      TISP encBits (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊) := by
  obtain ⟨t, s, p, r, q, ht, hs, _, hlin', hquad', hsub⟩ :=
    exists_nat_bounds_of_rpow hβ hlin hquad
  exact fun hN => NTIME_id_not_subset_TISP_of_mul_add_lt ht hs hlin' hquad' (hN.trans (hsub _))

/-- Intermediate sequential `MultiTapeTM` step, not the random-access TM lower bound of
[AroraBarak09] §5.4 / [Fortnow2000] (which remains open in #2896). Because `Cslib.Complexity.TISP`
models sequential single-head read-only binary multi-tape Turing machines, Cobham's
crossing-sequence argument already gives `T · S = Ω(n²)` even for `DTIME(n) ⊆ NTIME(n)`, strictly
subsuming `n^{6/5} · n^{1/5} = n^{7/5}`. Instantiates the alternation-trading bound
`NTIME_id_not_subset_TISP_rpow` at `(6/5, 1/5)` on sequential `MultiTapeTM` (after [AroraBarak09],
§5.4; [Fortnow2000]). -/
theorem NTIME_id_not_subset_TISP_sequentialMultiTape_six_fifths :
    ¬ NTIME encBits id ⊆
      TISP encBits (fun n => ⌊(n : ℝ) ^ (6 / 5 : ℝ)⌋₊) (fun n => ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊) :=
  NTIME_id_not_subset_TISP_rpow (by norm_num) (by norm_num) (by norm_num)

/-- Intermediate sequential `MultiTapeTM` step, not the random-access TM lower bound of
[LiptonViglas1999] (which remains open in #2896). Because `Cslib.Complexity.TISP` models
sequential single-head read-only binary multi-tape Turing machines, Cobham's crossing-sequence
argument already gives `T · S = Ω(n²)` even for `DTIME(n) ⊆ NTIME(n)`, strictly subsuming
`n^{√2 - ε} · n^δ`. Instantiates the alternation-trading bound `NTIME_id_not_subset_TISP_rpow` in
the sequential `MultiTapeTM` model (polynomial space, after [LiptonViglas1999]): for every `ε > 0`,
some `δ > 0` satisfies `NTIME(n) ⊄ TISP(n^{√2 - ε}, n^δ)`. -/
theorem NTIME_id_not_subset_TISP_sequentialMultiTape_sqrt_two_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ¬ NTIME encBits id ⊆
        TISP encBits (fun n => ⌊(n : ℝ) ^ (Real.sqrt 2 - ε)⌋₊) (fun n => ⌊(n : ℝ) ^ δ⌋₊) := by
  obtain ⟨δ, hδ, hlin, hquad⟩ := exists_delta_sqrt_two_sub hε
  exact ⟨δ, hδ, NTIME_id_not_subset_TISP_rpow hδ.le hlin hquad⟩

/-- Intermediate sequential `MultiTapeTM` step, not the random-access TM lower bound of
[LiptonViglas1999] (which remains open in #2896). Because `Cslib.Complexity.TISP` models
sequential single-head read-only binary multi-tape Turing machines, Cobham's crossing-sequence
argument already gives `T · S = Ω(n²)` even for `DTIME(n) ⊆ NTIME(n)`. Instantiates
`NTIME_id_not_subset_TISP_sequentialMultiTape_sqrt_two_sub` for polylogarithmic space (after
[LiptonViglas1999]): for every `ε > 0` and `d : ℕ`,
`NTIME(n) ⊄ TISP(n^{√2 - ε}, (⌊log₂ n⌋ + 1) ^ d)`. -/
theorem NTIME_id_not_subset_TISP_sequentialMultiTape_sqrt_two_sub_polylog {ε : ℝ} (hε : 0 < ε)
    (d : ℕ) :
    ¬ NTIME encBits id ⊆
      TISP encBits (fun n => ⌊(n : ℝ) ^ (Real.sqrt 2 - ε)⌋₊)
        (fun n => (Nat.log2 n + 1) ^ d) := by
  obtain ⟨δ, hδ, hnot⟩ := NTIME_id_not_subset_TISP_sequentialMultiTape_sqrt_two_sub hε
  exact fun hN => hnot (hN.trans (TISP_polylog_subset_rpow hδ d))

end Cslib.Complexity
