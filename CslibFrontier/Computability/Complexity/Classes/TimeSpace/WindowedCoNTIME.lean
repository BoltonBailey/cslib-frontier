/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Windowed
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedBound
public import CslibFrontier.Init
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Complexity.Classes.Constructible.Pow2Clock
import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwoChain -- shake: keep
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Separation
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Speedup
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WindowedSpeedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.LinearClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedInit
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Foundations.Data.Nat.SizePow
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Positivity

/-!
# Windowed virtual-padding contraction from `coNTIME(n^r)` to `Σ₂TIME(n^{1 + ε})`

Establishes the finite-step `S(a)-E` contraction engine for Williams-style `2 cos(π / 7)`
time–space lower bounds (tracked in
[#2896](https://github.com/cslib-community/cslib-frontier/issues/2896)), staying entirely inside
sequential binary multi-tape Turing machines (`MultiTapeTM`) and two-quantifier alternating time
(`Cslib.Complexity.SigmaTwoTIME`), with every intermediate verifier strictly superlinear in its
input length.

Given a `WindowedSlowdown cN sN cD` oracle (realized from `NTIME(n) ⊆ TISP(t, s)` in this module
via virtual zero-padding), any language `B` decided by a `WindowedVirtualInput` machine in time
`M^{t}` and small space `M^{s}` satisfies:
* **Base (`t + s < 2`):** `B ∈ Σ₂TIME(M^{1 + ε})` via `Universal.Windowed.sim` and
  `Cslib.Complexity.mem_SigmaTwoTIME_of_chain`.
* **Step (`t + s ≥ 2`):** Splitting `M^t` steps into `M^{1 - s - η}` blocks of
  `M^{t - 1 + s + η}` steps produces a linear-length existential witness `v` (`|v| = O(M)`) whose
  validity lies in `coNTIME(M^{t - 1 + s + 2η})` (`exists_coNTIME_of_chain`); applying
  `WindowedSlowdown` yields a new `WindowedVirtualInput` machine with time
  `M^{c · (t - 1 + s + 2η)}` and space `M^{δ · (t - 1 + s + 2η)}`, and merging the linear
  existential witness into `Σ₂TIME(M^{1 + ε})` completes the induction.

Whenever `c ≥ 1`, `δ ≥ 0`, and `r · (c + δ - 1) < 1` (i.e., `r < 1 / (c + δ - 1)` when
`c + δ > 1`), iterating the contraction step finitely many times proves
`coNTIME(M^r) ⊆ Σ₂TIME(M^{1 + ε})`
(`Cslib.Complexity.coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_windowedSlowdown`), and composing with
`Cslib.Complexity.windowedSlowdown_of_NTIME_subset_TISP` yields the standalone implication from
`NTIME(n) ⊆ TISP(t, s)`
(`Cslib.Complexity.coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_NTIME_subset_TISP`).

## Main definitions

* `Cslib.Complexity.WindowedVirtualInput`: a deterministic `MultiTapeTM` deciding a language on a
  virtually supplied input word with an `O(|z| + B · polylog)` radius-`B` input-window builder.
* `Cslib.Complexity.WindowedSlowdown`: slowdown hypothesis mapping `NTIME(M^{E/D})` complements
  into `WindowedVirtualInput` machines.

## Main results

* `Cslib.Complexity.coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_windowedSlowdown`: conditional
  finite-step `coNTIME(M^r) ⊆ Σ₂TIME(M^a)` contraction for `c ≥ 1`, `r · (c + δ - 1) < 1` (i.e.,
  `r < 1 / (c + δ - 1)` when `c + δ > 1`), and `a > 1` under `WindowedSlowdown`.
* `Cslib.Complexity.windowedSlowdown_of_NTIME_subset_TISP`: virtual zero-padding instantiation from
  `NTIME encBits id ⊆ TISP encBits t s`.
* `Cslib.Complexity.coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_NTIME_subset_TISP`: composed
  `NTIME(n) ⊆ TISP(t, s) → coNTIME(M^r) ⊆ Σ₂TIME(M^a)` contraction theorem.

## References

Original sequential multi-tape Turing machine formalization inspired by the alternating time–space
contraction technique of:

* [R. Williams, *Inductive Time-Space Lower Bounds for SAT and Related Problems*][Williams2006]
* [R. Williams, *Time-Space Tradeoffs for Counting NP Solutions Modulo Integers*][Williams2008]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open _root_.Turing.MultiTapeTM.Universal.Windowed
open _root_.Turing.MultiTapeTM.ComputableInOWithOutput (bitsEq linPair linAppend)
open Cslib.ForMathlib.Nat (size_pow_le_const_mul)

/-! ### Part 1: Elementary arithmetic, power-of-two clocks, and linear existential merging -/

private lemma nthRoot_pow_ge_succ {aN aD : ℕ} (haD : 0 < aD) (haN : aD ≤ aN) (m : ℕ) :
    m + 1 ≤ Nat.nthRoot aD ((m + 1) ^ aN) + 1 :=
  (Nat.pow_le_pow_iff_left haD.ne').mp
    ((Nat.pow_le_pow_right (Nat.succ_pos m) haN).trans (Nat.lt_pow_nthRoot_add_one haD.ne' _).le)

private lemma pow2CeilClock_ge_succ {E D : ℕ} (hD : 0 < D) (hDE : D ≤ E) (n : ℕ) :
    n + 1 ≤ pow2CeilClock E D n :=
  (Nat.pow_le_pow_iff_left hD.ne').mp
    ((Nat.pow_le_pow_right (Nat.succ_pos n) hDE).trans (pow_le_pow2CeilClock_pow hD n))

private lemma nthRoot_le_pow2CeilClock {E D n m : ℕ} (hD : 0 < D) (hnm : n ≤ m) :
    Nat.nthRoot D ((n + 1) ^ E) ≤ pow2CeilClock E D m :=
  (Nat.pow_le_pow_iff_left hD.ne').mp
    ((Nat.pow_nthRoot_le (.inl hD.ne')).trans
      ((Nat.pow_le_pow_left (by omega : n + 1 ≤ m + 1) E).trans (pow_le_pow2CeilClock_pow hD m)))

private lemma pow2CeilClock_le_mul_nthRoot {E D : ℕ} (hD : 0 < D) (n : ℕ) :
    pow2CeilClock E D n ≤ (2 ^ (E + 2 * D) + 1) * (Nat.nthRoot D ((n + 1) ^ E) + 1) :=
  le_of_pow_le_mul_pow hD ((pow2CeilClock_pow_le E D n).trans
    (Nat.mul_le_mul_left _ (Nat.lt_pow_nthRoot_add_one hD.ne' _).le))

private lemma pow_mul_le_of_pow_le {x y C a b k : ℕ} (h : x ^ a ≤ C * y ^ b) :
    x ^ (k * a) ≤ C ^ k * y ^ (b * k) := by
  rw [Nat.mul_comm k a, pow_mul]
  exact (Nat.pow_le_pow_left h k).trans_eq (by rw [mul_pow, ← pow_mul])

private lemma size_add_one_le_of_le_mul_pow {y c e n : ℕ} (h : y ≤ c * (n + 1) ^ e) :
    (y + 1).size + 1 ≤ (2 * (c + 1) + e + 4) * (n.size + 1) := by
  have h1 : y + 1 ≤ (c + 1) * (n + 1) ^ e + (c + 1) := by
    have := Nat.one_le_pow e (n + 1) (Nat.succ_pos n)
    nlinarith
  exact ((Nat.add_le_add_right (Nat.size_le_size h1) 1).trans
    (size_mul_pow_add_le (c + 1) e n)).trans (Nat.mul_le_mul_right _ (by omega))

private lemma scaled_succ_pow_le {x y c C D E : ℕ} (hx : x ^ D ≤ C * (y + 1) ^ E) :
    (c * (x + 1)) ^ D ≤ ((c * 2) ^ D * (C + 1)) * (y + 1) ^ E := by
  have h1 : 1 ^ D ≤ (y + 1) ^ E := by
    rw [one_pow]
    exact Nat.one_le_pow _ _ (Nat.succ_pos y)
  calc (c * (x + 1)) ^ D = c ^ D * (x + 1) ^ D := mul_pow _ _ _
    _ ≤ c ^ D * (2 ^ D * (x ^ D + 1 ^ D)) := Nat.mul_le_mul_left _ (add_pow_le_two_pow_mul _ _ _)
    _ ≤ c ^ D * (2 ^ D * (C * (y + 1) ^ E + (y + 1) ^ E)) := by gcongr
    _ = ((c * 2) ^ D * (C + 1)) * (y + 1) ^ E := by
      rw [mul_pow]
      ring

/-- Affine unary clock `K * (pow2CeilClock E D |z| + 1) + K`, computable in time and space
`O(|z| + pow2CeilClock E D |z|)`. -/
private theorem affinePow2Clock_unary_inO (K E D : ℕ) :
    ComputableInOWithOutput
      (fun z : List Bool => K * (pow2CeilClock E D z.length + 1) + K) encBits encUnary
      (fun z => z.length + pow2CeilClock E D z.length)
      (fun z => z.length + pow2CeilClock E D z.length) := by
  have haff : ComputableInOWithOutput (fun z : List Bool => K * (z.length + 1) + K) encBits encUnary
      (fun z => z.length) (fun z => z.length) :=
    ((ComputableInOWithOutput.unaryLinearLen encBits K).append
      (ComputableInOWithOutput.const (encIn := encBits) (encMid := encUnary) K) (encOut := encUnary)
      (g := fun z => K * (z.length + 1) + K) fun z => by
        simp only [encUnary_apply, encBits_apply, List.replicate_add]).mono (4 * (K + 1))
      (fun z => by simp only [encBits_apply]; nlinarith)
      (fun z => by simp only [encBits_apply]; nlinarith)
  have h := haff.comp ((ComputableInOWithOutput.of_eq (encIn := encUnary) (encMid := encBits)
    fun _ => rfl).comp (pow2CeilClock_unary_inO E D))
  exact (h.of_enc_eq (g := fun z : List Bool => K * (pow2CeilClock E D z.length + 1) + K)
    fun z => by simp only [Function.comp_apply, List.length_replicate]).mono 8
    (fun z => by enc_len [Function.comp_apply]) (fun z => by enc_len [Function.comp_apply])

private lemma nthRoot_pow_linear_scale {aN aD : ℕ} (haD : 0 < aD) (C : ℕ) :
    ∃ K : ℕ, ∀ m : ℕ,
      Nat.nthRoot aD ((C * (m + 1) + C + 1) ^ aN) + 1 ≤
        K * (Nat.nthRoot aD ((m + 1) ^ aN) + 1) + K := by
  let K := (2 * C + 2) ^ aN + 1
  refine ⟨K, fun m => ?_⟩
  have hpow : (Nat.nthRoot aD ((C * (m + 1) + C + 1) ^ aN)) ^ aD ≤
      (K * (Nat.nthRoot aD ((m + 1) ^ aN) + 1)) ^ aD := by
    have h2 : (2 * C + 2) ^ aN ≤ K ^ aD :=
      (Nat.le_succ _).trans (Nat.le_self_pow haD.ne' _)
    calc (Nat.nthRoot aD ((C * (m + 1) + C + 1) ^ aN)) ^ aD
        ≤ (C * (m + 1) + C + 1) ^ aN := Nat.pow_nthRoot_le (.inl haD.ne')
      _ ≤ ((2 * C + 2) * (m + 1)) ^ aN := Nat.pow_le_pow_left (by nlinarith) aN
      _ = (2 * C + 2) ^ aN * (m + 1) ^ aN := mul_pow _ _ _
      _ ≤ K ^ aD * (Nat.nthRoot aD ((m + 1) ^ aN) + 1) ^ aD :=
          Nat.mul_le_mul h2 (Nat.lt_pow_nthRoot_add_one haD.ne' _).le
      _ = (K * (Nat.nthRoot aD ((m + 1) ^ aN) + 1)) ^ aD := (mul_pow _ _ _).symm
  have hle := (Nat.pow_le_pow_iff_left haD.ne').mp hpow
  have hK1 : 1 ≤ K := Nat.succ_pos _
  omega

/-- Merging a linear-length existential witness into `Σ₂TIME(Nat.nthRoot aD ((n + 1) ^ aN) + 1)`. -/
private theorem exists_linear_mem_SigmaTwoTIME {B P : Set (List Bool)} {aN aD c_v : ℕ}
    (haD : 0 < aD) (haN : aD ≤ aN)
    (hP : P ∈ SigmaTwoTIME encBits (fun m => Nat.nthRoot aD ((m + 1) ^ aN) + 1))
    (hB : ∀ z : List Bool, z ∈ B ↔ ∃ v : List Bool, v.length = c_v * (z.length + 1) ∧
      delimit z ++ v ∈ P) :
    B ∈ SigmaTwoTIME encBits (fun m => Nat.nthRoot aD ((m + 1) ^ aN) + 1) := by
  obtain ⟨V_in, c_in, hV_in, hc_in⟩ := mem_SigmaTwoTIME_iff.mp hP
  let τ (m : ℕ) : ℕ := Nat.nthRoot aD ((m + 1) ^ aN) + 1
  obtain ⟨K_sc, hK_sc⟩ := nthRoot_pow_linear_scale (aN := aN) haD (c_v + 4)
  have hτ_scale (z v : List Bool) (hv : v.length = c_v * (z.length + 1)) :
      τ (delimit z ++ v).length ≤ K_sc * τ z.length + K_sc := by
    have hlen : (delimit z ++ v).length + 1 ≤ (c_v + 4) * (z.length + 1) + (c_v + 4) + 1 := by
      rw [List.length_append, length_delimit, hv]
      nlinarith
    have hmono := (Nat.le_nthRoot_iff haD.ne').2
      ((Nat.pow_nthRoot_le (.inl haD.ne')).trans (Nat.pow_le_pow_left hlen aN))
    exact (Nat.add_le_add_right hmono 1).trans (hK_sc z.length)
  let V_out (x : List Bool × (List Bool × List Bool)) : Bool :=
    let v := undelimit x.2.1
    let w₁ := dropDelimited x.2.1
    decide (v.length = c_v * (x.1.length + 1)) &&
      (x.2.1.drop (w₁.length + w₁.length)).isEmpty &&
      (w₁.drop x.2.2.length).isEmpty &&
      V_in (delimit x.1 ++ v, (w₁, x.2.2.take w₁.length))
  have hV_out : ComputableInOWithOutput V_out (encCertTriple encBits) encBool
      (fun x => (encCertTriple encBits x).length) (fun x => (encCertTriple encBits x).length) := by
    let LinE {β : Type} (eβ : β ↪ List Bool) (f : List Bool × (List Bool × List Bool) → β) :=
      ComputableInOWithOutput f (encCertTriple encBits) eβ
        (fun x => (encCertTriple encBits x).length)
        (fun x => (encCertTriple encBits x).length)
    have hz : LinE encBits Prod.fst := ComputableInOWithOutput.fst encBits (encProd encBits encBits)
    have hU : LinE encBits (fun x => x.2.1) :=
      (ComputableInOWithOutput.fst encBits encBits).comp_linear
        (ComputableInOWithOutput.snd encBits _)
    have hV : LinE encBits (fun x => x.2.2) :=
      (ComputableInOWithOutput.snd encBits encBits).comp_linear
        (ComputableInOWithOutput.snd encBits _)
    have hv := hU.undelimit'
    have hw₁ := hU.dropDelimited'
    have hU2B := ComputableInOWithOutput.of_eq (encIn := encUnary) (encMid := encBits) fun _ => rfl
    have hg1 : LinE encBool (fun x => decide ((undelimit x.2.1).length = c_v * (x.1.length + 1))) :=
      (linPair bitsEq (hU2B.comp_linear (ComputableInOWithOutput.lengthUnary.comp_linear hv))
        (hU2B.comp_linear
          ((ComputableInOWithOutput.unaryLinearLen encBits c_v).comp_linear hz))).of_enc_eq
        fun x => congrArg encBool (by
          dsimp only [Function.comp_apply]
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, encBits_apply]
          exact ⟨fun h => by rw [h], fun h => by
            simpa only [List.length_replicate] using congrArg List.length h⟩)
    have hw₁_u := ComputableInOWithOutput.lengthUnary.comp_linear hw₁
    have h2w₁_u : LinE encUnary
        (fun x => (dropDelimited x.2.1).length + (dropDelimited x.2.1).length) :=
      (hw₁_u.append hw₁_u (encOut := encUnary) fun _ => by
        simp only [encUnary_apply, Function.comp_apply, List.replicate_add]).mono 2
        (fun _ => by omega) (fun _ => by omega)
    have hEmpty {f : List Bool × (List Bool × List Bool) → List Bool} (hf : LinE encBits f) :
        LinE encBool (fun x => (f x).isEmpty) :=
      (linPair bitsEq hf (ComputableInOWithOutput.const (encMid := encBits) [])).of_enc_eq fun _ =>
        congrArg encBool (by
          dsimp only [Function.comp_apply]
          rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq])
    have hg2 := hEmpty (linPair ComputableInDegree.bitsDrop.inO_one hU h2w₁_u)
    have hg3 := hEmpty (linPair ComputableInDegree.bitsDrop.inO_one hw₁
      (ComputableInOWithOutput.lengthUnary.comp_linear hV))
    have hvin := linPair hV_in (linAppend hz.delimit' hv)
      ((hw₁.prod (linPair ComputableInDegree.bitsTake.inO_one hV hw₁_u)).mono 2
        (fun _ => by omega) (fun _ => by omega))
    exact (((hg1.and' hg2).and' hg3).and' hvin).mono 8 (fun _ => by omega) (fun _ => by omega)
  let c_out : ℕ := 4 * c_v + 2 * (c_in * K_sc + c_in) + 8
  refine mem_SigmaTwoTIME_iff.mpr ⟨V_out, c_out, hV_out, fun z L hL => ?_⟩
  have hL_split (v : List Bool) (hv : v.length = c_v * (z.length + 1)) :
      2 * (2 * v.length + 1) ≤ L ∧ 2 * (c_in * τ (delimit z ++ v).length + c_in) ≤ L := by
    have h1 := Nat.mul_le_mul_left c_v (nthRoot_pow_ge_succ haD haN z.length)
    have h2 := Nat.mul_le_mul_left c_in (hτ_scale z v hv)
    have h3 : 1 ≤ τ z.length := Nat.succ_pos _
    rw [encBits_apply] at hL
    dsimp only [c_out, τ] at hL h2 h3 ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  rw [hB z]
  constructor
  · rintro ⟨v, hv, hfv⟩
    obtain ⟨hL1, hL2⟩ := hL_split v hv
    let L_in := L - (2 * v.length + 1)
    obtain ⟨w₁, hw₁_len, hw₁_ok⟩ := (hc_in (delimit z ++ v) L_in
      (show c_in * τ (delimit z ++ v).length + c_in ≤ L_in by omega)).mp hfv
    have hU_len : (delimit v ++ w₁).length = L := by enc_len [hw₁_len, L_in]
    refine ⟨delimit v ++ w₁, hU_len, fun V hV => ?_⟩
    dsimp only [V_out]
    rw [undelimit_delimit_append, dropDelimited_delimit_append, decide_eq_true hv,
      List.isEmpty_iff.mpr (List.drop_eq_nil_iff.mpr (by omega)),
      List.isEmpty_iff.mpr (List.drop_eq_nil_iff.mpr (by omega))]
    simpa only [Bool.and_self, Bool.true_and] using
      hw₁_ok (V.take w₁.length) (by rw [List.length_take]; omega)
  · rintro ⟨U, hU, hV⟩
    have hbase := hV (List.replicate L false) List.length_replicate
    simp only [V_out, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
      List.drop_eq_nil_iff] at hbase
    have hU_2w₁ : L ≤ (dropDelimited U).length + (dropDelimited U).length := hU ▸ hbase.1.1.2
    have hw₁_le_L : (dropDelimited U).length ≤ L := hU ▸ length_dropDelimited_le U
    obtain ⟨_, hL2⟩ := hL_split (undelimit U) hbase.1.1.1
    refine ⟨undelimit U, hbase.1.1.1, (hc_in (delimit z ++ undelimit U) (dropDelimited U).length
      (show c_in * τ (delimit z ++ undelimit U).length + c_in ≤ (dropDelimited U).length by
        omega)).mpr ⟨dropDelimited U, rfl, fun w₂ hw₂ => ?_⟩⟩
    have hok := (hV (w₂ ++ List.replicate (L - (dropDelimited U).length) false)
      (by simp only [List.length_append, List.length_replicate, hw₂]; omega))
    simp only [V_out, Bool.and_eq_true] at hok
    exact (List.take_left' (l₂ := List.replicate (L - (dropDelimited U).length) false) hw₂) ▸ hok.2

/-! ### Part 2: Generic `exists_coNTIME_of_chain` (linear existential chain + `coNTIME` check) -/

/-- If a family `f : ℕ → List Bool` consists solely of prefixes of `tgt` and agrees with `cand` at
every 1-bit slice `j ≤ cand.length`, then `cand` is a prefix of `tgt`. -/
private lemma prefix_of_forall_take_drop_prefix_wc {cand tgt : List Bool} {f : ℕ → List Bool}
    (hpre : ∀ j, f j <+: tgt)
    (heq : ∀ j ≤ cand.length, ((f j).drop j).take 1 = (cand.drop j).take 1) :
    cand <+: tgt := by
  have hget (l : List Bool) {j : ℕ} (hj : j < l.length) : (l.drop j).take 1 = [l[j]] := by
    rw [List.drop_eq_getElem_cons hj, List.take_succ_cons, List.take_zero]
  have hlt_f {j : ℕ} (hj : j < cand.length) : j < (f j).length := by
    by_contra hge
    have h := heq j hj.le
    rw [List.drop_eq_nil_iff.mpr (Nat.not_lt.mp hge), List.take_nil, hget cand hj] at h
    exact nomatch h
  have hlen : cand.length ≤ tgt.length := by
    by_contra hgt
    exact absurd (hlt_f (Nat.lt_of_not_ge hgt)) (Nat.not_lt.mpr (hpre tgt.length).length_le)
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by rw [List.length_take_of_le hlen]) fun j hj _ => ?_
  have hf := hlt_f hj
  have h := heq j hj.le
  rw [hget (f j) hf, hget cand hj, List.cons.injEq] at h
  obtain ⟨_, ht⟩ := hpre j
  have happ := congrArg (·[j]?) ht
  rw [List.getElem?_append_left hf, List.getElem?_eq_getElem hf,
    List.getElem?_eq_getElem (lt_of_lt_of_le hj hlen)] at happ
  rw [List.getElem_take, ← h.1, Option.some.inj happ]

/-- **One-step chain-to-`coNTIME` split:** given a chain `(P, s₀, next, goal)` where honest witness
lists have linear length `O(|z|)` and each step/goal costs `O(|z|^{bN/bD})` (`0 < bD ≤ bN`), there
exist a constant `c_v` and a language `P_good` such that:
1. `z ∈ A ↔ ∃ v, v.length = c_v * (z.length + 1) ∧ delimit z ++ v ∈ P_good`, and
2. `P_goodᶜ ∈ NTIME encBits (fun m => Nat.nthRoot bD ((m + 1) ^ bN) + 1)`. -/
private theorem exists_coNTIME_of_chain {π σ : Type} {eP : π ↪ List Bool} {eS : σ ↪ List Bool}
    {A : Set (List Bool)} {bN bD : ℕ} {P : List Bool → π} {s₀ : σ}
    {next : π × (σ × List Bool) → σ} {goal : π × σ → Bool}
    {Tn Sn : π × (σ × List Bool) → ℕ} {Tg Sg : π × σ → ℕ}
    (hbD : 0 < bD) (hbN : bD ≤ bN)
    (hP : ComputableInOWithOutput P encBits eP (fun z => z.length) (fun z => z.length))
    (hnext : ComputableInOWithOutput (fun x => (next x, true)) (encProd eP (encProd eS encBits))
      (encProd eS encBool) Tn Sn)
    (hgoal : ComputableInOWithOutput goal (encProd eP eS) encBool Tg Sg)
    (hsound : ∀ z bw m, goal (P z, (fun s => next (P z, (s, bw)))^[m] s₀) = true → z ∈ A)
    (hcomplete : ∃ D_u D_t : ℕ, ∀ z ∈ A, ∃ bw m,
      goal (P z, (fun s => next (P z, (s, bw)))^[m] s₀) = true ∧
      (∀ i < m, Tn (P z, ((fun s => next (P z, (s, bw)))^[i] s₀, bw)) ≤
        D_t * (Nat.nthRoot bD ((z.length + 1) ^ bN) + 1) + D_t) ∧
      Tg (P z, (fun s => next (P z, (s, bw)))^[m] s₀) ≤
        D_t * (Nat.nthRoot bD ((z.length + 1) ^ bN) + 1) + D_t ∧
      (encProd encBits (encList eS) (bw, (List.range m).map
        fun i => (fun s => next (P z, (s, bw)))^[i + 1] s₀)).length ≤
        D_u * (z.length + 1)) :
    ∃ (c_v : ℕ) (P_good : Set (List Bool)),
      (∀ z : List Bool, z ∈ A ↔ ∃ v : List Bool, v.length = c_v * (z.length + 1) ∧
        delimit z ++ v ∈ P_good) ∧
      P_goodᶜ ∈ NTIME encBits (fun m => Nat.nthRoot bD ((m + 1) ^ bN) + 1) := by
  obtain ⟨D_u, D_t, hcomp⟩ := hcomplete
  obtain ⟨cF, rF, hrF, hpreF, heqF⟩ := exists_replay hnext
  obtain ⟨cG, rG, hrG, hpreG, heqG⟩ := exists_replay hgoal
  let c_v : ℕ := 2 * D_u + 8
  let k_clk : ℕ := (cF + cG + 1) * (2 * D_t + 4) + 8
  let clk (v : List Bool) : List Bool := repeatPow2 k_clk (true :: v)
  let ℓ (w : List Bool) : ℕ := 4 * (pow2CeilClock bN bD w.length + 1) + 4
  let check (p : List Bool × List Bool) : Bool :=
    cvVerdict rG (clk p.2) (eP (P (undelimit p.1))) (eS s₀) (dropDelimited p.1) p.2
      (replayTest rF (clk p.2) (eP (P (undelimit p.1))) (eS s₀) (dropDelimited p.1) p.2)
  let P_good : Set (List Bool) := {w | ∀ v : List Bool, v.length = ℓ w → check (w, v) = true}
  have hℓ_ge_len (w : List Bool) : 4 * (w.length + 1) + 4 ≤ ℓ w :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 4
      ((pow2CeilClock_ge_succ hbD hbN w.length).trans (Nat.le_succ _))) 4
  have hℓ_ge_root (w : List Bool) (n : ℕ) (hn : n ≤ w.length) :
      Nat.nthRoot bD ((n + 1) ^ bN) + 1 ≤ ℓ w :=
    (Nat.add_le_add_right (nthRoot_le_pow2CeilClock (E := bN) hbD hn) 1).trans
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 4)) (Nat.le_add_right _ 4))
  have hℓ_le_root (w : List Bool) :
      ℓ w ≤ (4 * 2 ^ (bN + 2 * bD) + 12) * (Nat.nthRoot bD ((w.length + 1) ^ bN) + 1) := by
    have := pow2CeilClock_le_mul_nthRoot (E := bN) hbD w.length
    have : 1 ≤ Nat.nthRoot bD ((w.length + 1) ^ bN) + 1 := Nat.succ_pos _
    dsimp only [ℓ]
    nlinarith
  refine ⟨c_v, P_good, fun z => ⟨?_, ?_⟩, ?_⟩
  · -- Completeness
    intro hz
    obtain ⟨bw, m, hgoal_ok, hTn, hTg, hu_len⟩ := hcomp z hz
    let step (s : σ) : σ := next (P z, (s, bw))
    let l := (List.range m).map fun i => step^[i + 1] s₀
    simp only [length_encProd, encBits_apply] at hu_len
    have h2u : 2 * bw.length + 2 * (encList eS l).length + 2 ≤ c_v * (z.length + 1) := by
      dsimp only [c_v]
      nlinarith
    let u := delimit bw ++ (delimit (encList eS l) ++
      List.replicate (c_v * (z.length + 1) - (2 * bw.length + 2 * (encList eS l).length + 2)) false)
    have hu_len_eq : u.length = c_v * (z.length + 1) := by enc_len [u]
    refine ⟨u, hu_len_eq, fun v hv => ?_⟩
    set w := delimit z ++ u
    have hclk_ge (X : ℕ) (hX : X ≤ D_t * (Nat.nthRoot bD ((z.length + 1) ^ bN) + 1) + D_t) :
        (cF + cG + 1) * (X + 1) ≤ (clk v).length := by
      have hrt := hℓ_ge_root w z.length (by enc_len [w])
      have h2k : (cF + cG + 1) * (2 * D_t + 4) + 8 ≤ 2 ^ k_clk := (Nat.lt_two_pow_self).le
      have hX1 : X + 1 ≤ (2 * D_t + 4) * (ℓ w + 1) := by
        have := Nat.mul_le_mul_left D_t hrt
        have := Nat.le_mul_of_pos_right D_t (show 1 ≤ ℓ w by omega)
        nlinarith
      rw [show (clk v).length = 2 ^ k_clk * (ℓ w + 1) by
        rw [length_repeatPow2, List.length_cons, hv]]
      exact ((Nat.mul_le_mul_left _ hX1).trans_eq (Nat.mul_assoc _ _ _).symm).trans
        (Nat.mul_le_mul_right _ (by omega))
    have hws : eS s₀ :: frames (undelimit (dropDelimited u)) =
        (List.range (m + 1)).map fun i => eS (step^[i] s₀) := by
      rw [show dropDelimited u = delimit (encList eS l) ++ _ from dropDelimited_delimit_append _ _,
        undelimit_delimit_append, frames_encList, List.map_map, List.range_succ_eq_map,
        List.map_cons, List.map_map]
      rfl
    change cvVerdict rG (clk v) (eP (P (undelimit w))) (eS s₀) (dropDelimited w) v _ = true
    rw [undelimit_delimit_append, dropDelimited_delimit_append]
    rcases hR : cvRest (eS s₀) u v with _ | ⟨w₁, rest⟩
    · exact cvVerdict_nil hR
    obtain ⟨hi, hw₁, hr⟩ := drop_map_range_eq_cons (by rwa [cvRest, hws] at hR)
    rcases rest with _ | ⟨w₂, r⟩
    · have him : leadingTrues v = m := by
        by_contra hne
        exact nomatch hr.trans (List.drop_eq_getElem_cons (by simp [List.length_map]; omega))
      have hg := heqG (clk v) (P z, step^[m] s₀)
        ((Nat.mul_le_mul_right _ (by omega)).trans (hclk_ge _ hTg))
      rw [show goal (P z, step^[m] s₀) = true from hgoal_ok] at hg
      simp only [encProd_apply, encBool_apply] at hg
      simp [cvVerdict_single hR, hw₁, him, hg]
    · obtain ⟨hi', hw₂, -⟩ := drop_map_range_eq_cons hr.symm
      have hf := heqF (clk v) (P z, (step^[leadingTrues v] s₀, bw))
        ((Nat.mul_le_mul_right _ (by omega)).trans (hclk_ge _ (hTn _ (by omega))))
      simp only [encProd_apply, encBits_apply, encBool_apply] at hf
      change rF (clk v, delimit (eP (P z)) ++ (delimit (eS (step^[leadingTrues v] s₀)) ++ bw)) =
        delimit (eS (step (step^[leadingTrues v] s₀))) ++ [true] at hf
      rw [← Function.iterate_succ_apply' step] at hf
      have hu₁ : undelimit u = bw := undelimit_delimit_append _ _
      simp [cvVerdict_cons_cons hR, replayTest, hR, hw₁, hw₂, hu₁, hf]
  · -- Soundness
    rintro ⟨u, -, hgood⟩
    set w := delimit z ++ u
    have hchk (v : List Bool) (hv : v.length = ℓ w) :
        cvVerdict rG (clk v) (eP (P z)) (eS s₀) u v
          (replayTest rF (clk v) (eP (P z)) (eS s₀) u v) = true := by
      have h := hgood v hv
      simp only [check, w, undelimit_delimit_append, dropDelimited_delimit_append] at h
      exact h
    let bw := undelimit u
    let E := undelimit (dropDelimited u)
    let step (s : σ) : σ := next (P z, (s, bw))
    have hE_le_w : E.length ≤ w.length := by
      have := length_undelimit_add_dropDelimited_le (dropDelimited u)
      have := length_dropDelimited_le u
      have : u.length ≤ w.length := by enc_len [w]
      dsimp only [E]
      omega
    have hchain : ∀ i ≤ (frames E).length,
        (eS s₀ :: frames E).drop i = eS (step^[i] s₀) :: (frames E).drop i := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        have ihi := ih (by omega)
        obtain ⟨w', r, hwr⟩ : ∃ w' r, (frames E).drop i = w' :: r :=
          ⟨_, _, List.drop_eq_getElem_cons (by omega)⟩
        rw [hwr] at ihi
        have hiw' := add_two_mul_length_le_of_drop_frames hwr
        have hpref_eq : ∀ j ≤ (delimit w' ++ [true]).length,
            ((rF (clk (pick i j (ℓ w)),
              encProd eP (encProd eS encBits) (P z, (step^[i] s₀, bw)))).drop j).take 1 =
            ((delimit w' ++ [true]).drop j).take 1 := by
          intro j hj
          have hpick : i + j + 2 ≤ ℓ w := by
            have := hℓ_ge_len w
            simp only [List.length_append, length_delimit, List.length_singleton] at hj
            omega
          have hR_ij : cvRest (eS s₀) u (pick i j (ℓ w)) = eS (step^[i] s₀) :: w' :: r := by
            simpa only [cvRest, leadingTrues_pick, E] using ihi
          have hok := hchk (pick i j (ℓ w)) (length_pick hpick)
          rw [cvVerdict_cons_cons hR_ij] at hok
          simp only [replayTest, hR_ij, List.headD_cons, List.tail_cons, cvPos_pick,
            decide_eq_true_eq] at hok
          simpa only [encProd_apply, encBits_apply, bw] using hok
        have htarget : encProd eS encBool (next (P z, (step^[i] s₀, bw)), true) =
            delimit (eS (step^[i + 1] s₀)) ++ [true] := by
          simp only [encProd_apply, encBool_apply, Function.iterate_succ_apply', step]
        have hw'_eq : w' = eS (step^[i + 1] s₀) := eq_of_delimit_prefix <|
          prefix_of_forall_take_drop_prefix_wc
            (fun j => htarget ▸ hpreF _ (P z, (step^[i] s₀, bw))) hpref_eq
        rw [← List.tail_drop, ihi, List.tail_cons, hw'_eq, ← List.tail_drop, hwr, List.tail_cons]
    set m := (frames E).length
    have hRm : cvRest (eS s₀) u (pick m 0 (ℓ w)) = [eS (step^[m] s₀)] := by
      rw [cvRest, leadingTrues_pick, show undelimit (dropDelimited u) = E from rfl,
        hchain m le_rfl, List.drop_length]
    have hok := hchk (pick m 0 (ℓ w)) (length_pick (by
      have := length_frames_le E
      have := hℓ_ge_len w
      omega))
    simp only [cvVerdict_single hRm, decide_eq_true_eq] at hok
    have hpre := hpreG (clk (pick m 0 (ℓ w))) (P z, step^[m] s₀)
    simp only [encProd_apply, encBool_apply] at hpre
    rw [List.take_of_length_le (hpre.length_le.trans (by simp))] at hok
    obtain ⟨_, hr⟩ := hok ▸ hpre
    exact hsound z bw m (List.cons.inj hr).1.symm
  · -- `P_goodᶜ ∈ NTIME encBits (fun m => Nat.nthRoot bD ((m + 1) ^ bN) + 1)`
    have hclk_inO :
      ComputableInOWithOutput clk encBits encBits (fun v => v.length) (fun v => v.length) :=
      (ComputableInOWithOutput.repeatPow2 k_clk).comp_linear
        (linAppend (ComputableInOWithOutput.const (encIn := encBits) (encMid := encBits) [true])
          (ComputableInOWithOutput.of_eq fun _ => rfl))
    have hV_not := (cvReplayVerdict_inO (eS s₀) (hP.of_enc_eq fun _ => rfl) hclk_inO hrF hrG).not'
    have hNT := setOf_exists_mem_NTIME
      (t := fun m => Nat.nthRoot bD ((m + 1) ^ bN) + 1)
      (C := 20 * (4 * 2 ^ (bN + 2 * bD) + 12) + 20)
      (affinePow2Clock_unary_inO 4 bN bD) hV_not fun w v hv => by
        have := hℓ_le_root w
        have := hℓ_ge_len w
        have : pow2CeilClock bN bD w.length ≤ ℓ w := by
          dsimp only [ℓ]
          omega
        simp only [encBits_apply, length_encProd, hv]
        nlinarith
    convert hNT using 1
    ext w
    simp only [Set.mem_compl_iff, P_good, Set.mem_ofPred_eq, not_forall, Bool.not_eq_true',
      Bool.not_eq_true, exists_prop]
    rfl

/-! ### Part 3: `WindowedVirtualInput`, `WindowedSlowdown`, and the `S(a)-E` contraction loop -/

/-- A deterministic `MultiTapeTM` deciding `A : Set (List Bool)` on a virtually supplied input
`ι z` in time `O(|z|^{E/D})` and space `O(|z|^{F/D})`, equipped with a radius-`B` coded
input-window builder `buildWin` running in time `O(|z| + (B + 1) · polylog(|z| + B))`. -/
structure WindowedVirtualInput (A : Set (List Bool)) (E F D : ℕ) where
  /-- Number of work tapes of the deterministic machine. -/
  numTapes : ℕ
  /-- Finite state space. -/
  State : Type
  /-- Fintype instance for `State`. -/
  [fintypeState : Fintype State]
  /-- State numbering. -/
  eS : State ↪ ℕ
  /-- Deterministic multi-tape machine deciding `A` on `ι z`. -/
  M : MultiTapeTM numTapes Bool State
  /-- Parameter type for the virtual input window builder. -/
  π : Type
  /-- Binary encoding of `π`. -/
  eP : π ↪ List Bool
  /-- Parameter map `z ↦ P z`. -/
  P : List Bool → π
  /-- Virtual input bitstring `ι z`. -/
  ι : List Bool → List Bool
  /-- Radius-`B` coded input-window builder around `pos`. -/
  buildWin : π × (ℕ × ℕ) → Tape
  /-- Polylogarithmic exponent in `buildWin`'s runtime. -/
  dLog : ℕ
  /-- Uniform constant factor. -/
  c0 : ℕ
  /-- Polynomial exponent bounding `|ι z|`. -/
  eLen : ℕ
  /-- Per-instance time bound of `M` on `ι z`. -/
  tA : List Bool → ℕ
  /-- Per-instance space bound of `M` on `ι z`. -/
  sA : List Bool → ℕ
  /-- Linear-time parameter map. -/
  hP_inO : ComputableInOWithOutput P encBits eP (fun z => z.length) (fun z => z.length)
  /-- Time and space bound function of `buildWin`. -/
  tWin : π × (ℕ × ℕ) → ℕ
  /-- Time and space complexity of `buildWin`. -/
  hbuildWin_inO :
    ComputableInOWithOutput buildWin (encProd eP (encProd encNat encNat)) eTape tWin tWin
  /-- Honest input-window runtime bound `O(|z| + (B + 1) · polylog(|z| + B))`. -/
  hT_win_honest : ∀ z pos, pos ≤ (ι z).length + 1 → ∀ B,
    tWin (P z, pos, B) ≤
      c0 * ((z.length + 1) + (B + 1) * ((z.length + B + 2).size + 1) ^ dLog)
  /-- Unconditional structural bounds on `buildWin` (for `WInv`). -/
  hbuildWin_cells : ∀ p pos B,
    (buildWin (p, pos, B)).head = 0 ∧
    cells (buildWin (p, pos, B)) ≤ 2 * B + 1 ∧
    ∀ o ∈ (buildWin (p, pos, B)).left ++ (buildWin (p, pos, B)).right, o.getD 0 ≤ 2
  /-- Exact agreement of `buildWin` with `inCell ((ι z).map eBit)` on honest inputs. -/
  hbuildWin_spec : ∀ z pos, pos ≤ (ι z).length + 1 → ∀ B,
    let t := buildWin (P z, pos, B)
    t.left.length = B ∧
    ∀ i : ℤ, -(B : ℤ) ≤ i → i ≤ B → cellAt t i = inCell ((ι z).map eBit) (pos + i)
  /-- Polynomial bound on virtual input length. -/
  hι_len : ∀ z, (ι z).length ≤ c0 * (z.length + 1) ^ eLen
  /-- Correctness and time/space bounds of `M` on `ι z`. -/
  hM : ∀ z, M.ComputesInTimeAndSpace (ι z) [indicator A z] (tA z) (sA z)
  /-- Rational time exponent bound `(tA z)^D ≤ c0 * (|z| + 1)^E`. -/
  hT_a : ∀ z, (tA z) ^ D ≤ c0 * (z.length + 1) ^ E
  /-- Rational space exponent bound `(sA z)^D ≤ c0 * (|z| + 1)^F`. -/
  hS_a : ∀ z, (sA z) ^ D ≤ c0 * (z.length + 1) ^ F

attribute [instance] WindowedVirtualInput.fintypeState

/-- **Windowed slowdown hypothesis:** every `A ∈ NTIME(M^{E/D})` (`0 < D ≤ E`) has its complement
`Aᶜ` decided by a `WindowedVirtualInput` machine in time `M^{E * cN / (D * cD)}` and space
`M^{E * sN / (D * cD)}`. -/
abbrev WindowedSlowdown (cN sN cD : ℕ) : Prop :=
  ∀ {A : Set (List Bool)} {E D : ℕ}, 0 < D → D ≤ E →
    A ∈ NTIME encBits (fun m => Nat.nthRoot D ((m + 1) ^ E) + 1) →
    Nonempty (WindowedVirtualInput Aᶜ (E * cN) (E * sN) (D * cD))

/-- Soundness + completeness core shared between the base case (`mem_SigmaTwoTIME_of_chain`) and
the contraction step (`exists_coNTIME_of_chain`) for a `WindowedVirtualInput` split into
`m(z) = Nat.nthRoot mD ((|z| + 1) ^ mN) + 1` blocks of `B(z) = T_a z / m(z) + 1` steps. -/
private lemma windowedVirtualInput_chain_bounds {A : Set (List Bool)} {E F D bN bD mN mD : ℕ}
    (W : WindowedVirtualInput A E F D)
    (hD : 0 < D) (hbD : 0 < bD) (hmD : 0 < mD)
    (hm_space : mN * D + F * mD < mD * D)
    (hB_time : E * mD * bD < (mN * bD + bN * mD) * D)
    (hbN_ge : bD ≤ bN) :
    let d := desc W.eS eBit W.M
    let next := winBlockStep d W.buildWin
    let goal : W.π × (SCfg × List ℕ) → Bool := fun x => let (_, (_, out)) := x; decide ([1] = out)
    (∀ z bw m, goal (W.P z, (fun s => next (W.P z, (s, bw)))^[m] (init d, [])) = true → z ∈ A) ∧
    ∃ D_u D_t : ℕ, ∀ z ∈ A, ∃ bw m,
      goal (W.P z, (fun s => next (W.P z, (s, bw)))^[m] (init d, [])) = true ∧
      (∀ i < m,
        let s_i := (fun s => next (W.P z, (s, bw)))^[i] (init d, [])
        let eInB := encProd W.eP (encProd eCfgOut encBits)
        (eInB (W.P z, (s_i, bw))).length +
          W.tWin (W.P z, s_i.1.inputPos, ofBits bw) +
          (descLen d + winBlockMaxVal d W.buildWin (W.P z, (s_i, bw)) + 2) ^ 6 *
            ((ofBits bw + 1) * (Nat.log 2 (ofBits bw + 1) + 1)) ≤
          D_t * (Nat.nthRoot bD ((z.length + 1) ^ bN) + 1) + D_t) ∧
      (encProd W.eP eCfgOut
        (W.P z, (fun s => next (W.P z, (s, bw)))^[m] (init d, []))).length ≤
          D_t * (Nat.nthRoot bD ((z.length + 1) ^ bN) + 1) + D_t ∧
      (encProd encBits (encList eCfgOut) (bw, (List.range m).map
        fun i => (fun s => next (W.P z, (s, bw)))^[i + 1] (init d, []))).length ≤
          D_u * (z.length + 1) := by
  set d := desc W.eS eBit W.M
  set Dd := descLen d
  let next := winBlockStep d W.buildWin
  refine ⟨fun z bw m hacc => ?_, ?_⟩
  · have hout := (winBlockStep_iterate_output d W.buildWin (W.P z) (W.ι z) bw
      (fun pos hpos => W.hbuildWin_spec z pos hpos (ofBits bw)) m).symm.trans
      (of_decide_eq_true hacc).symm
    have hsim := congrArg Prod.fst (simulate_desc W.eS eBit W.M (W.ι z) (ofBits bw * m))
    change ((stepOut d ((W.ι z).map eBit))^[ofBits bw * m] (init d, [])).2 = _ at hsim
    obtain ⟨_, hr⟩ : [1] <+: [indicator A z].map eBit :=
      hout ▸ hsim ▸ ((W.hM z).output_runFrom_prefix (ofBits bw * m)).map eBit
    simp only [List.map_cons, List.map_nil, List.cons_append, List.cons.injEq] at hr
    by_contra hnot
    exact absurd (eBit.injective (show eBit (indicator A z) = eBit true from hr.1.symm))
      (by simp [indicator, hnot])
  obtain ⟨cP, hcP⟩ := W.hP_inO.length_le
  let K_cfg := 40 * Dd ^ 2 + 200 * Dd + 100
  let K_sz := 2 * (W.c0 + 1) + W.eLen + 5
  have hmD_pos : 0 < mD * D := Nat.mul_pos hmD hD
  obtain ⟨C_sz1, hC_sz1⟩ := size_pow_le_const_mul (mD * D)
  obtain ⟨C_plog, hC_plog⟩ := size_pow_le_const_mul ((W.dLog + 2) * (mD * D * bD))
  let C_mS := (2 ^ mD) ^ D * (W.c0 ^ mD + K_sz ^ (mD * D) * C_sz1) * 2 ^ (mD * D)
  let C_Bpow := 2 ^ (mD * D) * (W.c0 ^ mD + 2 ^ (mD * D))
  let C_Bf := C_Bpow ^ bD * C_plog
  let K_szB := 2 * (W.c0 + 5) + (E + 1) + 4
  let c1 := 64 * (cP + W.c0 + K_cfg * (C_mS + 1) + K_szB + 1)
  let c2 := W.c0 * K_szB ^ (W.dLog + 2) * (C_Bf + 1)
  let c3 := (2 * Dd + 4) ^ 6 * K_szB * (C_Bf + 1)
  let D_u := 8 * K_cfg * (C_mS + 1) + 4 * K_szB + 16
  let D_t := c1 + c2 + c3 + 1
  have hgap_B : (E * mD - mN * D) * bD + 1 ≤ bN * (mD * D) := by
    by_cases hEm : mN * D ≤ E * mD
    · have : (E * mD - mN * D) * bD + mN * D * bD = E * mD * bD := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hEm]
      nlinarith
    · rw [Nat.sub_eq_zero_of_le (by omega), zero_mul, zero_add]
      exact Nat.mul_pos (lt_of_lt_of_le hbD hbN_ge) hmD_pos
  refine ⟨D_u, D_t, fun z hz => ?_⟩
  set n := z.length
  have hn1 : 0 < n + 1 := Nat.succ_pos n
  set m := Nat.nthRoot mD ((n + 1) ^ mN) + 1
  set B := W.tA z / m + 1
  set R := Nat.nthRoot bD ((n + 1) ^ bN) + 1
  let bw := B.bits
  have hmS_bound : m * (W.sA z + (W.ι z).length.size + 2) ≤ (C_mS + 1) * (n + 1) := by
    refine le_of_pow_le_mul_pow hmD_pos ?_
    have hm_pow : m ^ (mD * D) ≤ (2 ^ mD) ^ D * (n + 1) ^ (mN * D) :=
      (pow_mul _ _ _).trans_le <| (Nat.pow_le_pow_left
        (Nat.nthRoot_add_one_pow_le (Nat.pow_pos hn1)) D).trans_eq
        (by rw [mul_pow, ← pow_mul (n + 1)])
    have hι_sz : (W.ι z).length.size + 2 ≤ K_sz * (n.size + 1) := by
      dsimp only [K_sz]
      linarith only [size_add_one_le_of_le_mul_pow (W.hι_len z),
        Nat.size_le_size (Nat.le_succ (W.ι z).length),
        add_mul (2 * (W.c0 + 1) + W.eLen + 4) 1 (n.size + 1)]
    have hsum_pow : (W.sA z + ((W.ι z).length.size + 2)) ^ (mD * D) ≤
        2 ^ (mD * D) * (W.c0 ^ mD + K_sz ^ (mD * D) * C_sz1) * (n + 1) ^ (F * mD + 1) := by
      have hS := (pow_mul_le_of_pow_le (k := mD) (W.hS_a z)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by omega : F * mD ≤ F * mD + 1)))
      have hsz := ((Nat.pow_le_pow_left hι_sz (mD * D)).trans_eq (mul_pow _ _ _)).trans
        ((Nat.mul_le_mul_left _ ((hC_sz1 n).trans (Nat.mul_le_mul_left _
          (Nat.le_self_pow (by omega : F * mD + 1 ≠ 0) _)))).trans_eq (mul_assoc _ _ _).symm)
      exact (add_pow_le_two_pow_mul _ _ _).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add hS hsz)).trans_eq (by ring))
    rw [mul_pow, Nat.add_assoc (W.sA z)]
    exact ((Nat.mul_le_mul hm_pow hsum_pow).trans_eq (by
      dsimp only [C_mS]
      rw [pow_add]
      ring)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by omega : mN * D + (F * mD + 1) ≤ mD * D)))
  have hB_pow : (B + 1) ^ (mD * D) ≤ C_Bpow * (n + 1) ^ (E * mD - mN * D) := by
    have hm_lb : (n + 1) ^ (mN * D) ≤ m ^ (mD * D) :=
      (pow_mul _ _ _).trans_le <| (Nat.pow_le_pow_left
        (Nat.lt_pow_nthRoot_add_one hmD.ne' _).le D).trans_eq (pow_mul _ _ _).symm
    have hmul := (Nat.mul_le_mul_left ((W.tA z / m) ^ (mD * D)) hm_lb).trans <|
      (mul_pow _ _ _).symm.trans_le <|
        (Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _).trans (pow_mul_le_of_pow_le (W.hT_a z))
    have hdiv_pow : (W.tA z / m) ^ (mD * D) ≤ W.c0 ^ mD * (n + 1) ^ (E * mD - mN * D) :=
      Nat.le_of_mul_le_mul_right (hmul.trans <| (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hn1 (by omega : E * mD ≤ E * mD - mN * D + mN * D))
        ).trans_eq (by rw [pow_add, ← mul_assoc])) (Nat.pow_pos hn1)
    exact (add_pow_le_two_pow_mul (W.tA z / m) 2 _).trans <|
      (Nat.mul_le_mul_left _ (Nat.add_le_add hdiv_pow
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn1 (n := E * mD - mN * D))))).trans_eq
        (show _ = 2 ^ (mD * D) * (W.c0 ^ mD + 2 ^ (mD * D)) * (n + 1) ^ (E * mD - mN * D) by ring)
  have hCBf : (B + 1) * (n.size + 1) ^ (W.dLog + 2) ≤ (C_Bf + 1) * R := by
    refine le_of_pow_le_mul_pow (Nat.mul_pos hmD_pos hbD) ?_
    have hrt : (n + 1) ^ (bN * (mD * D)) ≤ R ^ (mD * D * bD) :=
      (pow_mul _ _ _).trans_le <| (Nat.pow_le_pow_left (Nat.lt_pow_nthRoot_add_one hbD.ne' _).le _
        ).trans_eq (by rw [← pow_mul, show bD * (mD * D) = mD * D * bD by ring])
    rw [mul_pow]
    exact ((Nat.mul_le_mul (Nat.mul_comm (mD * D) bD ▸ pow_mul_le_of_pow_le hB_pow)
      ((pow_mul (n.size + 1) (W.dLog + 2) _).symm ▸ hC_plog n)).trans_eq
      (show _ = C_Bf * (n + 1) ^ ((E * mD - mN * D) * bD + 1) by
        dsimp only [C_Bf]
        ring)).trans
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 hgap_B)).trans
        (Nat.mul_le_mul_left _ hrt))
  have hbw_val : ofBits bw = B := Nat.foldr_bit_bits B
  have hhon (i : ℕ) := winBlockStep_iterate_honest W.eS W.M W.buildWin (W.P z) (W.hM z) bw
    (fun pos hpos => let ⟨hL, hin⟩ := W.hbuildWin_spec z pos hpos (ofBits bw)
      ⟨hL, fun o ho => ((W.hbuildWin_cells (W.P z) pos (ofBits bw)).2.2 o ho).trans
        (Nat.le_add_left 2 _), hin⟩) i
  have hcfg_le (i : ℕ) : (eCfgOut ((fun s => next (W.P z, (s, bw)))^[i] (init d, []))).length ≤
      K_cfg * (W.sA z + (W.ι z).length.size + 2) :=
    (hhon i).2.2.1.trans (Nat.mul_le_mul_left K_cfg (by omega))
  have hcfg_lin (i : ℕ) : (eCfgOut ((fun s => next (W.P z, (s, bw)))^[i] (init d, []))).length ≤
      K_cfg * (C_mS + 1) * (n + 1) :=
    (hcfg_le i).trans ((Nat.mul_le_mul_left K_cfg
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hmS_bound)).trans_eq
      (mul_assoc _ _ _).symm)
  have hbig_sz : (n + B + 2).size + 1 ≤ K_szB * (n.size + 1) := by
    have hT1 : W.tA z ≤ (W.c0 + 1) * (n + 1) ^ (E + 1) :=
      (le_of_pow_le_mul_pow hD ((W.hT_a z).trans
        (Nat.mul_le_mul_left _ (Nat.le_self_pow hD.ne' _)))).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (Nat.le_succ E)))
    exact size_add_one_le_of_le_mul_pow (by
      dsimp only [B]
      linarith only [hT1, show n + 1 ≤ (n + 1) ^ (E + 1) from Nat.le_self_pow (by omega) _,
        Nat.div_le_self (W.tA z) m, add_mul (W.c0 + 1) 3 ((n + 1) ^ (E + 1))])
  have hbw_lin : bw.length ≤ K_szB * (n + 1) :=
    ((Nat.size_eq_bits_len B).symm ▸ (Nat.size_le_size (by omega : B ≤ n + B + 2)).trans
      ((Nat.le_succ _).trans hbig_sz)).trans
      (Nat.mul_le_mul_left K_szB (Nat.add_le_add_right (Nat.size_le_self n) 1))
  have hlogB : Nat.log 2 (B + 1) + 1 ≤ K_szB * (n.size + 1) :=
    Nat.size_eq_log_two_add_one (Nat.succ_ne_zero B) ▸
      (Nat.size_le_size (by omega : B + 1 ≤ n + B + 2)).trans ((Nat.le_succ _).trans hbig_sz)
  have hcP_z : (W.eP (W.P z)).length ≤ cP * (n + 1) := hcP z
  have hc1_eq : c1 * (n + 1) = 64 * (cP * (n + 1)) + 64 * (W.c0 * (n + 1)) +
      64 * (K_cfg * (C_mS + 1) * (n + 1)) + 64 * (K_szB * (n + 1)) + 64 * (n + 1) :=
    show (64 * (cP + W.c0 + K_cfg * (C_mS + 1) + K_szB + 1)) * (n + 1) = _ by ring
  have hrt_n : n + 1 ≤ R := nthRoot_pow_ge_succ hbD hbN_ge n
  refine ⟨bw, m, ?_, ?_, ?_, ?_⟩
  · rw [decide_eq_true_eq, (hhon m).2.1, hbw_val]
    have hsim := congrArg Prod.fst (simulate_desc W.eS eBit W.M (W.ι z) (B * m))
    change ((stepOut d ((W.ι z).map eBit))^[B * m] (init d, [])).2 = _ at hsim
    rw [hsim, ((W.hM z).runFrom_of_le
      (mul_comm B m ▸ (Nat.lt_mul_div_succ (W.tA z) (Nat.succ_pos _)).le)).2]
    simp only [indicator, hz, ↓reduceIte, List.map_cons, List.map_nil]
    decide
  · intro i _
    set s_i := (fun s => next (W.P z, (s, bw)))^[i] (init d, [])
    have h1_bound : (encProd W.eP (encProd eCfgOut encBits) (W.P z, (s_i, bw))).length +
        W.c0 * (n + 1) ≤ c1 * R :=
      (show _ ≤ c1 * (n + 1) by
        have := hcfg_lin i
        enc_len [s_i] at this ⊢).trans (Nat.mul_le_mul_left c1 hrt_n)
    have hterm3 : W.tWin (W.P z, s_i.1.inputPos, B) ≤ W.c0 * (n + 1) + c2 * R := by
      have hpow_sz := ((Nat.pow_le_pow_left hbig_sz W.dLog).trans_eq (mul_pow _ _ _)).trans <|
        Nat.mul_le_mul (Nat.pow_le_pow_right (n := K_szB) (Nat.succ_pos _)
            (by omega : W.dLog ≤ W.dLog + 2))
          (Nat.pow_le_pow_right (by omega : 0 < n.size + 1) (by omega : W.dLog ≤ W.dLog + 2))
      have h3 := (Nat.mul_le_mul_left W.c0
        (Nat.add_le_add_left (Nat.mul_le_mul_left (B + 1) hpow_sz) (n + 1))).trans_eq
        (show _ = W.c0 * (n + 1) + W.c0 * K_szB ^ (W.dLog + 2) *
          ((B + 1) * (n.size + 1) ^ (W.dLog + 2)) by ring)
      exact ((W.hT_win_honest z s_i.1.inputPos (hhon i).1 B).trans h3).trans <|
        Nat.add_le_add_left ((Nat.mul_le_mul_left _ hCBf).trans_eq (mul_assoc _ _ _).symm) _
    have h4_bound : (Dd + winBlockMaxVal d W.buildWin (W.P z, (s_i, bw)) + 2) ^ 6 *
        ((B + 1) * (Nat.log 2 (B + 1) + 1)) ≤ c3 * R := by
      have h2 := hlogB.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : W.dLog + 2 ≠ 0) _))
      exact ((Nat.mul_le_mul (Nat.pow_le_pow_left (show _ ≤ 2 * Dd + 4 by
            linarith only [(hhon i).2.2.2]) 6)
        (Nat.mul_le_mul_left _ h2)).trans_eq (by ring)).trans
        ((Nat.mul_le_mul_left _ hCBf).trans_eq (mul_assoc _ _ _).symm)
    rw [hbw_val]
    have hDt_eq : D_t * R = c1 * R + c2 * R + c3 * R + R :=
      show (c1 + c2 + c3 + 1) * R = _ by ring
    linarith only [h1_bound, hterm3, h4_bound, hDt_eq]
  · exact ((show (encProd W.eP eCfgOut
        (W.P z, (fun s => next (W.P z, (s, bw)))^[m] (init d, []))).length ≤ c1 * (n + 1) by
      have := hcfg_lin m
      enc_len at this ⊢).trans (Nat.mul_le_mul (show c1 ≤ c1 + c2 + c3 + 1 by omega) hrt_n)).trans
      (Nat.le_add_right _ _)
  · have hlist := length_encList_le eCfgOut
      ((List.range m).map fun i => (fun s => next (W.P z, (s, bw)))^[i + 1] (init d, []))
      (b := K_cfg * (W.sA z + (W.ι z).length.size + 2)) fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      exact hcfg_le (i + 1)
    rw [List.length_map, List.length_range] at hlist
    have hlist_lin := (hlist.trans (Nat.mul_le_mul_left m (by
      linarith only [show 1 ≤ K_cfg * (W.sA z + (W.ι z).length.size + 2) from
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)]))).trans <|
      (show m * (3 * (K_cfg * (W.sA z + (W.ι z).length.size + 2))) =
        3 * K_cfg * (m * (W.sA z + (W.ι z).length.size + 2)) by ring).trans_le
        ((Nat.mul_le_mul_left _ hmS_bound).trans_eq
          (show _ = 3 * (K_cfg * (C_mS + 1) * (n + 1)) by ring))
    have hDu_eq : D_u * (n + 1) =
        8 * (K_cfg * (C_mS + 1) * (n + 1)) + 4 * (K_szB * (n + 1)) + 16 * (n + 1) :=
      show (8 * K_cfg * (C_mS + 1) + 4 * K_szB + 16) * (n + 1) = _ by ring
    rw [length_encProd (enc₁ := encBits), encBits_apply]
    dsimp only [next] at hlist_lin ⊢
    omega

private lemma wcChainNext_inO {A : Set (List Bool)} {E F D : ℕ}
    (W : WindowedVirtualInput A E F D) :
    let d := desc W.eS eBit W.M
    ComputableInOWithOutput (fun x => (winBlockStep d W.buildWin x, true))
      (encProd W.eP (encProd eCfgOut encBits))
      (encProd eCfgOut encBool)
      (fun q =>
        let eInB := encProd W.eP (encProd eCfgOut encBits)
        (eInB q).length +
          W.tWin (q.1, q.2.1.1.inputPos, ofBits q.2.2) +
          (descLen d + winBlockMaxVal d W.buildWin q + 2) ^ 6 *
            ((ofBits q.2.2 + 1) * (Nat.log 2 (ofBits q.2.2 + 1) + 1)))
      (fun q =>
        let eInB := encProd W.eP (encProd eCfgOut encBits)
        (eInB q).length +
          W.tWin (q.1, q.2.1.1.inputPos, ofBits q.2.2) +
          (descLen d + winBlockMaxVal d W.buildWin q + 2) ^ 6 *
            ((ofBits q.2.2 + 1) * (Nat.log 2 (ofBits q.2.2 + 1) + 1))) :=
  ((winBlockStep_inO (desc W.eS eBit W.M) W.buildWin W.tWin W.hbuildWin_inO
    fun p pos B => ⟨(W.hbuildWin_cells p pos B).1, (W.hbuildWin_cells p pos B).2.1⟩).prod
    (ComputableInOWithOutput.const (encMid := encBool) true)).mono 2
    (fun ⟨_, ⟨_, _⟩, _⟩ => by dsimp only; omega) (fun ⟨_, ⟨_, _⟩, _⟩ => by dsimp only; omega)

/-- **Base case (`E + F < 2 * D`):** a `WindowedVirtualInput` machine with `E/D + F/D < 2` and
`F < D` places `A` into `Σ₂TIME(n^{aN/aD})` for ANY `aN / aD > 1`. -/
private theorem mem_SigmaTwoTIME_of_windowedVirtualInput_base {A : Set (List Bool)}
    {E F D aN aD : ℕ} (W : WindowedVirtualInput A E F D)
    (hD : 0 < D) (haD : 0 < aD) (haN : aD < aN) (hFD : F < D) (hEF : E + F < 2 * D) :
    A ∈ SigmaTwoTIME encBits (fun m => Nat.nthRoot aD ((m + 1) ^ aN) + 1) := by
  let mN : ℕ := 2 * (D - F) - 1
  let mD : ℕ := 2 * D
  have hmD : 0 < mD := by dsimp only [mD]; omega
  have hmN_eq : mN + 2 * F + 1 = 2 * D := by dsimp only [mN]; omega
  have hm_space : mN * D + F * mD < mD * D := by dsimp only [mD]; nlinarith
  have hB_time : E * mD * aD < (mN * aD + aN * mD) * D := by
    have h7 := Nat.mul_lt_mul_of_pos_right (show 2 * E * aD < mN * aD + 2 * aN * D by nlinarith) hD
    dsimp only [mD]
    linarith
  obtain ⟨hsound, D_u, D_t, hcomp⟩ :=
    windowedVirtualInput_chain_bounds W hD haD hmD hm_space hB_time haN.le
  set d := desc W.eS eBit W.M
  refine mem_SigmaTwoTIME_of_chain (eS := eCfgOut)
    (t := fun m => Nat.nthRoot aD ((m + 1) ^ aN) + 1) (s₀ := (init d, []))
    (next := winBlockStep d W.buildWin) W.hP_inO (wcChainNext_inO W)
    (computableInO_decide_one_eq_output W.eP eCfg) hsound
    ⟨4 * (D_t + D_u + 1), fun z hz => ?_⟩
  obtain ⟨bw, m, hacc, hTn, hTg, hu⟩ := hcomp z hz
  refine ⟨bw, m, hacc, fun i hi => ?_, ?_, ?_⟩
  · exact (hTn i hi).trans
      (Nat.add_le_add (Nat.mul_le_mul (by omega) (Nat.le_add_left _ _)) (by omega))
  · exact hTg.trans
      (Nat.add_le_add (Nat.mul_le_mul (by omega) (Nat.le_add_left _ _)) (by omega))
  · exact (hu.trans (Nat.mul_le_mul_left D_u (nthRoot_pow_ge_succ haD haN.le z.length))).trans
      ((Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_right _ _))

/-- **One contraction step:** given `W : WindowedVirtualInput A E F D` with `F < D` and any rational
`bN / bD ≥ 1` with `E/D + F/D < 1 + bN/bD`, produces `c_v` and `P_good` such that
`z ∈ A ↔ ∃ v, |v| = c_v * (|z| + 1) ∧ delimit z ++ v ∈ P_good` and
`P_goodᶜ ∈ NTIME(M^{bN / bD})`. -/
private theorem exists_coNTIME_of_windowedVirtualInput_step {A : Set (List Bool)}
    {E F D bN bD : ℕ} (W : WindowedVirtualInput A E F D)
    (hD : 0 < D) (hbD : 0 < bD) (hbN : bD ≤ bN) (hFD : F < D)
    (hstep : (E + F) * bD < (bD + bN) * D) :
    ∃ (c_v : ℕ) (P_good : Set (List Bool)),
      (∀ z : List Bool, z ∈ A ↔ ∃ v : List Bool, v.length = c_v * (z.length + 1) ∧
        delimit z ++ v ∈ P_good) ∧
      P_goodᶜ ∈ NTIME encBits (fun m => Nat.nthRoot bD ((m + 1) ^ bN) + 1) := by
  let mD : ℕ := 2 * bD * D
  let mN : ℕ := 2 * bD * (D - F) - 1
  have hmD : 0 < mD := by dsimp only [mD]; positivity
  have h1 : mN + 1 = 2 * bD * (D - F) := by
    have : 1 ≤ 2 * bD * (D - F) := Nat.mul_pos (by omega) (by omega)
    dsimp only [mN]
    omega
  have h2 : 2 * bD * (D - F) + 2 * bD * F = 2 * bD * D := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hFD.le]
  have hm_space : mN * D + F * mD < mD * D := by dsimp only [mD]; nlinarith
  have hB_time : E * mD * bD < (mN * bD + bN * mD) * D := by
    have hmul : 2 * bD * ((E + F) * bD) + 2 * bD ≤ 2 * bD * ((bD + bN) * D) := by
      have := Nat.mul_le_mul_left (2 * bD) (hstep : (E + F) * bD + 1 ≤ (bD + bN) * D)
      nlinarith
    have h5 : 2 * bD * (D - F) * bD + 2 * bD * (F * bD) = 2 * bD * D * bD := by
      have := congrArg (· * bD) h2
      linarith
    have h8 := Nat.mul_lt_mul_of_pos_right
      (show 2 * bD * (E * bD) + bD < 2 * bD * (D - F) * bD + bN * (2 * bD * D) by nlinarith) hD
    dsimp only [mD]
    nlinarith
  obtain ⟨hsound, D_u, D_t, hcomp⟩ :=
    windowedVirtualInput_chain_bounds W hD hbD hmD hm_space hB_time hbN
  exact exists_coNTIME_of_chain hbD hbN W.hP_inO (wcChainNext_inO W)
    (computableInO_decide_one_eq_output W.eP eCfg) hsound
    ⟨D_u, 4 * D_t + 4, fun z hz => by
      obtain ⟨bw, m, hacc, hTn, hTg, hu⟩ := hcomp z hz
      exact ⟨bw, m, hacc,
        fun i hi => (hTn i hi).trans
          (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)),
        hTg.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)), hu⟩⟩

private lemma lam_sub_one_eq {cN sN cD : ℕ} (hcD : 0 < cD) (hcs : cD < cN + sN) :
    1 < (cN + sN : ℝ) / cD ∧ (cN + sN : ℝ) / cD - 1 = ((cN + sN - cD : ℕ) : ℝ) / cD := by
  have hcD_pos : (0 : ℝ) < cD := by exact_mod_cast hcD
  refine ⟨(one_lt_div hcD_pos).mpr (by exact_mod_cast hcs), ?_⟩
  rw [Nat.cast_sub hcs.le]
  push_cast
  field_simp

/-- **Clean real-parameterized `J`-step `S(a)-E` contraction:**
if `W : WindowedVirtualInput B E F D` has `F < D` and `(E + F) / D` satisfies the `J`-step
contraction bound under `WindowedSlowdown cN sN cD`, then `B ∈ Σ₂TIME(M^{aN/aD})`. -/
private theorem mem_SigmaTwoTIME_of_windowedVirtualInput_of_gap {cN sN cD aN aD : ℕ}
    (hcD : 0 < cD) (hcN : cD ≤ cN) (hcs : cD < cN + sN) (haD : 0 < aD) (haN : aD < aN)
    (hSlow : WindowedSlowdown cN sN cD) :
    ∀ (J : ℕ) {B : Set (List Bool)} {E F D : ℕ},
      0 < D → F < D →
      WindowedVirtualInput B E F D →
      ((cN + sN : ℝ) / cD) ^ J *
          (((cN + sN : ℝ) / cD) / ((cN + sN : ℝ) / cD - 1) - ((E + F : ℝ) / D)) >
        ((cN + sN : ℝ) / cD) / ((cN + sN : ℝ) / cD - 1) - 2 →
      B ∈ SigmaTwoTIME encBits (fun m => Nat.nthRoot aD ((m + 1) ^ aN) + 1) := by
  set lam : ℝ := (cN + sN : ℝ) / cD
  have hcD_pos : (0 : ℝ) < cD := by exact_mod_cast hcD
  obtain ⟨hlam_gt1, hlam1_eq⟩ := lam_sub_one_eq hcD hcs
  have hlam1_pos : 0 < lam - 1 := sub_pos.mpr hlam_gt1
  set xstar : ℝ := lam / (lam - 1)
  have hxstar1 : (lam - 1) * (xstar - 1) = 1 := by
    dsimp only [xstar]
    field_simp [hlam1_pos.ne']
    ring
  intro J
  induction J with
  | zero =>
    intro B E F D hD hFD W hgap
    simp only [pow_zero, one_mul] at hgap
    have hEF_nat : E + F < 2 * D := by
      exact_mod_cast (div_lt_iff₀ (by exact_mod_cast hD : (0 : ℝ) < D)).mp
        (show (E + F : ℝ) / D < 2 by linarith)
    exact mem_SigmaTwoTIME_of_windowedVirtualInput_base W hD haD haN hFD hEF_nat
  | succ J ih =>
    intro B E F D hD hFD W hgap
    by_cases hEF : E + F < 2 * D
    · exact mem_SigmaTwoTIME_of_windowedVirtualInput_base W hD haD haN hFD hEF
    · push Not at hEF
      have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD
      set x : ℝ := (E + F : ℝ) / D
      have hx_ge2 : 2 ≤ x := (le_div_iff₀ hD_pos).mpr (by exact_mod_cast hEF)
      have hstep_gap : lam ^ J * (xstar - lam * (x - 1)) > xstar - 2 := by
        have hrew : xstar - lam * (x - 1) = lam * (xstar - x) := by linarith
        rw [hrew, show lam ^ J * (lam * (xstar - x)) = lam ^ (J + 1) * (xstar - x) by
          rw [pow_succ]; ring]
        linarith
      set δ_gap : ℝ := (lam ^ J * (xstar - lam * (x - 1)) - (xstar - 2)) / (2 * lam ^ (J + 1))
      have hx_lt_xstar : x < xstar := by nlinarith [one_le_pow₀ (n := J + 1) hlam_gt1.le]
      have hx1_sp : (sN : ℝ) * (x - 1) < cD := by
        have hden : (0 : ℝ) < (cN + sN - cD : ℕ) := by exact_mod_cast (by omega : 0 < cN + sN - cD)
        have h1 : ((cN + sN - cD : ℕ) : ℝ) * (xstar - 1) = cD := by
          have := hxstar1
          rw [hlam1_eq, div_mul_eq_mul_div, div_eq_iff hcD_pos.ne', one_mul] at this
          exact this
        have hs_le : (sN : ℝ) ≤ (cN + sN - cD : ℕ) := by
          exact_mod_cast (by omega : sN ≤ cN + sN - cD)
        nlinarith
      set δ_sp : ℝ := (cD - (sN : ℝ) * (x - 1)) / (2 * (sN + 1))
      have hδsp_pos : 0 < δ_sp := div_pos (sub_pos.mpr hx1_sp) (by positivity)
      set δ := min δ_gap δ_sp
      have hδ : 0 < δ := lt_min (div_pos (sub_pos.mpr hstep_gap) (by positivity)) hδsp_pos
      obtain ⟨bD, hbD_gt⟩ := exists_nat_gt (2 / δ)
      have hbD : 0 < bD := by exact_mod_cast lt_trans (by positivity : (0 : ℝ) < 2 / δ) hbD_gt
      have hbD_pos : (0 : ℝ) < bD := by exact_mod_cast hbD
      set bN : ℕ := ⌊(x - 1) * bD⌋₊ + 1
      have hbN_gt : (x - 1) * bD < bN := by exact_mod_cast Nat.lt_floor_add_one ((x - 1) * bD)
      have hbN_le : (bN : ℝ) ≤ (x - 1) * bD + 1 := by
        dsimp only [bN]
        push_cast
        linarith [Nat.floor_le (show (0 : ℝ) ≤ (x - 1) * bD by nlinarith)]
      have hbN_ge : bD ≤ bN := by
        exact_mod_cast (lt_of_le_of_lt (by nlinarith : (bD : ℝ) ≤ (x - 1) * bD) hbN_gt).le
      have hstep_nat : (E + F) * bD < (bD + bN) * D := by
        suffices (E + F : ℝ) * bD < (bD + bN : ℝ) * D from by exact_mod_cast this
        have : (E + F : ℝ) = x * D := (div_eq_iff hD_pos.ne').mp rfl
        nlinarith
      have hb_ratio_lt : (bN : ℝ) / bD < (x - 1) + δ :=
        (div_lt_iff₀ hbD_pos).mpr (by linarith [(div_lt_iff₀ hδ).mp hbD_gt])
      obtain ⟨c_v, P_good, hB_iff, hP_NTIME⟩ :=
        exists_coNTIME_of_windowedVirtualInput_step W hD hbD hbN_ge hFD hstep_nat
      obtain ⟨W'⟩ := hSlow hbD hbN_ge hP_NTIME
      have hW'_space : bN * sN < bD * cD := by
        suffices (bN : ℝ) * sN < bD * cD from by exact_mod_cast this
        have h1 : (bN : ℝ) / bD < (x - 1) + δ_sp :=
          hb_ratio_lt.trans_le (by linarith [min_le_right δ_gap δ_sp])
        have h4 : ((sN : ℝ) + 1) * δ_sp = (cD - (sN : ℝ) * (x - 1)) / 2 := by
          dsimp only [δ_sp]
          field_simp
        have h2 : (sN : ℝ) * ((bN : ℝ) / bD) < cD := by
          nlinarith [mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg (α := ℝ) sN)]
        linarith [(div_lt_iff₀ hbD_pos).mp (by rwa [mul_div_assoc'] at h2)]
      have hW'_gap :
          lam ^ J * (xstar - ((bN * cN + bN * sN : ℝ) / (bD * cD : ℕ))) > xstar - 2 := by
        rw [show ((bN * cN + bN * sN : ℝ) / (bD * cD : ℕ)) = lam * ((bN : ℝ) / bD) by
          dsimp only [lam]
          push_cast
          field_simp]
        have h1 : (bN : ℝ) / bD < (x - 1) + δ_gap :=
          hb_ratio_lt.trans_le (by linarith [min_le_left δ_gap δ_sp])
        have hpos : (0 : ℝ) < lam ^ (J + 1) := by positivity
        have h3 : lam ^ (J + 1) * δ_gap =
            (lam ^ J * (xstar - lam * (x - 1)) - (xstar - 2)) / 2 := by
          dsimp only [δ_gap]
          field_simp [hpos.ne']
        have hpow : lam ^ J * lam = lam ^ (J + 1) := (pow_succ lam J).symm
        nlinarith [mul_lt_mul_of_pos_left h1 hpos]
      exact exists_linear_mem_SigmaTwoTIME haD haN.le
        (ih (Nat.mul_pos hbD hcD) hW'_space (by simpa only [compl_compl] using W')
          (by simpa only [Nat.cast_mul, Nat.cast_add] using hW'_gap))
        hB_iff

/-- **Conditional `coNTIME(M^r) ⊆ Σ₂TIME(M^a)` contraction under `WindowedSlowdown`:**
with `1 ≤ c = cN / cD` and `δ = sN / cD`, whenever `r · (c + δ - 1) < 1` — i.e.,
`rN * (cN + sN - cD) < rD * cD` (which forces `0 < cD`, `0 < rD`, and `rN * sN < rD * cD` since
`cD ≤ cN`) — every `L ∈ NTIME(M^{rN / rD})` satisfies `Lᶜ ∈ Σ₂TIME(M^{aN / aD})` for every
`aN / aD > 1`. -/
theorem coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_windowedSlowdown {cN sN cD rN rD aN aD : ℕ}
    (hcN : cD ≤ cN) (haD : 0 < aD) (haN : aD < aN)
    (hSlow : WindowedSlowdown cN sN cD)
    (hr_lt : rN * (cN + sN - cD) < rD * cD) :
    ∀ {L : Set (List Bool)},
      L ∈ NTIME encBits (fun m => Nat.nthRoot rD ((m + 1) ^ rN) + 1) →
      Lᶜ ∈ SigmaTwoTIME encBits (fun m => Nat.nthRoot aD ((m + 1) ^ aN) + 1) := by
  have hrD : 0 < rD := Nat.pos_of_ne_zero fun h => by simp [h] at hr_lt
  intro L hL
  by_cases hrN : rD ≤ rN
  · have hcore : ∀ {cN sN cD : ℕ}, cD ≤ cN → cD < cN + sN →
        WindowedSlowdown cN sN cD → rN * (cN + sN - cD) < rD * cD →
        Lᶜ ∈ SigmaTwoTIME encBits (fun m => Nat.nthRoot aD ((m + 1) ^ aN) + 1) := by
      intro cN sN cD hcN hcs hSlow hr_lt
      have hcD : 0 < cD := Nat.pos_of_ne_zero fun h => by simp [h] at hr_lt
      obtain ⟨W⟩ := hSlow hrD hrN hL
      set lam : ℝ := (cN + sN : ℝ) / cD
      obtain ⟨hlam_gt1, hlam1_eq⟩ := lam_sub_one_eq hcD hcs
      set xstar : ℝ := lam / (lam - 1)
      set x0 : ℝ := ((rN * cN + rN * sN : ℕ) : ℝ) / ((rD * cD : ℕ) : ℝ)
      have hx0_lt : x0 < xstar := by
        have hx0_eq : x0 = lam * ((rN : ℝ) / rD) := by
          dsimp only [x0, lam]
          push_cast
          field_simp
        rw [hx0_eq, show xstar = lam * (1 / (lam - 1)) by dsimp only [xstar]; ring]
        refine mul_lt_mul_of_pos_left ?_ (by linarith)
        rw [lt_div_iff₀ (sub_pos.mpr hlam_gt1), hlam1_eq, div_mul_div_comm,
          div_lt_one (by positivity)]
        exact_mod_cast hr_lt
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
        ((tendsto_pow_atTop_atTop_of_one_lt hlam_gt1).eventually_gt_atTop
          ((xstar - 2) / (xstar - x0)))
      exact mem_SigmaTwoTIME_of_windowedVirtualInput_of_gap hcD hcN hcs haD haN hSlow J
        (Nat.mul_pos hrD hcD) ((Nat.mul_le_mul_left rN (by omega)).trans_lt hr_lt)
        W (by simpa only [x0, Nat.cast_add, Nat.cast_mul] using
          (div_lt_iff₀ (sub_pos.mpr hx0_lt)).mp (hJ J le_rfl))
    by_cases hcs : cD < cN + sN
    · exact hcore hcN hcs hSlow hr_lt
    · have hcD : 0 < cD := Nat.pos_of_ne_zero fun h => by simp [h] at hr_lt
      obtain ⟨rfl, rfl⟩ : cN = cD ∧ sN = 0 := by omega
      refine hcore (cN := (rN + 1) * cN + 1) (sN := 0) (cD := (rN + 1) * cN)
        (Nat.le_succ _) (by omega) (fun {A E D} hD hDE hA => ?_) (by
          rw [Nat.add_zero, Nat.add_sub_cancel_left, Nat.mul_one]
          exact (Nat.lt_succ_self rN).trans_le ((Nat.le_mul_of_pos_left _ hrD).trans
            (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hcD))))
      obtain ⟨W⟩ := hSlow hD hDE hA
      have hDcD : D * ((rN + 1) * cN) = (rN + 1) * (D * cN) := by ring
      exact ⟨{ W with
        c0 := max W.c0 (W.c0 ^ (rN + 1))
        hT_win_honest := fun z pos hpos B => (W.hT_win_honest z pos hpos B).trans
          (Nat.mul_le_mul_right _ (le_max_left _ _))
        hι_len := fun z => (W.hι_len z).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
        hT_a := fun z => hDcD ▸ (pow_mul_le_of_pow_le (W.hT_a z)).trans
          (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (by nlinarith)))
        hS_a := fun z => hDcD ▸ by
          simpa only [Nat.mul_zero, Nat.zero_mul] using
            (pow_mul_le_of_pow_le (W.hS_a z)).trans (Nat.mul_le_mul_right _ (le_max_right _ _)) }⟩
  · refine SigmaTwoTIME_mono_of_le_mul_add (C := 1) (fun m => ?_)
      (compl_mem_SigmaTwoTIME_of_mem_NTIME hL)
    have hle : Nat.nthRoot rD ((m + 1) ^ rN) ≤ m + 1 :=
      (Nat.pow_le_pow_iff_left hrD.ne').mp ((Nat.pow_nthRoot_le (.inl hrD.ne')).trans
        (Nat.pow_le_pow_right (Nat.succ_pos m) (by omega)))
    linarith only [hle, nthRoot_pow_ge_succ haD haN.le m]

/-! ### Part 4: Virtual zero-padding `WindowedSlowdown` from `NTIME(n) ⊆ TISP(t, s)` -/

/-- `n ↦ List.replicate n (some 1)` in `encList eSym` in linear time. -/
private lemma wcRepSomeOne_inO :
    ComputableInOWithOutput (fun n : ℕ => List.replicate n (some 1)) encUnary (encList eSym)
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
  have hrep : ComputableInOWithOutput (fun n : ℕ => List.replicate n false) encUnary encBits
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) :=
    (ComputableInDegree.bitsReplicate false).inO_one
  exact (codeBits_inO.comp_linear hrep).of_enc_eq fun n =>
    congrArg (encList eSym) (by simp only [Function.comp_apply, List.map_replicate, eBit]; rfl)

/-- Parameter for a virtually zero-padded bitstring `delimit z ++ List.replicate padLen false`. -/
private structure VPadWinParam where
  framedBits : List Bool
  totalLen : ℕ

private enc_structure encVPadWinParam : VPadWinParam where
  framedBits : encBits,
  totalLen : encNat

/-- Radius-`B` coded input-window builder for `fy ++ List.replicate (tot - fy.length) false` around
`pos`, running in linear time `O(|eQ q| + B)` (independent of `tot`!). -/
private def buildVPadWin (q : VPadWinParam × (ℕ × ℕ)) : Tape :=
  let fy := q.1.framedBits
  let tot := q.1.totalLen
  let pos := q.2.1
  let B := q.2.2
  let f1 := fy.length + 1
  let fwd : List (Option ℕ) := some 0 :: fy.map fun b => some (eBit b + 1)
  let rev : List (Option ℕ) := (fy.reverse.map fun b => some (eBit b + 1)) ++ [some 0]
  let p_cl := min pos f1
  let r1 := (fwd.drop p_cl).take (B + 1)
  let r2_cnt := min (pos + B + 1) (tot + 1) - max pos f1
  let right := (r1 ++ List.replicate r2_cnt (some 1)).take (B + 1)
  let l0_cnt := min B (pos - (tot + 1))
  let l1_cnt := min (B - l0_cnt) (min pos (tot + 1) - f1)
  let l2 := (rev.drop (f1 - p_cl)).take B
  let left := (List.replicate l0_cnt none ++ List.replicate l1_cnt (some 1) ++ l2 ++
    List.replicate B none).take B
  ⟨0, left, right⟩

private lemma buildVPadWin_cells (p : VPadWinParam) (pos B : ℕ) :
    (buildVPadWin (p, pos, B)).head = 0 ∧
    cells (buildVPadWin (p, pos, B)) ≤ 2 * B + 1 ∧
    ∀ o ∈ (buildVPadWin (p, pos, B)).left ++ (buildVPadWin (p, pos, B)).right, o.getD 0 ≤ 2 := by
  refine ⟨rfl, by simp only [cells, buildVPadWin, List.length_take]; omega, fun o ho => ?_⟩
  have hrep {n : ℕ} {v : Option ℕ} (hv : v.getD 0 ≤ 2) (h : o ∈ List.replicate n v) :
      o.getD 0 ≤ 2 :=
    (List.eq_of_mem_replicate h).symm ▸ hv
  have hbits {l : List Bool} (h : o ∈ l.map fun b => some (eBit b + 1)) : o.getD 0 ≤ 2 := by
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp h
    cases b <;> decide
  simp only [buildVPadWin, List.mem_append] at ho
  rcases ho with ho | ho
  · have h1 := List.mem_of_mem_take ho
    simp only [List.mem_append] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · exact hrep (by decide) h1
    · exact hrep (by decide) h1
    · rcases List.mem_append.mp (List.mem_of_mem_drop (List.mem_of_mem_take h1)) with h2 | h2
      · exact hbits h2
      · obtain rfl := List.mem_singleton.mp h2
        decide
    · exact hrep (by decide) h1
  · rcases List.mem_append.mp (List.mem_of_mem_take ho) with h1 | h1
    · rcases List.mem_cons.mp (List.mem_of_mem_drop (List.mem_of_mem_take h1)) with rfl | h2
      · decide
      · exact hbits h2
    · exact hrep (by decide) h1

private lemma inCell_vpad_eq (fy : List Bool) (padLen : ℕ) (z : ℤ) :
    inCell ((fy ++ List.replicate padLen false).map eBit) z =
      if z < 0 then none
      else if z = 0 then some 0
      else if z ≤ fy.length then (fy[z.toNat - 1]?).map (fun b => eBit b + 1)
      else if z ≤ fy.length + padLen then some 1
      else none := by
  unfold inCell
  by_cases hz0 : z = 0
  · subst hz0
    simp
  · by_cases hlt : z < 0
    · simp only [hz0, ↓reduceIte, hlt, show ¬ (0 : ℤ) < z by omega]
    · simp only [hz0, ↓reduceIte, hlt, show (0 : ℤ) < z by omega, List.map_append,
        List.map_replicate, List.getElem?_append, List.length_map,
        show (z - 1).toNat = z.toNat - 1 by omega]
      by_cases hle1 : z ≤ fy.length
      · simp only [hle1, ↓reduceIte, show z.toNat - 1 < fy.length by omega, List.getElem?_map,
          Option.map_map]
        rfl
      · simp only [hle1, ↓reduceIte, show ¬ z.toNat - 1 < fy.length by omega,
          List.getElem?_replicate]
        by_cases hle2 : z ≤ fy.length + padLen
        · simp only [hle2, ↓reduceIte, show z.toNat - 1 - fy.length < padLen by omega]
          rfl
        · simp only [hle2, ↓reduceIte, show ¬ z.toNat - 1 - fy.length < padLen by omega]
          rfl

private lemma buildVPadWin_spec (fy : List Bool) (padLen pos B : ℕ) :
    let t := buildVPadWin (⟨fy, fy.length + padLen⟩, pos, B)
    t.left.length = B ∧
    ∀ i : ℤ, -(B : ℤ) ≤ i → i ≤ B →
      cellAt t i = inCell ((fy ++ List.replicate padLen false).map eBit) (pos + i) := by
  dsimp only
  set f1 := fy.length + 1
  set tot := fy.length + padLen
  set fwd : List (Option ℕ) := some 0 :: fy.map fun b => some (eBit b + 1)
  set rev : List (Option ℕ) := (fy.reverse.map fun b => some (eBit b + 1)) ++ [some 0]
  have hfwd_len : fwd.length = f1 := by simp [fwd, f1]
  have hrev_eq : rev = fwd.reverse := by simp [rev, fwd, List.map_reverse]
  have hrev_len : rev.length = f1 := by rw [hrev_eq, List.length_reverse, hfwd_len]
  have hfwd_get (k : ℕ) (hk : k < f1) :
      fwd[k]?.getD none = inCell ((fy ++ List.replicate padLen false).map eBit) k := by
    rw [inCell_vpad_eq]
    rcases k with _ | k
    · simp [fwd]
    · have hk' : k < fy.length := by omega
      simp only [fwd, List.getElem?_cons_succ, List.getElem?_map, Option.getD_some,
        List.getElem?_eq_getElem hk', Option.map_some, show ¬ ((k + 1 : ℕ) : ℤ) < 0 by omega,
        show ((k + 1 : ℕ) : ℤ) ≠ 0 by omega, show ((k + 1 : ℕ) : ℤ) ≤ fy.length by omega,
        ↓reduceIte, Int.toNat_natCast, Nat.add_sub_cancel]
  have hin_pad {j : ℕ} (hlo : f1 ≤ j) (hhi : j ≤ tot) :
      inCell ((fy ++ List.replicate padLen false).map eBit) j = some 1 := by
    rw [inCell_vpad_eq]
    simp only [show ¬ (j : ℤ) < 0 by omega, show (j : ℤ) ≠ 0 by omega,
      show ¬ (j : ℤ) ≤ fy.length by omega, show (j : ℤ) ≤ fy.length + padLen by omega, ↓reduceIte]
  have hin_hi {j : ℕ} (hj : tot < j) :
      inCell ((fy ++ List.replicate padLen false).map eBit) j = none := by
    rw [inCell_vpad_eq]
    simp only [show ¬ (j : ℤ) < 0 by omega, show (j : ℤ) ≠ 0 by omega,
      show ¬ (j : ℤ) ≤ fy.length by omega, show ¬ (j : ℤ) ≤ fy.length + padLen by omega, ↓reduceIte]
  refine ⟨by simp only [buildVPadWin, List.length_take, List.length_append, List.length_replicate]
             omega,
    fun i hlo hhi => ?_⟩
  by_cases hi : 0 ≤ i
  · simp only [cellAt, ite_eq_left hi, buildVPadWin]
    set k := i.toNat
    have hkB : k < B + 1 := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hkB,
      show (pos : ℤ) + i = ((pos + k : ℕ) : ℤ) by omega]
    set p_cl := min pos f1
    set r1 := (fwd.drop p_cl).take (B + 1)
    set r2_cnt := min (pos + B + 1) (tot + 1) - max pos f1
    have hr1_len : r1.length = min (B + 1) (f1 - p_cl) := by
      simp only [r1, List.length_take, List.length_drop, hfwd_len]
    by_cases hlt1 : pos + k < f1
    · have hp_eq : p_cl = pos := Nat.min_eq_left (by omega)
      rw [List.getElem?_append_left (by omega)]
      simpa only [r1, List.getElem?_take_of_lt hkB, List.getElem?_drop, hp_eq] using
        hfwd_get (pos + k) hlt1
    · have hk_ge : r1.length ≤ k := by omega
      have hr1_exact : pos + r1.length = max pos f1 := by omega
      rw [List.getElem?_append_right hk_ge, List.getElem?_replicate]
      by_cases hle2 : pos + k ≤ tot
      · rw [ite_eq_left (by omega : k - r1.length < r2_cnt), Option.getD_some,
          hin_pad (by omega) hle2]
      · rw [ite_eq_right (by omega : ¬ k - r1.length < r2_cnt), Option.getD_none,
          hin_hi (by omega)]
  · simp only [cellAt, ite_eq_right hi, buildVPadWin]
    set k := (-i - 1).toNat
    have hkB : k < B := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hkB,
      show (pos : ℤ) + i = (pos : ℤ) - 1 - k by omega]
    set p_cl := min pos f1
    set l0_cnt := min B (pos - (tot + 1))
    set l1_cnt := min (B - l0_cnt) (min pos (tot + 1) - f1)
    set l2 := (rev.drop (f1 - p_cl)).take B
    have hl2_len : l2.length = min B p_cl := by
      simp only [l2, List.length_take, List.length_drop, hrev_len]
      omega
    by_cases hneg : (pos : ℤ) - 1 - k < 0
    · rw [inCell_vpad_eq, ite_eq_left hneg, List.getElem?_append_right (by
        simp only [List.length_append, List.length_replicate, hl2_len]
        omega), List.getElem?_replicate]
      split_ifs <;> rfl
    · set j := pos - 1 - k
      rw [show (pos : ℤ) - 1 - k = (j : ℤ) by omega]
      by_cases hgt_tot : tot < j
      · rw [hin_hi hgt_tot, List.getElem?_append_left (by simp; omega),
          List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
          List.getElem?_replicate, ite_eq_left (by omega : k < l0_cnt), Option.getD_some]
      · by_cases hge_f1 : f1 ≤ j
        · rw [hin_pad hge_f1 (by omega), List.getElem?_append_left (by simp; omega),
            List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by simp; omega), List.length_replicate,
            List.getElem?_replicate, ite_eq_left (by omega : k - l0_cnt < l1_cnt),
            Option.getD_some]
        · have hl01 : l0_cnt + l1_cnt = pos - p_cl := by omega
          rw [List.getElem?_append_left (by
              simp only [List.length_append, List.length_replicate, hl2_len]
              omega),
            List.getElem?_append_right (by
              simp only [List.length_append, List.length_replicate]
              omega)]
          simp only [List.length_append, List.length_replicate, l2,
            List.getElem?_take_of_lt (by omega : k - (l0_cnt + l1_cnt) < B),
            List.getElem?_drop, hrev_eq]
          rw [List.getElem?_reverse (by omega),
            show fwd.length - 1 - (f1 - p_cl + (k - (l0_cnt + l1_cnt))) = j by omega]
          exact hfwd_get j (by omega)

private def vpadWinTime (q : VPadWinParam × (ℕ × ℕ)) : ℕ :=
  (encProd encVPadWinParam (encProd encNat encNat) q).length + q.2.2

private lemma buildVPadWin_inO :
    ComputableInOWithOutput buildVPadWin (encProd encVPadWinParam (encProd encNat encNat)) eTape
      vpadWinTime vpadWinTime := by
  let Q := VPadWinParam × (ℕ × ℕ)
  let eQ := encProd encVPadWinParam (encProd encNat encNat)
  let enc4 := encProd encNat (encProd encNat (encProd encNat encNat))
  let Deg (f : ℕ × ℕ × ℕ × ℕ → ℕ) := ComputableInDegree f enc4 encNat 1 1
  let InW {β : Type} (eβ : β ↪ List Bool) (f : Q → β) :=
    ComputableInOWithOutput f eQ eβ vpadWinTime vpadWinTime
  let args (q : Q) : ℕ × ℕ × ℕ × ℕ := (q.1.framedBits.length + 1, q.1.totalLen + 1, q.2.1, q.2.2)
  have hfy_le (q : Q) : q.1.framedBits.length ≤ (eQ q).length := by
    have := encVPadWinParam_framedBits_length_le q.1
    enc_len [eQ] at this ⊢
  have hfy := encVPadWinParam_framedBits_inO.comp_linear
    (ComputableInOWithOutput.fst encVPadWinParam (encProd encNat encNat))
  have htot := encVPadWinParam_totalLen_inO.comp_linear
    (ComputableInOWithOutput.fst encVPadWinParam (encProd encNat encNat))
  have hpos := (ComputableInOWithOutput.snd encVPadWinParam (encProd encNat encNat)).fst'
  have hB := (ComputableInOWithOutput.snd encVPadWinParam (encProd encNat encNat)).snd'
  have hargs :
    ComputableInOWithOutput args eQ enc4 (fun q => (eQ q).length) (fun q => (eQ q).length) :=
    (((ComputableInOWithOutput.of_linear ComputableInDegree.natSucc).comp_linear
        (ComputableInOWithOutput.lengthNat.comp_linear hfy)).prod
      (((ComputableInOWithOutput.of_linear ComputableInDegree.natSucc).comp_linear htot).prod
        (hpos.prod hB))).mono 4 (fun _ => by dsimp only [eQ]; omega)
      (fun _ => by dsimp only [eQ]; omega)
  have dF1 : Deg (·.1) := ComputableInDegree.fst encNat _
  have dTot1 : Deg (·.2.1) := (ComputableInDegree.snd encNat _).fst'
  have dPos : Deg (·.2.2.1) := (ComputableInDegree.snd encNat _).snd'.fst'
  have dB : Deg (·.2.2.2) := (ComputableInDegree.snd encNat _).snd'.snd'
  have d1 : Deg (fun _ => 1) := (ComputableInDegree.const 1).mono (by decide) (by decide)
  have dAdd {f g} (hf : Deg f) (hg : Deg g) : Deg (fun x => f x + g x) :=
    ComputableInDegree.natAdd_le hf hg le_rfl le_rfl
  have dSub {f g} (hf : Deg f) (hg : Deg g) : Deg (fun x => f x - g x) :=
    (ComputableInDegree.natSub.comp (hf.prod hg)).mono (by decide) (by decide)
  have dMin {f g} (hf : Deg f) (hg : Deg g) : Deg (fun x => min (f x) (g x)) := by
    simp only [min_def]
    exact ComputableInDegree.ite_decide_le (ComputableInDegree.natLe_le hf hg le_rfl le_rfl)
      hf hg le_rfl le_rfl
  have dMax {f g} (hf : Deg f) (hg : Deg g) : Deg (fun x => max (f x) (g x)) := by
    simp only [max_def]
    exact ComputableInDegree.ite_decide_le (ComputableInDegree.natLe_le hf hg le_rfl le_rfl)
      hg hf le_rfl le_rfl
  have toU {f} (hf : Deg f) (hbd : ∀ q, f (args q) ≤ (eQ q).length + q.2.2 + 1) :
      InW encUnary (fun q => f (args q)) := by
    have hle (q : Q) : (eQ q).length + f (args q) ≤ 4 * (vpadWinTime q + 1) := by
      have := hbd q
      dsimp only [vpadWinTime, eQ] at *
      omega
    exact (ComputableInOWithOutput.natToUnary.comp (hf.inO_one.comp_linear hargs)).mono 4 hle hle
  have dp_cl := dMin dPos dF1
  have dl0 := dMin dB (dSub dPos dTot1)
  have hp_cl_u := toU dp_cl fun q => (Nat.min_le_right _ _).trans (by
    have := hfy_le q
    dsimp only [args]
    omega)
  have hf1_sub_p_u := toU (dSub dF1 dp_cl) fun q => by have := hfy_le q; dsimp only [args]; omega
  have hBU := toU dB fun _ => by dsimp only [args]; omega
  have hB1U := toU (dAdd dB d1) fun _ => by dsimp only [args]; omega
  have hr2_u := toU (dSub (dMin (dAdd (dAdd dPos dB) d1) dTot1) (dMax dPos dF1)) fun _ => by
    dsimp only [args]
    omega
  have hl0_u := toU dl0 fun _ => by dsimp only [args]; omega
  have hl1_u := toU (dMin (dSub dB dl0) (dSub (dMin dPos dTot1) dF1)) fun _ => by
    dsimp only [args]
    omega
  have liftW {β : Type} {eβ : β ↪ List Bool} {f : Q → β}
      (hf : ComputableInOWithOutput f eQ eβ (fun q => (eQ q).length) (fun q => (eQ q).length)) :
        InW eβ f :=
    hf.mono 1 (fun _ => by dsimp only [vpadWinTime, eQ]; omega)
      (fun _ => by dsimp only [vpadWinTime, eQ]; omega)
  have hfwd : InW (encList eSym)
      (fun q => some 0 :: q.1.framedBits.map fun b => some (eBit b + 1)) :=
    liftW
      ((((ComputableInOWithOutput.const (encIn := eQ) (encMid := encList eSym) [some 0]).listAppend'
      (codeBits_inO.comp_linear hfy)).of_enc_eq fun _ => rfl).mono 2
      (fun _ => by dsimp only [eQ]; omega) (fun _ => by dsimp only [eQ]; omega))
  have hrev : InW (encList eSym)
      (fun q => (q.1.framedBits.reverse.map fun b => some (eBit b + 1)) ++ [some 0]) :=
    liftW ((((codeBits_inO.comp_linear (ComputableInDegree.bitsReverse.inO_one.comp_linear hfy)
      ).listAppend' (ComputableInOWithOutput.const (encIn := eQ) (encMid := encList eSym) [some 0])
      ).of_enc_eq fun _ => rfl).mono 2
      (fun _ => by dsimp only [eQ]; omega) (fun _ => by dsimp only [eQ]; omega))
  have listApp {f g} (hf : InW (encList eSym) f) (hg : InW (encList eSym) g) :
      InW (encList eSym) (fun q => f q ++ g q) :=
    (hf.listAppend' hg).mono 2 (fun _ => by omega) (fun _ => by omega)
  have listDrop {f k} (hf : InW (encList eSym) f) (hk : InW encUnary k) :
      InW (encList eSym) (fun q => (f q).drop (k q)) :=
    ((ComputableInDegree.dropUnary eSym).inO_one.comp_linear (hf.prod hk)).mono 2
      (fun _ => by omega) (fun _ => by omega)
  have listTake {f k} (hf : InW (encList eSym) f) (hk : InW encUnary k) :
      InW (encList eSym) (fun q => (f q).take (k q)) :=
    ((ComputableInDegree.takeUnary eSym).inO_one.comp_linear (hf.prod hk)).mono 2
      (fun _ => by omega) (fun _ => by omega)
  have hrepNone : ComputableInOWithOutput (fun n : ℕ => List.replicate n (none : Option ℕ)) encUnary
      (encList eSym) (fun n => (encUnary n).length) (fun n => (encUnary n).length) :=
    repNone_inO.mono 1 (fun _ => by simp [encUnary_apply]) (fun _ => by simp [encUnary_apply])
  have hright := listTake (listApp (listTake (listDrop hfwd hp_cl_u) hB1U)
    (wcRepSomeOne_inO.comp_linear hr2_u)) hB1U
  have hleft := listTake (listApp (listApp (listApp (hrepNone.comp_linear hl0_u)
    (wcRepSomeOne_inO.comp_linear hl1_u)) (listTake (listDrop hrev hf1_sub_p_u) hBU))
    (hrepNone.comp_linear hBU)) hBU
  have h0 := liftW (ComputableInOWithOutput.const (encIn := eQ) (encMid := encIntUnary) (0 : ℤ))
  exact ((h0.prod (hleft.prod hright)).of_enc_eq (encOut := eTape) (g := buildVPadWin)
    fun _ => rfl).mono 4 (fun _ => by omega) (fun _ => by omega)

/-- **Virtual zero-padding `WindowedSlowdown` from `NTIME(n) ⊆ TISP(t, s)`.** -/
theorem windowedSlowdown_of_NTIME_subset_TISP {t s : ℕ → ℕ} {p r_sp q C : ℕ}
    (hNTISP : NTIME encBits id ⊆ TISP encBits t s)
    (ht : ∀ m, t m ^ q ≤ C * (m + 1) ^ p)
    (hs : ∀ m, s m ^ q ≤ C * (m + 1) ^ r_sp) :
    WindowedSlowdown p r_sp q := by
  intro A E D hD hDE hA
  obtain ⟨V, c_V, hV_inO, hV_iff⟩ := exists_verifier_of_mem_NTIME hA
  let A_pad : Set (List Bool) :=
    {x | ∃ w : List Bool, w.length = x.length ∧ V (undelimit x, w) = true}
  have hApad_NT : A_pad ∈ NTIME encBits id := by
    have hV_pad := linPair hV_inO (ComputableInOWithOutput.fst encBits encBits).undelimit'
      (ComputableInOWithOutput.snd encBits encBits)
    exact setOf_exists_mem_NTIME (t := id) (C := 8) ComputableInOWithOutput.lengthUnary hV_pad
      fun x w hw => by simp only [encBits_apply, length_encProd, hw, id_eq]; omega
  obtain ⟨c_M, ⟨k, State, hfin, M, hM_comp⟩, -⟩ :=
    mem_TISP_iff_computableInO.mp (compl_mem_TISP (hNTISP hApad_NT))
  have hFintype : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let k_pad : ℕ := 4 * (c_V + 1) + 4
  let padLen (z : List Bool) : ℕ := 2 ^ k_pad * pow2CeilClock E D z.length
  let ι (z : List Bool) : List Bool := delimit z ++ List.replicate (padLen z) false
  let P (z : List Bool) : VPadWinParam := ⟨delimit z, (delimit z).length + padLen z⟩
  have hpad_ge (z : List Bool) :
      c_V * (Nat.nthRoot D ((z.length + 1) ^ E) + 1) + c_V ≤ (ι z).length := by
    have h1 := Nat.mul_le_mul_left c_V (nthRoot_le_pow2CeilClock (E := E) hD (le_refl z.length))
    have h2 : 1 ≤ pow2CeilClock E D z.length :=
      (Nat.succ_pos z.length).trans_le (pow2CeilClock_ge_succ hD hDE z.length)
    have h4 := Nat.mul_le_mul_right (pow2CeilClock E D z.length)
      (show 4 * (c_V + 1) ≤ 2 ^ k_pad by have := Nat.lt_two_pow_self (n := k_pad); omega)
    have h9 := Nat.le_mul_of_pos_right c_V h2
    simp only [ι, padLen, List.length_append, List.length_replicate]
    nlinarith
  have hind_eq (z : List Bool) : indicator A_padᶜ (ι z) = indicator Aᶜ z := by
    have hmem : ι z ∈ A_pad ↔ z ∈ A := by
      simp only [A_pad, Set.mem_ofPred_eq,
        show undelimit (ι z) = z from undelimit_delimit_append _ _]
      exact (hV_iff z (ι z).length (hpad_ge z)).symm
    by_cases hz : z ∈ A <;> simp [indicator, hz, hmem]
  have hP_inO : ComputableInOWithOutput P encBits encVPadWinParam
      (fun z => z.length) (fun z => z.length) := by
    have hfr :=
      ComputableInOWithOutput.delimit'
      (ComputableInOWithOutput.of_eq (encIn := encBits) (encMid := encBits)
      fun _ => rfl)
    have hmul : ComputableInOWithOutput (fun n : ℕ => 2 ^ k_pad * n) encNat encNat
        (fun n => (encNat n).length) (fun n => (encNat n).length) :=
      ((ComputableInDegree.shiftLeftNat_le (d := 1) (e := 1) ComputableInDegree.id'
        (ComputableInDegree.const (encIn := encNat) (encMid := encUnary) k_pad)
        (by decide) (by decide)).inO_one).of_enc_eq fun n => congrArg encNat (Nat.mul_comm _ _)
    have htot_lin := linPair (ComputableInOWithOutput.of_linear ComputableInDegree.natAdd)
      (ComputableInOWithOutput.lengthNat.comp_linear hfr) (hmul.comp_linear (pow2CeilClock_inO E D))
    exact (encVPadWinParam_mk_inO hfr htot_lin).mono 4
      (fun _ => by simp only [encBits_apply]; omega)
      (fun _ => by simp only [encBits_apply]; omega)
  have hι_pow (z : List Bool) :
      ((ι z).length + 1) ^ D ≤ (2 ^ k_pad + 4) ^ D * 2 ^ (E + 2 * D) * (z.length + 1) ^ E := by
    have hlen : (ι z).length + 1 ≤ (2 ^ k_pad + 4) * pow2CeilClock E D z.length := by
      have := pow2CeilClock_ge_succ hD hDE z.length
      simp only [ι, padLen, List.length_append, length_delimit, List.length_replicate]
      nlinarith
    exact ((Nat.pow_le_pow_left hlen D).trans_eq (mul_pow _ _ _)).trans
      ((Nat.mul_le_mul_left _ (pow2CeilClock_pow_le E D z.length)).trans_eq (by ring))
  let C_ι : ℕ := (2 ^ k_pad + 4) ^ D * 2 ^ (E + 2 * D) + 1
  have hι_len (z : List Bool) : (ι z).length ≤ C_ι * (z.length + 1) ^ E := by
    have := (Nat.le_self_pow hD.ne' ((ι z).length + 1)).trans (hι_pow z)
    dsimp only [C_ι]
    nlinarith [Nat.one_le_pow E (z.length + 1) (Nat.succ_pos z.length)]
  let C_T : ℕ := ((c_M * 2) ^ q * (C + 1)) ^ D * C_ι ^ p + 1
  let C_S : ℕ := ((c_M * 2) ^ q * (C + 1)) ^ D * C_ι ^ r_sp + 1
  have hPow (f : ℕ → ℕ) (exp : ℕ) (hf : ∀ m, f m ^ q ≤ C * (m + 1) ^ exp) (z : List Bool) :
      (c_M * (f (ι z).length + 1)) ^ (D * q) ≤
        (((c_M * 2) ^ q * (C + 1)) ^ D * C_ι ^ exp + 1) * (z.length + 1) ^ (E * exp) := by
    have h1 := pow_mul_le_of_pow_le (k := D) (scaled_succ_pow_le (c := c_M) (hf (ι z).length))
    have h2 : ((ι z).length + 1) ^ (exp * D) ≤ C_ι ^ exp * (z.length + 1) ^ (E * exp) := by
      rw [Nat.mul_comm exp D, pow_mul]
      exact (Nat.pow_le_pow_left ((hι_pow z).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))) exp
        ).trans_eq (by rw [mul_pow, ← pow_mul])
    exact (h1.trans ((Nat.mul_le_mul_left _ h2).trans_eq (mul_assoc _ _ _).symm)).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _))
  let K_sz : ℕ := 2 * (C_ι + 1) + E + 4
  have htot_sz (z : List Bool) : ((ι z).length + 1).size ≤ K_sz * (z.length.size + 1) :=
    (Nat.le_succ _).trans (size_add_one_le_of_le_mul_pow (hι_len z))
  let C_0 : ℕ := max (max (max C_ι C_T) C_S) (8 * K_sz + 16)
  refine ⟨{
    numTapes := k, State := State, fintypeState := hFintype, eS := eS, M := M,
    π := VPadWinParam, eP := encVPadWinParam, P := P, ι := ι, buildWin := buildVPadWin,
    dLog := 1, c0 := C_0, eLen := E,
    tA := fun z => c_M * (t (ι z).length + 1), sA := fun z => c_M * (s (ι z).length + 1),
    tWin := vpadWinTime, hP_inO := hP_inO, hbuildWin_inO := buildVPadWin_inO,
    hbuildWin_cells := buildVPadWin_cells,
    hbuildWin_spec := fun z pos _ B => buildVPadWin_spec (delimit z) (padLen z) pos B,
    hT_win_honest := fun z pos hpos B => by
      set S := (z.length + B + 2).size + 1
      have hsz_mono : z.length.size + 1 ≤ S := Nat.add_le_add_right (Nat.size_le_size (by omega)) 1
      have hle_sz {x : ℕ} (hx : x ≤ (ι z).length + 1) : (encNat x).length ≤ K_sz * S := by
        rw [length_encNat_eq_size]
        exact ((Nat.size_le_size hx).trans (htot_sz z)).trans (Nat.mul_le_mul_left _ hsz_mono)
      have hB_sz : (encNat B).length ≤ S :=
        length_encNat_eq_size B ▸ (Nat.size_le_size (by omega)).trans (Nat.le_succ _)
      have htot_e := hle_sz (show (P z).totalLen ≤ (ι z).length + 1 by simp [P, ι])
      have hpos_e := hle_sz hpos
      have hlen : (encProd encVPadWinParam (encProd encNat encNat) (P z, pos, B)).length =
          4 * (2 * z.length + 1) + 2 * (encNat (P z).totalLen).length +
            2 * (encNat pos).length + (encNat B).length + 4 := by
        enc_len [encVPadWinParam_apply, encVPadWinParamFields, P]
      have hC : 8 * K_sz + 16 ≤ C_0 := le_max_right _ _
      have : S ≤ (B + 1) * S := Nat.le_mul_of_pos_left _ (Nat.succ_pos B)
      have : B ≤ (B + 1) * S := by nlinarith [Nat.succ_pos (z.length + B + 2).size]
      dsimp only [vpadWinTime]
      rw [pow_one]
      nlinarith
    hι_len := fun z => (hι_len z).trans (Nat.mul_le_mul_right _
      ((le_max_left C_ι C_T).trans ((le_max_left _ C_S).trans (le_max_left _ _))))
    hM := fun z => by
      have h := hM_comp (ι z)
      simp only [encBits_apply, encBool_apply, hind_eq z] at h
      exact h
    hT_a := fun z => (hPow t p ht z).trans (Nat.mul_le_mul_right _
      ((le_max_right C_ι C_T).trans ((le_max_left _ C_S).trans (le_max_left _ _))))
    hS_a := fun z => (hPow s r_sp hs z).trans (Nat.mul_le_mul_right _
      ((le_max_right _ C_S).trans (le_max_left _ _)))
  }⟩

/-- **Conditional Williams-style `coNTIME ⊆ Σ₂TIME` contraction from `NTIME(n) ⊆ TISP(t, s)`:**
composing `windowedSlowdown_of_NTIME_subset_TISP` with
`coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_windowedSlowdown`, if `NTIME(n) ⊆ TISP(t, s)` with
`t m ^ q ≤ C * (m + 1) ^ p`, `s m ^ q ≤ C * (m + 1) ^ r_sp`, `q ≤ p`, and
`rN * (p + r_sp - q) < rD * q` (which forces `0 < q` and `0 < rD`), then every
`L ∈ NTIME(M^{rN / rD})` satisfies `Lᶜ ∈ Σ₂TIME(M^{aN / aD})` for every `aN / aD > 1`. -/
theorem coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_NTIME_subset_TISP
    {t s : ℕ → ℕ} {p r_sp q C rN rD aN aD : ℕ}
    (hp : q ≤ p) (haD : 0 < aD) (haN : aD < aN)
    (hNTISP : NTIME encBits id ⊆ TISP encBits t s)
    (ht : ∀ m, t m ^ q ≤ C * (m + 1) ^ p)
    (hs : ∀ m, s m ^ q ≤ C * (m + 1) ^ r_sp)
    (hr_lt : rN * (p + r_sp - q) < rD * q) :
    ∀ {L : Set (List Bool)},
      L ∈ NTIME encBits (fun m => Nat.nthRoot rD ((m + 1) ^ rN) + 1) →
      Lᶜ ∈ SigmaTwoTIME encBits (fun m => Nat.nthRoot aD ((m + 1) ^ aN) + 1) :=
  coNTIME_rpow_subset_SigmaTwoTIME_rpow_of_windowedSlowdown hp haD haN
    (windowedSlowdown_of_NTIME_subset_TISP hNTISP ht hs) hr_lt

end Cslib.Complexity
