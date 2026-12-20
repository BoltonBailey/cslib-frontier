/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.TC0NWReconstruction
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.BPP.FPDeMorganTargetedHSG
public import CslibFrontier.Computability.Complexity.Classes.NQuasiP
public import CslibFrontier.Computability.Complexity.Classes.QuasiP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Circuit.Boolean.ConstDepth.Closure
import CslibFrontier.Computability.Circuit.Boolean.FixedDepthCollapse
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.TC0Wires
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Derandomization
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.SeedEnumeration
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.GreedyDesignSize
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasipolynomial targeted `TC⁰`-PRGs and win-win `QP` derandomization from `FP` hardness

This module connects the constant-depth (`+18`) threshold-circuit Nisan–Wigderson reconstruction
pipeline (`TC0NWReconstruction`) with `FP` multi-output hardness sources (`ttSlice` from
`FPDeMorganTargetedHSG` and sentinel padding `padSentinel`) and fixed-depth `TC⁰` wire collapse
(`FixedDepthCollapse`, `TC0Wires`) to obtain:

1. **Universal per-instance black-box NW `TC⁰`-PRG
   (`exists_quasipolyTargetedTC0PRG_of_instanceWise_tc0_hard`):**
   Given any `F ∈ FP` (`ComputableInPolyTime F encBits encBits`) and blowup constant `C_ell`,
   constructs a single deterministic `ComputableInOWithOutput` generator (taking `M` in unary via
   `encUnary`)
   enumerating `NisanWigderson.generator` outputs on `multilinearXorFun (ttSlice F y) M`
   (`y = padSentinel x (2 ^ ℓ₀)` when `x.length + 1 ≤ 2 ^ ℓ₀`, `ℓ₀ = C_ell * (⌊log₂ M⌋ + 1)`) in
   time and space `O(2 ^ (c * (⌊log₂ M⌋ + 1) ^ 8) * (|x| + 1) ^ c)` with seed length
   `ℓ_seed ≤ 2 ^ 28 * (C_ell + 2) ^ 6 * (⌊log₂ M⌋ + 1) ^ 8`. Simultaneously for every depth
   bound `d₀` and wire budget `W`, any individual `y` of length `2 ^ ℓ₀` whose truth table
   `ttSlice F y` requires more than
   `2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * (W + M * (⌊log₂ M⌋ + 2) * 2 ^ a_ov + 2)` wires at
   depth `≤ d₀ + 18` yields `< 1 / 6` advantage against every depth-`≤ d₀`, `W`-wire threshold
   circuit (non-uniform hardness, black-box NW reconstruction; cf. [ChenTell2019], [ChenTell2021]).
   **Regime note:** the wire-hardness premise is non-vacuous for `C_ell ≥ 5` (since for `C_ell ≤ 4`
   the threshold exceeds the brute-force depth-3 wire upper bound on `ℓ₀`-bit Boolean functions)
   with unary `M` (`encUnary`) and `x.length + 1 ≤ 2 ^ ℓ₀`.
2. **Win-win quasipolynomial derandomization
   (`winWin_P_not_subset_TC0_or_quasipoly_derand_of_FP_tc0_hard`):**
   If `F ∈ FP` has canonical power-of-two truth tables `ttSlice F (List.replicate (2 ^ n) false)`
   requiring non-uniform `2 ^ (ε(d) * n)` wires at every constant depth `d` for all sufficiently
   large `n` (`0 < ε(d)`; non-vacuous for `0 < ε(d) < 1`), then either `P encBits ⊄ TC0`, or across
   every encoding `enc`, `PromiseBPP enc ⊆ PromiseQP enc`, `BPP enc ⊆ QP enc`, and
   `MA enc ⊆ NQuasiP enc`.

## Main results

* `Cslib.Circuits.Boolean.Threshold.exists_quasipolyTargetedTC0PRG_of_instanceWise_tc0_hard`:
  universal quasipolynomial-time targeted `TC⁰`-PRG from an `FP` source.
* `Cslib.Circuits.Boolean.Threshold.winWin_P_not_subset_TC0_or_quasipoly_derand_of_FP_tc0_hard`:
  win-win `P ⊄ TC⁰` or `PromiseBPP ⊆ PromiseQP`, `BPP ⊆ QP`, `MA ⊆ NQuasiP` from `FP` non-uniform
  `TC⁰` wire hardness.

## References

* [L. Chen, R. Tell, *Bootstrapping Results for Threshold Circuits "Just Beyond" Known Lower
  Bounds*][ChenTell2019]
* [L. Chen, R. Tell, *Hardness vs Randomness, Revised: Uniform, Non-Black-Box, and
  Instance-Wise*][ChenTell2021]
* [N. Nisan, A. Wigderson, *Hardness vs. Randomness*][NisanWigderson1994]
* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, Lemma 5.1][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.Threshold

open Cslib Cslib.BinaryField Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson Cslib.HardnessEncoding
open Turing.MultiTapeTM Filter Finset

attribute [local irreducible] ComputableInOWithOutput

/-! ### Sentinel padding to exact power-of-two truth-table lengths -/

/-- Pad a bitstring `x` with a `true` sentinel bit followed by `false` bits to length `len`
(whenever `x.length + 1 ≤ len`). -/
@[expose] def padSentinel (x : List Bool) (len : ℕ) : List Bool :=
  x ++ [true] ++ List.replicate (len - (x.length + 1)) false

/-- Exact length of `padSentinel x len` when `x.length + 1 ≤ len`. -/
theorem length_padSentinel {x : List Bool} {len : ℕ} (h : x.length + 1 ≤ len) :
    (padSentinel x len).length = len := by
  simp only [padSentinel, List.length_append, List.length_singleton, List.length_replicate]
  omega

private theorem computableInPolyTime_padSentinel {α : Type} {enc : α ↪ List Bool}
    {xFn : α → List Bool} {lenFn : α → ℕ}
    (hx : ComputableInPolyTime xFn enc encBits)
    (hlen : ComputableInPolyTime lenFn enc encUnary) :
    ComputableInPolyTime (fun a => padSentinel (xFn a) (lenFn a)) enc encBits := by
  polytime [padSentinel]

/-! ### Fixed-depth threshold verifier circuits and quasipolynomial win-win core -/

/-- Under `P ⊆ TC0`, every polynomial-time verifier `(p, V)` on `enc` admits non-uniform
`Threshold.signature` circuits: for each hard-wired `x : α` and every `M ≥ p.eval |enc x|`,
there is a circuit on `M` inputs computing `r ↦ V (x, (List.ofFn r).take (p.eval |enc x|))`
with depth at most `d_U` (independent of `x`) and at most `c_U * (|enc x| + 1) ^ a_U` wires. -/
private theorem exists_tc0_verifier_circuits_of_P_subset_TC0
    (hP : ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0)
    {α : Type} (enc : α ↪ List Bool) (p : Polynomial ℕ) {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    ∃ d_U c_U a_U : ℕ, ∀ x : α,
      let N := (enc x).length
      let m := p.eval N
      m ≤ c_U * (N + 1) ^ a_U ∧
      ∀ M : ℕ, m ≤ M →
        ∃ T : Circuit Threshold.signature M 1,
          (∀ r : BitString M, T.eval Threshold.interpretation r 0 =
            V (x, (List.ofFn r).take m)) ∧
          T.depth ≤ d_U ∧ T.totalFanIn ≤ c_U * (N + 1) ^ a_U := by
  obtain ⟨d₀, hd₀⟩ := Set.mem_iUnion.1 (show circuitEvalLanguage ∈ ⋃ d, TC0WiresDepth d by
    rw [iUnion_TC0WiresDepth, ← TC0_eq_TC0Wires]
    exact hP circuitEvalLanguage circuitEvalLanguage_mem_P)
  obtain ⟨L', hL'_PPoly, hVL'⟩ := PPoly.exists_of_polyTime hV
  obtain ⟨sL, hsL_poly, hCL⟩ : L' ∈ TC0WiresDepth (d₀ + 1) :=
    PPoly_eq_TC0WiresDepth_of_circuitEvalLanguage_mem hd₀ ▸ hL'_PPoly
  obtain ⟨c_U, a_U, hcU⟩ := polynomiallyBounded_iff_le.1
    ((show PolynomiallyBounded fun N => p.eval N by fun_prop).add
      (hsL_poly.comp (by fun_prop : PolynomiallyBounded fun N => 2 * N + 1 + p.eval N)))
  refine ⟨d₀ + 2, c_U, a_U, fun x => ⟨(Nat.le_add_right _ _).trans (hcU (enc x).length),
    fun M hM => ?_⟩⟩
  set N := (enc x).length
  set m := p.eval N
  set pref := delimit (enc x)
  have hplen : pref.length = 2 * N + 1 := length_delimit (enc x)
  obtain ⟨Cext, hCext_comp, hCext_d, _, hCext_w⟩ := hCL (pref.length + m)
  let ρ : Fin (pref.length + m) → Fin M ⊕ Bool := fun j =>
    if hj : j.val < pref.length then .inr (pref[j.val]'hj)
    else .inl ⟨j.val - pref.length, by omega⟩
  obtain ⟨T, hTeval, hTd, _, hTw⟩ := Unbounded.exists_comp_sources Threshold.ofUnbounded
    (I := Threshold.interpretation) (Cext.mapOp Threshold.ofMajority) ρ
  refine ⟨T, fun r => ?_, ?_, ?_⟩
  · have hsub : List.ofFn (substitute ρ r) = pref ++ (List.ofFn r).take m := by
      refine List.ext_getElem (by simp [Nat.min_eq_left hM]) fun j _ _ => ?_
      simp only [List.getElem_ofFn, substitute, ρ]
      split_ifs with hj
      · simp [List.getElem_append_left hj]
      · simp [List.getElem_append_right (Nat.le_of_not_lt hj)]
    rw [congrFun (hTeval r) 0,
      congrFun (Circuit.eval_mapOp (φ := Threshold.ofMajority)
        (I := Unbounded.extInterpretation majority)
        (J := Threshold.interpretation) Cext (substitute ρ r)) 0,
      Circuit.computes_single_iff.1 hCext_comp, Bool.eq_iff_iff,
      Language.slice_eq_true_iff, hsub]
    exact (hVL' (x, (List.ofFn r).take m)).symm
  · rw [Circuit.depth_mapOp] at hTd
    omega
  · have h2 := hcU N
    rw [hTw, Circuit.totalFanIn_mapOp]
    rw [← hplen] at h2
    dsimp only [m] at hCext_w
    omega

/-! ### Parameter bounds for the multilinear-XOR Nisan–Wigderson `TC⁰`-PRG -/

private theorem fp_nXor_le (C_ell M : ℕ) :
    let L := Nat.log 2 M + 1
    let ℓ₀ := C_ell * L
    multilinearXorInputLen ℓ₀ M ≤ 4096 * (C_ell + 2) ^ 3 * L ^ 4 := by
  intro L ℓ₀
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hℓ2 : ℓ₀ + 2 ≤ (C_ell + 2) * L := by
    dsimp only [ℓ₀]
    nlinarith
  have hℓ1 : ℓ₀ + 1 ≤ (C_ell + 2) * L := by omega
  have hw : (multilinearXorParams ℓ₀ M).w ≤ (C_ell + 2) * L :=
    (multilinearXorParams_w_bounds ℓ₀ M).2.2.2.trans hℓ2
  have hlog12 : Nat.log 2 (12 * M) + 1 ≤ 4 * L := by
    rcases Nat.lt_trichotomy M 1 with h0 | rfl | h2
    · obtain rfl := Nat.lt_one_iff.1 h0
      decide
    · decide
    · have h1 : 1 ≤ Nat.log 2 M := Nat.le_log_of_pow_le one_lt_two h2
      have hm : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self one_lt_two M
      have h12 : 12 * M < 2 ^ (Nat.log 2 M + 5) := by
        rw [show Nat.log 2 M + 5 = 4 + (Nat.log 2 M + 1) by omega, pow_add,
          show (2 : ℕ) ^ 4 = 16 by decide]
        omega
      have := Nat.log_lt_of_lt_pow (by omega) h12
      dsimp only [L]
      omega
  calc multilinearXorInputLen ℓ₀ M
      = 1024 * ((ℓ₀ + 1) ^ 2 * (Nat.log 2 (12 * M) + 1) * (multilinearXorParams ℓ₀ M).w) := by
        dsimp only [multilinearXorInputLen, multilinearXorParams]
        ring
    _ ≤ 1024 * (((C_ell + 2) * L) ^ 2 * (4 * L) * ((C_ell + 2) * L)) := by gcongr
    _ = 4096 * (C_ell + 2) ^ 3 * L ^ 4 := by ring

private theorem fp_seed_le_bound (C_ell M : ℕ) :
    let L := Nat.log 2 M + 1
    let nXor := multilinearXorInputLen (C_ell * L) M
    10 * nXor ^ 2 / L + 1 ≤ 2 ^ 28 * (C_ell + 2) ^ 6 * L ^ 8 := by
  intro L nXor
  have hnXor := fp_nXor_le C_ell M
  have hdiv : 10 * nXor ^ 2 / L ≤ 10 * 2 ^ 24 * (C_ell + 2) ^ 6 * L ^ 7 :=
    Nat.div_le_of_le_mul <| by
      calc 10 * nXor ^ 2 ≤ 10 * (4096 * (C_ell + 2) ^ 3 * L ^ 4) ^ 2 := by gcongr
        _ = L * (10 * 2 ^ 24 * (C_ell + 2) ^ 6 * L ^ 7) := by ring
  have hLpow : L ^ 7 ≤ L ^ 8 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  have hpos : 1 ≤ (C_ell + 2) ^ 6 * L ^ 8 := Nat.succ_le_of_lt (by positivity)
  nlinarith [Nat.mul_le_mul_left (10 * 2 ^ 24 * (C_ell + 2) ^ 6) hLpow]

private theorem fp_design_params_ok (C_ell M : ℕ) :
    let a_ov := Nat.log 2 M + 1
    let ℓ₀ := C_ell * a_ov
    let nXor := multilinearXorInputLen ℓ₀ M
    let ℓ_seed := 10 * nXor ^ 2 / a_ov + 1
    ℓ₀ ≤ ℓ_seed ∧ M ≤ (greedyMasks ℓ_seed nXor a_ov).length := by
  intro a_ov ℓ₀ nXor ℓ_seed
  have ha1 : 1 ≤ a_ov := Nat.succ_pos _
  have hw2 : 2 ≤ (multilinearXorParams ℓ₀ M).w := (multilinearXorParams_w_bounds ℓ₀ M).1
  have hlog12 : a_ov ≤ Nat.log 2 (12 * M) + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hnXor : 2048 * (ℓ₀ + 1) * a_ov ≤ nXor := by
    calc 2048 * (ℓ₀ + 1) * a_ov = 1024 * (ℓ₀ + 1) * a_ov * 2 := by ring
      _ ≤ 1024 * (ℓ₀ + 1) * (Nat.log 2 (12 * M) + 1) *
            (ℓ₀ * (multilinearXorParams ℓ₀ M).w + (multilinearXorParams ℓ₀ M).w) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hlog12) (by nlinarith)
  have hlt : a_ov < nXor := by nlinarith
  have h10 : 10 * nXor ^ 2 < ℓ_seed * a_ov := by
    have := Nat.div_add_mod (10 * nXor ^ 2) a_ov
    have := Nat.mod_lt (10 * nXor ^ 2) ha1
    dsimp only [ℓ_seed]
    nlinarith
  have hℓ_le : ℓ₀ ≤ ℓ_seed := by
    have h1 : ℓ₀ ≤ nXor := by nlinarith
    exact (Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul h1 hlt.le).trans_lt (by nlinarith))).le
  have h2M : M ≤ 2 ^ (a_ov + 1) :=
    (Nat.lt_pow_succ_log_self one_lt_two M).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  exact ⟨hℓ_le, h2M.trans (two_pow_succ_le_length_greedyMasks hlt h10)⟩

/-! ### Padded polynomial-time generator evaluator -/

private def fpNWℓ (C_ell M P_pad : ℕ) : ℕ :=
  min (C_ell * (Nat.log 2 M + 1)) (Nat.log 2 P_pad)

private def fpNWs (C_ell M P_pad : ℕ) : ℕ :=
  min (10 * (multilinearXorInputLen (fpNWℓ C_ell M P_pad) M) ^ 2 / (Nat.log 2 M + 1) + 1)
    (Nat.log 2 P_pad)

private def fpSeedNu (C_ell M : ℕ) : ℕ :=
  let a_ov := Nat.log 2 M + 1
  let nXor := multilinearXorInputLen (C_ell * a_ov) M
  10 * nXor ^ 2 / a_ov + 1

private structure FPNWRowParams where
  tab : List (List (List Bool))
  w : ℕ
  ℓ₀ : ℕ
  nH : ℕ
  pts : List (List Bool)

private enc_structure encFPNWRowParams : FPNWRowParams where
  tab : encTable,
  w : encUnary,
  ℓ₀ : encUnary,
  nH : encUnary,
  pts : (encList encBits)

private structure FPXorEnv where
  params : FPNWRowParams
  y : List Bool

private enc_structure encFPXorEnv : FPXorEnv where
  params : encFPNWRowParams,
  y : encBits

private structure FPNWBitArgs where
  params : FPNWRowParams
  k : ℕ
  nXor : ℕ
  z : List Bool
  m : List Bool

private enc_structure encFPNWBitArgs : FPNWBitArgs where
  params : encFPNWRowParams,
  k : encUnary,
  nXor : encUnary,
  z : encBits,
  m : encBits

private structure FPNWQuery where
  x : List Bool
  M : ℕ
  P_pad : ℕ

private enc_structure encFPNWQuery : FPNWQuery where
  x : encBits,
  M : encUnary,
  P_pad : encUnary

private def fpXorStep (env : FPXorEnv) (acc : Bool) (j : ℕ) : Bool :=
  xor acc (multilinearHardnessBlock env.params.tab env.params.w env.params.ℓ₀ env.params.pts
    ((env.y.drop (j * env.params.nH)).take env.params.nH))

private def fpNWBit (a : FPNWBitArgs) : Bool :=
  let y := (NisanWigderson.restrictMask a.m a.z).take a.nXor
  (List.range a.k).foldl (fpXorStep ⟨a.params, y⟩) false

private def fpNWPts (F : List Bool → List Bool) (C_ell : ℕ) (q : FPNWQuery) : List (List Bool) :=
  let enumℓ := BitString.enumList (fpNWℓ C_ell q.M q.P_pad)
  let tbl := F (padSentinel q.x enumℓ.length)
  enumℓ.filter fun v => tbl.getD (BitString.lsbValue v) false

private def fpNWMasks (C_ell : ℕ) (q : FPNWQuery) : List (List Bool) :=
  (NisanWigderson.greedyMasks (fpNWs C_ell q.M q.P_pad)
    (multilinearXorInputLen (fpNWℓ C_ell q.M q.P_pad) q.M) (Nat.log 2 q.M + 1)).take q.M

private def fpNWRowParams (F : List Bool → List Bool) (C_ell : ℕ) (q : FPNWQuery) : FPNWRowParams :=
  let ℓ := fpNWℓ C_ell q.M q.P_pad
  let p := multilinearXorParams ℓ q.M
  ⟨BinaryField.fieldTable p.w, p.w, ℓ, p.nH, fpNWPts F C_ell q⟩

private def fpNWRow (F : List Bool → List Bool) (C_ell : ℕ)
    (q : FPNWQuery) (z : List Bool) : List Bool :=
  let ℓ := fpNWℓ C_ell q.M q.P_pad
  (fpNWMasks C_ell q).map fun m =>
    fpNWBit ⟨fpNWRowParams F C_ell q, (multilinearXorParams ℓ q.M).k,
      multilinearXorInputLen ℓ q.M, z, m⟩

private def fpNWOutRaw (F : List Bool → List Bool) (C_ell : ℕ)
    (x : List Bool) (M P_pad : ℕ) : List (List Bool) :=
  (BitString.enumList (fpNWs C_ell M P_pad)).map (fpNWRow F C_ell ⟨x, M, P_pad⟩)

private theorem computableInPolyTime_fpXorFold :
    ComputableInPolyTime
      (fun q : FPXorEnv × ℕ => (List.range q.2).foldl (fpXorStep q.1) false)
      (encProd encFPXorEnv encUnary) encBool := by
  open ComputableInPolyTime in
  have hstep : ComputableInPolyTime (fun q : (FPXorEnv × Bool) × ℕ => fpXorStep q.1.1 q.1.2 q.2)
      (encProd (encProd encFPXorEnv encBool) encUnary) encBool :=
    ((of_finite fun p : Bool × Bool => xor p.1 p.2).comp
      ((by polytime : ComputableInPolyTime (fun q : (FPXorEnv × Bool) × ℕ => q.1.2)
        _ encBool).prod
        (by polytime [multilinearHardnessBlock] : ComputableInPolyTime
          (fun q : (FPXorEnv × Bool) × ℕ =>
            multilinearHardnessBlock q.1.1.params.tab q.1.1.params.w q.1.1.params.ℓ₀
              q.1.1.params.pts ((q.1.1.y.drop (q.2 * q.1.1.params.nH)).take q.1.1.params.nH))
          (encProd (encProd encFPXorEnv encBool) encUnary) encBool))).of_enc_eq fun _ => rfl
  exact foldlWith (encA := encUnary) (encB := encBool) (encL := encList encUnary)
    (step := fpXorStep) (by polytime) (by polytime) (const (encOut := encBool) false) hstep
    (B := fun _ => 1) (PolyBounded.of_forall_le 1 0 fun _ => by simp)
    (fun _ _ _ => by simp only [encBool_apply, List.length_singleton, le_rfl])

private theorem computableInPolyTime_fpNWBit :
    ComputableInPolyTime fpNWBit encFPNWBitArgs encBool :=
  (computableInPolyTime_fpXorFold.comp (by
    polytime [NisanWigderson.restrictMask] : ComputableInPolyTime
      (fun a : FPNWBitArgs =>
        (FPXorEnv.mk a.params ((NisanWigderson.restrictMask a.m a.z).take a.nXor), a.k))
      encFPNWBitArgs (encProd encFPXorEnv encUnary))).of_enc_eq fun _ => rfl

private theorem polyBounded_two_pow_min_log {α : Type} {enc : α ↪ List Bool}
    (f P : α → ℕ) (hP : ∀ q, P q ≤ (enc q).length) :
    PolyBounded (fun q => (enc q).length) (fun q => 2 ^ min (f q) (Nat.log 2 (P q))) := by
  refine (show PolyBounded (fun q => (enc q).length) (fun q => (enc q).length + 1) by
    growth_poly).mono fun q => ?_
  rcases Nat.eq_zero_or_pos (P q) with h0 | hpos
  · simp [h0]
  · exact (((Nat.pow_le_pow_right two_pos (min_le_right _ _)).trans
      (Nat.pow_log_le_self 2 hpos.ne')).trans (hP q)).trans (Nat.le_succ _)

private theorem computableInPolyTime_fpNWPts {F : List Bool → List Bool}
    (hF : ComputableInPolyTime F encBits encBits) (C_ell : ℕ) :
    ComputableInPolyTime (fpNWPts F C_ell) encFPNWQuery (encList encBits) := by
  open ComputableInPolyTime in
  have henumℓ := bitsEnumList_of_polyBounded (by polytime)
    (polyBounded_two_pow_min_log (enc := encFPNWQuery) (fun q => C_ell * (Nat.log 2 q.M + 1))
      (fun q => q.P_pad) fun q => by enc_len [encFPNWQuery_apply])
  have htest : ComputableInPolyTime
      (fun p : List Bool × List Bool => p.1.getD (BitString.lsbValue p.2) false)
      (encProd encBits encBits) encBool :=
    (by polytime : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        p.1.getD (BitString.boundedBinaryValue p.1.length p.2.reverse) false)
      (encProd encBits encBits) encBool).of_enc_eq fun p => congrArg encBool <| by
        rw [BitString.boundedBinaryValue_eq, ← BitString.lsbValue_eq_binaryValue_reverse]
        rcases le_or_gt p.1.length (BitString.lsbValue p.2) with hge | hlt
        · rw [min_eq_left hge, List.getD_eq_default _ _ hge, List.getD_eq_default _ _ le_rfl]
        · rw [min_eq_right hlt.le]
  exact filterWith htest
    (hF.comp (computableInPolyTime_padSentinel (by polytime) ((length encBits).comp henumℓ)))
    henumℓ

private theorem polyBounded_two_pow_fpNWs (C_ell : ℕ) :
    PolyBounded (fun q : FPNWQuery => (encFPNWQuery q).length)
      (fun q => 2 ^ fpNWs C_ell q.M q.P_pad) :=
  polyBounded_two_pow_min_log (enc := encFPNWQuery)
    (fun q => 10 * (multilinearXorInputLen (fpNWℓ C_ell q.M q.P_pad) q.M) ^ 2 /
      (Nat.log 2 q.M + 1) + 1)
    (fun q => q.P_pad) fun q => by enc_len [encFPNWQuery_apply]

private theorem computableInPolyTime_fpNWTab (C_ell : ℕ) :
    ComputableInPolyTime
      (fun q : FPNWQuery =>
        BinaryField.fieldTable (multilinearXorParams (fpNWℓ C_ell q.M q.P_pad) q.M).w)
      encFPNWQuery encTable := by
  refine BinaryField.computableInPolyTime_fieldTable (by polytime [multilinearXorParams, fpNWℓ]) <|
    (show PolyBounded (fun q : FPNWQuery => (encFPNWQuery q).length)
      (fun q => 4 * ((encFPNWQuery q).length + 2)) by growth_poly).mono fun q => ?_
  have h2w := (multilinearXorParams_w_bounds (fpNWℓ C_ell q.M q.P_pad) q.M).2.2.1
  have h3 : q.P_pad ≤ (encFPNWQuery q).length := by enc_len [encFPNWQuery_apply]
  have hℓle : fpNWℓ C_ell q.M q.P_pad ≤ (encFPNWQuery q).length :=
    ((min_le_right _ _).trans (Nat.log_le_self 2 q.P_pad)).trans h3
  omega

private theorem computableInPolyTime_fpNWMasks (C_ell : ℕ) :
    ComputableInPolyTime (fpNWMasks C_ell) encFPNWQuery (encList encBits) :=
  ComputableInPolyTime.listTakeWithInput (computableInPolyTime_greedyMasks
    (by polytime [fpNWs, multilinearXorInputLen, multilinearXorParams, fpNWℓ])
    (by polytime [multilinearXorInputLen, multilinearXorParams, fpNWℓ])
    (by polytime) (polyBounded_two_pow_fpNWs C_ell)) (by polytime)

private theorem computableInPolyTime_fpNWRowParams {F : List Bool → List Bool}
    (hF : ComputableInPolyTime F encBits encBits) (C_ell : ℕ) :
    ComputableInPolyTime (fpNWRowParams F C_ell) encFPNWQuery encFPNWRowParams :=
  encFPNWRowParams_mk_polyTime (computableInPolyTime_fpNWTab C_ell)
    (by polytime [multilinearXorParams, fpNWℓ]) (by polytime [fpNWℓ])
    (by polytime [multilinearXorParams, fpNWℓ]) (computableInPolyTime_fpNWPts hF C_ell)

private theorem computableInPolyTime_fpNWRow {F : List Bool → List Bool}
    (hF : ComputableInPolyTime F encBits encBits) (C_ell : ℕ) :
    ComputableInPolyTime (fun p : FPNWQuery × List Bool => fpNWRow F C_ell p.1 p.2)
      (encProd encFPNWQuery encBits) encBits := by
  have _ := computableInPolyTime_fpNWRowParams hF C_ell
  have _ := computableInPolyTime_fpNWMasks C_ell
  have _ := computableInPolyTime_fpNWBit
  exact (ComputableInPolyTime.mapToBitsWithInput (by polytime)
    (by polytime [multilinearXorInputLen, multilinearXorParams, fpNWℓ])).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_fpNWOutRaw {F : List Bool → List Bool}
    (hF : ComputableInPolyTime F encBits encBits) (C_ell : ℕ) :
    ComputableInPolyTime (fun q : FPNWQuery => fpNWOutRaw F C_ell q.x q.M q.P_pad)
      encFPNWQuery (encList encBits) :=
  (ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.bitsEnumList_of_polyBounded
      (by polytime [fpNWs, multilinearXorInputLen, multilinearXorParams, fpNWℓ])
      (polyBounded_two_pow_fpNWs C_ell))
    (computableInPolyTime_fpNWRow hF C_ell)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_fpSeedNu (C_ell : ℕ) :
    ComputableInPolyTime (fpSeedNu C_ell) encUnary encUnary := by
  polytime [fpSeedNu, multilinearXorInputLen, multilinearXorParams]

/-! ### Black-box NW fooling and agreement with `fpNWOutRaw` -/

private theorem fpNW_greedy_fools {F : List Bool → List Bool} {C_ell M : ℕ} :
    let ℓ₀ := C_ell * (Nat.log 2 M + 1)
    let nXor := multilinearXorInputLen ℓ₀ M
    let a_ov := Nat.log 2 M + 1
    let ℓ_seed := 10 * nXor ^ 2 / a_ov + 1
    let D := NisanWigderson.Design.greedy ℓ_seed nXor a_ov M (fp_design_params_ok C_ell M).2
    ∀ (d₀ W : ℕ) (y : List Bool) (hy : y.length = 2 ^ ℓ₀),
      (∀ C : Circuit Threshold.signature (Nat.log 2 y.length) 1,
        C.depth ≤ d₀ + 18 →
        C.Computes Threshold.interpretation (single (ttSlice F y)) →
        2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 *
          (W + M * (Nat.log 2 M + 2) * 2 ^ a_ov + 2) < C.totalFanIn) →
      ∀ T : Circuit Threshold.signature M 1,
        T.depth ≤ d₀ → T.totalFanIn ≤ W →
        (NisanWigderson.generator D
          (multilinearXorFun (fun i => ttSlice F y fun j =>
            i (Fin.cast (by rw [hy, Nat.log_pow Nat.one_lt_two]) j)) M)).advantage
          (fun u => PMF.pure (T.eval Threshold.interpretation u 0)) < 1 / 6 := by
  intro ℓ₀ nXor a_ov ℓ_seed D d₀ W y hy hhard T hTd hTW
  by_contra hadv
  let hlog : Nat.log 2 y.length = ℓ₀ := by rw [hy, Nat.log_pow one_lt_two]
  obtain ⟨C, hC_comp, hC_d, hC_w⟩ := exists_thrCircuit_of_nw_distinguisher_multilinearXor
    (fun i => ttSlice F y fun j => i (Fin.cast hlog j)) D T hTd hTW (not_lt.1 hadv)
  let C' : Circuit Threshold.signature (Nat.log 2 y.length) 1 :=
    C.comp (Circuit.wiring Threshold.signature fun i => Fin.cast hlog.symm i)
  have hC'_comp : C'.Computes Threshold.interpretation (single (ttSlice F y)) :=
    Circuit.computes_single_iff.2 fun u => by
      simp only [C', Circuit.eval_comp, Circuit.eval_wiring, Circuit.computes_single_iff.1 hC_comp]
      congr 1
  exact (hhard C' (by circuit_bound [C']) hC'_comp).not_ge (by simpa [C'] using hC_w)

private theorem fpNWRow_eq_generator {F : List Bool → List Bool} {C_ell M : ℕ} :
    let ℓ₀ := C_ell * (Nat.log 2 M + 1)
    let nXor := multilinearXorInputLen ℓ₀ M
    let a_ov := Nat.log 2 M + 1
    let ℓ_seed := 10 * nXor ^ 2 / a_ov + 1
    let D := NisanWigderson.Design.greedy ℓ_seed nXor a_ov M (fp_design_params_ok C_ell M).2
    ∀ (x : List Bool) (hx : x.length + 1 ≤ 2 ^ ℓ₀) (z : List Bool), z.length = ℓ_seed →
      let y := padSentinel x (2 ^ ℓ₀)
      fpNWRow F C_ell ⟨x, M, 2 ^ ℓ_seed⟩ z =
        List.ofFn (NisanWigderson.generator D
          (multilinearXorFun (fun i => ttSlice F y fun j =>
            i (Fin.cast (by rw [length_padSentinel hx, Nat.log_pow Nat.one_lt_two]) j)) M)
          (BitString.ofList ℓ_seed z)) := by
  intro ℓ₀ nXor a_ov ℓ_seed D x hx z hz_len
  set y := padSentinel x (2 ^ ℓ₀)
  have hlog_y : Nat.log 2 y.length = ℓ₀ := by rw [length_padSentinel hx, Nat.log_pow one_lt_two]
  let gL : List Bool → Bool := fun u => (F y).getD (BitString.lsbValue u) false
  let L_y : Language Bool := {u | gL u = true}
  have hslice : L_y.slice ℓ₀ = fun i => ttSlice F y fun j => i (Fin.cast hlog_y j) :=
    funext fun i => by
      have hlist : List.ofFn i = List.ofFn (fun j => i (Fin.cast hlog_y j)) :=
        List.ext_getElem (by simp [hlog_y]) fun _ _ _ => by simp
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
      simp only [L_y, gL, ttSlice_apply, ← BitString.lsbValue_ofFn, hlist]
      exact Iff.rfl
  have hℓeq : fpNWℓ C_ell M (2 ^ ℓ_seed) = ℓ₀ := by
    simp only [fpNWℓ, Nat.log_pow one_lt_two]
    exact min_eq_left (fp_design_params_ok C_ell M).1
  have hseq : fpNWs C_ell M (2 ^ ℓ_seed) = ℓ_seed := by
    simp only [fpNWs, hℓeq, Nat.log_pow one_lt_two]
    exact min_self _
  unfold fpNWRow fpNWRowParams fpNWMasks fpNWPts fpNWBit fpXorStep
  dsimp only
  rw [hℓeq, hseq, BitString.length_enumList]
  change NisanWigderson.listGenerator (multilinearXorProgram gL ℓ₀ M)
      nXor ((NisanWigderson.greedyMasks ℓ_seed nXor a_ov).take M) z = _
  conv_lhs =>
    arg 4
    rw [← BitString.ofFn_ofList hz_len]
  rw [NisanWigderson.listGenerator_take_greedyMasks (fp_design_params_ok C_ell M).2]
  exact congrArg (fun fn => List.ofFn (NisanWigderson.generator D fn
    (BitString.ofList ℓ_seed z))) (funext fun u =>
      hslice ▸ multilinearXorProgram_eq (L := L_y) (gL := gL) (fun _ => Iff.rfl) ℓ₀ M u)

private theorem fpNWOutRaw_eq_map_generator {F : List Bool → List Bool} {C_ell M : ℕ} :
    let ℓ₀ := C_ell * (Nat.log 2 M + 1)
    let nXor := multilinearXorInputLen ℓ₀ M
    let a_ov := Nat.log 2 M + 1
    let ℓ_seed := 10 * nXor ^ 2 / a_ov + 1
    let D := NisanWigderson.Design.greedy ℓ_seed nXor a_ov M (fp_design_params_ok C_ell M).2
    ∀ (x : List Bool) (hx : x.length + 1 ≤ 2 ^ ℓ₀),
      let y := padSentinel x (2 ^ ℓ₀)
      fpNWOutRaw F C_ell x M (2 ^ ℓ_seed) = (BitString.enumList ℓ_seed).map fun z =>
        List.ofFn (NisanWigderson.generator D
          (multilinearXorFun (fun i => ttSlice F y fun j =>
            i (Fin.cast (by rw [length_padSentinel hx, Nat.log_pow Nat.one_lt_two]) j)) M)
          (BitString.ofList ℓ_seed z)) := by
  intro ℓ₀ nXor a_ov ℓ_seed D x hx
  have hℓeq : fpNWℓ C_ell M (2 ^ ℓ_seed) = ℓ₀ := by
    simp only [fpNWℓ, Nat.log_pow one_lt_two]
    exact min_eq_left (fp_design_params_ok C_ell M).1
  have hseq : fpNWs C_ell M (2 ^ ℓ_seed) = ℓ_seed := by
    simp only [fpNWs, hℓeq, Nat.log_pow one_lt_two]
    exact min_self _
  rw [fpNWOutRaw, hseq]
  exact List.map_congr_left fun z hz =>
    fpNWRow_eq_generator x hx z (BitString.mem_enumList.1 hz)

private theorem fpNW_quasipoly_bound (C_ell C₁ D₁ : ℕ) (p : List Bool × ℕ) :
    let c := D₁ * (2 ^ 28 * (C_ell + 2) ^ 6) + 4 * D₁ + 1
    C₁ * 2 ^ (D₁ * fpSeedNu C_ell p.2) * ((encProd encBits encUnary p).length + 1) ^ D₁ ≤
      (C₁ * 4 ^ D₁ + C₁) * 2 ^ (c * (Nat.log 2 p.2 + 1) ^ 8) * (p.1.length + 1) ^ c +
        (C₁ * 4 ^ D₁ + C₁) := by
  intro c
  set M := p.2
  set x := p.1
  have hlen_p : (encProd encBits encUnary p).length + 1 ≤
      4 * 2 ^ (Nat.log 2 M + 1) ^ 8 * (x.length + 1) := by
    have hm : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self one_lt_two M
    have hpow : 2 ^ (Nat.log 2 M + 1) ≤ 2 ^ (Nat.log 2 M + 1) ^ 8 :=
      Nat.pow_le_pow_right two_pos (Nat.le_self_pow (by decide) _)
    rw [length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
    nlinarith
  have hhexp : D₁ * fpSeedNu C_ell M + D₁ * (Nat.log 2 M + 1) ^ 8 ≤
      c * (Nat.log 2 M + 1) ^ 8 := by
    have h1 := Nat.mul_le_mul_left D₁ (fp_seed_le_bound C_ell M)
    dsimp only [c, fpSeedNu] at h1 ⊢
    nlinarith [Nat.one_le_pow 8 (Nat.log 2 M + 1) (Nat.succ_pos _)]
  have hDc : D₁ ≤ c := by
    dsimp only [c]
    omega
  calc C₁ * 2 ^ (D₁ * fpSeedNu C_ell M) * ((encProd encBits encUnary p).length + 1) ^ D₁
      ≤ C₁ * 2 ^ (D₁ * fpSeedNu C_ell M) *
          (4 * 2 ^ (Nat.log 2 M + 1) ^ 8 * (x.length + 1)) ^ D₁ := by gcongr
    _ = C₁ * 4 ^ D₁ * 2 ^ (D₁ * fpSeedNu C_ell M + D₁ * (Nat.log 2 M + 1) ^ 8) *
          (x.length + 1) ^ D₁ := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm _ D₁, pow_add]
        ring
    _ ≤ (C₁ * 4 ^ D₁ + C₁) * 2 ^ (c * (Nat.log 2 M + 1) ^ 8) * (x.length + 1) ^ c :=
        Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right two_pos hhexp))
          (Nat.pow_le_pow_right (Nat.succ_pos _) hDc)
    _ ≤ _ := Nat.le_add_right _ _

/-- **Per-instance black-box NW `TC⁰`-PRG from an `FP` multi-output source**:
for any `F ∈ FP` (`ComputableInPolyTime F encBits encBits`) and blowup constant `C_ell`, builds a
single deterministic `ComputableInOWithOutput` generator (taking `M` in unary via `encUnary`)
enumerating
`NisanWigderson.generator` outputs on `multilinearXorFun (ttSlice F y) M`
(`y = padSentinel x (2 ^ ℓ₀)` when `x.length + 1 ≤ 2 ^ ℓ₀`, `ℓ₀ = C_ell * (⌊log₂ M⌋ + 1)`) in time
and space `O(2 ^ (c * (⌊log₂ M⌋ + 1) ^ 8) * (|x| + 1) ^ c)` with seed length
`ℓ_seed = 10 * nXor ^ 2 / a_ov + 1 ≤ 2 ^ 28 * (C_ell + 2) ^ 6 * (⌊log₂ M⌋ + 1) ^ 8`.
Simultaneously for every depth bound `d₀` and wire budget `W`, any individual `y` of length
`2 ^ ℓ₀` whose truth table `ttSlice F y` requires more than
`2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 * (W + M * (⌊log₂ M⌋ + 2) * 2 ^ a_ov + 2)` wires at
depth `≤ d₀ + 18` gives `< 1 / 6` advantage against every depth-`≤ d₀`, `W`-wire threshold
circuit (non-uniform hardness, black-box NW reconstruction; cf. [ChenTell2019], [ChenTell2021]).

**Regime note:** non-vacuous wire hardness requires `C_ell ≥ 5` (for `C_ell ≤ 4` the threshold
exceeds the brute-force depth-3 wire upper bound on `ℓ₀`-bit Boolean functions) and
`x.length + 1 ≤ 2 ^ ℓ₀` (with `M` encoded in unary via `encUnary`). -/
theorem exists_quasipolyTargetedTC0PRG_of_instanceWise_tc0_hard
    {F : List Bool → List Bool} (hF : ComputableInPolyTime F encBits encBits)
    (C_ell : ℕ) :
    ∃ (G_out : List Bool × ℕ → List (List Bool)) (K c : ℕ),
      (∀ M : ℕ,
        let ℓ₀ := C_ell * (Nat.log 2 M + 1)
        let nXor := multilinearXorInputLen ℓ₀ M
        let a_ov := Nat.log 2 M + 1
        let ℓ_seed := 10 * nXor ^ 2 / a_ov + 1
        ℓ_seed ≤ 2 ^ 28 * (C_ell + 2) ^ 6 * (Nat.log 2 M + 1) ^ 8 ∧
        ∃ D : NisanWigderson.Design ℓ_seed nXor a_ov M,
          (∀ (d₀ W : ℕ) (y : List Bool) (hy : y.length = 2 ^ ℓ₀),
            (∀ C : Circuit Threshold.signature (Nat.log 2 y.length) 1,
              C.depth ≤ d₀ + 18 →
              C.Computes Threshold.interpretation (single (ttSlice F y)) →
              2 ^ 36 * (ℓ₀ + 2) ^ 6 * (M + 2) ^ 2 *
                (W + M * (Nat.log 2 M + 2) * 2 ^ a_ov + 2) < C.totalFanIn) →
            ∀ T : Circuit Threshold.signature M 1,
              T.depth ≤ d₀ → T.totalFanIn ≤ W →
              (NisanWigderson.generator D
                (multilinearXorFun (fun i => ttSlice F y fun j =>
                  i (Fin.cast (by rw [hy, Nat.log_pow Nat.one_lt_two]) j)) M)).advantage
                (fun u => PMF.pure (T.eval Threshold.interpretation u 0)) < 1 / 6) ∧
          (∀ x : List Bool, ∀ hx : x.length + 1 ≤ 2 ^ ℓ₀,
            let y := padSentinel x (2 ^ ℓ₀)
            G_out (x, M) = (BitString.enumList ℓ_seed).map fun z =>
              List.ofFn (NisanWigderson.generator D
                (multilinearXorFun (fun i => ttSlice F y fun j =>
                  i (Fin.cast (by rw [length_padSentinel hx, Nat.log_pow Nat.one_lt_two]) j)) M)
                (BitString.ofList ℓ_seed z)))) ∧
      ComputableInOWithOutput G_out (encProd encBits encUnary) (encList encBits)
        (fun p => K * 2 ^ (c * (Nat.log 2 p.2 + 1) ^ 8) * (p.1.length + 1) ^ c + K)
        (fun p => K * 2 ^ (c * (Nat.log 2 p.2 + 1) ^ 8) * (p.1.length + 1) ^ c + K) := by
  let ν : List Bool × ℕ → ℕ := fun p => fpSeedNu C_ell p.2
  let G_out : List Bool × ℕ → List (List Bool) := fun p =>
    fpNWOutRaw F C_ell p.1 p.2 (2 ^ ν p)
  have hraw_pt : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => fpNWOutRaw F C_ell q.1.1 q.1.2 q.2)
      (encProd (encProd encBits encUnary) encUnary) (encList encBits) :=
    ((computableInPolyTime_fpNWOutRaw hF C_ell).comp
      (by polytime : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ =>
        FPNWQuery.mk q.1.1 q.1.2 q.2) _ encFPNWQuery)).of_enc_eq fun _ => rfl
  obtain ⟨C₁, D₁, hO_raw⟩ := ComputableInPolyTime.exists_computableInO_pad hraw_pt
    ((computableInPolyTime_fpSeedNu C_ell).comp (ComputableInPolyTime.snd encBits encUnary))
  exact ⟨G_out, C₁ * 4 ^ D₁ + C₁, D₁ * (2 ^ 28 * (C_ell + 2) ^ 6) + 4 * D₁ + 1,
    fun M => ⟨fp_seed_le_bound C_ell M,
      NisanWigderson.Design.greedy _ _ _ M (fp_design_params_ok C_ell M).2,
      fpNW_greedy_fools, fpNWOutRaw_eq_map_generator⟩,
    hO_raw.mono_le (fpNW_quasipoly_bound C_ell C₁ D₁) (fpNW_quasipoly_bound C_ell C₁ D₁)⟩

/-! ### Win-win quasipolynomial derandomization from `FP` `TC⁰` wire hardness -/

private theorem fpNW_wire_upper (C_ell M : ℕ) (hM4 : 4 ≤ M) :
    let L := Nat.log 2 M + 1
    2 ^ 36 * (C_ell * L + 2) ^ 6 * (M + 2) ^ 2 *
        (M + M * (Nat.log 2 M + 2) * 2 ^ L + 2) ≤
      9 * 2 ^ 36 * (C_ell + 2) ^ 6 * (L + 3) ^ 7 * 2 ^ (4 * L) := by
  intro L
  have hm_lt : M < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two M
  have hM2 : M + 2 ≤ 3 * 2 ^ L := by omega
  have hsq : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
  have hinner : M + M * (Nat.log 2 M + 2) * 2 ^ L + 2 ≤ (L + 3) * 2 ^ (2 * L) := by
    have h2L : 2 ^ L ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right two_pos (by omega)
    dsimp only [L] at hm_lt hsq h2L ⊢
    nlinarith [Nat.mul_le_mul_right ((Nat.log 2 M + 2) * 2 ^ (Nat.log 2 M + 1)) hm_lt.le]
  calc 2 ^ 36 * (C_ell * L + 2) ^ 6 * (M + 2) ^ 2 *
        (M + M * (Nat.log 2 M + 2) * 2 ^ L + 2)
      ≤ 2 ^ 36 * ((C_ell + 2) * (L + 3)) ^ 6 * (3 * 2 ^ L) ^ 2 * ((L + 3) * 2 ^ (2 * L)) := by
        gcongr
        nlinarith
    _ = 9 * 2 ^ 36 * (C_ell + 2) ^ 6 * (L + 3) ^ 7 * 2 ^ (4 * L) := by
        rw [mul_pow, mul_pow, ← pow_mul, show 4 * L = L * 2 + 2 * L by omega, pow_add]
        ring

private theorem fpNW_wire_lb
    {F : List Bool → List Bool}
    (hhard : ∀ d : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ C : Circuit Threshold.signature (Nat.log 2 (List.replicate (2 ^ n) false).length) 1,
          C.depth ≤ d →
          C.Computes Threshold.interpretation (single (ttSlice F (List.replicate (2 ^ n) false))) →
          (2 : ℝ) ^ (ε * n) ≤ (C.totalFanIn : ℝ))
    (d_U : ℕ) :
    let F' : List Bool → List Bool := fun w => F (List.replicate w.length false)
    ∃ C_ell M₀ : ℕ,
      ∀ (M : ℕ) (y : List Bool), M₀ ≤ M →
        y.length = 2 ^ (C_ell * (Nat.log 2 M + 1)) →
        ∀ C : Circuit Threshold.signature (Nat.log 2 y.length) 1,
          C.depth ≤ d_U + 18 →
          C.Computes Threshold.interpretation (single (ttSlice F' y)) →
          2 ^ 36 * (C_ell * (Nat.log 2 M + 1) + 2) ^ 6 * (M + 2) ^ 2 *
            (M + M * (Nat.log 2 M + 2) * 2 ^ (Nat.log 2 M + 1) + 2) < C.totalFanIn := by
  intro F'
  obtain ⟨ε, hε, hhard_ev⟩ := hhard (d_U + 18)
  obtain ⟨n₀, hhard_d⟩ := eventually_atTop.1 hhard_ev
  let C_ell : ℕ := max 1 (Nat.ceil (7 / ε) + 1)
  have h7_le : (7 : ℝ) ≤ ε * (C_ell : ℝ) :=
    ((div_le_iff₀ hε).1 ((Nat.le_ceil _).trans
      (by exact_mod_cast (Nat.le_succ _).trans (le_max_right 1 _)))).trans_eq (mul_comm _ _)
  let K_w : ℕ := 9 * 2 ^ 36 * (C_ell + 2) ^ 6
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
    (Nat.eventually_mul_add_one_pow_le_pow (K_w * 3 ^ 7 + 1) 7 (b := 8) (by decide))
  refine ⟨C_ell, max 4 (2 ^ max L₀ n₀), fun M y hMM₀ hy C hCd hCc => ?_⟩
  set L := Nat.log 2 M + 1
  set n := C_ell * L
  have hM4 : 4 ≤ M := (le_max_left _ _).trans hMM₀
  have hL_ge : max L₀ n₀ ≤ L :=
    ((Nat.le_log_iff_pow_le one_lt_two (by omega)).2 ((le_max_right _ _).trans hMM₀)).trans
      (Nat.le_succ _)
  have hn_ge : n₀ ≤ n :=
    ((le_max_right L₀ n₀).trans hL_ge).trans (Nat.le_mul_of_pos_left L (le_max_left 1 _))
  have hlen_eq : Nat.log 2 y.length = Nat.log 2 (List.replicate (2 ^ n) false).length := by
    rw [hy, List.length_replicate]
  let C_rep : Circuit Threshold.signature (Nat.log 2 (List.replicate (2 ^ n) false).length) 1 :=
    C.comp (Circuit.wiring Threshold.signature fun i => Fin.cast hlen_eq i)
  have hCrep_comp : C_rep.Computes Threshold.interpretation
      (single (ttSlice F (List.replicate (2 ^ n) false))) :=
    Circuit.computes_single_iff.2 fun u => by
      simp only [C_rep, Circuit.eval_comp, Circuit.eval_wiring, Circuit.computes_single_iff.1 hCc,
        ttSlice_apply, F', hy]
      congr 1
      have hlist : List.ofFn (u ∘ fun i => Fin.cast hlen_eq i) = List.ofFn u :=
        List.ext_getElem (by simp [hlen_eq]) fun _ _ _ => by simp
      rw [← BitString.lsbValue_ofFn, ← BitString.lsbValue_ofFn, hlist]
  have hlb_real : (2 : ℝ) ^ (ε * (n : ℝ)) ≤ (C.totalFanIn : ℝ) := by
    simpa [C_rep] using hhard_d n hn_ge C_rep (by circuit_bound [C_rep]) hCrep_comp
  have h2_7 : 2 ^ (7 * L) ≤ C.totalFanIn := by
    have h7R : ((7 * L : ℕ) : ℝ) ≤ ε * (n : ℝ) := by
      push_cast [n]
      nlinarith
    exact_mod_cast (by norm_cast : ((2 ^ (7 * L) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((7 * L : ℕ) : ℝ)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) h7R).trans hlb_real)
  have hKL : K_w * (L + 3) ^ 7 < 2 ^ (3 * L) := by
    have h8 : (K_w * 3 ^ 7 + 1) * (L + 1) ^ 7 ≤ 2 ^ (3 * L) := by
      simpa only [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul] using
        hL₀ L ((le_max_left L₀ n₀).trans hL_ge)
    have hL3 : (L + 3) ^ 7 ≤ 3 ^ 7 * (L + 1) ^ 7 :=
      (Nat.pow_le_pow_left (by omega) 7).trans_eq (mul_pow 3 (L + 1) 7)
    nlinarith [Nat.pow_pos (Nat.succ_pos L) (n := 7)]
  refine ((fpNW_wire_upper C_ell M hM4).trans_lt ?_).trans_le h2_7
  rw [show 7 * L = 3 * L + 4 * L by omega, pow_add]
  exact Nat.mul_lt_mul_of_pos_right hKL (by positivity)

private theorem exists_quasipoly_seedDecider_of_FP_tc0_hard
    {F : List Bool → List Bool} (hF : ComputableInPolyTime F encBits encBits)
    (hhard : ∀ d : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ C : Circuit Threshold.signature (Nat.log 2 (List.replicate (2 ^ n) false).length) 1,
          C.depth ≤ d →
          C.Computes Threshold.interpretation (single (ttSlice F (List.replicate (2 ^ n) false))) →
          (2 : ℝ) ^ (ε * n) ≤ (C.totalFanIn : ℝ))
    (hP : ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0)
    {α : Type} (enc : α ↪ List Bool) (p : Polynomial ℕ) {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    ∃ (f : α → Bool) (T : ℕ → ℕ),
      QuasipolynomiallyBounded T ∧
      ComputableInOWithOutput f enc encBool (fun x => T (enc x).length)
        (fun x => T (enc x).length) ∧
      ∀ x ans, BoundedErrorAt enc p V x ans → f x = ans := by
  let F' : List Bool → List Bool := fun w => F (List.replicate w.length false)
  have hF' : ComputableInPolyTime F' encBits encBits := hF.comp (by polytime)
  obtain ⟨d_U, c_U, a_U, hCirc⟩ := exists_tc0_verifier_circuits_of_P_subset_TC0 hP enc p hV
  obtain ⟨C_ell, M₀, hhard_W⟩ := fpNW_wire_lb hhard d_U
  let M_pol : ℕ → ℕ := fun N => c_U * (N + 1) ^ a_U + M₀
  let M_fn : α → ℕ := fun x => M_pol (enc x).length
  have hM_pt : ComputableInPolyTime M_fn enc encUnary := by polytime [M_fn, M_pol]
  let ν : α → ℕ := fun x => fpSeedNu C_ell (M_fn x)
  let gen' : α × ℕ → List Bool → List Bool := fun q z =>
    (fpNWRow F' C_ell ⟨[], M_fn q.1, q.2⟩ z).take (p.eval (enc q.1).length)
  let gen : α → List Bool → List Bool := fun x z => gen' (x, 2 ^ ν x) z
  have hgen : ComputableInPolyTime (fun q : (α × ℕ) × List Bool => gen' q.1 q.2)
      (encProd (encProd enc encUnary) encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (((computableInPolyTime_fpNWRow hF' C_ell).comp
        (by polytime : ComputableInPolyTime
          (fun q : (α × ℕ) × List Bool => (FPNWQuery.mk [] (M_fn q.1.1) q.1.2, q.2))
          _ (encProd encFPNWQuery encBits))).of_enc_eq fun _ => rfl)
      (by polytime)
  obtain ⟨C₁, D₁, hO_raw⟩ := exists_computableInO_seedDecider gen' hV hgen (fun _ _ _ => rfl)
    ((computableInPolyTime_fpSeedNu C_ell).comp hM_pt)
  let T : ℕ → ℕ := fun N => C₁ * 2 ^ (D₁ * fpSeedNu C_ell (M_pol N)) * (N + 1) ^ D₁
  have hT_qp : QuasipolynomiallyBounded T :=
    ((QuasipolynomiallyBounded.const C₁).mul <|
      ((QuasipolynomiallyBounded.of_le_two_pow_log_succ (c := D₁ * (2 ^ 28 * (C_ell + 2) ^ 6))
        (k := 8) fun _ => le_rfl).comp
        (.of_polynomiallyBounded (by fun_prop : PolynomiallyBounded M_pol))).of_le fun N =>
          Nat.pow_le_pow_right two_pos <|
            (Nat.mul_le_mul_left D₁ (fp_seed_le_bound C_ell (M_pol N))).trans_eq
              (mul_assoc ..).symm).mul (.of_polynomiallyBounded (by fun_prop))
  refine ⟨seedDecider V gen ν, T, hT_qp, hO_raw, fun x ans hans => ?_⟩
  set M := M_fn x
  set m := p.eval (enc x).length
  obtain ⟨hm_le, hTx⟩ := hCirc x
  have hmM : m ≤ M := hm_le.trans (Nat.le_add_right _ _)
  obtain ⟨T, hTeval_V, hTd', hTw_u⟩ := hTx M hmM
  have hx1_2ℓ : ([] : List Bool).length + 1 ≤ 2 ^ (C_ell * (Nat.log 2 M + 1)) := Nat.one_le_two_pow
  have hadv := fpNW_greedy_fools (F := F') (C_ell := C_ell) (M := M) d_U M
    (padSentinel [] (2 ^ (C_ell * (Nat.log 2 M + 1)))) (length_padSentinel hx1_2ℓ)
    (hhard_W M _ (Nat.le_add_left _ _) (length_padSentinel hx1_2ℓ)) T hTd'
    (hTw_u.trans (Nat.le_add_right _ _))
  rw [Generator.advantage_pure_eq] at hadv
  have hstrings : (#{y : BitString M | T.eval Threshold.interpretation y 0 = true} : ℝ) / 2 ^ M =
      (acceptCount V x m : ℝ) / 2 ^ m := by
    simp_rw [hTeval_V]
    rw [BitString.card_filter_take hmM fun w => V (x, w) = true, ← pow_sub_mul_pow 2 hmM]
    push_cast
    field_simp
    rfl
  refine seedDecider_eq_of_boundedError
    (fun h => boundedErrorAt_true_iff.1 (h ▸ hans))
    (fun h => boundedErrorAt_false_iff.1 (h ▸ hans)) gen ν ?_
  rw [← hstrings]
  refine (congrArg (fun k : ℕ => |(k : ℝ) / 2 ^ ν x -
    (#{y : BitString M | T.eval Threshold.interpretation y 0 = true} : ℝ) / 2 ^ M| < 1 / 6) ?_).mpr
    hadv
  refine congrArg Finset.card (Finset.filter_congr fun z _ => ?_)
  rw [hTeval_V]
  have hrow := fpNWRow_eq_generator (F := F') (C_ell := C_ell) (M := M)
    [] hx1_2ℓ (List.ofFn z) (List.length_ofFn (f := z))
  dsimp only [gen, gen', ν, fpSeedNu, M] at z hrow ⊢
  rw [hrow, BitString.ofList_ofFn]

/-- **Win-win quasipolynomial derandomization from non-uniform `TC⁰` wire hardness of `F ∈ FP`**:
if `F ∈ FP` has canonical power-of-two truth tables `ttSlice F (List.replicate (2 ^ n) false)`
requiring non-uniform `2 ^ (ε(d) * n)` wires at every constant depth `d` for all sufficiently large
`n` (`0 < ε(d)`; matching `FPDeMorganTargetedHSG.targetedHSGExists_of_FP_deMorgan_hard`;
cf. [ChenTell2019]), then black-box NW reconstruction yields either `P encBits ⊄ TC0`, or across
every encoding `enc`, `PromiseBPP enc ⊆ PromiseQP enc`, `BPP enc ⊆ QP enc`, and
`MA enc ⊆ NQuasiP enc`.

**Regime note:** instances with `ε(d) > 1` are vacuous since every `n`-bit Boolean function has a
depth-3 threshold circuit with `O(n * 2 ^ n)` wires; the non-vacuous regime is `0 < ε(d) ≤ 1`. -/
theorem winWin_P_not_subset_TC0_or_quasipoly_derand_of_FP_tc0_hard
    {F : List Bool → List Bool} (hF : ComputableInPolyTime F encBits encBits)
    (hhard : ∀ d : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ C : Circuit Threshold.signature (Nat.log 2 (List.replicate (2 ^ n) false).length) 1,
          C.depth ≤ d →
          C.Computes Threshold.interpretation (single (ttSlice F (List.replicate (2 ^ n) false))) →
          (2 : ℝ) ^ (ε * n) ≤ (C.totalFanIn : ℝ)) :
    (¬ ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0) ∨
    (∀ {α : Type} (enc : α ↪ List Bool),
      PromiseBPP enc ⊆ PromiseQP enc ∧ BPP enc ⊆ QP enc ∧ MA enc ⊆ NQuasiP enc) := by
  by_cases hP : ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0
  · right
    have hPBPP : ∀ {β : Type} (enc : β ↪ List Bool), PromiseBPP enc ⊆ PromiseQP enc := by
      rintro β enc Q ⟨p, V, hV, hQ⟩
      obtain ⟨f, T, hT_qp, hfO, hf_spec⟩ :=
        exists_quasipoly_seedDecider_of_FP_tc0_hard hF hhard hP enc p hV
      obtain ⟨k, hev⟩ := hT_qp.eventually_le_two_pow_log_pow
      refine mem_PromiseQP_iff.2 ⟨k, {x : β | f x = true},
        DTIME_mono_of_eventually_le (hev.mono fun n hn =>
          hn.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (log_add_two_le n) k)))
          (setOf_mem_DTIME_of_computableInO hfO fun _ => le_rfl),
        fun x hx => hf_spec x true ((hQ x).1 hx),
        Set.disjoint_left.2 fun x hfx hno =>
          Bool.false_ne_true ((hf_spec x false ((hQ x).2 hno)).symm.trans hfx)⟩
    exact fun {_} enc => ⟨hPBPP enc,
      fun _ hA => ofSet_mem_PromiseQP.1 (hPBPP enc (ofSet_mem_PromiseBPP.2 hA)),
      MA_subset_NQuasiP_of_PromiseBPP_subset_PromiseQP (hPBPP (encProd enc encBits))⟩
  · exact Or.inl hP

-- Boundary and non-vacuous parameter-regime witnesses:
-- (1) `padSentinel` at `x.length + 1 ≤ len` and `len < x.length + 1`;
-- (2) at `C_ell = 5`, the wire threshold of the targeted-PRG theorem drops strictly below
--     `2 ^ (5 * L)` (the brute-force `2 ^ ℓ₀` ceiling) for every `L ≥ 120`.
private example :
    padSentinel [false, true] 5 = [false, true, true, false, false] ∧
    padSentinel [false, true] 2 = [false, true, true] ∧
    ∀ L : ℕ, 120 ≤ L →
      2 ^ 36 * (5 * L + 2) ^ 6 * (2 ^ L + 2) ^ 2 *
        (2 ^ L + 2 ^ L * (L + 1) * 2 ^ L + 2) < 2 ^ (5 * L) := by
  refine ⟨by decide, by decide, fun L hL => ?_⟩
  have hpoly : 2 ^ 55 * L ^ 7 < 2 ^ L := by
    induction L, hL using Nat.le_induction with
    | base =>
      calc 2 ^ 55 * 120 ^ 7 ≤ 2 ^ 55 * (2 ^ 7) ^ 7 := by gcongr; decide
        _ = 2 ^ 104 := by rw [← pow_mul, ← pow_add]
        _ < 2 ^ 120 := Nat.pow_lt_pow_right Nat.one_lt_two (by decide)
    | succ k hk ih =>
      have hstep : (k + 1) ^ 7 ≤ 2 * k ^ 7 := by
        have h10 : 10 ^ 7 * (k + 1) ^ 7 ≤ 10 ^ 7 * (2 * k ^ 7) := by
          calc 10 ^ 7 * (k + 1) ^ 7 = (10 * (k + 1)) ^ 7 := (mul_pow 10 (k + 1) 7).symm
            _ ≤ (11 * k) ^ 7 := Nat.pow_le_pow_left (by omega) 7
            _ = 11 ^ 7 * k ^ 7 := mul_pow 11 k 7
            _ ≤ 2 * 10 ^ 7 * k ^ 7 := Nat.mul_le_mul_right _ (by decide)
            _ = 10 ^ 7 * (2 * k ^ 7) := by ring
        exact Nat.le_of_mul_le_mul_left h10 (by positivity)
      calc 2 ^ 55 * (k + 1) ^ 7 ≤ 2 ^ 55 * (2 * k ^ 7) := Nat.mul_le_mul_left _ hstep
        _ = 2 * (2 ^ 55 * k ^ 7) := by ring
        _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih two_pos
        _ = 2 ^ (k + 1) := by rw [pow_succ']
  have h2L : 2 ≤ 2 ^ L := Nat.pow_le_pow_right two_pos (by omega : 1 ≤ L)
  have h1 : (5 * L + 2) ^ 6 ≤ 6 ^ 6 * L ^ 6 :=
    (Nat.pow_le_pow_left (by omega : 5 * L + 2 ≤ 6 * L) 6).trans_eq (mul_pow 6 L 6)
  have h2 : (2 ^ L + 2) ^ 2 ≤ 2 ^ 2 * 2 ^ (2 * L) := by
    calc (2 ^ L + 2) ^ 2 ≤ (2 * 2 ^ L) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 2 ^ 2 * 2 ^ (2 * L) := by rw [mul_pow, ← pow_mul, mul_comm L 2]
  have h3 : 2 ^ L + 2 ^ L * (L + 1) * 2 ^ L + 2 ≤ 2 * L * 2 ^ (2 * L) := by
    have hsq : 2 ^ L * 2 ^ L = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
    have hlo : 2 ^ L + 2 ≤ 2 ^ (2 * L) := by
      have : 2 ^ L + 2 ≤ 2 * 2 ^ L := by omega
      exact this.trans (by rw [← hsq]; exact Nat.mul_le_mul_right _ h2L)
    calc 2 ^ L + 2 ^ L * (L + 1) * 2 ^ L + 2
        = (2 ^ L + 2) + (L + 1) * 2 ^ (2 * L) := by rw [← hsq]; ring
      _ ≤ 1 * 2 ^ (2 * L) + (L + 1) * 2 ^ (2 * L) := by
          rw [one_mul]
          exact Nat.add_le_add_right hlo _
      _ = (L + 2) * 2 ^ (2 * L) := by ring
      _ ≤ 2 * L * 2 ^ (2 * L) := Nat.mul_le_mul_right _ (by omega)
  calc 2 ^ 36 * (5 * L + 2) ^ 6 * (2 ^ L + 2) ^ 2 *
        (2 ^ L + 2 ^ L * (L + 1) * 2 ^ L + 2)
      ≤ 2 ^ 36 * (6 ^ 6 * L ^ 6) * (2 ^ 2 * 2 ^ (2 * L)) * (2 * L * 2 ^ (2 * L)) := by gcongr
    _ = 2 ^ 39 * 6 ^ 6 * L ^ 7 * 2 ^ (4 * L) := by
        rw [show 2 ^ (4 * L) = 2 ^ (2 * L) * 2 ^ (2 * L) by rw [← pow_add]; congr 1; omega]
        ring
    _ ≤ 2 ^ 55 * L ^ 7 * 2 ^ (4 * L) := by
        have hc : 2 ^ 39 * 6 ^ 6 ≤ 2 ^ 55 := by
          rw [show (55 : ℕ) = 39 + 16 by decide, pow_add]
          exact Nat.mul_le_mul_left _ (by decide)
        gcongr
    _ < 2 ^ L * 2 ^ (4 * L) := Nat.mul_lt_mul_of_pos_right hpoly (by positivity)
    _ = 2 ^ (5 * L) := by rw [← pow_add]; congr 1; omega

end Cslib.Circuits.Boolean.Threshold
