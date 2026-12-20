/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.CountingEndpoint
public import CslibFrontier.Computability.Complexity.FineGrained.SharpCountingExponent
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Computability.Complexity.FineGrained.Theorem11BoundedDensity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.CNF.DeclaredInput
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Native declared-variable counting and the ETH/SETH consequences

For every fixed clause-width bound `k`, this module constructs one native counter on the full
external input `(N, φ)`, encoded by `encProd encUnary encCNF`. It returns the number of satisfying
assignments on `Finset.range N` when `validDeclaredInput k N φ` holds, and zero otherwise.
The contract covers every input, including small (`N < 20`) and zero declared sizes.

Time is bounded by `c * (2 ^ (A * sharpCountingExponent N) * (L + 1) ^ e) + c`, and independent
workspace by `a * (L + 1) ^ b`, where `L` is the original external encoded input length and
`sharpCountingExponent N = N * log (log (N + 16)) / √(log (N + 16))` is the Appendix D.3
arbitrary-density exponent of Theorem 1.1 in [OpenAI2026ETH]. The counter, both natural-valued
resource functions, and all natural constants are fixed before the input is supplied.

The declared counter wraps `Theorem11BoundedDensity.exists_theorem11Counter_boundedDensity`,
guarding invalid inputs in polynomial time and padding small declared sizes `N < 20` up to
`max 20 N` before shifting off the `20 - N` dummy variables. The downstream bridge charges dense
relabeling in the original CNF encoding and derives subexponential-time `k`-SAT, zero SAT
exponents, `¬ETH`, and `¬SETH` directly from this Theorem 1.1 counter.

## Main results

* `CountingNativeEndpoint.exists_declaredCounter`: exact guarded declared counting at
  `sharpCountingExponent` with fixed native witnesses and independent time and polynomial
  workspace on every input.
* `CountingNativeEndpoint.decidableInSubexpTime_KSAT`: subexponential-time `k`-SAT for every `k`.
* `CountingNativeEndpoint.satExponent_eq_zero`, `CountingNativeEndpoint.not_ETH`, and
  `CountingNativeEndpoint.not_SETH`: the fine-grained complexity consequences.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Theorem 1.1 and
  Appendix D.3 (`main_full_version.tex`, lines 30–39, 45–53, and 70–85;
  `quantitative-reduction.tex`, lines 363–369, at `7ef5c0cc5c`).
-/

/-! ## All-input padding of the Theorem 1.1 declared counter -/

namespace Cslib.Complexity.CountingNativeEndpointPrep

open Cslib.Logic.PL Turing.MultiTapeTM SubexponentialSAT
open Cslib.Logic.PL.CNF (validDeclaredInput validDeclaredInput_eq_true_iff)

private abbrev Input := ℕ × CNF ℕ
private abbrev encInput := encProd encUnary encCNF

/-- Pad the declared variable count to at least `20` so Theorem 1.1's `20 ≤ n` threshold holds. -/
private def padDeclared (x : Input) : Input := (max 20 x.1, x.2)

/-- Number of dummy declared variables added by `padDeclared`. -/
private def padShift (x : Input) : ℕ := 20 - x.1

private theorem computableInPolyTime_padDeclared :
    ComputableInPolyTime padDeclared encInput encInput := by
  polytime [padDeclared]

private theorem computableInPolyTime_padShift :
    ComputableInPolyTime padShift encInput encNat := by
  polytime [padShift]

private theorem padDeclared_valid {k : ℕ} {x : Input}
    (hv : validDeclaredInput k x.1 x.2 = true) :
    validDeclaredInput k (max 20 x.1) x.2 = true := by
  obtain ⟨hw, hsub⟩ := validDeclaredInput_eq_true_iff.mp hv
  exact validDeclaredInput_eq_true_iff.mpr
    ⟨hw, hsub.trans (Finset.range_mono (le_max_right 20 x.1))⟩

private theorem padDeclared_shiftRight_eq {x : Input}
    (hsub : x.2.vars.toFinset ⊆ Finset.range x.1) :
    x.2.modelCountOn (Finset.range (max 20 x.1)) >>> padShift x =
      x.2.modelCountOn (Finset.range x.1) := by
  have hnum : x.2.numVars ≤ x.1 := by
    simpa [CNF.numVars, Finset.card_range] using Finset.card_le_card hsub
  have hexp : max 20 x.1 - x.2.numVars = (x.1 - x.2.numVars) + padShift x := by
    dsimp only [padShift]
    omega
  rw [Nat.shiftRight_eq_div_pow,
    x.2.modelCountOn_eq_mul_modelCount _ (hsub.trans (Finset.range_mono (le_max_right 20 x.1))),
    x.2.modelCountOn_eq_mul_modelCount _ hsub, Finset.card_range, Finset.card_range, hexp,
    Nat.pow_add, show 2 ^ (x.1 - x.2.numVars) * 2 ^ padShift x * x.2.modelCount =
      2 ^ (x.1 - x.2.numVars) * x.2.modelCount * 2 ^ padShift x by ring]
  exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)

private theorem fst_le_encInput (x : Input) : x.1 ≤ (encInput x).length := by
  enc_len [encInput]

private theorem padSize_le (x : Input) :
    (padDeclared x).1 + (padDeclared x).2.length + 1 ≤ 21 * ((encInput x).length + 1) := by
  have h1 := fst_le_encInput x
  have h2 : x.2.length ≤ (encInput x).length :=
    (length_le_length_encList _ x.2).trans (length_le_encProd_right encUnary encCNF x)
  dsimp only [padDeclared]
  omega

private theorem shiftPair_len_le {x : Input} {m : ℕ} (hm : m ≤ 2 ^ max 20 x.1) :
    (encProd encNat encNat (m, padShift x)).length + 1 ≤ 50 * ((encInput x).length + 1) := by
  have hmLen : (encNat m).length ≤ max 20 x.1 + 1 := length_encNat_le_of_le_two_pow hm
  have hshLen : (encNat (padShift x)).length ≤ 6 :=
    length_encNat_le_of_le_two_pow (show padShift x ≤ 2 ^ 5 by dsimp only [padShift]; omega)
  have hx1 := fst_le_encInput x
  rw [length_encProd]
  dsimp only
  omega

private theorem two_pow_sharp_pad_le (C n : ℕ) :
    (2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent (max 20 n)) ≤
      (⌈(2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent 20)⌉₊ : ℝ) *
        (2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent n) := by
  have hM1 : (1 : ℝ) ≤ (⌈(2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent 20)⌉₊ : ℝ) := by
    exact_mod_cast Nat.one_le_ceil_iff.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hXn : (1 : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent n) :=
    Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg C) (sharpCountingExponent_nonneg n))
  rcases le_or_gt 20 n with hn | hn
  · rw [max_eq_right hn]
    exact le_mul_of_one_le_left (by positivity) hM1
  · rw [max_eq_left hn.le]
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hXn)

private theorem padOverhead_le (dV dP dSh dSr D : ℕ) {m : ℕ} {x : Input}
    (hm : m ≤ 2 ^ max 20 x.1) (hdV : dV ≤ D) (hdP : dP ≤ D) (hdSh : dSh ≤ D) (hdSr : dSr ≤ D) :
    let Y := (encInput x).length + 1
    Y ^ dV + Y ^ dP + Y ^ dSh + ((encProd encNat encNat (m, padShift x)).length + 1) ^ dSr ≤
      (3 + 50 ^ dSr) * Y ^ D := by
  intro Y
  have hY1 : 1 ≤ Y := Nat.le_add_left 1 _
  have hle {d : ℕ} (hd : d ≤ D) : Y ^ d ≤ Y ^ D := Nat.pow_le_pow_right hY1 hd
  have hsr : ((encProd encNat encNat (m, padShift x)).length + 1) ^ dSr ≤ 50 ^ dSr * Y ^ D :=
    ((Nat.pow_le_pow_left (shiftPair_len_le hm) dSr).trans_eq (Nat.mul_pow 50 Y dSr)).trans
      (by gcongr)
  nlinarith [hle hdV, hle hdP, hle hdSh]

private theorem invalid_branch_le (dV D K : ℕ) {x : Input} (hdV : dV ≤ D) (hD : 1 ≤ D)
    (hK : 2 ≤ K) :
    ((encInput x).length + 1) ^ dV + (encInput x).length ≤ K * ((encInput x).length + 1) ^ D := by
  set Y := (encInput x).length + 1
  have h1 : Y ^ dV ≤ Y ^ D := Nat.pow_le_pow_right (Nat.le_add_left 1 _) hdV
  have h2 : (encInput x).length ≤ Y ^ D := (Nat.le_succ _).trans (Nat.le_self_pow (by omega) Y)
  nlinarith

private theorem padTval_le {C e E Tval : ℕ} {x : Input} (he : e ≤ E)
    (hTval : (Tval : ℝ) ≤ (((padDeclared x).1 + (padDeclared x).2.length + 1 : ℕ) : ℝ) ^ e *
      (2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent (padDeclared x).1)) :
    (Tval : ℝ) ≤ (21 : ℝ) ^ e * (⌈(2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent 20)⌉₊ : ℝ) *
      ((2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent x.1) * (((encInput x).length : ℝ) + 1) ^ E) := by
  have hsz : (((padDeclared x).1 + (padDeclared x).2.length + 1 : ℕ) : ℝ) ^ e ≤
      (21 : ℝ) ^ e * (((encInput x).length : ℝ) + 1) ^ E := calc
    _ ≤ (21 * (((encInput x).length : ℝ) + 1)) ^ e :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast padSize_le x) e
    _ = (21 : ℝ) ^ e * (((encInput x).length : ℝ) + 1) ^ e := mul_pow ..
    _ ≤ (21 : ℝ) ^ e * (((encInput x).length : ℝ) + 1) ^ E :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) he) (by positivity)
  calc (Tval : ℝ) ≤ ((21 : ℝ) ^ e * (((encInput x).length : ℝ) + 1) ^ E) *
        ((⌈(2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent 20)⌉₊ : ℝ) *
          (2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent x.1)) :=
        hTval.trans (mul_le_mul hsz (two_pow_sharp_pad_le C x.1) (by positivity) (by positivity))
    _ = _ := by ring

end Cslib.Complexity.CountingNativeEndpointPrep

/-! ## Dense counting and SAT consequences -/

namespace Cslib.Complexity.CountingNativeEndpointConsequencesPrep

open Cslib.Logic.PL Turing.MultiTapeTM SubexponentialSAT
open Cslib.Logic.PL.CNF (validDeclaredInput validDeclaredInput_eq_true_iff)

private abbrev Input := ℕ × CNF ℕ
private abbrev encInput := encProd encUnary encCNF
private def declareInput (φ : CNF ℕ) : Input := (φ.numVars, φ)

private theorem computableInPolyTime_declareInput :
    ComputableInPolyTime declareInput encCNF encInput := by
  polytime [declareInput]

private theorem length_declareInput (φ : CNF ℕ) :
    (encInput (declareInput φ)).length + 1 ≤ 3 * ((encCNF φ).length + 1) := by
  have hn := φ.numVars_le_length_vars.trans (SAT.length_vars_le φ)
  enc_len [declareInput, encInput]

private theorem dense_spec {k : ℕ} {count : Input → ℕ}
    (hspec : ∀ x, count x = if validDeclaredInput k x.1 x.2 then
      x.2.modelCountOn (Finset.range x.1) else 0)
    {ψ : CNF ℕ} (hw : ∀ cl ∈ ψ, cl.length ≤ k)
    (hdense : ψ.vars.toFinset = Finset.range ψ.numVars) :
    count (declareInput ψ) = ψ.modelCountOn (Finset.range ψ.numVars) := by
  have hv := validDeclaredInput_eq_true_iff.mpr ⟨hw, hdense.subset⟩
  simpa only [declareInput, hv, ↓reduceIte] using hspec (declareInput ψ)

/-- Construct the common allowance needed by the dense-counting bridge after charging
preparation and transferring the independent workspace bound to `encCNF`. -/
private theorem exists_common_dense_resources {count : Input → ℕ} {T S : Input → ℕ}
    (hcount : ComputableInOWithOutput count encInput encNat T S) {A c e a b : ℕ}
    (hT : ∀ x, (T x : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * sharpCountingExponent x.1) *
      (((encInput x).length : ℝ) + 1) ^ e) + c)
    (hS : ∀ x, S x ≤ a * ((encInput x).length + 1) ^ b) :
    ∃ t : CNF ℕ → ℕ, ∃ C E : ℕ,
      ComputableInOWithOutput (fun φ => count (declareInput φ)) encCNF encNat t t ∧
      ∀ φ, (t φ : ℝ) ≤ C * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale φ.numVars) *
        (((encCNF φ).length : ℝ) + 1) ^ E) + C := by
  obtain ⟨d, _, hp⟩ := computableInPolyTime_declareInput.exists_degree
  have hcomp := hcount.comp hp.inO
  let P (φ : CNF ℕ) := ((encCNF φ).length + 1) ^ d + S (declareInput φ)
  have hP : PolyBounded (fun φ : CNF ℕ => (encCNF φ).length) P := by
    have hspace : PolyBounded (fun x => (encInput x).length) S := PolyBounded.of_forall_le a b hS
    dsimp only [P]
    growth_poly [computableInPolyTime_declareInput]
  obtain ⟨p, q, hP⟩ := hP.exists_le
  let t (φ : CNF ℕ) := P φ + T (declareInput φ)
  let C := p + c * 3 ^ e + c
  refine ⟨t, C, q + e,
    hcomp.mono_le (fun _ => Nat.add_le_add_right (Nat.le_add_right _ _) _)
      (fun _ => Nat.le_add_right _ _),
    fun φ => ?_⟩
  let Y : ℝ := (encCNF φ).length + 1
  let X : ℝ := (2 : ℝ) ^ ((A : ℝ) * interpolationScale φ.numVars)
  have hY : 1 ≤ Y := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hX : 1 ≤ X :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg A) (interpolationScale_nonneg _))
  have hsharp : (2 : ℝ) ^ ((A : ℝ) * sharpCountingExponent φ.numVars) ≤ X :=
    two_pow_mul_sharpCountingExponent_le_interpolationScale A _
  have hPr : (P φ : ℝ) ≤ p * (X * Y ^ (q + e)) :=
    (show (P φ : ℝ) ≤ p * (((encCNF φ).length : ℝ) + 1) ^ q by exact_mod_cast hP φ).trans
      (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hY (Nat.le_add_right q e)).trans
        (le_mul_of_one_le_left (by positivity) hX)) (Nat.cast_nonneg p))
  have hpower : (((encInput (declareInput φ)).length : ℝ) + 1) ^ e ≤
      (3 : ℝ) ^ e * Y ^ (q + e) := calc
    _ ≤ (3 * (((encCNF φ).length : ℝ) + 1)) ^ e :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast length_declareInput φ) e
    _ = 3 ^ e * Y ^ e := mul_pow ..
    _ ≤ 3 ^ e * Y ^ (q + e) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY (Nat.le_add_left e q)) (by positivity)
  have hTfinal : (T (declareInput φ) : ℝ) ≤ (c : ℝ) * 3 ^ e * (X * Y ^ (q + e)) + c :=
    ((hT (declareInput φ)).trans (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul hsharp hpower (by positivity) (by positivity)) (Nat.cast_nonneg c))
      le_rfl)).trans_eq (by ring)
  change ((P φ + T (declareInput φ) : ℕ) : ℝ) ≤ C * (X * Y ^ (q + e)) + C
  dsimp only [C]
  cast_linarith [show (0 : ℝ) ≤ (c : ℝ) * (X * Y ^ (q + e)) by positivity,
    show (0 : ℝ) ≤ (c : ℝ) * 3 ^ e by positivity]

private theorem KSAT_of_declared_contract {k : ℕ} {count : Input → ℕ} {T S : Input → ℕ}
    (hcount : ComputableInOWithOutput count encInput encNat T S)
    (hspec : ∀ x, count x = if validDeclaredInput k x.1 x.2 then
      x.2.modelCountOn (Finset.range x.1) else 0) {A c e a b : ℕ}
    (hT : ∀ x, (T x : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * sharpCountingExponent x.1) *
      (((encInput x).length : ℝ) + 1) ^ e) + c)
    (hS : ∀ x, S x ≤ a * ((encInput x).length + 1) ^ b) :
    DecidableInSubexpTime (KSAT k) encCNF CNF.numVars := by
  obtain ⟨t, C, E, hc, ht⟩ := exists_common_dense_resources hcount hT hS
  exact DecidableInSubexpTime.KSAT_of_dense_modelCount_interpolationScale hc
    (fun _ hw hdense => dense_spec hspec hw hdense) ht

end Cslib.Complexity.CountingNativeEndpointConsequencesPrep

/-! ## Unconditional native endpoint -/

namespace Cslib.Complexity.CountingNativeEndpoint

open Cslib.Logic.PL Cslib.Logic.PL.CNF Turing.MultiTapeTM
open SubexponentialSAT CountingNativeEndpointPrep

/-- For each fixed width bound, one native counter computes the exact guarded declared-variable
model count on every unary-size/CNF input. Both resource functions and all constants are fixed
before the input; time uses the Theorem 1.1 arbitrary-density exponent `sharpCountingExponent`
and workspace is polynomial in the original external encoded input length. -/
public theorem exists_declaredCounter (k : ℕ) :
    ∃ (count : ℕ × CNF ℕ → ℕ) (T S : ℕ × CNF ℕ → ℕ) (A c e a b : ℕ),
      ComputableInOWithOutput count (encProd encUnary encCNF) encNat T S ∧
      (∀ x, count x = if validDeclaredInput k x.1 x.2 then
        x.2.modelCountOn (Finset.range x.1) else 0) ∧
      (∀ x, (T x : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * sharpCountingExponent x.1) *
        (((encProd encUnary encCNF x).length : ℝ) + 1) ^ e) + c) ∧
      (∀ x, S x ≤ a * ((encProd encUnary encCNF x).length + 1) ^ b) := by
  obtain ⟨count11, T11, S11, C, e, a, b, hcomp11, hspec11, hT11, -, hS11⟩ :=
    Theorem11BoundedDensity.exists_theorem11Counter_boundedDensity k
  obtain ⟨dV, _, hV⟩ := (computableInPolyTime_validDeclaredInput (P := ℕ) (encP := encUnary) k
    (ComputableInPolyTime.id' (encIn := encUnary))).exists_degree
  obtain ⟨dP, _, hP⟩ := computableInPolyTime_padDeclared.exists_degree
  obtain ⟨dSh, _, hSh⟩ := computableInPolyTime_padShift.exists_degree
  obtain ⟨dSr, _, hSr⟩ := ComputableInPolyTime.binary_shiftRight.exists_degree
  have hite := hV.inO.ite (hSr.inO.comp ((hcomp11.comp hP.inO).prod hSh.inO))
    (ComputableInOWithOutput.const (encIn := encInput) 0)
  let E := max (max (max (max dV dP) dSh) (max dSr e)) 1
  let B := max (max (max (max dV dP) dSh) (max dSr b)) 1
  let M := ⌈(2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent 20)⌉₊
  have hm {x : Input} (hv : validDeclaredInput k x.1 x.2 = true) :
      count11 (padDeclared x) ≤ 2 ^ max 20 x.1 := by
    rw [hspec11, padDeclared, ite_eq_left (padDeclared_valid hv)]
    simpa [Finset.card_range] using x.2.modelCountOn_le_two_pow_card (Finset.range (max 20 x.1))
  have hK {n : ℕ} : 2 ≤ 3 + 50 ^ dSr + n :=
    (by decide : 2 ≤ 3).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  refine ⟨_, _, _, C, 3 + 50 ^ dSr + 21 ^ e * M, E, 3 + 50 ^ dSr + a * 21 ^ b, B,
    hite, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · by_cases hv : validDeclaredInput k x.1 x.2 = true
    · simp only [Function.comp_apply, hv, ↓reduceIte, hspec11, padDeclared, padDeclared_valid hv]
      exact padDeclared_shiftRight_eq (validDeclaredInput_eq_true_iff.mp hv).2
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
  · set X : ℝ := (2 : ℝ) ^ ((C : ℝ) * sharpCountingExponent x.1)
    have hX1 : (1 : ℝ) ≤ X := Real.one_le_rpow one_le_two
      (mul_nonneg (Nat.cast_nonneg C) (sharpCountingExponent_nonneg _))
    have hYX : (((encInput x).length : ℝ) + 1) ^ E ≤ X * (((encInput x).length : ℝ) + 1) ^ E :=
      le_mul_of_one_le_left (by positivity) hX1
    by_cases hv : validDeclaredInput k x.1 x.2 = true
    · simp only [hv, ↓reduceIte, Function.comp_apply]
      have hov := padOverhead_le dV dP dSh dSr E (hm hv) (by omega) (by omega) (by omega) (by omega)
      have hTv := padTval_le (E := E) (by omega)
        (hT11 (padDeclared x) (le_max_left 20 x.1) (padDeclared_valid hv))
      have hmul := mul_le_mul_of_nonneg_left hYX (by positivity : (0 : ℝ) ≤ (3 + 50 ^ dSr : ℕ))
      dsimp only [encInput, M, X] at hov hTv hmul ⊢
      cast_nlinarith [show (0 : ℝ) ≤ 3 + 50 ^ dSr + 21 ^ e * M by positivity]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have hinv := invalid_branch_le (x := x) dV E (3 + 50 ^ dSr + 21 ^ e * M)
        (by omega) (by omega) hK
      have hmul := mul_le_mul_of_nonneg_left hYX
        (by positivity : (0 : ℝ) ≤ (3 + 50 ^ dSr + 21 ^ e * M : ℕ))
      dsimp only [encInput, X] at hinv hmul ⊢
      cast_nlinarith [show (0 : ℝ) ≤ 3 + 50 ^ dSr + 21 ^ e * M by positivity]
  · by_cases hv : validDeclaredInput k x.1 x.2 = true
    · simp only [hv, ↓reduceIte, Function.comp_apply]
      have hov := padOverhead_le dV dP dSh dSr B (hm hv) (by omega) (by omega) (by omega) (by omega)
      have hS11' : S11 (padDeclared x) ≤ a * 21 ^ b * ((encInput x).length + 1) ^ B :=
        (hS11 _ (padDeclared_valid hv)).trans <|
          (Nat.mul_le_mul_left a (Nat.pow_le_pow_left (padSize_le x) b)).trans <| by
            rw [Nat.mul_pow, ← Nat.mul_assoc]
            exact Nat.mul_le_mul_left (a * 21 ^ b)
              (Nat.pow_le_pow_right (Nat.le_add_left 1 _) (by omega : b ≤ B))
      dsimp only [encInput] at hov hS11' ⊢
      nlinarith
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact invalid_branch_le (x := x) dV B (3 + 50 ^ dSr + a * 21 ^ b) (by omega) (by omega) hK

/-- Every fixed-width `k`-SAT problem is decidable in subexponential time in its number of
occurring variables, with the CNF encoded in the native model. Arbitrary variable labels are
handled by dense relabeling, backed by the Theorem 1.1 counter. -/
public theorem decidableInSubexpTime_KSAT (k : ℕ) :
    DecidableInSubexpTime (KSAT k) encCNF CNF.numVars := by
  obtain ⟨count, T, S, A, c, e, a, b, hc, hspec, hT, hS⟩ := exists_declaredCounter k
  exact CountingNativeEndpointConsequencesPrep.KSAT_of_declared_contract hc hspec hT hS

/-- The SAT exponent vanishes for every fixed clause width. -/
public theorem satExponent_eq_zero (k : ℕ) : satExponent k = 0 :=
  satExponent_eq_zero_of_decidableInSubexpTime (decidableInSubexpTime_KSAT k)

/-- The Theorem 1.1 native counting construction refutes the Exponential Time Hypothesis. -/
public theorem not_ETH : ¬ETH :=
  not_not_intro (decidableInSubexpTime_KSAT 3)

/-- The Theorem 1.1 native counting construction refutes the Strong Exponential Time Hypothesis. -/
public theorem not_SETH : ¬SETH :=
  not_SETH_of_forall_decidableInSubexpTime decidableInSubexpTime_KSAT

/-- Concrete small-size (`n < 20`), valid, invalid-support, and wide-clause witnesses for
`exists_declaredCounter 2`, exercising the padding and validity guard. -/
private example :
    ∃ count T S, ComputableInOWithOutput count (encProd encUnary encCNF) encNat T S ∧
      count (0, []) = 1 ∧ count (3, []) = 8 ∧ count (3, [[]]) = 0 ∧
      count (3, [[(3, true)]]) = 0 ∧
      count (3, [[(0, true), (1, true), (2, true)]]) = 0 ∧
      ∃ c e, (T (0, []) : ℝ) ≤
        c * (((encProd encUnary encCNF (0, [])).length : ℝ) + 1) ^ e + c := by
  obtain ⟨count, T, S, _, c, e, _, _, hcomp, hspec, hT, _⟩ := exists_declaredCounter 2
  refine ⟨count, T, S, hcomp, ?_, ?_, ?_, ?_, ?_, c, e, ?_⟩
  · have hv : validDeclaredInput 2 0 ([] : CNF ℕ) = true := by decide
    simp [hspec, hv, modelCountOn_nil]
  · have hv : validDeclaredInput 2 3 ([] : CNF ℕ) = true := by decide
    simp [hspec, hv, modelCountOn_nil, Finset.card_range]
  · have hv : validDeclaredInput 2 3 ([[]] : CNF ℕ) = true := by decide
    simp [hspec, hv, modelCountOn_eq_zero_of_nil_mem (by simp : [] ∈ ([[]] : CNF ℕ))]
  · have hv : validDeclaredInput 2 3 ([[(3, true)]] : CNF ℕ) = false := by decide
    simp [hspec, hv]
  · have hv : validDeclaredInput 2 3 ([[(0, true), (1, true), (2, true)]] : CNF ℕ) = false := by
      decide
    simp [hspec, hv]
  · simpa [sharpCountingExponent_zero] using hT (0, [])

end Cslib.Complexity.CountingNativeEndpoint
