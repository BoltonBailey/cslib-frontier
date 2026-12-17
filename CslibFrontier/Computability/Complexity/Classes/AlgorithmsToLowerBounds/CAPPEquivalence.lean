/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat

import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW
import CslibFrontier.Computability.Circuit.Boolean.NCCollapse
import CslibFrontier.Computability.Circuit.Boolean.TC0.DeMorganCompiler
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Decoding
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.AmplifiedMACircuit
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.DeMorganVerify
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.DeMorganVerifyExt
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
import CslibFrontier.Computability.Complexity.Classes.PH.Meyer
import CslibFrontier.Computability.Complexity.Problems.NEXPBoundedAcceptance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Bool
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.TableGeneratorListPolyTime
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Foundations.Data.Nat.Quasipolynomial
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `NEXP` lower bounds and infinitely-often nondeterministic additive CAPP

This module proves the exact two-way derandomization-versus-circuit-lower-bound equivalences
characterizing `NEXP` lower bounds across the canonical nonuniform circuit classes
`P/poly`, `TC⁰`, `NCᵏ` (`k ≥ 1`), and `NC/poly = ⋃ k, NC k`
following [ImpagliazzoKabanetsWigderson2002] and [Williams2016]. Here the algorithmic
side uses nondeterministic additive approximation with advice. Successful branches can
return distinct rationals. For a constant-false circuit both `0` and `-1 / 24` qualify.
None of the four equivalences asserts single-valuedness.

## Architecture

1. **Almost-everywhere `EXP` advice diagonalization & `NEXPBoundedAcceptance` engine:**
   For any exponent `a₀ : ℕ`, `adviceDiagonal a₀` lies in `EXP encBits` and cannot be decided
   infinitely often by any `DTIME(2 ^ (n + 1) ^ (a₀ + 1))` machine taking `≤ n / 4` bits of advice.
   Under `NEXP encBits ⊆ PPolyOn encBits`, `NEXPBoundedAcceptance ∈ EXP` fixes `a₀`, and
   `exists_amplified_MA_circuit_of_mem_NEXP` yields a polytime-uniform `(7/8, 1/8)`-amplified
   De Morgan circuit family `C_ma` for `adviceDiagonal a₀`.
2. **Uniform `TC⁰ → De Morgan` polynomial-time compiler:**
   Every Muroga-normalized `Unbounded.extSignature` (`majority`) circuit with bounded fan-in
   compiles in polynomial time (`compileMajorityToDeMorgan`) into an equivalent De Morgan circuit
   with identical `satCount`, giving `HasIOSubexpNondetCAPPForPPoly → HasIOSubexpNondetCAPPForTC0`
   and `HasIOSubexpNondetCAPPForPPoly → HasIOSubexpNondetCAPPForNC k`.
3. **Sufficiency `(⟸)` (`HasIOSubexpNondetCAPP_𝒞 → NEXP ⊄ 𝒞`):**
   Assuming `NEXP ⊆ 𝒞`, instantiating `HasIOSubexpNondetCAPP_𝒞` at `r = 4 * d_p + 4` pads `C_ma`
   (for `PPoly`) or the `verifyCircuitBM` / `outputCircuitBM` (for `NC k`) or
   `verifyExtCert` / `outputExtCert` (for `TC0`) circuits from `p_ma(n) + n + 1` to `m`
   with `C_p * (n + 1) ^ d_p ≤ m < C_p * (n + 2) ^ d_p`. Advice `β n = frame (encNat δ) ++ α m`
   has length `O(log n) + Nat.nthRoot r m ≤ n / 4`, placing `adviceDiagonal a₀` on slice `n`
   inside `NEXPBoundedAcceptance` at length `O(n)` and contradicting advice diagonalization.
4. **Necessity `(⟹)` (`NEXP ⊄ 𝒞 → HasIOSubexpNondetCAPP_𝒞`):**
   Case-splits on `EXP ⊆ PPoly` and `NEXP ⊆ PPoly`:
   - `EXP ⊄ PPoly`: depth-preserving BFNW (`hasIOSubexpDetCAPP_PPoly_of_not_EXP_subset_PPoly`)
     gives zero-advice deterministic `CAPP` for `PPoly`, hence `TC0` and `NC k`.
   - `EXP ⊆ PPoly ∧ NEXP ⊄ PPoly`: any `A ∈ NEXP \ P/poly` lies outside `EXP`, so its
     uniform succinct 3-CNF decoder `(q, r, D)` from `MIP.exists_succinctCNF_of_mem_NEXP` has
     infinitely many hard instances `x ∈ A` beating any polynomial circuit-size threshold
     `s_star.eval |x|` (otherwise `smallWitnessLanguage_mem_SigmaP_two` + Meyer's theorem
     `EXP_eq_SigmaP_two_of_EXP_subset_PPoly` put `A ∈ EXP`).
     Setting `α m := x` at `m = (|x| + 2) ^ E`, the verifier checks a candidate truth table `w`
     (`|w| = 2 ^ r x`) against all `2 ^ q x` clauses and runs `NisanWigderson.tableGeneratorList`
     (combining `HardnessEncoding.exists_isAverageCaseHard_polyEncode` with the bit-indexed
     polynomial design via `exists_tableGenerator_foolsWith`) to estimate `c.satCount / 2 ^ m`
     within `1 / 12` on every valid witness.
   - `NEXP ⊆ PPoly ∧ NEXP ⊄ 𝒞`: `NEXP = EXP` gives `EXP ⊄ 𝒞`, so depth-preserving BFNW
     (`hasIOSubexpDetCAPP_TC0_of_not_EXP_subset_TC0` / `_NC_`) yields zero-advice deterministic
     `CAPP` directly.
   - `⋃ k, NC k` follows via `PPoly_eq_NC_of_circuitEvalLanguage_mem_NC`.

## Main definitions

* `Cslib.Complexity.NondetCAPPInput`, `Cslib.Complexity.encNondetCAPPInput`: structured input
  `(arity, advice, circuit, witness)` and canonical binary-tape encoding for nondeterministic
  white-box `CAPP` verifiers.
* `Cslib.Complexity.HasIOSubexpNondetCAPPAt`, `Cslib.Complexity.HasIOSubexpNondetCAPPForPPoly`,
  `Cslib.Complexity.HasIOSubexpNondetCAPPForTC0`, `Cslib.Complexity.HasIOSubexpNondetCAPPForNC`:
  infinitely-often subexponential nondeterministic `±1/12`-`CAPP` predicates with
  `≤ Nat.nthRoot r m` bits of advice.

## Main results

* `Cslib.Complexity.not_NEXP_subset_PPoly_iff_ioSubexpNondetCAPP`:
  `NEXP ⊄ P/poly ↔ HasIOSubexpNondetCAPPForPPoly`.
* `Cslib.Complexity.not_NEXP_subset_TC0_iff_ioSubexpNondetCAPP`:
  `NEXP ⊄ TC⁰ ↔ HasIOSubexpNondetCAPPForTC0`.
* `Cslib.Complexity.not_NEXP_subset_NC_iff_ioSubexpNondetCAPP`:
  `NEXP ⊄ NCᵏ ↔ HasIOSubexpNondetCAPPForNC k` for all `k ≥ 1`.
* `Cslib.Complexity.not_NEXP_subset_iUnion_NC_iff_forall_ioSubexpNondetCAPP`:
  `NEXP ⊄ ⋃ k, NC k ↔ ∀ k ≥ 1, HasIOSubexpNondetCAPPForNC k`.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994]
* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
* [R. R. Williams, *Natural proofs versus derandomization*][Williams2016]
-/

public section

open Turing Turing.MultiTapeTM

namespace Cslib.Complexity

open Filter Finset
open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity.AlgorithmsToLowerBounds

/-! ### 0. Nondeterministic `CAPP` Predicates and Deterministic-to-Nondeterministic Transfer -/

section NondetCAPPPredicates

/-- Structured input `(arity, advice, circuit, witness)` for a nondeterministic white-box `CAPP`
verifier over circuit signature `σ`. -/
structure NondetCAPPInput (σ : Signature) where
  /-- Input arity `m` of the target circuit (encoded in unary). -/
  arity : ℕ
  /-- Sublinear advice bit string `α m` (encoded as raw bits). -/
  advice : List Bool
  /-- Target single-output circuit over `σ` (arity in unary, gates with binary wire indices). -/
  circuit : Σ n, Circuit σ n 1
  /-- Nondeterministic witness bit string `π` (encoded as raw bits). -/
  witness : List Bool

/-- Binary-tape encoding of `NondetCAPPInput σ`: unary `arity`, raw `advice`, canonical circuit
encoding `Circuit.encCircuit encOp 1`, and raw `witness`. -/
enc_structure encNondetCAPPInput (σ : Signature) (encOp : σ.Op ↪ List Bool) :
    NondetCAPPInput σ where
  arity : encUnary,
  advice : encBits,
  circuit : (Circuit.encCircuit encOp 1),
  witness : encBits

/-- **Infinitely-often subexponential nondeterministic `±1/12`-`CAPP` with sublinear
advice** ([ImpagliazzoKabanetsWigderson2002]; [Williams2016]): for a family of admitted
single-output circuits `P_adm` over `(σ, I, encOp)`, for every root `r ≥ 1` there exist a
deterministic verifier `V` computing `Option ℚ` with explicit time and space bounds,
and advice `α : ℕ → List Bool` with `|α m| ≤ Nat.nthRoot r m`, such that at infinitely many input
arities `m`, every admitted `m`-input circuit `c` has some witness `π` of length
`≤ 2 ^ Nat.nthRoot r m` with `(V ⟨m, α m, ⟨m, c⟩, π⟩).isSome`, and every witness `π` of length
`≤ 2 ^ Nat.nthRoot r m` has time budget at most `C₀ * 2 ^ Nat.nthRoot r m + C₀` and (when returning
`some μ`) satisfies `|μ - c.satCount I / 2 ^ m| ≤ 1 / 12`. The estimates need only be
accurate, so they may depend on the successful witness and need not lie in `[0, 1]`. -/
@[expose] def HasIOSubexpNondetCAPPAt {σ : Signature} (I : Interpretation σ Bool)
    (encOp : σ.Op ↪ List Bool) (P_adm : ∀ m : ℕ, Circuit σ m 1 → Prop) : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    ∃ (V : NondetCAPPInput σ → Option ℚ)
      (T S : NondetCAPPInput σ → ℕ)
      (α : ℕ → List Bool) (C₀ : ℕ),
      ComputableInOWithOutput V (encNondetCAPPInput σ encOp) (encOption encRat) T S ∧
      (∀ m, (α m).length ≤ Nat.nthRoot r m) ∧
      ∃ᶠ m : ℕ in atTop, ∀ c : Circuit σ m 1, P_adm m c →
        (∃ π : List Bool, π.length ≤ 2 ^ Nat.nthRoot r m ∧
          (V ⟨m, α m, ⟨m, c⟩, π⟩).isSome) ∧
        (∀ π : List Bool, π.length ≤ 2 ^ Nat.nthRoot r m →
          T ⟨m, α m, ⟨m, c⟩, π⟩ ≤ C₀ * 2 ^ Nat.nthRoot r m + C₀ ∧
          ∀ μ : ℚ, V ⟨m, α m, ⟨m, c⟩, π⟩ = some μ →
            |μ - (c.satCount I : ℚ) / (2 : ℚ) ^ m| ≤ 1 / 12)

/-- Infinitely-often subexponential nondeterministic `CAPP` for polynomial-size De Morgan
circuits. -/
@[expose] def HasIOSubexpNondetCAPPForPPoly : Prop :=
  ∀ d : ℕ, HasIOSubexpNondetCAPPAt Boolean.interpretation Boolean.encOp
    fun m c => c.size ≤ (m + 1) ^ d

/-- Infinitely-often subexponential nondeterministic `CAPP` for `NCᵏ` circuits. -/
@[expose] def HasIOSubexpNondetCAPPForNC (k : ℕ) : Prop :=
  ∀ d c_d : ℕ, HasIOSubexpNondetCAPPAt Boolean.interpretation Boolean.encOp
    fun m c => c.size ≤ (m + 1) ^ d ∧ c.depth ≤ c_d * (Nat.log 2 m + 1) ^ k

/-- Infinitely-often subexponential nondeterministic `CAPP` for polynomial-fan-in `TC⁰` circuits
(constant depth, polynomial gate count, and polynomial per-gate fan-in). -/
@[expose] def HasIOSubexpNondetCAPPForTC0 : Prop :=
  ∀ d Δ : ℕ, HasIOSubexpNondetCAPPAt (Unbounded.extInterpretation majority) Unbounded.encExtOp
    fun m c => c.size ≤ (m + 1) ^ d ∧ c.depth ≤ Δ ∧ c.FanInAtMost ((m + 1) ^ d)

/-- Zero-advice deterministic `CAPP` implies nondeterministic `CAPP` whenever admitted circuits
have polynomially bounded canonical encoding length. -/
private theorem HasIOSubexpDetCAPPAt.toNondet {σ : Signature} {I : Interpretation σ Bool}
    {encOp : σ.Op ↪ List Bool} {P_adm : ∀ m : ℕ, Circuit σ m 1 → Prop}
    (hdet : HasIOSubexpDetCAPPAt I encOp P_adm)
    (hpoly : ∃ E : ℕ → ℕ, PolynomiallyBounded E ∧ ∀ m (c : Circuit σ m 1), P_adm m c →
      (Circuit.encCircuit encOp 1 ⟨m, c⟩).length ≤ E m) :
    HasIOSubexpNondetCAPPAt I encOp P_adm := by
  intro r hr
  obtain ⟨est, T, S, C₀, hO, hfreq⟩ := hdet r hr
  obtain ⟨E, hE_pb, hE⟩ := hpoly
  let hproj := encNondetCAPPInput_circuit_inO σ encOp
  let hsome : ComputableInOWithOutput (Option.some : ℚ → Option ℚ) encRat (encOption encRat)
      (fun q => (encRat q).length) (fun q => (encRat q).length) :=
    (ComputableInDegree.optionSome (enc₁ := encRat) (enc := encOption encRat)).inO_one
  have hV : ComputableInOWithOutput (fun inp : NondetCAPPInput σ => some (est inp.circuit))
      (encNondetCAPPInput σ encOp) (encOption encRat)
      (fun inp => (encNondetCAPPInput σ encOp inp).length + T inp.circuit)
      (fun inp => (encNondetCAPPInput σ encOp inp).length + S inp.circuit) :=
    hsome.comp_linear (hO.comp hproj)
  have hpoly_q : QuasipolynomiallyBounded fun m => 2 * m + 2 * E m + 5 :=
    .of_polynomiallyBounded (by fun_prop)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hpoly_q.eventually_le_two_pow_nthRoot (by omega : 0 < r))
  refine ⟨fun inp => some (est inp.circuit), _, _, fun _ => [], C₀ + 4, hV,
    fun _ => Nat.zero_le _, ?_⟩
  refine (hfreq.and_eventually (eventually_ge_atTop M₀)).mono fun m ⟨hgood, hm⟩ c hc => ?_
  obtain ⟨hT, herr⟩ := hgood c hc
  refine ⟨⟨[], Nat.zero_le _, rfl⟩, fun π hπ => ⟨?_, fun μ hμ => ?_⟩⟩
  · have henc : (encNondetCAPPInput σ encOp ⟨m, [], ⟨m, c⟩, π⟩).length ≤
        2 * m + 2 * (Circuit.encCircuit encOp 1 ⟨m, c⟩).length + π.length + 5 := by
      enc_len [encNondetCAPPInput_apply, encNondetCAPPInputFields]
    have hclen := hE m c hc
    have h2n := hM₀ m hm
    have hexp : (C₀ + 4) * 2 ^ Nat.nthRoot r m + (C₀ + 4) =
        C₀ * 2 ^ Nat.nthRoot r m + 4 * 2 ^ Nat.nthRoot r m + C₀ + 4 := by ring
    dsimp only
    omega
  · obtain rfl := Option.some.inj hμ
    exact herr

private theorem HasIOSubexpDetCAPPForPPoly.toNondet (h : HasIOSubexpDetCAPPForPPoly) :
    HasIOSubexpNondetCAPPForPPoly := fun d =>
  let ⟨E, hE_pb, hE⟩ := Boolean.exists_polynomiallyBounded_length_encCircuit 1
    (q := id) (g := fun m => (m + 1) ^ d) (by fun_prop) (by fun_prop)
  (h d).toNondet ⟨E, hE_pb, fun m c hc => hE m ⟨m, c⟩ le_rfl hc⟩

private theorem HasIOSubexpDetCAPPForNC.toNondet {k : ℕ} (h : HasIOSubexpDetCAPPForNC k) :
    HasIOSubexpNondetCAPPForNC k := fun d c_d =>
  let ⟨E, hE_pb, hE⟩ := Boolean.exists_polynomiallyBounded_length_encCircuit 1
    (q := id) (g := fun m => (m + 1) ^ d) (by fun_prop) (by fun_prop)
  (h d c_d).toNondet ⟨E, hE_pb, fun m c hc => hE m ⟨m, c⟩ le_rfl hc.1⟩

private theorem HasIOSubexpDetCAPPForTC0.toNondet (h : HasIOSubexpDetCAPPForTC0) :
    HasIOSubexpNondetCAPPForTC0 := fun d Δ =>
  (h d Δ).toNondet
    ⟨fun m => 2 * m + 1 + 32 * ((m + 1) ^ d + 1) * (m + (m + 1) ^ d + 1) * ((m + 1) ^ d + 2),
      by fun_prop, fun _ c hc =>
        (Unbounded.length_encExtCircuit_le_of_fanInAtMost c hc.2.2).trans
          (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by have := hc.1; omega))
            (by have := hc.1; omega)) _)⟩

end NondetCAPPPredicates

/-! ### 1. Almost-Everywhere `EXP` Advice Diagonalization & `NEXPBoundedAcceptance` Engine -/

section AdviceDiagonalization

/-- Advice-diagonalizing Boolean function in `EXP`: parses a machine code `undelimit x` and advice
word `undelimit (dropDelimited x)` from `x`, simulates the machine on
`encProd encBits encBits (adv, x)` for `2 ^ (x.length + 1) ^ (a₀ + 2)` steps, and negates the
verdict. -/
private def adviceDiagonal (a₀ : ℕ) (x : List Bool) : Bool :=
  let code := undelimit x
  let adv := undelimit (dropDelimited x)
  Diagonal.verdict (Universal.universal
    (Universal.decodeDesc code, (encProd encBits encBits (adv, x)).map Universal.eBit,
      2 ^ (x.length + 1) ^ (a₀ + 2)))

/-- `{x | adviceDiagonal a₀ x = true}` belongs to `EXP encBits`. -/
private theorem setOf_adviceDiagonal_mem_EXP (a₀ : ℕ) :
    {x : List Bool | adviceDiagonal a₀ x = true} ∈ EXP encBits := by
  obtain ⟨_, _, hdec_deg⟩ := Universal.exists_computableInDegree_decodeDesc
  have _ := hdec_deg.computableInPolyTime
  have _ := Universal.computableInPolyTime_map_eBit
  have _ : ComputableInPolyTime
      (fun x : List Bool => encProd encBits encBits (undelimit (dropDelimited x), x))
      encBits encBits :=
    (ComputableInPolyTime.of_eq (encIn := encProd encBits encBits) (encOut := encBits)
      (f := encProd encBits encBits) fun _ => rfl).comp (by polytime)
  have hinp_pt : ComputableInPolyTime
      (fun x : List Bool => (Universal.decodeDesc (undelimit x),
        (encProd encBits encBits (undelimit (dropDelimited x), x)).map Universal.eBit,
        2 ^ (x.length + 1) ^ (a₀ + 2))) encBits Universal.eIn := by
    have _ : ComputableInPolyTime (fun x : List Bool => 2 ^ (x.length + 1) ^ (a₀ + 2))
        encBits encNat := ComputableInPolyTime.binary_two_pow.comp (by polytime)
    polytime
  obtain ⟨Ti, Si, hTi_pb, hSi_pb, hinpO⟩ := hinp_pt.exists_computableInO
  obtain ⟨Ci, di, hCi_len⟩ := hinp_pt.polyBounded_length.exists_le
  obtain ⟨CTi, dTi, hCTi⟩ := hTi_pb.exists_le
  obtain ⟨CSi, dSi, hCSi⟩ := hSi_pb.exists_le
  have hU := Universal.computableInO_universal_polynomialBound.comp hinpO
  have hV := Diagonal.computableInO_verdict.comp hU
  obtain ⟨C_out, hC_out⟩ := hU.length_le
  let inpU (x : List Bool) := (Universal.decodeDesc (undelimit x),
    (encProd encBits encBits (undelimit (dropDelimited x), x)).map Universal.eBit,
    2 ^ (x.length + 1) ^ (a₀ + 2))
  let J (x : List Bool) : ℕ := 2 ^ (x.length + 1) ^ (a₀ + 2)
  let T_all (x : List Bool) : ℕ :=
    (Ti x + ((Universal.eIn (inpU x)).length + 1) ^ 4 * (J x + 1) ^ 2) +
      ((Universal.eOut (Universal.universal (inpU x))).length + 1) ^ 2
  let S_all (x : List Bool) : ℕ :=
    (Si x + ((Universal.eIn (inpU x)).length + 1) ^ 2 * (J x + 1)) +
      (Universal.eOut (Universal.universal (inpU x))).length
  let P_poly (n : ℕ) : ℕ :=
    CTi * (n + 1) ^ dTi + CSi * (n + 1) ^ dSi + (Ci * (n + 1) ^ di + 1) ^ 4 + 4
  have hP_pb : PolynomiallyBounded P_poly := by
    dsimp only [P_poly]
    fun_prop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (PolynomiallyBounded.eventually_lt_two_pow
    (f := fun n => (8 * (C_out + 1) ^ 2 + 4) * 16 * (P_poly n) ^ 2 + 4) (by fun_prop))
  let N₁ := max N₀ 2
  let E_fin : ℕ := ((Finset.range N₁).biUnion fun n => (BitString.enumList n).toFinset).sup
    fun x => T_all x + S_all x
  have hbd (x : List Bool) :
      T_all x + S_all x ≤ (C_out + E_fin + 16) * 2 ^ (x.length + 1) ^ (a₀ + 4) +
        (C_out + E_fin + 16) := by
    by_cases hbig : N₁ ≤ x.length
    · have hI4 : ((Universal.eIn (inpU x)).length + 1) ^ 4 ≤ P_poly x.length := by
        have := Nat.pow_le_pow_left (Nat.add_le_add_right (hCi_len x) 1) 4
        dsimp only [inpU, P_poly, encBits_apply] at *
        omega
      have hJ1 : 1 ≤ J x := Nat.one_le_two_pow
      set Q := P_poly x.length * (4 * (J x) ^ 2)
      have hQ1 : 1 ≤ Q := Nat.mul_pos (by dsimp only [P_poly]; omega) (by positivity)
      have hP_le : P_poly x.length ≤ P_poly x.length * (2 * (J x) ^ 2) :=
        Nat.le_mul_of_pos_right _ (by positivity)
      have hSU : Si x + ((Universal.eIn (inpU x)).length + 1) ^ 2 * (J x + 1) ≤ Q := by
        have hSi : Si x ≤ P_poly x.length := by
          have := hCSi x
          dsimp only [P_poly, encBits_apply] at *
          omega
        have hI2 := (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 4)).trans hI4
        have := Nat.mul_le_mul hI2 (show J x + 1 ≤ 2 * (J x) ^ 2 by nlinarith only [hJ1])
        dsimp only [Q]
        linarith only [hSi, this, hP_le]
      have hTU : Ti x + ((Universal.eIn (inpU x)).length + 1) ^ 4 * (J x + 1) ^ 2 ≤ 2 * Q := by
        have hTi : Ti x ≤ P_poly x.length := by
          have := hCTi x
          dsimp only [P_poly, encBits_apply] at *
          omega
        have := Nat.mul_le_mul hI4 (show (J x + 1) ^ 2 ≤ 4 * (J x) ^ 2 by nlinarith only [hJ1])
        dsimp only [Q]
        linarith only [hTi, this, hP_le]
      have hOut_sq : ((Universal.eOut (Universal.universal (inpU x))).length + 1) ^ 2 ≤
          4 * (C_out + 1) ^ 2 * Q ^ 2 :=
        (Nat.pow_le_pow_left (show _ ≤ (C_out + 1) * (2 * Q) by
          have h1 : (Universal.eOut (Universal.universal (inpU x))).length ≤ C_out * (Q + 1) :=
            (hC_out x).trans (Nat.mul_le_mul_left C_out (Nat.add_le_add_right hSU 1))
          nlinarith only [h1, hQ1]) 2).trans_eq (by ring)
      have hSum_Q : T_all x + S_all x ≤ (8 * (C_out + 1) ^ 2 + 4) * Q ^ 2 := by
        have hQ12 : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) Q
        have hO_sq := (Nat.le_succ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0)
          ((Universal.eOut (Universal.universal (inpU x))).length + 1))
        dsimp only [T_all, S_all]
        nlinarith only [hTU, hSU, hOut_sq, hQ12, hO_sq]
      have hexp : x.length + 4 * (x.length + 1) ^ (a₀ + 2) ≤ (x.length + 1) ^ (a₀ + 4) := by
        have hx2 : 2 ≤ x.length := (le_max_right _ _).trans hbig
        have h5 : 5 * (x.length + 1) ^ (a₀ + 2) ≤ (x.length + 1) ^ (a₀ + 4) :=
          (Nat.mul_le_mul_right _ (by nlinarith only [hx2] : 5 ≤ (x.length + 1) ^ 2)).trans_eq
            (by rw [← pow_add, show 2 + (a₀ + 2) = a₀ + 4 by omega])
        have := (Nat.le_succ x.length).trans
          (Nat.le_self_pow (n := a₀ + 2) (by omega) (x.length + 1))
        omega
      have hpow_le : (8 * (C_out + 1) ^ 2 + 4) * Q ^ 2 ≤ 2 ^ (x.length + 1) ^ (a₀ + 4) := by
        have hN := hN₀ x.length ((le_max_left _ _).trans hbig)
        calc (8 * (C_out + 1) ^ 2 + 4) * Q ^ 2
            = ((8 * (C_out + 1) ^ 2 + 4) * 16 * (P_poly x.length) ^ 2) * (J x) ^ 4 := by
              dsimp only [Q]
              ring
          _ ≤ 2 ^ x.length * (J x) ^ 4 := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (x.length + 4 * (x.length + 1) ^ (a₀ + 2)) := by
              dsimp only [J]
              rw [← pow_mul, mul_comm _ 4, ← pow_add]
          _ ≤ 2 ^ (x.length + 1) ^ (a₀ + 4) := Nat.pow_le_pow_right Nat.two_pos hexp
      have := Nat.le_mul_of_pos_left (2 ^ (x.length + 1) ^ (a₀ + 4))
        (by omega : 0 < C_out + E_fin + 16)
      omega
    · have hle : T_all x + S_all x ≤ E_fin := Finset.le_sup (f := fun z => T_all z + S_all z)
        (Finset.mem_biUnion.2 ⟨x.length, Finset.mem_range.2 (by omega),
          List.mem_toFinset.2 (BitString.mem_enumList.2 rfl)⟩)
      omega
  refine mem_EXP_iff.2 ⟨a₀ + 5, DTIME_mono_of_eventually_le ?_
    (setOf_mem_DTIME_of_computableInO
      (hV.mono (C_out + E_fin + 16) (fun x => (Nat.le_add_right _ _).trans (hbd x))
        (fun x => (Nat.le_add_left _ _).trans (hbd x)))
      (t := fun n => 2 ^ (n + 1) ^ (a₀ + 4)) (fun _ => le_rfl))⟩
  filter_upwards [eventually_ge_atTop (max 2 (2 ^ (a₀ + 4)))] with n hn
  have h1 : n + 1 ≤ 2 * n := by have := (le_max_left _ _).trans hn; omega
  exact Nat.pow_le_pow_right Nat.two_pos <|
    ((Nat.pow_le_pow_left h1 _).trans_eq (mul_pow 2 n _)).trans
      ((Nat.mul_le_mul_right _ ((le_max_right _ _).trans hn)).trans_eq (pow_succ' n _).symm)

/-- **Shared `NEXPBoundedAcceptance` contradiction engine**: given `NEXP ⊆ P/poly` (so
`NEXPBoundedAcceptance ∈ DTIME(2 ^ L ^ a₀)`), if there exists a deterministic verifier `check`
(`ComputableInOWithOutput`) and an advice family `β` (`|β n| ≤ n / 4` eventually) such that at
infinitely many
lengths `n`, every `x` of length `n` with `adviceDiagonal a₀ x = true` has a witness `cert` of
length and verification time `≤ 2 ^ (n + C_step)` accepted by `check`, while **no** `cert` makes
`check` accept when `adviceDiagonal a₀ x = false`, then we derive `False`. -/
private theorem false_of_io_nondet_advice_decider_adviceDiagonal
    {a₀ : ℕ}
    (hNBA : NEXPBoundedAcceptance ∈ DTIME encNEXPBoundedAcceptanceInstance fun L => 2 ^ L ^ a₀)
    {check : (List Bool × List Bool) × List Bool → Bool}
    {T_chk S_chk : (List Bool × List Bool) × List Bool → ℕ}
    (hchkO :
      ComputableInOWithOutput check (encProd (encProd encBits encBits) encBits) encBool T_chk S_chk)
    (β : ℕ → List Bool) (hβ : ∀ᶠ n in atTop, (β n).length ≤ n / 4)
    (C_step : ℕ)
    (hfreq : ∃ᶠ n in atTop, ∀ x : List Bool, x.length = n →
      (adviceDiagonal a₀ x = true →
        ∃ cert : List Bool, cert.length ≤ 2 ^ (n + C_step) ∧
          T_chk ((β n, x), cert) ≤ 2 ^ (n + C_step) ∧ check ((β n, x), cert) = true) ∧
      (∀ cert : List Bool, check ((β n, x), cert) = true → adviceDiagonal a₀ x = true)) :
    False := by
  obtain ⟨c_chk, ⟨k_c, State_c, hfin_c, tm_c, htm_c⟩, _⟩ := hchkO
  have := Fintype.ofFinite State_c
  let eSc : State_c ↪ ℕ := (Fintype.equivFin State_c).toEmbedding.trans Fin.valEmbedding
  let d_c : Universal.Desc := Universal.desc eSc Universal.eBit tm_c
  let C_tm : ℕ := C_step + (c_chk + 2).size + 2
  obtain ⟨c₁_nb, c₂_nb, hdec_nb⟩ := hNBA
  obtain ⟨g_nb, ⟨k_nb, State_nb, hfin_nb, tm_nb, htm_nb⟩, hg_nb⟩ :=
    decidableInTimeAndSpace_iff.mp hdec_nb
  have hnb_O : ComputableInOWithOutput g_nb encNEXPBoundedAcceptanceInstance encBool
      (fun a => 2 ^ (encNEXPBoundedAcceptanceInstance a).length ^ a₀)
      (fun a => c₁_nb * 2 ^ (encNEXPBoundedAcceptanceInstance a).length ^ a₀ + c₂_nb) :=
    ⟨max c₁_nb c₂_nb + 1, ⟨k_nb, State_nb, hfin_nb, tm_nb, fun a =>
      ⟨(htm_nb a).1,
        (htm_nb a).2.1.mono (by
          have h1 : 1 ≤ 2 ^ (encNEXPBoundedAcceptanceInstance a).length ^ a₀ := Nat.one_le_two_pow
          nlinarith only [le_max_left c₁_nb c₂_nb, le_max_right c₁_nb c₂_nb, h1]),
        (htm_nb a).2.2.mono ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega)))⟩⟩,
      fun _ => by
        simp only [encBool_apply, List.length_singleton]
        exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩
  let mkInstG (p : List Bool × List Bool) : NEXPBoundedAcceptanceInstance :=
    ⟨d_c, encProd encBits encBits (p.1.take p.2.length, p.2), 2 ^ (p.2.length + C_tm)⟩
  have hmkG_pt : ComputableInPolyTime mkInstG (encProd encBits encBits)
      encNEXPBoundedAcceptanceInstance := by
    have _ : ComputableInPolyTime
        (fun p : List Bool × List Bool => encProd encBits encBits (p.1.take p.2.length, p.2))
        (encProd encBits encBits) encBits :=
      (ComputableInPolyTime.of_eq (encIn := encProd encBits encBits) (encOut := encBits)
        (f := encProd encBits encBits) fun _ => rfl).comp (by polytime)
    have _ : ComputableInPolyTime (fun p : List Bool × List Bool => 2 ^ (p.2.length + C_tm))
        (encProd encBits encBits) encNat := ComputableInPolyTime.binary_two_pow.comp (by polytime)
    polytime [mkInstG]
  obtain ⟨T_g, _, hTg_pb, _, hmkGO⟩ := hmkG_pt.exists_computableInO
  obtain ⟨c_g, ⟨k_g, State_g, hfin_g, tm_g, htm_g⟩, _⟩ := hnb_O.comp hmkGO
  obtain ⟨C_g, d_g, hCg⟩ := hTg_pb.exists_le
  let L_lin : ℕ := 2 * (Universal.eDesc d_c).length + 2 * C_tm + 16
  have hlen_instG (p : List Bool × List Bool) :
      (encNEXPBoundedAcceptanceInstance (mkInstG p)).length ≤ L_lin * (p.2.length + 1) := by
    rw [encNEXPBoundedAcceptanceInstance_apply]
    simp only [encNEXPBoundedAcceptanceInstanceFields, length_encProd, encBits_apply, mkInstG]
    have hsz : (encNat (2 ^ (p.2.length + C_tm))).length ≤ p.2.length + C_tm + 1 := by
      rw [length_encNat_eq_size]
      exact Nat.size_le.2 (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
    dsimp only [L_lin]; nlinarith only [List.length_take_le p.2.length p.1, hsz]
  have := Fintype.ofFinite State_g
  let eSg : State_g ↪ ℕ := (Fintype.equivFin State_g).toEmbedding.trans Fin.valEmbedding
  let code : List Bool := Universal.eDesc (Universal.desc eSg Universal.eBit tm_g)
  have htime_ev : ∀ᶠ n in atTop,
      (β n).length ≤ n / 4 ∧ 4 * code.length + 8 ≤ n ∧
      c_g * (C_g * (3 * n + 2) ^ d_g + 2 ^ (L_lin * (n + 1)) ^ a₀) + c_g ≤
        2 ^ (n + 1) ^ (a₀ + 2) := by
    have hpoly_ev := PolynomiallyBounded.eventually_lt_two_pow
      (f := fun n => c_g * (C_g * (3 * n + 2) ^ d_g) + 2 * c_g + 1) (by fun_prop)
    filter_upwards [hβ, eventually_ge_atTop (max (4 * code.length + 8) (L_lin ^ a₀ + c_g + 4)),
        hpoly_ev] with n hβn hbig hp
    refine ⟨hβn, (le_max_left _ _).trans hbig, ?_⟩
    have hn_ge : L_lin ^ a₀ + c_g + 4 ≤ n := (le_max_right _ _).trans hbig
    have hLpow : (L_lin * (n + 1)) ^ a₀ + (n + 1) + 2 ≤ (n + 1) ^ (a₀ + 2) := by
      rw [mul_pow, show (n + 1) ^ (a₀ + 2) = ((n + 1) * (n + 1)) * (n + 1) ^ a₀ by ring]
      have h1 : 1 ≤ (n + 1) ^ a₀ := Nat.one_le_pow _ _ (Nat.succ_pos n)
      nlinarith only [Nat.mul_le_mul_right ((n + 1) ^ a₀) (show L_lin ^ a₀ + (n + 3) ≤
        (n + 1) * (n + 1) by nlinarith only [hn_ge]), h1]
    have hpow := Nat.pow_le_pow_right Nat.two_pos hLpow
    rw [pow_add, pow_add, show 2 ^ 2 = 4 by decide] at hpow
    have hcg2 : c_g + 2 ≤ 2 ^ (n + 1) := (by omega : c_g + 2 ≤ n + 1).trans Nat.lt_two_pow_self.le
    have h2n : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ n)
    have h1 : 1 ≤ 2 ^ (L_lin * (n + 1)) ^ a₀ := Nat.one_le_two_pow
    rw [Nat.mul_add]
    nlinarith only [hp, hpow, Nat.mul_le_mul_left (2 ^ (L_lin * (n + 1)) ^ a₀) hcg2,
      Nat.mul_le_mul_right (2 ^ (n + 1)) h1, h2n, h1]
  obtain ⟨n, hn_spec, hβn, hn_len, ht_le⟩ := (hfreq.and_eventually htime_ev).exists
  let pref : List Bool := delimit code ++ delimit (β n)
  have hpref_len : pref.length ≤ n := by enc_len [pref]
  let x : List Bool := pref ++ List.replicate (n - pref.length) false
  have hx_len : x.length = n := by enc_len [x]
  have hmkG_eq : mkInstG (β n, x) = ⟨d_c, encProd encBits encBits (β n, x), 2 ^ (n + C_tm)⟩ := by
    simp only [mkInstG, hx_len, List.take_of_length_le (by omega : (β n).length ≤ n)]
  have henc_c (cert : List Bool) : encProd (encProd encBits encBits) encBits ((β n, x), cert) =
      encProd encBits encBits (encProd encBits encBits (β n, x), cert) := rfl
  have hiff : mkInstG (β n, x) ∈ NEXPBoundedAcceptance ↔ adviceDiagonal a₀ x = true := by
    rw [hmkG_eq, NEXPBoundedAcceptance.mem_iff]
    constructor
    · rintro ⟨cert, _, hacc⟩
      obtain ⟨hhalt_c, hout_c⟩ := (NEXPBoundedAcceptanceInstance.accepts_desc_iff eSc tm_c
        (encProd encBits encBits (β n, x)) (2 ^ (n + C_tm)) cert).1 hacc
      have hcomp_c := htm_c ((β n, x), cert)
      rw [henc_c cert] at hcomp_c
      let T_run := c_chk * T_chk ((β n, x), cert) + c_chk
      have hrun_eq := tm_c.runFrom_eq_of_halt _ (Nat.le_max_left (2 ^ (n + C_tm)) T_run) hhalt_c
      obtain ⟨-, hout_c'⟩ := hcomp_c.runFrom_of_le (Nat.le_max_right (2 ^ (n + C_tm)) T_run)
      have hchk_eq : [true] = [check ((β n, x), cert)] :=
        hout_c.symm.trans ((congrArg Cfg.output hrun_eq).symm.trans
          (hout_c'.trans (by rw [encBool_apply])))
      exact (hn_spec x hx_len).2 cert (List.cons.inj hchk_eq).1.symm
    · intro hdiag_true
      obtain ⟨cert, hcert_len, hTchk, hchk_true⟩ := (hn_spec x hx_len).1 hdiag_true
      have hstep_ge : c_chk * T_chk ((β n, x), cert) + c_chk ≤ 2 ^ (n + C_tm) := by
        rw [show n + C_tm = n + C_step + (c_chk + 2).size + 2 by dsimp only [C_tm]; omega,
          pow_add, pow_add, show 2 ^ 2 = 4 by decide]
        nlinarith only [hTchk, (Nat.lt_size_self (c_chk + 2)).le,
          Nat.one_le_two_pow (n := n + C_step)]
      refine ⟨cert, hcert_len.trans (Nat.pow_le_pow_right Nat.two_pos
          (by dsimp only [C_tm]; omega)),
        (NEXPBoundedAcceptanceInstance.accepts_desc_iff eSc tm_c
          (encProd encBits encBits (β n, x)) (2 ^ (n + C_tm)) cert).2 ?_⟩
      have hcomp_c := htm_c ((β n, x), cert)
      rw [henc_c cert, encBool_apply, hchk_true] at hcomp_c
      exact hcomp_c.runFrom_of_le hstep_ge
  have ht_g_le : c_g * (T_g (β n, x) +
      2 ^ (encNEXPBoundedAcceptanceInstance (mkInstG (β n, x))).length ^ a₀) + c_g ≤
      2 ^ (n + 1) ^ (a₀ + 2) := by
    have h1 : T_g (β n, x) ≤ C_g * (3 * n + 2) ^ d_g :=
      (hCg (β n, x)).trans (Nat.mul_le_mul_left C_g (Nat.pow_le_pow_left
        (by enc_len [hx_len]) d_g))
    have h3 := Nat.pow_le_pow_right Nat.two_pos
      (Nat.pow_le_pow_left (by simpa only [hx_len] using hlen_instG (β n, x)) a₀)
    have := Nat.mul_le_mul_left c_g (Nat.add_le_add h1 h3)
    omega
  obtain ⟨hhalt_g, hout_g⟩ := (htm_g (β n, x)).runFrom_of_le ht_g_le
  have hdiag : adviceDiagonal a₀ x = !(g_nb (mkInstG (β n, x))) := by
    unfold adviceDiagonal; dsimp only
    rw [show undelimit x = code by simp only [x, pref, List.append_assoc, undelimit_delimit_append],
      show undelimit (dropDelimited x) = β n by
        simp only [x, pref, List.append_assoc, dropDelimited_delimit_append,
          undelimit_delimit_append],
      hx_len, Universal.decodeDesc_eDesc, Universal.universal_desc, hout_g]
    simp only [Cfg.Halted] at hhalt_g ⊢; rw [hhalt_g]
    cases hgb : g_nb (mkInstG (β n, x)) <;>
      simp [hgb, Diagonal.verdict, encBool_apply, Universal.eBit.injective.eq_iff]
  have hg_iff : g_nb (mkInstG (β n, x)) = true ↔ adviceDiagonal a₀ x = true :=
    (hg_nb (mkInstG (β n, x))).symm.trans hiff
  rw [hdiag] at hg_iff
  cases g_nb (mkInstG (β n, x)) <;> simp at hg_iff

/-- Pad any single-output circuit from `q` inputs to `m ≥ q` inputs by ignoring the last `m - q`
inputs; preserves gate count, depth upper bound, fan-in upper bound, and acceptance probability. -/
private def padCircuit {σ : Signature} {q m : ℕ} (c : Circuit σ q 1) (hqm : q ≤ m) :
    Circuit σ m 1 :=
  c.comp (Circuit.wiring σ (Fin.castLE hqm))

private theorem size_padCircuit {σ : Signature} {q m : ℕ} (c : Circuit σ q 1) (hqm : q ≤ m) :
    (padCircuit c hqm).size = c.size := by
  simp only [padCircuit, Circuit.size_comp, Circuit.size_wiring, zero_add]

private theorem depth_padCircuit_le {σ : Signature} {q m : ℕ} (c : Circuit σ q 1) (hqm : q ≤ m) :
    (padCircuit c hqm).depth ≤ c.depth := by
  circuit_bound [padCircuit]

private theorem fanInAtMost_padCircuit {σ : Signature} {q m K : ℕ} (c : Circuit σ q 1)
    (hqm : q ≤ m) (hfan : c.FanInAtMost K) : (padCircuit c hqm).FanInAtMost K :=
  hfan.comp (Program.fanInAtMost_iff.2 fun k => k.elim0)

private theorem satCount_padCircuit_div {σ : Signature} (I : Interpretation σ Bool) {q m : ℕ}
    (c : Circuit σ q 1) (hqm : q ≤ m) :
    ((padCircuit c hqm).satCount I : ℚ) / (2 : ℚ) ^ m =
      (c.satCount I : ℚ) / (2 : ℚ) ^ q := by
  have heval (r : BitString m) :
      (padCircuit c hqm).eval I r 0 = c.eval I (fun i : Fin q => r (Fin.castLE hqm i)) 0 := by
    simp only [padCircuit, Circuit.eval_comp, Circuit.eval_wiring]; rfl
  let e : BitString m ≃ BitString q × BitString (m - q) :=
    (Equiv.piCongrLeft' (fun _ => Bool) (finCongr (Nat.add_sub_of_le hqm).symm)).trans
      (Fin.appendEquiv q (m - q)).symm
  have hcard : (padCircuit c hqm).satCount I = c.satCount I * 2 ^ (m - q) := by
    unfold Circuit.satCount
    have hbij : #{r : BitString m | (padCircuit c hqm).eval I r 0 = true} =
        #((Finset.univ.filter fun r₀ : BitString q => c.eval I r₀ 0 = true) ×ˢ
          (Finset.univ : Finset (BitString (m - q)))) := by
      refine Finset.card_equiv e fun r => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true, heval]
      have hfst : (e r).1 = fun i : Fin q => r (Fin.castLE hqm i) := by
        funext i
        simp only [e, Equiv.trans_apply]
        rfl
      rw [hfst]
    rw [hbij, Finset.card_product, Finset.card_univ, BitString.card]
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hm_eq : (2 : ℚ) ^ m = (2 : ℚ) ^ q * (2 : ℚ) ^ (m - q) := by
    rw [← pow_add, Nat.add_sub_of_le hqm]
  rw [hm_eq, mul_div_mul_right _ _ (by positivity : (2 : ℚ) ^ (m - q) ≠ 0)]

end AdviceDiagonalization


/-! ### 2. Uniform Polynomial-Time `TC⁰ → De Morgan` Compiler and `CAPP` Transfers -/

section TC0ToDeMorganCompiler

/-- Build `mapInp` in `ComputableInOWithOutput` running in linear time in `arity, advice, witness`
and
polynomial time in `circuit` only, avoiding any superlinear blowup in witness length `|π|`. -/
private theorem computableInO_mapNondetCAPP_majorityToDeMorgan :
    ∃ (C_c d_c : ℕ),
      ComputableInOWithOutput
        (fun inp : NondetCAPPInput Unbounded.extSignature =>
          (⟨inp.arity, inp.advice, compileMajorityToDeMorgan inp.circuit, inp.witness⟩ :
            NondetCAPPInput Boolean.signature))
        (encNondetCAPPInput Unbounded.extSignature Unbounded.encExtOp)
        (encNondetCAPPInput Boolean.signature Boolean.encOp)
        (fun inp => (encNondetCAPPInput Unbounded.extSignature Unbounded.encExtOp inp).length +
          C_c * ((Unbounded.encExtCircuit 1 inp.circuit).length + 1) ^ d_c)
        (fun inp => (encNondetCAPPInput Unbounded.extSignature Unbounded.encExtOp inp).length +
          C_c * ((Unbounded.encExtCircuit 1 inp.circuit).length + 1) ^ d_c) := by
  obtain ⟨Tc, Sc, hTc, hSc, hcO⟩ :=
    computableInPolyTime_compileMajorityToDeMorgan.exists_computableInO
  obtain ⟨C1, d1, hC1⟩ := hTc.exists_le
  obtain ⟨C2, d2, hC2⟩ := hSc.exists_le
  let Cc := max C1 C2 + 1
  let dc := max d1 d2
  have hcO' : ComputableInOWithOutput compileMajorityToDeMorgan
      (Unbounded.encExtCircuit 1) (Boolean.encCircuit 1)
      (fun c => Cc * ((Unbounded.encExtCircuit 1 c).length + 1) ^ dc)
      (fun c => Cc * ((Unbounded.encExtCircuit 1 c).length + 1) ^ dc) := by
    refine hcO.mono 1 (fun c => ?_) (fun c => ?_)
    · have h1 := hC1 c
      have hp : ((Unbounded.encExtCircuit 1 c).length + 1) ^ d1 ≤
          ((Unbounded.encExtCircuit 1 c).length + 1) ^ dc :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d1 d2)
      have hm := Nat.mul_le_mul (show C1 ≤ Cc by dsimp only [Cc]; omega) hp
      omega
    · have h2 := hC2 c
      have hp : ((Unbounded.encExtCircuit 1 c).length + 1) ^ d2 ≤
          ((Unbounded.encExtCircuit 1 c).length + 1) ^ dc :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d1 d2)
      have hm := Nat.mul_le_mul (show C2 ≤ Cc by dsimp only [Cc]; omega) hp
      omega
  have ha := encNondetCAPPInput_arity_inO Unbounded.extSignature Unbounded.encExtOp
  have hadv := encNondetCAPPInput_advice_inO Unbounded.extSignature Unbounded.encExtOp
  have hcirc := hcO'.comp (encNondetCAPPInput_circuit_inO Unbounded.extSignature Unbounded.encExtOp)
  have hwit := encNondetCAPPInput_witness_inO Unbounded.extSignature Unbounded.encExtOp
  have hmk := (encNondetCAPPInput_mk_inO Boolean.signature Boolean.encOp ha hadv hcirc hwit)
  refine ⟨Cc, dc, hmk.mono 16 (fun inp => ?_) (fun inp => ?_)⟩ <;> omega

/-- Infinitely-often subexponential nondeterministic `CAPP` for `P/poly` implies the same for
Muroga-normalized `TC⁰` circuits via `compileMajorityToDeMorgan`. -/
private theorem hasIOSubexpNondetCAPP_TC0_of_PPoly
    (h : HasIOSubexpNondetCAPPForPPoly) : HasIOSubexpNondetCAPPForTC0 := by
  intro d Δ r hr
  obtain ⟨V, T, S, α, C₀, hVO, hα, hfreq⟩ := h (3 * d + 3) r hr
  obtain ⟨Cc, dc, hmapO⟩ := computableInO_mapNondetCAPP_majorityToDeMorgan
  let mapInp (inp : NondetCAPPInput Unbounded.extSignature) : NondetCAPPInput Boolean.signature :=
    ⟨inp.arity, inp.advice, compileMajorityToDeMorgan inp.circuit, inp.witness⟩
  have hV' := hVO.comp hmapO
  let E_ext (m : ℕ) : ℕ :=
    2 * m + 1 + 32 * ((m + 1) ^ d + 1) * (m + (m + 1) ^ d + 1) * ((m + 1) ^ d + 2)
  let P_poly (m : ℕ) : ℕ := 3 * m + 2 * E_ext m + 5 + Cc * (E_ext m + 1) ^ dc
  have hev_poly : ∀ᶠ m : ℕ in atTop, P_poly m ≤ 2 ^ Nat.nthRoot r m :=
    (QuasipolynomiallyBounded.of_polynomiallyBounded
      (by dsimp only [P_poly, E_ext]; fun_prop)).eventually_le_two_pow_nthRoot (by omega)
  refine ⟨V ∘ mapInp, _, _, α, C₀ + 4, hV', hα, ?_⟩
  refine (hfreq.and_eventually (hev_poly.and (eventually_ge_atTop 4))).mono
    fun m ⟨hgood, hPm, hm4⟩ c ⟨hc_sz, _, hc_fan⟩ => ?_
  obtain ⟨hsz', _, hsat'⟩ := compileMajorityToDeMorganCircuit_spec c hc_fan
  have hc'_sz : (compileMajorityToDeMorganCircuit c).size ≤ (m + 1) ^ (3 * d + 3) := by
    have h1 : ((m + 1) ^ d) ^ 2 + (m + 1) ^ d + 2 ≤ 4 * (m + 1) ^ (2 * d) := by
      have hsq : ((m + 1) ^ d) ^ 2 = (m + 1) ^ (2 * d) := by rw [← pow_mul, mul_comm]
      have hle : (m + 1) ^ d ≤ (m + 1) ^ (2 * d) :=
        Nat.pow_le_pow_right (Nat.succ_pos m) (by omega)
      have h1p : 1 ≤ (m + 1) ^ (2 * d) := Nat.one_le_pow _ _ (Nat.succ_pos m)
      omega
    have h4le : 4 ≤ (m + 1) ^ 3 :=
      (by decide : 4 ≤ 5 ^ 3).trans (Nat.pow_le_pow_left (by omega) 3)
    calc (compileMajorityToDeMorganCircuit c).size
        ≤ c.size * (((m + 1) ^ d) ^ 2 + (m + 1) ^ d + 2) := hsz'
      _ ≤ (m + 1) ^ d * (4 * (m + 1) ^ (2 * d)) := Nat.mul_le_mul hc_sz h1
      _ = 4 * (m + 1) ^ (3 * d) := by rw [show 3 * d = d + 2 * d by omega, pow_add]; ring
      _ ≤ (m + 1) ^ 3 * (m + 1) ^ (3 * d) := Nat.mul_le_mul_right _ h4le
      _ = (m + 1) ^ (3 * d + 3) := by rw [← pow_add, add_comm 3]
  have hclen : (Unbounded.encExtCircuit 1 ⟨m, c⟩).length ≤ E_ext m :=
    (Unbounded.length_encExtCircuit_le_of_fanInAtMost c hc_fan).trans
      (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) _)
  have hmap_eq (π : List Bool) :
      mapInp ⟨m, α m, ⟨m, c⟩, π⟩ = ⟨m, α m, ⟨m, compileMajorityToDeMorganCircuit c⟩, π⟩ := by
    dsimp only [mapInp]; rw [compileMajorityToDeMorgan_eq c]
  obtain ⟨⟨π₀, hπ₀_len, hπ₀_some⟩, hall⟩ := hgood (compileMajorityToDeMorganCircuit c) hc'_sz
  refine ⟨⟨π₀, hπ₀_len, by simpa only [Function.comp_apply, hmap_eq π₀] using hπ₀_some⟩,
    fun π hπ => ?_⟩
  obtain ⟨hT, herr⟩ := hall π hπ
  refine ⟨?_, fun μ hμ => ?_⟩
  · have hαm : (α m).length ≤ m :=
      (hα m).trans ((Nat.le_self_pow (by omega : r ≠ 0) _).trans
        (Nat.pow_nthRoot_le (Or.inl (by omega))))
    have hinp_len :
        (encNondetCAPPInput Unbounded.extSignature Unbounded.encExtOp ⟨m, α m, ⟨m, c⟩, π⟩).length ≤
          4 * m + 2 * (Unbounded.encExtCircuit 1 ⟨m, c⟩).length + π.length + 5 := by
      enc_len [encNondetCAPPInput_apply, encNondetCAPPInputFields, Unbounded.encExtCircuit]
    have hCpow : Cc * ((Unbounded.encExtCircuit 1 ⟨m, c⟩).length + 1) ^ dc ≤
        Cc * (E_ext m + 1) ^ dc :=
      Nat.mul_le_mul_left Cc (Nat.pow_le_pow_left (by omega) dc)
    have hT' : T (mapInp ⟨m, α m, ⟨m, c⟩, π⟩) ≤ C₀ * 2 ^ Nat.nthRoot r m + C₀ := by
      rw [hmap_eq π]; exact hT
    have hexp : (C₀ + 4) * 2 ^ Nat.nthRoot r m + (C₀ + 4) =
        C₀ * 2 ^ Nat.nthRoot r m + 4 * 2 ^ Nat.nthRoot r m + C₀ + 4 := by ring
    dsimp only [Function.comp_apply, P_poly, mapInp] at hPm hT' ⊢
    omega
  · rw [Function.comp_apply, hmap_eq π] at hμ
    rw [← hsat']
    exact herr μ hμ

/-- Infinitely-often subexponential nondeterministic `CAPP` for `P/poly` trivially restricts to
`NCᵏ` for every `k`. -/
private theorem hasIOSubexpNondetCAPP_NC_of_PPoly (k : ℕ)
    (h : HasIOSubexpNondetCAPPForPPoly) : HasIOSubexpNondetCAPPForNC k := by
  intro d c_d r hr
  obtain ⟨V, T, S, α, C₀, hVO, hα, hfreq⟩ := h d r hr
  exact ⟨V, T, S, α, C₀, hVO, hα, hfreq.mono fun m hm c hc => hm c hc.1⟩

end TC0ToDeMorganCompiler

/-! ### 3. Sufficiency `(⟸)`: Infinitely-Often Subexponential Nondeterministic `CAPP` Implies
`NEXP ⊄ 𝒞` -/

section Sufficiency

/-- Helper: given `C_p ≥ 1`, `d_p ≥ 1`, and `m ≥ C_p * 2 ^ d_p`, there exists `n ≥ 1` with
`C_p * (n + 1) ^ d_p ≤ m < C_p * (n + 2) ^ d_p`. -/
private theorem exists_bucket_of_ge {C_p d_p m : ℕ} (hCp : 1 ≤ C_p) (hdp : 1 ≤ d_p)
    (hm : C_p * 2 ^ d_p ≤ m) :
    ∃ n : ℕ, 1 ≤ n ∧ C_p * (n + 1) ^ d_p ≤ m ∧ m < C_p * (n + 2) ^ d_p := by
  have hne : (Finset.filter (fun n => C_p * (n + 1) ^ d_p ≤ m) (Finset.range (m + 2))).Nonempty :=
    ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
      have : 2 ≤ 2 ^ d_p := Nat.le_self_pow (by omega) 2
      have : 2 ≤ C_p * 2 ^ d_p := by nlinarith only [hCp, this]
      omega), hm⟩⟩
  let n := (Finset.filter (fun n => C_p * (n + 1) ^ d_p ≤ m) (Finset.range (m + 2))).max' hne
  have hn_mem := Finset.max'_mem _ hne
  rw [Finset.mem_filter, Finset.mem_range] at hn_mem
  have hn1 : 1 ≤ n :=
    Finset.le_max' _ 1 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by
      have : 2 ≤ 2 ^ d_p := Nat.le_self_pow (by omega) 2
      have : 2 ≤ C_p * 2 ^ d_p := by nlinarith only [hCp, this]
      omega), hm⟩)
  have hlt : m < C_p * (n + 2) ^ d_p := by
    by_contra! hle
    have hn_lt : n + 1 < m + 2 := by
      have : n + 2 ≤ (n + 2) ^ d_p := Nat.le_self_pow (by omega) (n + 2)
      have : n + 2 ≤ C_p * (n + 2) ^ d_p := by nlinarith only [hCp, this]
      omega
    have hmem' : n + 1 ∈ Finset.filter (fun n => C_p * (n + 1) ^ d_p ≤ m) (Finset.range (m + 2)) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hn_lt, hle⟩
    have := Finset.le_max' _ (n + 1) hmem'
    omega
  exact ⟨n, hn1, hn_mem.2, hlt⟩

/-- From infinitely many good arities `m`, extract infinitely many bucket indices `n` admitting a
good `m ∈ [C_p * (n + 1) ^ d_p, C_p * (n + 2) ^ d_p)`. -/
private theorem frequently_bucket_of_frequently {C_p d_p : ℕ} (hCp : 1 ≤ C_p) (hdp : 1 ≤ d_p)
    {P : ℕ → Prop} (hP : ∃ᶠ m : ℕ in atTop, P m) :
    ∃ᶠ n : ℕ in atTop, ∃ m : ℕ, C_p * (n + 1) ^ d_p ≤ m ∧ m < C_p * (n + 2) ^ d_p ∧ P m := by
  rw [frequently_atTop] at hP ⊢
  intro N₀
  obtain ⟨m, hm_ge, hmP⟩ := hP (max (C_p * 2 ^ d_p) (C_p * (N₀ + 2) ^ d_p))
  obtain ⟨n, _, hlo, hhi⟩ := exists_bucket_of_ge hCp hdp ((le_max_left _ _).trans hm_ge)
  have hn_ge : N₀ ≤ n := by
    by_contra! hlt
    have hpow : (n + 2) ^ d_p ≤ (N₀ + 2) ^ d_p := Nat.pow_le_pow_left (by omega) d_p
    have hmul : C_p * (n + 2) ^ d_p ≤ C_p * (N₀ + 2) ^ d_p := Nat.mul_le_mul_left C_p hpow
    have h2 : C_p * (N₀ + 2) ^ d_p ≤ m := (le_max_right _ _).trans hm_ge
    omega
  exact ⟨n, hn_ge, m, hlo, hhi, hmP⟩

/-- Asymptotic root and advice bound for bucketed arities: with `r = 4 * d_p + 4` and any fixed
multiplier `K_div ≥ 1`, for all large `n` and all `m ∈ [C_p * (n + 1)^d_p, C_p * (n + 2)^d_p)`,
we have `K_div * Nat.nthRoot r m ≤ n / 4` and
`2 * (encNat (m - C_p * (n + 1) ^ d_p)).length + 1 + Nat.nthRoot r m ≤ n / 4`. -/
private theorem eventually_bucket_advice_and_root_le (C_p d_p K_div : ℕ)
    (hCp : 1 ≤ C_p) (hdp : 1 ≤ d_p) (hK : 1 ≤ K_div) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      C_p * (n + 1) ^ d_p ≤ m → m < C_p * (n + 2) ^ d_p →
      K_div * Nat.nthRoot (4 * d_p + 4) m ≤ n / 4 ∧
      2 * (encNat (m - C_p * (n + 1) ^ d_p)).length + 1 + Nat.nthRoot (4 * d_p + 4) m ≤ n / 4 := by
  let r := 4 * d_p + 4
  have hr_pos : 0 < r := by omega
  have hlog_ev : ∀ᶠ n : ℕ in atTop,
      2 * (C_p.size + d_p * (Nat.log 2 (n + 2) + 1) + 2) + 1 ≤ n / 8 := by
    have h1 := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 1 2 1
      (K := (16 * (C_p.size + d_p + 4) : ℝ)) (by positivity) (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h1, eventually_ge_atTop 16] with n hn hn16
    simp only [Real.rpow_one, pow_one] at hn
    have hnat : 16 * (C_p.size + d_p + 4) * (Nat.log 2 (n + 1) + 2) ≤ n := by exact_mod_cast hn
    have hlog2 : Nat.log 2 (n + 2) ≤ Nat.log 2 (n + 1) + 1 := Nat.log_add_one_le 2 (n + 1)
    have hnat2 : 16 * (C_p.size + d_p + 4) * (Nat.log 2 (n + 2) + 1) ≤ n :=
      (Nat.mul_le_mul_left _ (by omega)).trans hnat
    have hmul : 2 * (C_p.size + d_p * (Nat.log 2 (n + 2) + 1) + 2) + 1 ≤
        2 * (C_p.size + d_p + 4) * (Nat.log 2 (n + 2) + 1) := by
      have : 1 ≤ Nat.log 2 (n + 2) + 1 := Nat.succ_pos _
      nlinarith only [this]
    have h16 : 8 * (2 * (C_p.size + d_p + 4) * (Nat.log 2 (n + 2) + 1)) =
        16 * (C_p.size + d_p + 4) * (Nat.log 2 (n + 2) + 1) := by ring
    omega
  let M_div := max (8 * K_div) 8
  filter_upwards [hlog_ev, eventually_ge_atTop (max (M_div ^ 2 * (C_p + 4)) (64 * M_div))]
    with n hlog hbig m hm_lo hm_hi
  have hM1 : 8 ≤ M_div := le_max_right _ _
  have hMK : 8 * K_div ≤ M_div := le_max_left _ _
  have hnM : 64 * M_div ≤ n := (le_max_right _ _).trans hbig
  have hnCp : M_div ^ 2 * (C_p + 4) ≤ n := (le_max_left _ _).trans hbig
  have hroot_div : Nat.nthRoot r m ≤ n / M_div := by
    by_contra! hgt
    have hge : n / M_div + 1 ≤ Nat.nthRoot r m := hgt
    have hpow := (Nat.pow_le_pow_left hge r).trans (Nat.pow_nthRoot_le (Or.inl hr_pos.ne'))
    have hq_ge : M_div ≤ n / M_div + 1 := by
      have : M_div * M_div ≤ n := by
        have h1 : M_div ^ 2 * 1 ≤ M_div ^ 2 * (C_p + 4) := Nat.mul_le_mul_left _ (by omega)
        rw [sq] at h1; linarith
      have := Nat.div_le_div_right (c := M_div) this
      rw [Nat.mul_div_cancel _ (by omega)] at this
      omega
    have hCp_le : C_p ≤ n / M_div + 1 := by
      have : C_p * M_div ≤ n := by
        have h1 : M_div ≤ M_div ^ 2 := Nat.le_self_pow (by decide) M_div
        have h2 : M_div * C_p ≤ M_div ^ 2 * (C_p + 4) := Nat.mul_le_mul h1 (by omega)
        rw [mul_comm] at h2; omega
      have := Nat.div_le_div_right (c := M_div) this
      rw [Nat.mul_div_cancel _ (by omega)] at this
      omega
    have hn2 : n + 2 ≤ (n / M_div + 1) ^ 3 := by
      have h1 : n + 2 ≤ (M_div + 1) * (n / M_div + 1) := by
        have hdiv : n < M_div * (n / M_div + 1) := by
          have := Nat.lt_div_mul_add (a := n) (b := M_div) (by omega)
          rw [mul_comm] at this; rw [Nat.mul_succ]; omega
        have : 2 ≤ n / M_div + 1 := by omega
        rw [Nat.add_one_mul]; omega
      have h2 : M_div + 1 ≤ (n / M_div + 1) ^ 2 := by
        have : 2 ≤ n / M_div + 1 := by omega
        nlinarith only [hq_ge, this]
      calc n + 2 ≤ (M_div + 1) * (n / M_div + 1) := h1
        _ ≤ (n / M_div + 1) ^ 2 * (n / M_div + 1) := Nat.mul_le_mul_right _ h2
        _ = (n / M_div + 1) ^ 3 := by ring
    have hCpow : C_p * (n + 2) ^ d_p ≤ (n / M_div + 1) ^ r := by
      calc C_p * (n + 2) ^ d_p
          ≤ (n / M_div + 1) * ((n / M_div + 1) ^ 3) ^ d_p :=
            Nat.mul_le_mul hCp_le (Nat.pow_le_pow_left hn2 d_p)
        _ = (n / M_div + 1) ^ (3 * d_p + 1) := by rw [← pow_mul, ← pow_succ']
        _ ≤ (n / M_div + 1) ^ r := Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [r]; omega)
    omega
  have hKroot : K_div * Nat.nthRoot r m ≤ n / 8 := by
    have h1 : K_div * (n / M_div) ≤ n / 8 := by
      have hmul : 8 * (K_div * (n / M_div)) ≤ n := by
        calc 8 * (K_div * (n / M_div)) = (8 * K_div) * (n / M_div) := by ring
          _ ≤ M_div * (n / M_div) := Nat.mul_le_mul_right _ hMK
          _ ≤ n := Nat.mul_div_le n M_div
      omega
    exact (Nat.mul_le_mul_left K_div hroot_div).trans h1
  have hroot8 : Nat.nthRoot r m ≤ n / 8 :=
    (Nat.le_mul_of_pos_left _ hK).trans hKroot
  have hδ_len : (encNat (m - C_p * (n + 1) ^ d_p)).length ≤
      C_p.size + d_p * (Nat.log 2 (n + 2) + 1) + 2 := by
    rw [length_encNat_eq_size]
    refine Nat.size_le.2 ?_
    have hlt1 : m - C_p * (n + 1) ^ d_p < C_p * (n + 2) ^ d_p := by omega
    have hC2 : C_p < 2 ^ C_p.size := Nat.lt_size_self C_p
    have hn2 : (n + 2) ^ d_p ≤ 2 ^ (d_p * (Nat.log 2 (n + 2) + 1)) := by
      calc (n + 2) ^ d_p ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ d_p :=
            Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le d_p
        _ = 2 ^ (d_p * (Nat.log 2 (n + 2) + 1)) := by rw [← pow_mul, mul_comm]
    calc m - C_p * (n + 1) ^ d_p < C_p * (n + 2) ^ d_p := hlt1
      _ ≤ 2 ^ C_p.size * 2 ^ (d_p * (Nat.log 2 (n + 2) + 1)) := Nat.mul_le_mul hC2.le hn2
      _ = 2 ^ (C_p.size + d_p * (Nat.log 2 (n + 2) + 1)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (C_p.size + d_p * (Nat.log 2 (n + 2) + 1) + 2) :=
          Nat.pow_le_pow_right Nat.two_pos (by omega)
  have h2δ : 2 * (encNat (m - C_p * (n + 1) ^ d_p)).length + 1 ≤ n / 8 := by omega
  exact ⟨by dsimp only [r] at hKroot; omega, by dsimp only [r] at hroot8; omega⟩

private theorem sigma_cast_eq {α : Type*} {P : α → Type*} {a : α} (x : Σ i, P i) (h : x.1 = a) :
    (⟨a, h ▸ x.2⟩ : Σ i, P i) = x := by cases x; cases h; rfl

private theorem satCount_cast {σ : Signature} (I : Interpretation σ Bool) {m m' : ℕ}
    (c : Circuit σ m' 1) (h : m' = m) : (h ▸ c).satCount I = c.satCount I := by
  subst h; rfl

private theorem size_cast_circuit {σ : Signature} {m₁ m₂ : ℕ} (c : Circuit σ m₁ 1)
    (h : m₁ = m₂) : (h ▸ c).size = c.size := by
  subst h; rfl

private theorem depth_cast_circuit {σ : Signature} {m₁ m₂ : ℕ} (c : Circuit σ m₁ 1)
    (h : m₁ = m₂) : (h ▸ c).depth = c.depth := by
  subst h; rfl

private theorem fanInAtMost_cast_circuit {σ : Signature} {m₁ m₂ K : ℕ} (c : Circuit σ m₁ 1)
    (h : m₁ = m₂) : (h ▸ c).FanInAtMost K ↔ c.FanInAtMost K := by
  subst h; rfl

private theorem satCount_padCircuit_eq_zero {σ : Signature} (I : Interpretation σ Bool)
    {q m : ℕ} (c : Circuit σ q 1) (hqm : q ≤ m) (h0 : c.satCount I = 0) :
    (padCircuit c hqm).satCount I = 0 := by
  have hsc := satCount_padCircuit_div I c hqm
  rw [h0, Nat.cast_zero, zero_div] at hsc
  exact_mod_cast (div_eq_zero_iff.1 hsc).resolve_right (by positivity : (2 : ℚ) ^ m ≠ 0)

private theorem satCount_padCircuit_div_eq {σ : Signature} (I : Interpretation σ Bool)
    {q q' m m' : ℕ} (c : Circuit σ q 1) (hqm : q ≤ m) (hq : q = q') (hm : m = m') :
    ((padCircuit c hqm).satCount I : ℚ) / (2 : ℚ) ^ m' =
      (c.satCount I : ℚ) / (2 : ℚ) ^ q' := by
  subst hq; subst hm; exact satCount_padCircuit_div I c hqm

private theorem mul_pow_le_succ_pow {C d₀ n m : ℕ} (hn : 1 ≤ n) (hmn : n + 1 ≤ m) :
    C * (n + 1) ^ d₀ ≤ (m + 1) ^ (C.size + d₀ + 2) := by
  have hC : C ≤ (n + 1) ^ C.size :=
    (Nat.lt_size_self C).le.trans (Nat.pow_le_pow_left (by omega) _)
  calc C * (n + 1) ^ d₀ ≤ (n + 1) ^ C.size * (n + 1) ^ d₀ := Nat.mul_le_mul_right _ hC
    _ = (n + 1) ^ (C.size + d₀) := (pow_add _ _ _).symm
    _ ≤ (m + 1) ^ (C.size + d₀ + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (Nat.succ_pos m) (by omega))

private def bucketParseM (C_p d_p : ℕ) (p : List Bool × List Bool) : ℕ :=
  C_p * (p.2.length + 1) ^ d_p +
    min (Decoder.nat.decode (undelimit p.1)) (C_p * (p.2.length + 2) ^ d_p)

private theorem computableInPolyTime_bucketParseM (C_p d_p : ℕ) :
    ComputableInPolyTime (bucketParseM C_p d_p) (encProd encBits encBits) encUnary := by
  have _ := Decoder.nat.computableInPolyTime
  have _ : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        min (C_p * (p.2.length + 2) ^ d_p) (Decoder.nat.decode (undelimit p.1)))
      (encProd encBits encBits) encUnary :=
    ComputableInPolyTime.binary_min_unary' (by polytime) (by polytime)
  exact (show ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        C_p * (p.2.length + 1) ^ d_p +
          min (C_p * (p.2.length + 2) ^ d_p) (Decoder.nat.decode (undelimit p.1)))
      (encProd encBits encBits) encUnary by polytime).of_enc_eq fun p =>
    congrArg encUnary (by simp only [bucketParseM, Nat.min_comm])

private theorem bucketParseM_eq {C_p d_p n m : ℕ} {adv x : List Bool}
    (hx : x.length = n) (hm_lo : C_p * (n + 1) ^ d_p ≤ m) (hm_hi : m < C_p * (n + 2) ^ d_p)
    (hadv : undelimit adv = encNat (m - C_p * (n + 1) ^ d_p)) :
    bucketParseM C_p d_p (adv, x) = m := by
  simp only [bucketParseM, hx, hadv, Decoder.nat.decode_enc]
  rw [Nat.min_eq_left (by omega)]
  omega

private theorem computableInPolyTime_padCircuitOrFallback {σ : Signature} {encOp : σ.Op ↪ List Bool}
    {α : Type} {enc : α ↪ List Bool} {q m : α → ℕ}
    (cRaw : ∀ a, Circuit σ (q a) 1) (opC : σ.Op) (fallback : ∀ k, Circuit σ k 1)
    (hfb : ∀ k, (fallback k).code = ([(opC, ([] : List ℕ))], [k]))
    (hq : ComputableInPolyTime q enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hRaw : ComputableInPolyTime (fun a => (⟨q a, cRaw a⟩ : Σ n, Circuit σ n 1))
      enc (Circuit.encCircuit encOp 1)) :
    ComputableInPolyTime
      (fun a : α =>
        if hle : q a ≤ m a then (⟨m a, padCircuit (cRaw a) hle⟩ : Σ n, Circuit σ n 1)
        else ⟨m a, fallback (m a)⟩)
      enc (Circuit.encCircuit encOp 1) := by
  let encC := Circuit.encCode encOp
  have hmB : ComputableInPolyTime m enc encNat := by polytime
  have _ : ComputableInPolyTime (fun a : α => List.range (q a)) enc (encList encNat) :=
    ComputableInPolyTime.range_binary.comp hq
  have hrangeQ : ComputableInPolyTime (fun a : α => (([] : List (σ.Op × List ℕ)), List.range (q a)))
      enc encC := by polytime
  have hcode : ComputableInPolyTime (fun a : α => (cRaw a).code) enc encC :=
    ((Circuit.computableInPolyTime_arity_code (σ := σ) encOp 1).comp hRaw).snd'
  have _ := Circuit.computableInPolyTime_compCode (encOp := encOp) hmB hcode hrangeQ
  refine (show ComputableInPolyTime (fun a : α =>
      (m a, if decide (q a ≤ m a) then Circuit.compCode (m a) (cRaw a).code ([], List.range (q a))
        else ([(opC, ([] : List ℕ))], [m a])))
      enc (encProd encUnary encC) by polytime).of_enc_eq fun a => ?_
  by_cases hle : q a ≤ m a
  · have hw : (Circuit.wiring σ (Fin.castLE hle)).code = ([], List.range (q a)) := by
      simpa using Circuit.code_wiring_eq_map (σ := σ) (f := Fin.castLE hle) (g := id) fun _ => rfl
    simp only [encC, hle, ↓reduceDIte, decide_true, ↓reduceIte, Circuit.encCircuit_apply,
      padCircuit, Circuit.code_comp, hw]
  · simp only [encC, hle, ↓reduceDIte, decide_false, Bool.false_eq_true, ↓reduceIte,
      Circuit.encCircuit_apply, hfb]

private theorem computableInPolyTime_maQueryArity (p_ma : Polynomial ℕ) :
    ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool => delimit q.1.2 ++ undelimit q.2)
      (encProd (encProd encBits encBits) encBits) encBits ∧
    ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool =>
        p_ma.eval (undelimit (delimit q.1.2 ++ undelimit q.2)).length +
          (undelimit (delimit q.1.2 ++ undelimit q.2)).length + 1)
      (encProd (encProd encBits encBits) encBits) encUnary := by
  have hu : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool => delimit q.1.2 ++ undelimit q.2)
      (encProd (encProd encBits encBits) encBits) encBits :=
    (ComputableInPolyTime.of_eq (encIn := encProd encBits encBits) (encOut := encBits)
      (f := encProd encBits encBits) fun _ => rfl).comp
      (show ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool =>
        (q.1.2, undelimit q.2)) (encProd (encProd encBits encBits) encBits)
        (encProd encBits encBits) by polytime)
  exact ⟨hu, by polytime⟩

private theorem exists_ma_bucket_setup_of_NEXP_subset_PPoly
    (hNEXP_PPoly : NEXP encBits ⊆ PPolyOn encBits) :
    ∃ (a₀ C_p d_p C_q d_q C_v : ℕ) (q_ma p_ma : Polynomial ℕ)
      (C_ma : ∀ u : List Bool,
        Circuit Boolean.signature (p_ma.eval (undelimit u).length + (undelimit u).length + 1) 1),
      1 ≤ C_p ∧ 1 ≤ d_p ∧
      NEXPBoundedAcceptance ∈ DTIME encNEXPBoundedAcceptanceInstance (fun L => 2 ^ L ^ a₀) ∧
      ComputableInPolyTime (fun u => (C_ma u).code) encBits Boolean.encCode ∧
      (∀ u, (C_ma u).size ≤ C_v * (u.length + 1) ^ C_v + C_v) ∧
      (∀ n, p_ma.eval n + n + 1 ≤ C_p * (n + 1) ^ d_p) ∧
      (∀ n, q_ma.eval n ≤ C_q * (n + 1) ^ d_q) ∧
      ∀ x : List Bool,
        let Q := q_ma.eval x.length
        let P := p_ma.eval x.length + x.length + 1
        (adviceDiagonal a₀ x = true → ∃ y : List Bool, y.length = Q ∧
          (7 : ℚ) / 8 ≤
            ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P) ∧
        (adviceDiagonal a₀ x ≠ true → ∀ y : List Bool, y.length = Q →
          ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P ≤
            (1 : ℚ) / 8) := by
  have hNBA_EXP : NEXPBoundedAcceptance ∈ EXP encNEXPBoundedAcceptanceInstance := by
    rw [← NEXP_eq_EXP_of_NEXP_subset_PPoly
      (fun L hL => mem_PPolyOn_encBits_iff.mp (hNEXP_PPoly hL)) encNEXPBoundedAcceptanceInstance]
    exact NEXPBoundedAcceptance.mem_NEXP
  obtain ⟨a₀, hNBA_DTIME⟩ := mem_EXP_iff.1 hNBA_EXP
  obtain ⟨q_ma, p_ma, C_ma, C_v, hC_code, hC_sz, hC_gap⟩ :=
    exists_amplified_MA_circuit_of_mem_NEXP hNEXP_PPoly
      (EXP_subset_NEXP (setOf_adviceDiagonal_mem_EXP a₀))
  obtain ⟨C_p0, d_p0, hCp0⟩ := polynomiallyBounded_iff_le.mp
    (by fun_prop : PolynomiallyBounded fun n => p_ma.eval n + n + 1)
  obtain ⟨C_q, d_q, hCq_bd⟩ := polynomiallyBounded_iff_le.mp
    (by fun_prop : PolynomiallyBounded fun n => q_ma.eval n)
  refine ⟨a₀, max C_p0 1, max d_p0 1, C_q, d_q, C_v, q_ma, p_ma, C_ma,
    le_max_right _ _, le_max_right _ _, hNBA_DTIME, hC_code, hC_sz, fun n =>
      (hCp0 n).trans (Nat.mul_le_mul (le_max_left _ _)
        (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _))),
    hCq_bd, fun x => by simpa only [Set.mem_ofPred_eq] using hC_gap x⟩

private def maBucketPad {σ : Signature} (C_p d_p : ℕ) (p_ma : Polynomial ℕ)
    (cRaw : ∀ q : (List Bool × List Bool) × List Bool,
      Circuit σ (p_ma.eval (undelimit (delimit q.1.2 ++ undelimit q.2)).length +
        (undelimit (delimit q.1.2 ++ undelimit q.2)).length + 1) 1)
    (fallback : ∀ k, Circuit σ k 1) (q : (List Bool × List Bool) × List Bool) :
    Σ m, Circuit σ m 1 :=
  let m := bucketParseM C_p d_p q.1
  if hle : p_ma.eval (undelimit (delimit q.1.2 ++ undelimit q.2)).length +
      (undelimit (delimit q.1.2 ++ undelimit q.2)).length + 1 ≤ m then
    ⟨m, padCircuit (cRaw q) hle⟩
  else ⟨m, fallback m⟩

private theorem maBucketPad_eq_of_le {σ : Signature} {C_p d_p n m : ℕ} {p_ma : Polynomial ℕ}
    {cRaw : ∀ q : (List Bool × List Bool) × List Bool,
      Circuit σ (p_ma.eval (undelimit (delimit q.1.2 ++ undelimit q.2)).length +
        (undelimit (delimit q.1.2 ++ undelimit q.2)).length + 1) 1}
    {fallback : ∀ k, Circuit σ k 1} {adv x yG : List Bool}
    (hparse : bucketParseM C_p d_p (adv, x) = m)
    (hx : x.length = n) (hCp : p_ma.eval n + n + 1 ≤ C_p * (n + 1) ^ d_p)
    (hm_lo : C_p * (n + 1) ^ d_p ≤ m) :
    ∃ hle : p_ma.eval (undelimit (delimit x ++ undelimit yG)).length +
        (undelimit (delimit x ++ undelimit yG)).length + 1 ≤ bucketParseM C_p d_p (adv, x),
      maBucketPad C_p d_p p_ma cRaw fallback ((adv, x), yG) =
        ⟨bucketParseM C_p d_p (adv, x), padCircuit (cRaw ((adv, x), yG)) hle⟩ :=
  have hle : p_ma.eval (undelimit (delimit x ++ undelimit yG)).length +
      (undelimit (delimit x ++ undelimit yG)).length + 1 ≤ bucketParseM C_p d_p (adv, x) := by
    rw [hparse, undelimit_delimit_append, hx]
    exact hCp.trans hm_lo
  ⟨hle, dite_eq_left hle⟩

private theorem maBucketPad_spec_of_le {σ : Signature} {C_p d_p n m : ℕ} {p_ma : Polynomial ℕ}
    {cRaw : ∀ q : (List Bool × List Bool) × List Bool,
      Circuit σ (p_ma.eval (undelimit (delimit q.1.2 ++ undelimit q.2)).length +
        (undelimit (delimit q.1.2 ++ undelimit q.2)).length + 1) 1}
    {fallback : ∀ k, Circuit σ k 1} {adv x yG : List Bool}
    (hparse : bucketParseM C_p d_p (adv, x) = m)
    (hx : x.length = n) (hCp : p_ma.eval n + n + 1 ≤ C_p * (n + 1) ^ d_p)
    (hm_lo : C_p * (n + 1) ^ d_p ≤ m) :
    ∃ hm : (maBucketPad C_p d_p p_ma cRaw fallback ((adv, x), yG)).1 = m,
      (hm ▸ (maBucketPad C_p d_p p_ma cRaw fallback ((adv, x), yG)).2).size =
        (cRaw ((adv, x), yG)).size ∧
      (hm ▸ (maBucketPad C_p d_p p_ma cRaw fallback ((adv, x), yG)).2).depth ≤
        (cRaw ((adv, x), yG)).depth ∧
      ∀ K, (cRaw ((adv, x), yG)).FanInAtMost K →
        (hm ▸ (maBucketPad C_p d_p p_ma cRaw fallback ((adv, x), yG)).2).FanInAtMost K := by
  obtain ⟨hle, heq⟩ := maBucketPad_eq_of_le (cRaw := cRaw) (fallback := fallback) (yG := yG)
    hparse hx hCp hm_lo
  refine ⟨heq ▸ hparse, ?_, ?_, fun K hK => ?_⟩
  · rw [size_cast_circuit _ (heq ▸ hparse), heq]; exact size_padCircuit _ hle
  · rw [depth_cast_circuit _ (heq ▸ hparse), heq]; exact depth_padCircuit_le _ hle
  · rw [fanInAtMost_cast_circuit _ (heq ▸ hparse), heq]; exact fanInAtMost_padCircuit _ hle hK

private theorem satCount_maBucketPad_div {σ : Signature} (I : Interpretation σ Bool)
    {C_p d_p n m : ℕ} {p_ma : Polynomial ℕ}
    (cRaw : ∀ q : (List Bool × List Bool) × List Bool,
      Circuit σ (p_ma.eval (undelimit (delimit q.1.2 ++ undelimit q.2)).length +
        (undelimit (delimit q.1.2 ++ undelimit q.2)).length + 1) 1)
    (fallback : ∀ k, Circuit σ k 1) {adv x yG : List Bool}
    (hparse : bucketParseM C_p d_p (adv, x) = m)
    (hx : x.length = n) (hCp : p_ma.eval n + n + 1 ≤ C_p * (n + 1) ^ d_p)
    (hm_lo : C_p * (n + 1) ^ d_p ≤ m) :
    ((maBucketPad C_p d_p p_ma cRaw fallback ((adv, x), yG)).2.satCount I : ℚ) / (2 : ℚ) ^ m =
      ((cRaw ((adv, x), yG)).satCount I : ℚ) / (2 : ℚ) ^ (p_ma.eval n + n + 1) := by
  obtain ⟨hle, heq⟩ := maBucketPad_eq_of_le (cRaw := cRaw) (fallback := fallback) (yG := yG)
    hparse hx hCp hm_lo
  rw [heq]
  exact satCount_padCircuit_div_eq I _ hle (by simp only [undelimit_delimit_append, hx]) hparse

private theorem satCount_maBucketPad_delimit_eq_zero {σ : Signature} (I : Interpretation σ Bool)
    {C_p d_p n m : ℕ} {p_ma : Polynomial ℕ}
    (build : ∀ (x y : List Bool), List Bool →
      Circuit σ (p_ma.eval (undelimit (delimit x ++ y)).length +
        (undelimit (delimit x ++ y)).length + 1) 1)
    (fallback : ∀ k, Circuit σ k 1) {adv x y G : List Bool}
    (hparse : bucketParseM C_p d_p (adv, x) = m)
    (hx : x.length = n) (hCp : p_ma.eval n + n + 1 ≤ C_p * (n + 1) ^ d_p)
    (hm_lo : C_p * (n + 1) ^ d_p ≤ m)
    (h0 : (build x y G).satCount I = 0) :
    (maBucketPad C_p d_p p_ma
        (fun q => build q.1.2 (undelimit q.2) (dropDelimited q.2)) fallback
        ((adv, x), delimit y ++ G)).2.satCount I = 0 := by
  obtain ⟨hle, heq⟩ := maBucketPad_eq_of_le
    (cRaw := fun q => build q.1.2 (undelimit q.2) (dropDelimited q.2))
    (fallback := fallback) (yG := delimit y ++ G) hparse hx hCp hm_lo
  rw [heq]
  clear heq
  dsimp only
  revert hle
  rw [undelimit_delimit_append y, dropDelimited_delimit_append y]
  intro hle
  exact satCount_padCircuit_eq_zero I _ hle h0

private theorem satCount_maBucketPad_delimit_div {σ : Signature} (I : Interpretation σ Bool)
    {C_p d_p n m : ℕ} {p_ma : Polynomial ℕ}
    (build : ∀ (x y : List Bool), List Bool →
      Circuit σ (p_ma.eval (undelimit (delimit x ++ y)).length +
        (undelimit (delimit x ++ y)).length + 1) 1)
    (fallback : ∀ k, Circuit σ k 1) {adv x y G : List Bool}
    (hparse : bucketParseM C_p d_p (adv, x) = m)
    (hx : x.length = n) (hCp : p_ma.eval n + n + 1 ≤ C_p * (n + 1) ^ d_p)
    (hm_lo : C_p * (n + 1) ^ d_p ≤ m) :
    ((maBucketPad C_p d_p p_ma
        (fun q => build q.1.2 (undelimit q.2) (dropDelimited q.2)) fallback
        ((adv, x), delimit y ++ G)).2.satCount I : ℚ) / (2 : ℚ) ^ m =
      ((build x y G).satCount I : ℚ) / (2 : ℚ) ^ (p_ma.eval n + n + 1) := by
  obtain ⟨hle, heq⟩ := maBucketPad_eq_of_le
    (cRaw := fun q => build q.1.2 (undelimit q.2) (dropDelimited q.2))
    (fallback := fallback) (yG := delimit y ++ G) hparse hx hCp hm_lo
  rw [heq]
  clear heq
  dsimp only
  revert hle
  rw [undelimit_delimit_append y, dropDelimited_delimit_append y]
  intro hle
  exact satCount_padCircuit_div_eq I _ hle (by simp only [undelimit_delimit_append, hx]) hparse

private theorem maBucket_setup {C_p d_p C_q d_q C_v n m : ℕ} {q_ma p_ma : Polynomial ℕ}
    {C_ma : ∀ u : List Bool,
      Circuit Boolean.signature (p_ma.eval (undelimit u).length + (undelimit u).length + 1) 1}
    {adv x : List Bool} (hCp1 : 1 ≤ C_p) (hdp1 : 1 ≤ d_p)
    (hC_sz : ∀ u, (C_ma u).size ≤ C_v * (u.length + 1) ^ C_v + C_v)
    (hCq_bd : ∀ k, q_ma.eval k ≤ C_q * (k + 1) ^ d_q)
    (hx : x.length = n) (hm_lo : C_p * (n + 1) ^ d_p ≤ m) (hm_hi : m < C_p * (n + 2) ^ d_p)
    (hadv : undelimit adv = encNat (m - C_p * (n + 1) ^ d_p)) :
    bucketParseM C_p d_p (adv, x) = m ∧ n + 1 ≤ m ∧
      ∀ y : List Bool, y.length = q_ma.eval n →
        (C_ma (delimit x ++ y)).size ≤ C_v * (2 * n + 1 + C_q * (n + 1) ^ d_q + 1) ^ C_v + C_v := by
  refine ⟨bucketParseM_eq hx hm_lo hm_hi hadv,
    (Nat.le_self_pow (by omega) (n + 1)).trans ((Nat.le_mul_of_pos_left _ hCp1).trans hm_lo),
    fun y hy => (hC_sz (delimit x ++ y)).trans ?_⟩
  have hulen : (delimit x ++ y).length ≤ 2 * n + 1 + C_q * (n + 1) ^ d_q := by
    have := hCq_bd n; enc_len [hx, hy]
  gcongr

private theorem computableInPolyTime_maBucketPad {σ : Signature} {encOp : σ.Op ↪ List Bool}
    (C_p d_p : ℕ) (p_ma : Polynomial ℕ)
    (cRaw : ∀ q : (List Bool × List Bool) × List Bool,
      Circuit σ (p_ma.eval (undelimit (delimit q.1.2 ++ undelimit q.2)).length +
        (undelimit (delimit q.1.2 ++ undelimit q.2)).length + 1) 1)
    (opC : σ.Op) (fallback : ∀ k, Circuit σ k 1)
    (hfb : ∀ k, (fallback k).code = ([(opC, ([] : List ℕ))], [k]))
    (hRaw : ComputableInPolyTime (fun q => (⟨_, cRaw q⟩ : Σ n, Circuit σ n 1))
      (encProd (encProd encBits encBits) encBits) (Circuit.encCircuit encOp 1)) :
    ComputableInPolyTime (maBucketPad C_p d_p p_ma cRaw fallback)
      (encProd (encProd encBits encBits) encBits) (Circuit.encCircuit encOp 1) :=
  (computableInPolyTime_padCircuitOrFallback (σ := σ) (encOp := encOp) cRaw opC fallback hfb
    (computableInPolyTime_maQueryArity p_ma).2
    ((computableInPolyTime_bucketParseM C_p d_p).comp
      (ComputableInPolyTime.fst (encProd encBits encBits) encBits)) hRaw).of_enc_eq
    fun _ => congrArg (Circuit.encCircuit encOp 1) rfl

private theorem computableInPolyTime_maBucketPad_dropDelimited {σ : Signature}
    {encOp : σ.Op ↪ List Bool} (C_p d_p : ℕ) (p_ma : Polynomial ℕ)
    (cRaw : ∀ q : (List Bool × List Bool) × List Bool, List Bool →
      Circuit σ (p_ma.eval (undelimit (delimit q.1.2 ++ undelimit q.2)).length +
        (undelimit (delimit q.1.2 ++ undelimit q.2)).length + 1) 1)
    (opC : σ.Op) (fallback : ∀ k, Circuit σ k 1)
    (hfb : ∀ k, (fallback k).code = ([(opC, ([] : List ℕ))], [k]))
    (hRaw : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × List Bool) × List Bool =>
        (⟨_, cRaw p.1 p.2⟩ : Σ n, Circuit σ n 1))
      (encProd (encProd (encProd encBits encBits) encBits) encBits)
      (Circuit.encCircuit encOp 1)) :
    ComputableInPolyTime (maBucketPad C_p d_p p_ma (fun q => cRaw q (dropDelimited q.2)) fallback)
      (encProd (encProd encBits encBits) encBits) (Circuit.encCircuit encOp 1) :=
  computableInPolyTime_maBucketPad C_p d_p p_ma _ opC fallback hfb
    (hRaw.comp (show ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool => (q, dropDelimited q.2))
      (encProd (encProd encBits encBits) encBits)
      (encProd (encProd (encProd encBits encBits) encBits) encBits) by polytime))

private def cmpTwo (p : Option ℚ × Option ℚ) : Bool :=
  p.1.isSome && decide (p.1.getD 1 ≤ (1 : ℚ) / 12) &&
    p.2.isSome && decide ((5 : ℚ) / 8 ≤ p.2.getD 0)

private theorem cmpTwo_computableInPolyTime :
    ComputableInPolyTime cmpTwo
      (encProd (encOption encRat) (encOption encRat)) encBool := by
  polytime [cmpTwo]

/-- **Basis-parametric two-query sufficiency engine** (used for `P/poly`, `NCᵏ`, and `TC⁰`):
given `NEXPBoundedAcceptance ∈ DTIME(2 ^ L ^ a₀)`, an amplified `MA` circuit family `C_ma` for
`adviceDiagonal a₀`, a class-level `HasIOSubexpNondetCAPPAt I encOp P_adm`, and polynomial-time
compilers `mkBad, mkOut` satisfying the Williams Lemma 3.1 admissibility, sandwich, and completeness
properties on all bucketed arities `m ∈ [C_p * (n + 1)^d_p, C_p * (n + 2)^d_p)`, derives `False`. -/
private theorem false_of_twoQuery_ioSubexpNondetCAPP
    {σ : Signature} {I : Interpretation σ Bool} {encOp : σ.Op ↪ List Bool}
    {P_adm : ∀ m : ℕ, Circuit σ m 1 → Prop}
    {a₀ C_p d_p : ℕ} (hCp1 : 1 ≤ C_p) (hdp1 : 1 ≤ d_p)
    (hNBA_DTIME : NEXPBoundedAcceptance ∈ DTIME encNEXPBoundedAcceptanceInstance fun L =>
      2 ^ L ^ a₀)
    {q_ma p_ma : Polynomial ℕ}
    (C_ma : ∀ u : List Bool,
      Circuit Boolean.signature (p_ma.eval (undelimit u).length + (undelimit u).length + 1) 1)
    (hC_gap : ∀ x : List Bool,
      let Q := q_ma.eval x.length
      let P := p_ma.eval x.length + x.length + 1
      (adviceDiagonal a₀ x = true → ∃ y : List Bool, y.length = Q ∧
        (7 : ℚ) / 8 ≤
          ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P) ∧
      (adviceDiagonal a₀ x ≠ true → ∀ y : List Bool, y.length = Q →
        ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ P ≤
          (1 : ℚ) / 8))
    (hCAPP : HasIOSubexpNondetCAPPAt I encOp P_adm)
    (mkBad mkOut : (List Bool × List Bool) × List Bool → Σ m, Circuit σ m 1)
    (hmkBad_pt : ComputableInPolyTime mkBad
      (encProd (encProd encBits encBits) encBits) (Circuit.encCircuit encOp 1))
    (hmkOut_pt : ComputableInPolyTime mkOut
      (encProd (encProd encBits encBits) encBits) (Circuit.encCircuit encOp 1))
    {P_G : ℕ → ℕ} (hPG_pb : PolynomiallyBounded P_G)
    (N_adm : ℕ)
    (hSpec : ∀ (n m : ℕ) (adv x : List Bool),
      N_adm ≤ n → x.length = n →
      C_p * (n + 1) ^ d_p ≤ m → m < C_p * (n + 2) ^ d_p →
      undelimit adv = encNat (m - C_p * (n + 1) ^ d_p) →
      (∀ (yG : List Bool), (undelimit yG).length = q_ma.eval n →
        ∃ (hmB : (mkBad ((adv, x), yG)).1 = m) (hmO : (mkOut ((adv, x), yG)).1 = m),
          P_adm m (hmB ▸ (mkBad ((adv, x), yG)).2) ∧
          P_adm m (hmO ▸ (mkOut ((adv, x), yG)).2) ∧
          (((mkOut ((adv, x), yG)).2.satCount I : ℚ) / (2 : ℚ) ^ m ≤
            ((C_ma (delimit x ++ undelimit yG)).satCount Boolean.interpretation : ℚ) /
              (2 : ℚ) ^ (p_ma.eval n + n + 1) +
            ((mkBad ((adv, x), yG)).2.satCount I : ℚ) / (2 : ℚ) ^ m)) ∧
      (∀ (y : List Bool), y.length = q_ma.eval n →
        ∃ G : List Bool, G.length ≤ P_G n ∧
          (mkBad ((adv, x), delimit y ++ G)).2.satCount I = 0 ∧
          ((mkOut ((adv, x), delimit y ++ G)).2.satCount I : ℚ) / (2 : ℚ) ^ m =
            ((C_ma (delimit x ++ y)).satCount Boolean.interpretation : ℚ) /
              (2 : ℚ) ^ (p_ma.eval n + n + 1))) :
    False := by
  classical
  let r := 4 * d_p + 4
  obtain ⟨V, T_V, S_V, α, C₀, hVO, hα, hfreq⟩ := hCAPP r (by omega)
  let parseM := bucketParseM C_p d_p
  let mkInp (f : (List Bool × List Bool) × List Bool → Σ m, Circuit σ m 1)
      (wit : List Bool → List Bool) (q : (List Bool × List Bool) × List Bool) : NondetCAPPInput σ :=
    ⟨parseM q.1, dropDelimited q.1.1, f (q.1, undelimit q.2), wit (dropDelimited q.2)⟩
  let checkPre (q : (List Bool × List Bool) × List Bool) : Bool :=
    decide ((undelimit (undelimit q.2)).length = q_ma.eval q.1.2.length) &&
      decide ((undelimit (dropDelimited q.2)).length ≤ 2 ^ Nat.nthRoot r (parseM q.1)) &&
      decide ((dropDelimited (dropDelimited q.2)).length ≤ 2 ^ Nat.nthRoot r (parseM q.1))
  let encQ := encProd (encProd encBits encBits) encBits
  have hmU := (computableInPolyTime_bucketParseM C_p d_p).comp
    (ComputableInPolyTime.fst (encProd encBits encBits) encBits)
  have hmkPair_pt : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool =>
        (mkInp mkBad undelimit q, mkInp mkOut dropDelimited q))
      encQ (encProd (encNondetCAPPInput σ encOp) (encNondetCAPPInput σ encOp)) :=
    (encNondetCAPPInput_mk_polyTime σ encOp hmU (by polytime)
        (hmkBad_pt.comp (by polytime)) (by polytime)).prod
      (encNondetCAPPInput_mk_polyTime σ encOp hmU (by polytime)
        (hmkOut_pt.comp (by polytime)) (by polytime))
  have hcheckPre_pt : ComputableInPolyTime checkPre encQ encBool := by
    open ComputableInPolyTime in
    have h2r := binary_two_pow.comp (binary_to_unary_bounded
      (binary_nthRoot' (.const r) (unary_to_binary.comp hmU)) hmU fun _ =>
      (Nat.le_self_pow (by omega) _).trans (Nat.pow_nthRoot_le (Or.inl (by omega))))
    exact bool_and' (bool_and' (decide_eq' (by polytime) (by polytime))
      (binary_le' (unary_to_binary.comp (by polytime)) h2r))
      (binary_le' (unary_to_binary.comp (by polytime)) h2r)
  obtain ⟨T_pre, _, hTpre_pb, _, hpreO⟩ := hcheckPre_pt.exists_computableInO
  obtain ⟨T_mk, _, hTmk_pb, _, hmkO⟩ := hmkPair_pt.exists_computableInO
  obtain ⟨T_cmp, _, hTcmp_pb, _, hcmpO⟩ := cmpTwo_computableInPolyTime.exists_computableInO
  obtain ⟨C_pre, d_pre, hCpre⟩ := hTpre_pb.exists_le
  obtain ⟨C_mk, d_mk, hCmk⟩ := hTmk_pb.exists_le
  obtain ⟨C_cmp, d_cmp, hCcmp⟩ := hTcmp_pb.exists_le
  obtain ⟨C_mkL, d_mkL, hCmkL⟩ := hmkPair_pt.polyBounded_length.exists_le
  obtain ⟨C_Vlen, hCVlen⟩ := hVO.length_le_time
  have hchkO := hpreO.ite (hcmpO.comp
    (((hVO.comp (ComputableInOWithOutput.fst _ _)).prod
      (hVO.comp (ComputableInOWithOutput.snd _ _))).comp hmkO))
    (ComputableInOWithOutput.const false)
  let Pgood (m : ℕ) : Prop := ∀ c : Circuit σ m 1, P_adm m c →
    (∃ π : List Bool, π.length ≤ 2 ^ Nat.nthRoot r m ∧ (V ⟨m, α m, ⟨m, c⟩, π⟩).isSome) ∧
    ∀ π : List Bool, π.length ≤ 2 ^ Nat.nthRoot r m →
      T_V ⟨m, α m, ⟨m, c⟩, π⟩ ≤ C₀ * 2 ^ Nat.nthRoot r m + C₀ ∧
      ∀ μ : ℚ, V ⟨m, α m, ⟨m, c⟩, π⟩ = some μ → |μ - (c.satCount I : ℚ) / (2 : ℚ) ^ m| ≤ 1 / 12
  let β (n : ℕ) : List Bool :=
    if h : ∃ m, C_p * (n + 1) ^ d_p ≤ m ∧ m < C_p * (n + 2) ^ d_p ∧ Pgood m then
      delimit (encNat (Classical.choose h - C_p * (n + 1) ^ d_p)) ++ α (Classical.choose h)
    else []
  let D : ℕ := max (max d_pre d_mk) (max d_cmp d_mkL) + 1
  have hD_pos : D ≠ 0 := by omega
  have hev_b := eventually_bucket_advice_and_root_le C_p d_p (2 * D + 2) hCp1 hdp1 (by omega)
  have hβ_ev : ∀ᶠ n in atTop, (β n).length ≤ n / 4 := hev_b.mono fun n hn => by
    dsimp only [β]
    split_ifs with h
    · obtain ⟨hlo, hhi, _⟩ := Classical.choose_spec h
      have := (hn _ hlo hhi).2
      have : (α _).length ≤ Nat.nthRoot (4 * d_p + 4) (Classical.choose h) := hα _
      enc_len
    · simp
  obtain ⟨C_q, d_q, hCq_bd⟩ := polynomiallyBounded_iff_le.mp
    (by fun_prop : PolynomiallyBounded fun n => q_ma.eval n)
  obtain ⟨C_G, d_G, hCG_bd⟩ := polynomiallyBounded_iff_le.mp hPG_pb
  let P_n (n : ℕ) : ℕ := 4 * n + 8 * (C_q * (n + 1) ^ d_q) + 4 * (C_G * (n + 1) ^ d_G) + 28
  let B_V : ℕ := 8 * C_Vlen * (C₀ + 1) + 4
  let BigC : ℕ := C_pre + C_mk + 2 * C_mkL + C_cmp * B_V ^ D + 4 * C₀ + 6
  let C_step : ℕ := BigC.size + 4
  have hpoly_n_ev : ∀ᶠ n in atTop, P_n n ^ D ≤ 2 ^ (n / 4) := by
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 (PolynomiallyBounded.eventually_lt_two_pow
      (f := fun n => P_n (4 * n + 3) ^ D) (by fun_prop))
    refine (eventually_ge_atTop (4 * N1 + 4)).mono fun n hn =>
      (Nat.pow_le_pow_left (by
        have : n ≤ 4 * (n / 4) + 3 := by omega
        dsimp only [P_n]; gcongr) D).trans (hN1 (n / 4) (by omega)).le
  refine false_of_io_nondet_advice_decider_adviceDiagonal hNBA_DTIME hchkO β hβ_ev C_step ?_
  refine ((frequently_bucket_of_frequently hCp1 hdp1 (P := Pgood) hfreq).and_eventually
      (hev_b.and (hβ_ev.and (hpoly_n_ev.and (eventually_ge_atTop (max N_adm 16)))))).mono
    fun n ⟨hgood_n, hbn, hβ4, hPn, hn_big⟩ x hx_len => ?_
  set m := Classical.choose hgood_n
  obtain ⟨hm_lo, hm_hi, hm_good⟩ :
      C_p * (n + 1) ^ d_p ≤ m ∧ m < C_p * (n + 2) ^ d_p ∧ Pgood m := Classical.choose_spec hgood_n
  obtain ⟨hKroot, _⟩ := hbn m hm_lo hm_hi
  have hβ_eq : β n = delimit (encNat (m - C_p * (n + 1) ^ d_p)) ++ α m := dite_eq_left hgood_n
  have hdrop_β : dropDelimited (β n) = α m := hβ_eq ▸ dropDelimited_delimit_append _ _
  have hunf_β : undelimit (β n) = encNat (m - C_p * (n + 1) ^ d_p) :=
    hβ_eq ▸ undelimit_delimit_append _ _
  have hparse_eq : parseM (β n, x) = m := bucketParseM_eq hx_len hm_lo hm_hi hunf_β
  have hmk_eq (f : (List Bool × List Bool) × List Bool → Σ k, Circuit σ k 1)
      (wit : List Bool → List Bool) (cert : List Bool) {yG' : List Bool} (w' : List Bool)
      (hy : undelimit cert = yG') (hw : wit (dropDelimited cert) = w')
      (hm : (f ((β n, x), yG')).1 = m) :
      mkInp f wit ((β n, x), cert) = ⟨m, α m, ⟨m, hm ▸ (f ((β n, x), yG')).2⟩, w'⟩ := by
    simp only [mkInp, hparse_eq, hdrop_β, hy, hw, sigma_cast_eq _ hm]
  obtain ⟨hAdm_all, hComp_all⟩ :=
    hSpec n m (β n) x ((le_max_left _ _).trans hn_big) hx_len hm_lo hm_hi hunf_β
  constructor
  · intro hxH
    obtain ⟨y, hy_len, hgap⟩ := (hC_gap x).1 hxH
    rw [hx_len] at hy_len
    obtain ⟨G, hG_len, hbad0, hout_eq⟩ := hComp_all y hy_len
    let yG := delimit y ++ G
    obtain ⟨hmB, hmO, hPadB, hPadO, _⟩ :=
      hAdm_all yG (by simpa only [yG, undelimit_delimit_append] using hy_len)
    obtain ⟨⟨πB, hπB_len, hπB_s⟩, hallB⟩ := hm_good _ hPadB
    obtain ⟨⟨πO, hπO_len, hπO_s⟩, hallO⟩ := hm_good _ hPadO
    obtain ⟨μB, hVB_eq⟩ := Option.isSome_iff_exists.1 hπB_s
    obtain ⟨μO, hVO_eq⟩ := Option.isSome_iff_exists.1 hπO_s
    let cert : List Bool := delimit yG ++ (delimit πB ++ πO)
    have h2nrD : (2 ^ Nat.nthRoot r m) ^ D ≤ 2 ^ (n / 4) := by
      rw [← pow_mul, mul_comm (Nat.nthRoot r m) D]
      exact Nat.pow_le_pow_right Nat.two_pos ((Nat.mul_le_mul_right _ (by omega)).trans hKroot)
    have hq_len : (encQ ((β n, x), cert)).length + 1 ≤ P_n n * 2 ^ Nat.nthRoot r m := by
      simp only [encQ, length_encProd, encBits_apply, cert, yG, List.length_append,
        length_delimit, hx_len]
      dsimp only [P_n]
      nlinarith [hCq_bd n, hCG_bd n, Nat.one_le_two_pow (n := Nat.nthRoot r m),
        show 4 * (β n).length ≤ n by omega]
    have hM_pow : ((encQ ((β n, x), cert)).length + 1) ^ D ≤ 2 ^ (n / 2) :=
      ((Nat.pow_le_pow_left hq_len D).trans_eq (mul_pow _ _ D)).trans
        ((Nat.mul_le_mul hPn h2nrD).trans
          ((pow_add 2 (n / 4) (n / 4)).symm.le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))))
    have hmkB_eq := hmk_eq mkBad undelimit cert πB (undelimit_delimit_append yG _)
      (by simp only [cert, dropDelimited_delimit_append, undelimit_delimit_append]) hmB
    have hmkO_eq := hmk_eq mkOut dropDelimited cert πO (undelimit_delimit_append yG _)
      (by simp only [cert, dropDelimited_delimit_append]) hmO
    have hpre_true : checkPre ((β n, x), cert) = true := by
      simp only [checkPre, hparse_eq, cert, yG, undelimit_delimit_append,
        dropDelimited_delimit_append, Bool.and_eq_true, decide_eq_true_eq, hx_len]
      exact ⟨⟨hy_len, hπB_len⟩, hπO_len⟩
    have hq_le : (encQ ((β n, x), cert)).length ≤ 2 ^ (n / 2) :=
      (Nat.le_succ _).trans ((Nat.le_self_pow hD_pos _).trans hM_pow)
    refine ⟨cert, ((by enc_len [encQ] : cert.length ≤ _).trans hq_le).trans
      (Nat.pow_le_pow_right Nat.two_pos (by omega)), ?_, ?_⟩
    · simp only [hpre_true, ↓reduceIte, Function.comp_apply]
      rw [hmkB_eq, hmkO_eq]
      have hbd_q {f : (List Bool × List Bool) × List Bool → ℕ} {C d : ℕ}
          (hf : ∀ a, f a ≤ C * ((encQ a).length + 1) ^ d) (hd : d ≤ D) :
          f ((β n, x), cert) ≤ C * 2 ^ (n / 2) :=
        (hf _).trans (Nat.mul_le_mul_left C
          ((Nat.pow_le_pow_right (Nat.succ_pos _) hd).trans hM_pow))
      have hTpre_le := hbd_q hCpre (by omega)
      have hTmk_le := hbd_q hCmk (by omega)
      have hpair_le := hbd_q hCmkL (by omega)
      rw [hmkB_eq, hmkO_eq] at hpair_le
      have h2nr2 : 2 ^ Nat.nthRoot r m ≤ 2 ^ (n / 2) :=
        ((Nat.le_self_pow hD_pos _).trans h2nrD).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
      have h1nr : 1 ≤ 2 ^ Nat.nthRoot r m := Nat.one_le_two_pow
      have hV_bd (inp : NondetCAPPInput σ) (hT : T_V inp ≤ C₀ * 2 ^ Nat.nthRoot r m + C₀) :
          T_V inp ≤ 2 * C₀ * 2 ^ (n / 2) ∧
          (encOption encRat (V inp)).length ≤ 2 * C_Vlen * (C₀ + 1) * 2 ^ Nat.nthRoot r m :=
        ⟨by nlinarith only [hT, h2nr2, h1nr],
          (hCVlen inp).trans ((Nat.mul_le_mul_left C_Vlen
            (show T_V inp + 1 ≤ 2 * (C₀ + 1) * 2 ^ Nat.nthRoot r m by
              nlinarith only [hT, h1nr])).trans_eq (by ring))⟩
      obtain ⟨hTVB_le, hlenB⟩ := hV_bd _ (hallB πB hπB_len).1
      obtain ⟨hTVO_le, hlenO⟩ := hV_bd _ (hallO πO hπO_len).1
      have hlen_p : (encProd (encOption encRat) (encOption encRat)
          (V ⟨m, α m, ⟨m, hmB ▸ (mkBad ((β n, x), yG)).2⟩, πB⟩,
            V ⟨m, α m, ⟨m, hmO ▸ (mkOut ((β n, x), yG)).2⟩, πO⟩)).length + 1 ≤
          B_V * 2 ^ Nat.nthRoot r m := by
        rw [length_encProd]; dsimp only [B_V]; nlinarith only [hlenB, hlenO, h1nr]
      have hTcmp_le : T_cmp _ ≤ C_cmp * B_V ^ D * 2 ^ (n / 2) :=
        ((hCcmp _).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (Nat.succ_pos _)
          (by omega)).trans (Nat.pow_le_pow_left hlen_p D)))).trans
          ((by rw [mul_pow, ← mul_assoc] : C_cmp * (B_V * 2 ^ Nat.nthRoot r m) ^ D = _).le.trans
            (Nat.mul_le_mul_left _ (h2nrD.trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))))
      have hBig2 : BigC * 2 ^ (n / 2) ≤ 2 ^ (n + C_step) :=
        ((Nat.mul_le_mul_right _ (Nat.lt_size_self BigC).le).trans_eq (pow_add 2 _ _).symm).trans
          (Nat.pow_le_pow_right Nat.two_pos (by omega))
      have : 1 ≤ 2 ^ (n / 2) := Nat.one_le_two_pow
      dsimp only [BigC] at hBig2
      nlinarith only [hTpre_le, hTmk_le, hpair_le, hTVB_le, hTVO_le, hTcmp_le, hBig2, this, hq_le]
    · simp only [hpre_true, ↓reduceIte, Function.comp_apply, hmkB_eq, hmkO_eq, hVB_eq, hVO_eq,
        cmpTwo, Option.isSome_some, Option.getD_some, Bool.true_and, Bool.and_true,
        Bool.and_eq_true, decide_eq_true_eq]
      have h1 := (abs_le.1 ((hallB πB hπB_len).2 μB hVB_eq)).2
      have h2 := (abs_le.1 ((hallO πO hπO_len).2 μO hVO_eq)).1
      rw [satCount_cast I _ hmB, hbad0, Nat.cast_zero, zero_div, sub_zero] at h1
      rw [satCount_cast I _ hmO, hout_eq, ← hx_len] at h2
      exact ⟨by linarith, by linarith⟩
  · intro cert hchk
    by_contra hxnot
    split_ifs at hchk with hpre
    simp only [checkPre, hparse_eq, Bool.and_eq_true, decide_eq_true_eq] at hpre
    obtain ⟨⟨hy_len, hπB_len⟩, hπO_len⟩ := hpre
    obtain ⟨hmB, hmO, hPadB, hPadO, hsand⟩ := hAdm_all (undelimit cert) (hx_len ▸ hy_len)
    simp only [Function.comp_apply, hmk_eq mkBad undelimit cert _ rfl rfl hmB,
      hmk_eq mkOut dropDelimited cert _ rfl rfl hmO, cmpTwo, Bool.and_eq_true,
      decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨hBsome, hBle⟩, hOsome⟩, hOge⟩ := hchk
    obtain ⟨μB, hVB⟩ := Option.isSome_iff_exists.1 hBsome
    obtain ⟨μO, hVO⟩ := Option.isSome_iff_exists.1 hOsome
    simp only [hVB, hVO, Option.getD_some] at hBle hOge
    have hb1 := satCount_cast I _ hmB ▸ (abs_le.1 (((hm_good _ hPadB).2 _ hπB_len).2 μB hVB)).1
    have ho2 := satCount_cast I _ hmO ▸ (abs_le.1 (((hm_good _ hPadO).2 _ hπO_len).2 μO hVO)).2
    have hgap := hx_len ▸ (hC_gap x).2 hxnot (undelimit (undelimit cert)) hy_len
    linarith

/-- **Sufficiency for `P/poly`**: infinitely-often subexponential nondeterministic `CAPP` for
polynomial-size De Morgan circuits implies `NEXP ⊄ P/poly`. -/
private theorem exists_mem_NEXP_notMem_PPoly_of_ioSubexpNondetCAPP
    (hCAPP : HasIOSubexpNondetCAPPForPPoly) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly := by
  classical
  by_contra hAll
  push Not at hAll
  obtain ⟨a₀, C_p, d_p, C_q, d_q, C_v, q_ma, p_ma, C_ma, hCp1, hdp1, hNBA_DTIME, hC_code, hC_sz,
      hCp, hCq_bd, hC_gap⟩ :=
    exists_ma_bucket_setup_of_NEXP_subset_PPoly fun L hL => mem_PPolyOn_encBits_iff.mpr (hAll L hL)
  let sz_bd (n : ℕ) : ℕ := C_v * (2 * n + 1 + C_q * (n + 1) ^ d_q + 1) ^ C_v + C_v
  obtain ⟨C_s, d_s0, hCs_bd⟩ := polynomiallyBounded_iff_le.mp
    (by fun_prop : PolynomiallyBounded sz_bd)
  let d_s := C_s.size + d_s0 + 2
  let fbF (k : ℕ) : Circuit Boolean.signature k 1 :=
    Circuit.oneGate (σ := Boolean.signature) (.const false) Fin.elim0
  let mkBad (q : (List Bool × List Bool) × List Bool) : Σ m, Circuit Boolean.signature m 1 :=
    ⟨bucketParseM C_p d_p q.1, fbF (bucketParseM C_p d_p q.1)⟩
  let mkOut := maBucketPad C_p d_p p_ma (fun q => C_ma (delimit q.1.2 ++ undelimit q.2)) fbF
  have _ := computableInPolyTime_bucketParseM C_p d_p
  have hmkBad_pt : ComputableInPolyTime mkBad
      (encProd (encProd encBits encBits) encBits) (Boolean.encCircuit 1) :=
    (show ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool =>
          (bucketParseM C_p d_p q.1, ([(Boolean.Op.const false, ([] : List ℕ))],
            [bucketParseM C_p d_p q.1])))
        (encProd (encProd encBits encBits) encBits) (encProd encUnary Boolean.encCode) by
      polytime).of_enc_eq fun q => by
      simp only [mkBad, fbF, Boolean.encCircuit_apply, Circuit.code_oneGate]
      rfl
  obtain ⟨hu_pt, hqu_pt⟩ := computableInPolyTime_maQueryArity p_ma
  have hmkOut_pt : ComputableInPolyTime mkOut
      (encProd (encProd encBits encBits) encBits) (Boolean.encCircuit 1) :=
    computableInPolyTime_maBucketPad C_p d_p p_ma (fun q => C_ma (delimit q.1.2 ++ undelimit q.2))
      (Boolean.Op.const false) fbF (fun _ => Circuit.code_oneGate _ _)
      ((hqu_pt.prod (hC_code.comp hu_pt)).of_enc_eq fun _ => by
        rw [Circuit.encCircuit_apply]
        rfl)
  refine false_of_twoQuery_ioSubexpNondetCAPP hCp1 hdp1 hNBA_DTIME C_ma hC_gap (hCAPP d_s)
    mkBad mkOut hmkBad_pt hmkOut_pt (PolynomiallyBounded.const 0) 4
    fun n m adv x hn4 hx hm_lo hm_hi hadv => ?_
  obtain ⟨hparse, hmn, hB_sz⟩ := maBucket_setup hCp1 hdp1 hC_sz hCq_bd hx hm_lo hm_hi hadv
  have hbad0 (yG : List Bool) : (mkBad ((adv, x), yG)).2.satCount Boolean.interpretation = 0 := by
    simp only [mkBad, fbF, Circuit.satCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro _ _
    simp only [Circuit.eval_oneGate, Boolean.interpretation, Bool.false_eq_true, not_false_eq_true]
  constructor
  · intro yG hyG
    obtain ⟨hmO, hO_sz, -, -⟩ := maBucketPad_spec_of_le
      (cRaw := fun q => C_ma (delimit q.1.2 ++ undelimit q.2)) (fallback := fbF) (yG := yG)
      hparse hx (hCp n) hm_lo
    have hmB : (mkBad ((adv, x), yG)).1 = m := hparse
    refine ⟨hmB, hmO, ?_, ?_, ?_⟩
    · rw [size_cast_circuit _ hmB]
      simp only [mkBad, fbF, Circuit.size_oneGate]
      exact Nat.one_le_pow _ _ (Nat.succ_pos m)
    · exact hO_sz.le.trans
        ((hB_sz (undelimit yG) hyG).trans ((hCs_bd n).trans (mul_pow_le_succ_pow (by omega) hmn)))
    · rw [hbad0, satCount_maBucketPad_div Boolean.interpretation _ fbF hparse hx (hCp n) hm_lo]
      simp only [Nat.cast_zero, zero_div, add_zero, le_rfl]
  · intro y _
    exact ⟨[], le_rfl, hbad0 _,
      satCount_maBucketPad_delimit_div Boolean.interpretation (fun x y _ => C_ma (delimit x ++ y))
        fbF hparse hx (hCp n) hm_lo⟩

/-- **Sufficiency for `NCᵏ` (`k ≥ 1`)**: infinitely-often subexponential nondeterministic `CAPP`
for `NCᵏ` circuits implies `NEXP ⊄ NCᵏ`. -/
private theorem exists_mem_NEXP_notMem_NC_of_ioSubexpNondetCAPP {k : ℕ} (hk : 1 ≤ k)
    (hCAPP : HasIOSubexpNondetCAPPForNC k) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ NC k := by
  classical
  by_contra hAll
  push Not at hAll
  obtain ⟨a₀, C_p, d_p, C_q, d_q, C_v, q_ma, p_ma, C_ma, hCp1, hdp1, hNBA_DTIME, hC_code, hC_sz,
      hCp, hCq_bd, hC_gap⟩ :=
    exists_ma_bucket_setup_of_NEXP_subset_PPoly fun L hL =>
      mem_PPolyOn_encBits_iff.mpr (NC_subset_PPoly k (hAll L hL))
  obtain ⟨cE, sE_raw, hsE_poly, hU_NC⟩ :=
    PolylogDepth.mem_iff.1 (hAll circuitEvalLanguage
      (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P))))
  obtain ⟨CE, dE, hsE_le⟩ := polynomiallyBounded_iff_le.mp hsE_poly
  let sE_fn (N : ℕ) : ℕ := CE * (N + 1) ^ dE
  let dE_fn (N : ℕ) : ℕ := cE * (Nat.log 2 N + 1) ^ k
  have hsE_mono : Monotone sE_fn := fun _ _ h => by
    dsimp only [sE_fn]
    gcongr
  have hdE_mono : Monotone dE_fn := fun _ _ h => by
    dsimp only [dE_fn]
    gcongr
  have hEval (N : ℕ) : ∃ U : Circuit Boolean.signature N 1,
      U.Computes Boolean.interpretation (single (circuitEvalLanguage.slice N)) ∧
      U.size ≤ sE_fn N ∧ U.depth ≤ dE_fn N := by
    obtain ⟨U, hUc, hUd, hUs⟩ := hU_NC N
    exact ⟨U, hUc, hUs.trans (hsE_le N), hUd⟩
  let S_B (n : ℕ) : ℕ := C_v * (2 * n + 1 + C_q * (n + 1) ^ d_q + 1) ^ C_v + C_v
  let P_bd (n : ℕ) : ℕ := C_p * (n + 1) ^ d_p
  let N_max (n : ℕ) : ℕ := P_bd n + 124 * (S_B n + 1) * (P_bd n + S_B n + 2)
  let sE_bd (n : ℕ) : ℕ := S_B n * (sE_fn (N_max n) + 2)
  obtain ⟨eN, heN⟩ := PolynomiallyBounded.exists_clog_le_mul_log
    (by fun_prop : PolynomiallyBounded fun n => N_max n + 1)
  let cE_tot : ℕ := cE * (eN + 1) ^ k + 1
  let dE_bd (n : ℕ) : ℕ := cE_tot * (Nat.log 2 n + 1) ^ k
  obtain ⟨eB, heB⟩ := PolynomiallyBounded.exists_clog_le_mul_log
    (by fun_prop : PolynomiallyBounded S_B)
  let c_d_tot : ℕ := cE_tot + eB + 6
  let tot_sz (n : ℕ) : ℕ := sE_bd n + 8 * S_B n + 2
  obtain ⟨C_sz, d_sz0, hCsz⟩ := polynomiallyBounded_iff_le.mp
    (by fun_prop : PolynomiallyBounded tot_sz)
  let d_s := C_sz.size + d_sz0 + 2
  let fb (b : Bool) (m : ℕ) : Circuit Boolean.signature m 1 :=
    Circuit.oneGate (σ := Boolean.signature) (.const b) Fin.elim0
  let mkBad := maBucketPad C_p d_p p_ma (fun q => verifyCircuitBM
    (C_ma (delimit q.1.2 ++ undelimit q.2)) (sE_bd q.1.2.length) (dE_bd q.1.2.length)
    (dropDelimited q.2)) (fb true)
  let mkOut := maBucketPad C_p d_p p_ma (fun q => outputCircuitBM
    (C_ma (delimit q.1.2 ++ undelimit q.2)) (sE_bd q.1.2.length) (dE_bd q.1.2.length)
    (dropDelimited q.2)) (fb false)
  have hsE_pt : ComputableInPolyTime sE_bd encUnary encUnary := by
    dsimp only [sE_bd, sE_fn, N_max, P_bd, S_B]
    fun_prop
  have hdE_pt : ComputableInPolyTime dE_bd encUnary encUnary := by polytime [dE_bd]
  obtain ⟨hu_pt, hqu_pt⟩ := computableInPolyTime_maQueryArity p_ma
  let encQ := encProd (encProd encBits encBits) encBits
  have hxLen_pt : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => q.1.2.length)
      encQ encUnary := by polytime
  have hmkB_pt := computableInPolyTime_maBucketPad_dropDelimited C_p d_p p_ma
    (fun q g => verifyCircuitBM (C_ma (delimit q.1.2 ++ undelimit q.2))
      (sE_bd q.1.2.length) (dE_bd q.1.2.length) g)
    (Boolean.Op.const true) (fb true) (fun _ => Circuit.code_oneGate _ _)
    (computableInPolyTime_verifyCircuitBM
      (fun q : (List Bool × List Bool) × List Bool => C_ma (delimit q.1.2 ++ undelimit q.2))
      hqu_pt (hC_code.comp hu_pt) (hsE_pt.comp hxLen_pt) (hdE_pt.comp hxLen_pt))
  have hmkO_pt := computableInPolyTime_maBucketPad_dropDelimited C_p d_p p_ma
    (fun q g => outputCircuitBM (C_ma (delimit q.1.2 ++ undelimit q.2))
      (sE_bd q.1.2.length) (dE_bd q.1.2.length) g)
    (Boolean.Op.const false) (fb false) (fun _ => Circuit.code_oneGate _ _)
    (computableInPolyTime_outputCircuitBM
      (fun q : (List Bool × List Bool) × List Bool => C_ma (delimit q.1.2 ++ undelimit q.2))
      hqu_pt (hC_code.comp hu_pt) (hsE_pt.comp hxLen_pt) (hdE_pt.comp hxLen_pt))
  let L_E (n : ℕ) : ℕ :=
    2 * sE_bd n * (23 + 8 * (P_bd n + sE_bd n)) + 1 + S_B n * (2 * (P_bd n + sE_bd n) + 1)
  let P_G (n : ℕ) : ℕ := 2 * L_E n + 1
  refine false_of_twoQuery_ioSubexpNondetCAPP hCp1 hdp1 hNBA_DTIME C_ma hC_gap
    (hCAPP d_s c_d_tot) mkBad mkOut hmkB_pt hmkO_pt
    (by fun_prop : PolynomiallyBounded P_G) 4 fun n m adv x hn4 hx hm_lo hm_hi hadv => ?_
  obtain ⟨hparse, hmn, hB_sz⟩ := maBucket_setup hCp1 hdp1 hC_sz hCq_bd hx hm_lo hm_hi hadv
  have htot_le : tot_sz n ≤ (m + 1) ^ d_s := (hCsz n).trans (mul_pow_le_succ_pow (by omega) hmn)
  constructor
  · intro yG hyG
    obtain ⟨hmB, hB_sz', hB_dep', -⟩ := maBucketPad_spec_of_le
      (cRaw := fun q => verifyCircuitBM (C_ma (delimit q.1.2 ++ undelimit q.2))
        (sE_bd q.1.2.length) (dE_bd q.1.2.length) (dropDelimited q.2))
      (fallback := fb true) (yG := yG) hparse hx (hCp n) hm_lo
    obtain ⟨hmO, hO_sz', hO_dep', -⟩ := maBucketPad_spec_of_le
      (cRaw := fun q => outputCircuitBM (C_ma (delimit q.1.2 ++ undelimit q.2))
        (sE_bd q.1.2.length) (dE_bd q.1.2.length) (dropDelimited q.2))
      (fallback := fb false) (yG := yG) hparse hx (hCp n) hm_lo
    have hlog_nm : Nat.log 2 n + 1 ≤ Nat.log 2 m + 1 :=
      Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have hdep_base : dE_bd n + eB * (Nat.log 2 n + 1) + 6 ≤ c_d_tot * (Nat.log 2 m + 1) ^ k := by
      have h1pow : 1 ≤ (Nat.log 2 m + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpow_le : (Nat.log 2 n + 1) ^ k ≤ (Nat.log 2 m + 1) ^ k := Nat.pow_le_pow_left hlog_nm k
      have hlog1 : Nat.log 2 n + 1 ≤ (Nat.log 2 m + 1) ^ k :=
        hlog_nm.trans (Nat.le_self_pow (by omega) _)
      dsimp only [dE_bd, c_d_tot]; nlinarith only [h1pow, hpow_le, hlog1]
    have hcl := (Nat.clog_mono_right 2 (hB_sz (undelimit yG) hyG)).trans (heB n)
    have hBs := hB_sz (undelimit yG) hyG
    dsimp only at hB_sz' hB_dep' hO_sz' hO_dep'
    rw [hx] at hB_sz' hB_dep' hO_sz' hO_dep'
    dsimp only [mkBad, mkOut]
    refine ⟨hmB, hmO, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · have := size_verifyCircuitBM_le (C_ma (delimit x ++ undelimit yG)) (sE_bd n) (dE_bd n)
        (dropDelimited yG)
      dsimp only [tot_sz, S_B] at htot_le; omega
    · have := depth_verifyCircuitBM_le (C_ma (delimit x ++ undelimit yG)) (sE_bd n) (dE_bd n)
        (dropDelimited yG)
      omega
    · have := size_outputCircuitBM_le (C_ma (delimit x ++ undelimit yG)) (sE_bd n) (dE_bd n)
        (dropDelimited yG)
      dsimp only [tot_sz] at htot_le; omega
    · have := depth_outputCircuitBM_le (C_ma (delimit x ++ undelimit yG)) (sE_bd n) (dE_bd n)
        (dropDelimited yG)
      omega
    · rw [satCount_maBucketPad_div Boolean.interpretation _ (fb true) hparse hx (hCp n) hm_lo,
        satCount_maBucketPad_div Boolean.interpretation _ (fb false) hparse hx (hCp n) hm_lo,
        ← add_div]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast satCount_outputCircuitBM_le_add_verifyCircuitBM _ _ _ _) (by positivity)
  · intro y hy_n
    let B := C_ma (delimit x ++ y)
    have hB_size : B.size ≤ S_B n := hB_sz y hy_n
    have hP_le : p_ma.eval (undelimit (delimit x ++ y)).length +
        (undelimit (delimit x ++ y)).length + 1 ≤ P_bd n := by
      simpa only [undelimit_delimit_append, hx] using hCp n
    obtain ⟨E, hE_eval, hE_sz, hE_dep, hE_len⟩ :=
      exists_wireEvaluatorBM_of_evalCircuits hsE_mono hdE_mono hEval B
    have hN_le : (p_ma.eval (undelimit (delimit x ++ y)).length +
          (undelimit (delimit x ++ y)).length + 1) + 124 * (B.size + 1) *
          ((p_ma.eval (undelimit (delimit x ++ y)).length +
            (undelimit (delimit x ++ y)).length + 1) + B.size + 2) ≤ N_max n := by
      dsimp only [N_max]; gcongr
    have hSE_le : B.size * (sE_fn _ + 2) ≤ sE_bd n :=
      Nat.mul_le_mul hB_size (Nat.add_le_add_right (hsE_mono hN_le) 2)
    have hE_dep' : E.depth ≤ dE_bd n := by
      have hlog : Nat.log 2 (N_max n) + 1 ≤ (eN + 1) * (Nat.log 2 n + 1) := by
        have h1 : Nat.log 2 (N_max n) ≤ Nat.clog 2 (N_max n + 1) :=
          (Nat.log_mono_right (Nat.le_succ (N_max n))).trans (Nat.log_le_clog 2 _)
        have h2 := heN n
        rw [Nat.add_mul, one_mul]; omega
      have hpow := (Nat.pow_le_pow_left hlog k).trans_eq (Nat.mul_pow _ _ k)
      have hhd := hE_dep.trans (Nat.add_le_add_right (hdE_mono hN_le) 1)
      dsimp only [dE_bd, cE_tot, dE_fn] at hhd ⊢
      nlinarith only [hhd, hpow, Nat.one_le_pow k (Nat.log 2 n + 1) (Nat.succ_pos _)]
    have hE_len' : (Boolean.encCode E.code).length ≤ L_E n := hE_len.trans (by
      dsimp only [L_E]; gcongr)
    let G := delimit (Boolean.encCode E.code)
    have hdec : decodeWireEvalBM _ B.size (sE_bd n) (dE_bd n) G = some E := by
      simpa only [G, List.append_nil] using
        decodeWireEvalBM_frame_append E (hE_sz.trans hSE_le) hE_dep' []
    refine ⟨G, by enc_len [G, P_G] at hE_len' ⊢, ?_, ?_⟩
    · exact satCount_maBucketPad_delimit_eq_zero Boolean.interpretation
        (fun x y g => verifyCircuitBM (C_ma (delimit x ++ y)) (sE_bd x.length) (dE_bd x.length) g)
        (fb true) hparse hx (hCp n) hm_lo (by
        rw [hx]
        exact satCount_verifyCircuitBM_eq_zero_of_decode B hdec hE_eval)
    · rw [satCount_maBucketPad_delimit_div Boolean.interpretation
        (fun x y g => outputCircuitBM (C_ma (delimit x ++ y)) (sE_bd x.length) (dE_bd x.length) g)
        (fb false) hparse hx (hCp n) hm_lo, hx,
        satCount_outputCircuitBM_eq_of_decode B hdec hE_eval]

/-! #### `TC⁰` Lemma 3.1 guarded decoding and sufficiency -/

/-- Transparent local decoder for framed `Unbounded.extSignature` wire-evaluator codes. -/
private def decodeExtWireEvalLocal (q s : ℕ) (u : List Bool) :
    Option (Circuit Unbounded.extSignature q s) :=
  let code := Unbounded.decExtCode.decode (undelimit u)
  if Circuit.encCode Unbounded.encExtOp code = undelimit u then
    Circuit.ofCode (σ := Unbounded.extSignature) q s code
  else none

private theorem decodeExtWireEvalLocal_frame_append {q s : ℕ}
    (E : Circuit Unbounded.extSignature q s) (pad : List Bool) :
    decodeExtWireEvalLocal q s (delimit (Circuit.encCode Unbounded.encExtOp E.code) ++ pad) =
      some E := by
  simp only [decodeExtWireEvalLocal, undelimit_delimit_append, Unbounded.decExtCode.decode_enc,
    ↓reduceIte, Circuit.ofCode_code]

/-- Size- and fan-in-guarded decoder for an `Unbounded.extSignature` wire-evaluator. -/
private def decodeExtWireEvalSzFan (q s sE fE : ℕ) (u : List Bool) :
    Option (Circuit Unbounded.extSignature q s) :=
  match decodeExtWireEvalLocal q s u with
  | some E =>
    if E.size ≤ sE ∧ E.code.1.all (fun g => decide (g.2.length ≤ fE)) then some E
    else none
  | none => none

private def constTrueExtLocal (q : ℕ) : Circuit Unbounded.extSignature q 1 :=
  Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.and 0)) Fin.elim0

private def constFalseExtLocal (q : ℕ) : Circuit Unbounded.extSignature q 1 :=
  Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or 0)) Fin.elim0

private theorem fanInAtMost_of_code_all_le {q s fE : ℕ}
    (E : Circuit Unbounded.extSignature q s)
    (hall : E.code.1.all (fun g => decide (g.2.length ≤ fE)) = true) :
    E.FanInAtMost fE := by
  refine Program.fanInAtMost_iff.2 fun k => ?_
  have hmem : (E.program.lines k).code ∈ E.code.1 := by
    have hk : k.val < E.code.1.length := by rw [Circuit.length_code_fst]; exact k.isLt
    have hget : E.code.1[k.val]'hk = (E.program.lines k).code := by
      change E.program.code[k.val]'(by rw [Program.length_code]; exact k.isLt) = _
      simp only [Program.code_eq_ofFn_lines, List.getElem_ofFn]
    rw [← hget]; exact List.getElem_mem hk
  have hlen : ((E.program.lines k).code.2).length ≤ fE :=
    of_decide_eq_true (List.all_eq_true.1 hall _ hmem)
  simpa only [Line.code, List.length_ofFn] using hlen

private theorem code_all_le_of_fanInAtMost {q s fE : ℕ}
    (E : Circuit Unbounded.extSignature q s) (hfan : E.FanInAtMost fE) :
    E.code.1.all (fun g => decide (g.2.length ≤ fE)) = true := by
  refine List.all_eq_true.2 fun g hg => decide_eq_true ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  have hi' : i < E.size := by rwa [Circuit.length_code_fst] at hi
  have hget : E.code.1[i]'hi = (E.program.lines ⟨i, hi'⟩).code := by
    change E.program.code[i]'(by rw [Program.length_code]; exact hi') = _
    simp only [Program.code_eq_ofFn_lines, List.getElem_ofFn]
  rw [hget]
  simpa only [Line.code, List.length_ofFn] using Program.fanInAtMost_iff.1 hfan ⟨i, hi'⟩

private def verifyExtCert {q : ℕ} (Q : Circuit Boolean.signature q 1) (sE d_tot fE : ℕ)
    (u : List Bool) : Circuit Unbounded.extSignature q 1 :=
  match decodeExtWireEvalSzFan q Q.size sE fE u with
  | some E =>
    let V := verifyDeMorganExt Q E
    let O := extractOutput0Ext Q E
    if V.depth ≤ d_tot ∧ O.depth ≤ d_tot then V else constTrueExtLocal q
  | none => constTrueExtLocal q

private def outputExtCert {q : ℕ} (Q : Circuit Boolean.signature q 1) (sE d_tot fE : ℕ)
    (u : List Bool) : Circuit Unbounded.extSignature q 1 :=
  match decodeExtWireEvalSzFan q Q.size sE fE u with
  | some E =>
    let V := verifyDeMorganExt Q E
    let O := extractOutput0Ext Q E
    if V.depth ≤ d_tot ∧ O.depth ≤ d_tot then O else constFalseExtLocal q
  | none => constFalseExtLocal q

private theorem verifyExtCert_outputExtCert_props {q : ℕ} (Q : Circuit Boolean.signature q 1)
    {sE d_tot fE : ℕ} (hd : 1 ≤ d_tot) (u : List Bool) :
    (verifyExtCert Q sE d_tot fE u).size ≤ sE + 8 * Q.size + 1 ∧
    (verifyExtCert Q sE d_tot fE u).depth ≤ d_tot ∧
    (verifyExtCert Q sE d_tot fE u).FanInAtMost (max fE (max Q.size 3)) ∧
    (outputExtCert Q sE d_tot fE u).size ≤ sE + 1 ∧
    (outputExtCert Q sE d_tot fE u).depth ≤ d_tot ∧
    (outputExtCert Q sE d_tot fE u).FanInAtMost fE ∧
    (outputExtCert Q sE d_tot fE u).satCount (Unbounded.extInterpretation majority) ≤
      Q.satCount Boolean.interpretation +
        (verifyExtCert Q sE d_tot fE u).satCount (Unbounded.extInterpretation majority) := by
  have hfb :
      (constTrueExtLocal q).size ≤ sE + 8 * Q.size + 1 ∧
      (constTrueExtLocal q).depth ≤ d_tot ∧
      (constTrueExtLocal q).FanInAtMost (max fE (max Q.size 3)) ∧
      (constFalseExtLocal q).size ≤ sE + 1 ∧
      (constFalseExtLocal q).depth ≤ d_tot ∧
      (constFalseExtLocal q).FanInAtMost fE ∧
      (constFalseExtLocal q).satCount (Unbounded.extInterpretation majority) ≤
        Q.satCount Boolean.interpretation +
          (constTrueExtLocal q).satCount (Unbounded.extInterpretation majority) := by
    have hcF_sc : (constFalseExtLocal q).satCount (Unbounded.extInterpretation majority) = 0 := by
      rw [Circuit.satCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro idx _
      simp [constFalseExtLocal, Circuit.eval_oneGate, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_or]
    refine ⟨by simp [constTrueExtLocal], by simpa [constTrueExtLocal] using hd,
      Program.fanInAtMost_iff.2 fun k => (Fin.eq_zero k).symm ▸ Nat.zero_le _,
      by simp [constFalseExtLocal], by simpa [constFalseExtLocal] using hd,
      Program.fanInAtMost_iff.2 fun k => (Fin.eq_zero k).symm ▸ Nat.zero_le _,
      hcF_sc.symm ▸ Nat.zero_le _⟩
  unfold verifyExtCert outputExtCert
  cases hdec : decodeExtWireEvalSzFan q Q.size sE fE u with
  | none => exact hfb
  | some E =>
    dsimp only
    have hE_ok : E.size ≤ sE ∧ E.code.1.all (fun g => decide (g.2.length ≤ fE)) = true := by
      unfold decodeExtWireEvalSzFan at hdec
      cases hraw : decodeExtWireEvalLocal q Q.size u with
      | none => simp [hraw] at hdec
      | some E' =>
        simp only [hraw] at hdec
        split_ifs at hdec with hcond
        · obtain rfl := Option.some.inj hdec; exact hcond
    have hEfan : E.FanInAtMost fE := fanInAtMost_of_code_all_le E hE_ok.2
    split_ifs with hdep
    · exact ⟨(size_verifyDeMorganExt_le Q E).trans (by omega), hdep.1,
        fanInAtMost_verifyDeMorganExt Q E hEfan,
        (size_extractOutput0Ext Q E).le.trans (by omega), hdep.2,
        fanInAtMost_extractOutput0Ext Q E hEfan,
        satCount_extractOutput0Ext_le_add_verifyDeMorganExt majority Q E⟩
    · exact hfb

private theorem computableInPolyTime_verifyExtCert_and_outputExtCert
    {α : Type} {enc : α ↪ List Bool} {q sE fE : α → ℕ}
    (Q : ∀ a, Circuit Boolean.signature (q a) 1) (d_tot : ℕ)
    (hq : ComputableInPolyTime q enc encUnary)
    (hQ : ComputableInPolyTime (fun a => (Q a).code) enc Boolean.encCode)
    (hsE : ComputableInPolyTime sE enc encUnary)
    (hfE : ComputableInPolyTime fE enc encUnary) :
    ComputableInPolyTime
      (fun p : α × List Bool =>
        (⟨q p.1, verifyExtCert (Q p.1) (sE p.1) d_tot (fE p.1) p.2⟩ :
          Σ n, Circuit Unbounded.extSignature n 1))
      (encProd enc encBits) (Unbounded.encExtCircuit 1) ∧
    ComputableInPolyTime
      (fun p : α × List Bool =>
        (⟨q p.1, outputExtCert (Q p.1) (sE p.1) d_tot (fE p.1) p.2⟩ :
          Σ n, Circuit Unbounded.extSignature n 1))
      (encProd enc encBits) (Unbounded.encExtCircuit 1) := by
  open ComputableInPolyTime in
  let P := α × List Bool
  let encP := encProd enc encBits
  let encC := Circuit.encCode Unbounded.encExtOp
  let encCirc := Unbounded.encExtCircuit 1
  let codeE (p : P) := Unbounded.decExtCode.decode (undelimit p.2)
  have hcE : ComputableInPolyTime codeE encP encC :=
    Unbounded.decExtCode.computableInPolyTime.comp (by polytime)
  have _ : ComputableInPolyTime (fun p : P => Circuit.encCode Unbounded.encExtOp (codeE p))
      encP encBits := hcE.of_enc_eq fun _ => rfl
  have _ := Circuits.computableInPolyTime_codeCheck Unbounded.computableInPolyTime_extArity
    (by polytime : ComputableInPolyTime (fun p : P => q p.1) encP encUnary) hcE.fst'
  have hQ' : ComputableInPolyTime (fun p : P => (Q p.1).code) encP Boolean.encCode :=
    hQ.comp (fst enc encBits)
  have _ : ComputableInPolyTime (fun p : P => (Q p.1).size) encP encUnary :=
    (show ComputableInPolyTime (fun p : P => (Q p.1).code.1.length) encP encUnary by
      polytime).of_enc_eq fun p => congrArg encUnary (Circuit.length_code_fst (Q p.1)).symm
  have _ : ComputableInPolyTime (fun p : P => (codeE p).2.all (· < q p.1 + (codeE p).1.length))
      encP encBool := allWithInput hcE.snd' (binary_lt' (by polytime) (by polytime))
  have _ : ComputableInPolyTime (fun p : P =>
      verifyDeMorganExtCode (q p.1) (Q p.1).code.1 (codeE p)) encP encC :=
    computableInPolyTime_verifyDeMorganExtCode.comp
      (show ComputableInPolyTime (fun p : P => (q p.1, (Q p.1).code.1, codeE p)) encP
        (encProd encUnary (encProd (encList Boolean.encGate) encC)) by polytime)
  have _ : ComputableInPolyTime (fun p : P =>
      extractOutput0ExtCode (q p.1) (Q p.1).code.2 (codeE p)) encP encC :=
    computableInPolyTime_extractOutput0ExtCode.comp
      (show ComputableInPolyTime (fun p : P => (q p.1, (Q p.1).code.2, codeE p)) encP
        (encProd encUnary (encProd (encList encNat) encC)) by polytime)
  let rawVO (p : P) : Option ((Σ n, Circuit Unbounded.extSignature n 1) ×
      (Σ n, Circuit Unbounded.extSignature n 1)) :=
    (decodeExtWireEvalSzFan (q p.1) (Q p.1).size (sE p.1) (fE p.1) p.2).map fun E =>
      (⟨q p.1, verifyDeMorganExt (Q p.1) E⟩, ⟨q p.1, extractOutput0Ext (Q p.1) E⟩)
  have hrawVO : ComputableInPolyTime rawVO encP (encOption (encProd encCirc encCirc)) := by
    refine (show ComputableInPolyTime (fun p : P =>
        if decide (Circuit.encCode Unbounded.encExtOp (codeE p) = undelimit p.2) &&
            (codeCheck Unbounded.extSignature (q p.1) (codeE p).1 &&
              decide ((codeE p).2.length = (Q p.1).size) &&
              (codeE p).2.all (· < q p.1 + (codeE p).1.length)) &&
            (decide ((codeE p).1.length ≤ sE p.1) &&
              (codeE p).1.all fun g => decide (g.2.length ≤ fE p.1)) then
          some ((q p.1, verifyDeMorganExtCode (q p.1) (Q p.1).code.1 (codeE p)),
            (q p.1, extractOutput0ExtCode (q p.1) (Q p.1).code.2 (codeE p)))
        else none)
        encP (encOption (encProd (encProd encUnary encC) (encProd encUnary encC))) by
      polytime).of_enc_eq fun p => ?_
    dsimp only [rawVO, decodeExtWireEvalSzFan, decodeExtWireEvalLocal, codeE]
    by_cases hcan :
        Circuit.encCode Unbounded.encExtOp (Unbounded.decExtCode.decode (undelimit p.2)) =
        undelimit p.2
    · have hE_eq : (codeCheck Unbounded.extSignature (q p.1)
            (Unbounded.decExtCode.decode (undelimit p.2)).1 &&
          decide ((Unbounded.decExtCode.decode (undelimit p.2)).2.length = (Q p.1).size) &&
          (Unbounded.decExtCode.decode (undelimit p.2)).2.all
            (· < q p.1 + (Unbounded.decExtCode.decode (undelimit p.2)).1.length)) =
          (Circuit.ofCode (σ := Unbounded.extSignature) (q p.1) (Q p.1).size
            (Unbounded.decExtCode.decode (undelimit p.2))).isSome := by
        rw [Bool.eq_iff_iff, Circuit.isSome_ofCode_iff, Bool.and_eq_true, Bool.and_eq_true,
          codeCheck_eq_true_iff, decide_eq_true_eq, List.all_eq_true]
        simp only [decide_eq_true_eq, and_assoc]
      simp only [hcan, decide_true, Bool.true_and, ↓reduceIte, hE_eq]
      rcases hE : Circuit.ofCode (σ := Unbounded.extSignature) (q p.1) (Q p.1).size
          (Unbounded.decExtCode.decode (undelimit p.2)) with _ | E
      · simp
      · have hcEq := Circuit.code_of_ofCode_eq_some hE
        simp only [Option.isSome_some, Bool.true_and, ← hcEq, Circuit.length_code_fst E,
          Bool.and_eq_true, decide_eq_true_eq]
        split_ifs <;>
          simp [encCirc, Unbounded.encExtCircuit, Circuit.encCircuit_apply, encC,
            code_verifyDeMorganExt, code_extractOutput0Ext]
    · simp only [hcan, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.map_none]
      rfl
  let C1 := Σ n, Circuit Unbounded.extSignature n 1
  have hdep : ComputableInPolyTime (fun c : C1 => c.2.depth) encCirc encUnary :=
    Circuit.computableInPolyTime_circuitDepth (σ := Unbounded.extSignature) Unbounded.encExtOp 1
  have hpick (pick : C1 × C1 → C1)
      (hproj : ComputableInPolyTime (fun s : P × (C1 × C1) => pick s.2)
        (encProd encP (encProd encCirc encCirc)) encCirc)
      (op : Unbounded.ExtOp) (fb : ∀ k, Circuit Unbounded.extSignature k 1)
      (hfb : ∀ k, (fb k).code = ([(op, ([] : List ℕ))], [k])) :
      ComputableInPolyTime
        (fun p : P => match decodeExtWireEvalSzFan (q p.1) (Q p.1).size (sE p.1) (fE p.1) p.2 with
          | some E =>
            let V := verifyDeMorganExt (Q p.1) E
            let O := extractOutput0Ext (Q p.1) E
            if V.depth ≤ d_tot ∧ O.depth ≤ d_tot then pick (⟨q p.1, V⟩, ⟨q p.1, O⟩)
            else ⟨q p.1, fb (q p.1)⟩
          | none => ⟨q p.1, fb (q p.1)⟩) encP encCirc := by
    let encS := encProd encP (encProd encCirc encCirc)
    have hfb_pt : ComputableInPolyTime (fun p : P => (⟨q p.1, fb (q p.1)⟩ : C1)) encP encCirc :=
      (show ComputableInPolyTime (fun p : P => (q p.1, ([(op, ([] : List ℕ))], [q p.1])))
        encP (encProd encUnary encC) by polytime).of_enc_eq fun p => by
        simp only [encCirc, Unbounded.encExtCircuit, Circuit.encCircuit_apply, hfb, encC]
    have _ : ComputableInPolyTime (fun s : P × (C1 × C1) => s.2.1.2.depth) encS encUnary :=
      hdep.comp (show ComputableInPolyTime (fun s : P × (C1 × C1) => s.2.1) encS encCirc by
        polytime)
    have _ : ComputableInPolyTime (fun s : P × (C1 × C1) => s.2.2.2.depth) encS encUnary :=
      hdep.comp (show ComputableInPolyTime (fun s : P × (C1 × C1) => s.2.2) encS encCirc by
        polytime)
    have hbody : ComputableInPolyTime (fun s : P × (C1 × C1) =>
        if decide (s.2.1.2.depth ≤ d_tot) && decide (s.2.2.2.depth ≤ d_tot) then pick s.2
        else ⟨q s.1.1, fb (q s.1.1)⟩) encS encCirc := by
      polytime
    refine (hrawVO.optionElimWithInput
        (body := fun p vo =>
          if decide (vo.1.2.depth ≤ d_tot) && decide (vo.2.2.depth ≤ d_tot) then pick vo
          else ⟨q p.1, fb (q p.1)⟩)
        hfb_pt hbody).of_enc_eq fun p => congrArg encCirc ?_
    dsimp only [rawVO]
    cases decodeExtWireEvalSzFan (q p.1) (Q p.1).size (sE p.1) (fE p.1) p.2 with
    | none => rfl
    | some E => simp only [Option.map_some, Option.elim_some, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨(hpick Prod.fst (by polytime) (.ac (.and 0)) constTrueExtLocal
      fun _ => by simp [constTrueExtLocal, Circuit.code_oneGate]).of_enc_eq fun p =>
        congrArg encCirc <| by
          dsimp only [verifyExtCert]
          cases decodeExtWireEvalSzFan _ _ _ _ _ with
          | none => rfl
          | some _ => dsimp only; split_ifs <;> rfl,
    (hpick Prod.snd (by polytime) (.ac (.or 0)) constFalseExtLocal
      fun _ => by simp [constFalseExtLocal, Circuit.code_oneGate]).of_enc_eq fun p =>
        congrArg encCirc <| by
          dsimp only [outputExtCert]
          cases decodeExtWireEvalSzFan _ _ _ _ _ with
          | none => rfl
          | some _ => dsimp only; split_ifs <;> rfl⟩

/-- **Sufficiency for `TC⁰`**: infinitely-often subexponential nondeterministic `CAPP` for
Muroga-normalized `TC⁰` circuits implies `NEXP ⊄ TC⁰`. -/
private theorem exists_mem_NEXP_notMem_TC0_of_ioSubexpNondetCAPP
    (hCAPP : HasIOSubexpNondetCAPPForTC0) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ TC0 := by
  classical
  by_contra hAll
  push Not at hAll
  obtain ⟨a₀, C_p, d_p, C_q, d_q, C_v, q_ma, p_ma, C_ma, hCp1, hdp1, hNBA_DTIME, hC_code, hC_sz,
      hCp, hCq_bd, hC_gap⟩ :=
    exists_ma_bucket_setup_of_NEXP_subset_PPoly fun L hL =>
      mem_PPolyOn_encBits_iff.mpr (NC_subset_PPoly 1 (TC0_subset_NC_one (hAll L hL)))
  obtain ⟨d₀, cE, kE, hWE⟩ := exists_wireEvaluatorExt_of_circuitEval_mem_TC0
    (hAll circuitEvalLanguage
      (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P))))
  let S_B (n : ℕ) : ℕ := C_v * (2 * n + 1 + C_q * (n + 1) ^ d_q + 1) ^ C_v + C_v
  let P_bd (n : ℕ) : ℕ := C_p * (n + 1) ^ d_p
  let sE_bd (n : ℕ) : ℕ := cE * (P_bd n + S_B n + 1) ^ kE
  let d_tot : ℕ := d₀ + 5
  let P_G (n : ℕ) : ℕ := 2 * sE_bd n + 1
  let tot_bd (n : ℕ) : ℕ := sE_bd n + 8 * S_B n + 4
  obtain ⟨C_sz, d_sz0, hCsz⟩ := polynomiallyBounded_iff_le.mp
    (by fun_prop : PolynomiallyBounded tot_bd)
  let d_s : ℕ := C_sz.size + d_sz0 + 2
  let mkBad := maBucketPad C_p d_p p_ma (fun q => verifyExtCert
    (C_ma (delimit q.1.2 ++ undelimit q.2)) (sE_bd q.1.2.length) d_tot (sE_bd q.1.2.length)
    (dropDelimited q.2)) constTrueExtLocal
  let mkOut := maBucketPad C_p d_p p_ma (fun q => outputExtCert
    (C_ma (delimit q.1.2 ++ undelimit q.2)) (sE_bd q.1.2.length) d_tot (sE_bd q.1.2.length)
    (dropDelimited q.2)) constFalseExtLocal
  have _ : ComputableInPolyTime sE_bd encUnary encUnary := by
    dsimp only [sE_bd, P_bd, S_B]; fun_prop
  obtain ⟨hu_pt, hqu_pt⟩ := computableInPolyTime_maQueryArity p_ma
  let encQ := encProd (encProd encBits encBits) encBits
  have hsE_q : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool => sE_bd q.1.2.length) encQ encUnary := by
    polytime
  obtain ⟨hv_pt, ho_pt⟩ := computableInPolyTime_verifyExtCert_and_outputExtCert
    (enc := encQ) (Q := fun q => C_ma (delimit q.1.2 ++ undelimit q.2)) d_tot hqu_pt
    (hC_code.comp hu_pt) hsE_q hsE_q
  have hmkB_pt := computableInPolyTime_maBucketPad_dropDelimited C_p d_p p_ma
    (fun q g => verifyExtCert (C_ma (delimit q.1.2 ++ undelimit q.2))
      (sE_bd q.1.2.length) d_tot (sE_bd q.1.2.length) g)
    (Unbounded.ExtOp.ac (.and 0)) constTrueExtLocal
    (fun _ => by simp [constTrueExtLocal, Circuit.code_oneGate]) hv_pt
  have hmkO_pt := computableInPolyTime_maBucketPad_dropDelimited C_p d_p p_ma
    (fun q g => outputExtCert (C_ma (delimit q.1.2 ++ undelimit q.2))
      (sE_bd q.1.2.length) d_tot (sE_bd q.1.2.length) g)
    (Unbounded.ExtOp.ac (.or 0)) constFalseExtLocal
    (fun _ => by simp [constFalseExtLocal, Circuit.code_oneGate]) ho_pt
  refine false_of_twoQuery_ioSubexpNondetCAPP hCp1 hdp1 hNBA_DTIME C_ma hC_gap
    (hCAPP d_s d_tot) mkBad mkOut hmkB_pt hmkO_pt
    (by fun_prop : PolynomiallyBounded P_G) 4 fun n m adv x hn4 hx hm_lo hm_hi hadv => ?_
  obtain ⟨hparse, hmn, hB_sz⟩ := maBucket_setup hCp1 hdp1 hC_sz hCq_bd hx hm_lo hm_hi hadv
  have htot_le : tot_bd n ≤ (m + 1) ^ d_s := (hCsz n).trans (mul_pow_le_succ_pow (by omega) hmn)
  constructor
  · intro yG hyG
    obtain ⟨hmB, hB_sz', hB_dep', hB_fan'⟩ := maBucketPad_spec_of_le
      (cRaw := fun q => verifyExtCert (C_ma (delimit q.1.2 ++ undelimit q.2))
        (sE_bd q.1.2.length) d_tot (sE_bd q.1.2.length) (dropDelimited q.2))
      (fallback := constTrueExtLocal) (yG := yG) hparse hx (hCp n) hm_lo
    obtain ⟨hmO, hO_sz', hO_dep', hO_fan'⟩ := maBucketPad_spec_of_le
      (cRaw := fun q => outputExtCert (C_ma (delimit q.1.2 ++ undelimit q.2))
        (sE_bd q.1.2.length) d_tot (sE_bd q.1.2.length) (dropDelimited q.2))
      (fallback := constFalseExtLocal) (yG := yG) hparse hx (hCp n) hm_lo
    let B := C_ma (delimit x ++ undelimit yG)
    have hBs : B.size ≤ S_B n := hB_sz (undelimit yG) hyG
    obtain ⟨hVs, hVd, hVf, hOs, hOd, hOf, hsand⟩ :=
      verifyExtCert_outputExtCert_props B (by omega : 1 ≤ d_tot) (dropDelimited yG)
    have hmax_le : max (sE_bd n) (max B.size 3) ≤ (m + 1) ^ d_s :=
      (show max (sE_bd n) (max B.size 3) ≤ tot_bd n by dsimp only [tot_bd]; omega).trans htot_le
    rw [hx] at hB_sz' hB_dep' hB_fan' hO_sz' hO_dep' hO_fan'
    refine ⟨hmB, hmO,
      ⟨hB_sz'.le.trans ((hVs.trans (by dsimp only [tot_bd]; omega)).trans htot_le),
        hB_dep'.trans hVd, (hB_fan' _ hVf).mono hmax_le⟩,
      ⟨hO_sz'.le.trans ((hOs.trans (by dsimp only [tot_bd]; omega)).trans htot_le),
        hO_dep'.trans hOd, (hO_fan' _ hOf).mono ((le_max_left _ _).trans hmax_le)⟩, ?_⟩
    rw [satCount_maBucketPad_div (Unbounded.extInterpretation majority) _ constTrueExtLocal
          hparse hx (hCp n) hm_lo,
        satCount_maBucketPad_div (Unbounded.extInterpretation majority) _ constFalseExtLocal
          hparse hx (hCp n) hm_lo,
        ← add_div]
    dsimp only; rw [hx]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hsand) (by positivity)
  · intro y hy_n
    let B := C_ma (delimit x ++ y)
    have hBs : B.size ≤ S_B n := hB_sz y hy_n
    have hP_le : p_ma.eval (undelimit (delimit x ++ y)).length +
        (undelimit (delimit x ++ y)).length + 1 ≤ P_bd n := by
      simpa only [undelimit_delimit_append, hx] using hCp n
    obtain ⟨E, hE_eval, hE_dep, hE_sz, hE_tw, hE_len⟩ := hWE B
    have hbd_le : cE * ((p_ma.eval (undelimit (delimit x ++ y)).length +
          (undelimit (delimit x ++ y)).length + 1) + B.size + 1) ^ kE ≤ sE_bd n := by
      dsimp only [sE_bd]; gcongr
    have hE_sz' : E.size ≤ sE_bd n := hE_sz.trans hbd_le
    have hE_fan' : E.FanInAtMost (sE_bd n) := E.fanInAtMost_totalFanIn.mono (hE_tw.trans hbd_le)
    have hE_len' : (Circuit.encCode Unbounded.encExtOp E.code).length ≤ sE_bd n :=
      hE_len.trans hbd_le
    let G := delimit (Circuit.encCode Unbounded.encExtOp E.code)
    have hdec : decodeExtWireEvalSzFan _ B.size (sE_bd n) (sE_bd n) G = some E := by
      unfold decodeExtWireEvalSzFan
      rw [show decodeExtWireEvalLocal _ B.size G = some E by
        simpa only [G, List.append_nil] using decodeExtWireEvalLocal_frame_append E []]
      exact ite_eq_left ⟨hE_sz', code_all_le_of_fanInAtMost E hE_fan'⟩
    have hguard : (verifyDeMorganExt B E).depth ≤ d_tot ∧
        (extractOutput0Ext B E).depth ≤ d_tot :=
      ⟨(depth_verifyDeMorganExt_le B E).trans (by omega),
       (depth_extractOutput0Ext_le B E).trans (by omega)⟩
    refine ⟨G, by enc_len [G, P_G] at hE_len' ⊢, ?_, ?_⟩
    · exact satCount_maBucketPad_delimit_eq_zero (Unbounded.extInterpretation majority)
        (fun x y g => verifyExtCert (C_ma (delimit x ++ y)) (sE_bd x.length) d_tot
          (sE_bd x.length) g) constTrueExtLocal hparse hx (hCp n) hm_lo (by
        rw [hx]; dsimp only [B] at hdec hguard
        simp only [verifyExtCert, hdec, ite_eq_left hguard, Circuit.satCount, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro idx _
        rw [(eval_verifyDeMorganExt_eq_false_iff majority B E idx).2 (congrFun hE_eval idx)]
        decide)
    · rw [satCount_maBucketPad_delimit_div (Unbounded.extInterpretation majority)
        (fun x y g => outputExtCert (C_ma (delimit x ++ y)) (sE_bd x.length) d_tot
          (sE_bd x.length) g) constFalseExtLocal hparse hx (hCp n) hm_lo, hx]
      dsimp only [B] at hdec hguard
      congr 2
      simp only [outputExtCert, hdec, ite_eq_left hguard]
      exact congrArg Finset.card (Finset.filter_congr fun idx _ => by
        rw [eval_extractOutput0Ext majority B E idx, congrFun hE_eval idx]; rfl)

end Sufficiency

/-! ### 4. Necessity `(⟹)`: IKW Hard-Witness `NondetCAPP` Under `EXP ⊆ P/poly ∧ NEXP ⊄ P/poly` -/

section IKWNondetCAPP

open Cslib.Code Cslib.HardnessEncoding Cslib.Crypto.PRG.NisanWigderson

/-- Under `EXP ⊆ P/poly` and `NEXP ⊄ P/poly`, some `A ∈ NEXP encBits` has a polytime-uniform
succinct 3-CNF decoder `(q, r_v, D)` with `q x ≤ r_v x + 2` whose satisfying assignments beat every
polynomial circuit-size bound at arbitrarily large lengths. -/
private theorem exists_hard_succinctDecoder_of_EXP_subset_PPoly_of_not_NEXP_subset_PPoly
    (hEXP : EXP encBits ⊆ PPolyOn encBits) (hNEXP : ¬ (NEXP encBits ⊆ PPolyOn encBits)) :
    ∃ (A : Set (List Bool)) (q r_v : List Bool → ℕ)
      (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1))),
      A ∈ NEXP encBits ∧
      ComputableInPolyTime q encBits encUnary ∧
      ComputableInPolyTime r_v encBits encUnary ∧
      ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode ∧
      (∀ x, q x ≤ r_v x + 2) ∧
      (∀ x, x ∈ A ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) ∧
      (∀ (s : Polynomial ℕ) (M₀ : ℕ), ∃ x ∈ A, M₀ ≤ x.length ∧
        ∀ f : BitString (r_v x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
          s.eval x.length < complexity Boolean.interpretation (single f)) := by
  obtain ⟨A, hA_nexp, hA_notPP⟩ := Set.not_subset.mp hNEXP
  have hA_notEXP : A ∉ EXP encBits := fun h => hA_notPP (hEXP h)
  obtain ⟨k, State, hF, hDec, tm, n_tab, T_tab, hn_pt, hT_pt, -, hmem⟩ :=
    MIP.exists_succinctCNF_of_mem_NEXP hA_nexp
  let q : List Bool → ℕ := fun x => @Tableau.clauseBits k State hF (T_tab x)
  let r_v : List Bool → ℕ := fun x => @Tableau.labelBits k State hF (T_tab x)
  have hex (x : List Bool) :=
    @Tableau.Decoder.exists_decoder k State hF hDec tm (delimit x) (n_tab x) (T_tab x)
      (hmem x).2.1 (hmem x).1
  let D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1)) :=
    fun x => Classical.choose (hex x)
  let sb : ℕ := @Tableau.slotBits k State hF
  have _ := ComputableInPolyTime.binary_size
  have hst_pt : ComputableInPolyTime
      (fun x : List Bool => sb + Tableau.colBits (T_tab x) + Tableau.timeBits (T_tab x))
      encBits encUnary := by
    polytime [Tableau.colBits, Tableau.timeBits]
  have hq_pt : ComputableInPolyTime q encBits encUnary :=
    ComputableInPolyTime.unary_add' (.const 4) hst_pt
  have hr_pt : ComputableInPolyTime r_v encBits encUnary :=
    ComputableInPolyTime.unary_add' (.const 2) hst_pt
  have hD_pt : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode :=
    ((@MIP.computableInPolyTime_decoderCode k State hF hDec tm).comp
      (show ComputableInPolyTime (fun x : List Bool => (delimit x, n_tab x, T_tab x)) encBits
        (encProd encBits (encProd encNat encNat)) by polytime)).of_enc_eq
      fun x => congrArg Boolean.encCode (Classical.choose_spec (hex x)).1
  have hqr (x : List Bool) : q x ≤ r_v x + 2 := by
    simp only [q, r_v, Tableau.clauseBits, Tableau.labelBits]; omega
  have hA_sat (x : List Bool) : x ∈ A ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable :=
    ((hmem x).2.2).trans
      (@MIP.satisfiable_toCNF_iff_succinctCNF k State hF hDec tm (delimit x) (n_tab x) (T_tab x)
        (hmem x).2.1 (hmem x).1 (D x) (Classical.choose_spec (hex x)).2.2).symm
  have hfail (s : Polynomial ℕ) : ∃ x ∈ A,
      ∀ f : BitString (r_v x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
        s.eval x.length < complexity Boolean.interpretation (single f) := by
    by_contra! hall
    have hA_eq : A = smallWitnessLanguage D fun x => s.eval x.length := Set.ext fun x =>
      ⟨fun hxA => by
        obtain ⟨f, hf_sat, hf_le⟩ := hall x hxA
        obtain ⟨W, hWc, hWs⟩ := complexity_le_iff.1 hf_le
        exact ⟨W, hWs, (funext (Circuit.computes_single_iff.1 hWc)).symm ▸ hf_sat⟩,
       fun ⟨_, _, hW⟩ => (hA_sat x).2 ⟨_, hW⟩⟩
    have hA_sig2 : A ∈ SigmaP 2 encBits := hA_eq ▸
      smallWitnessLanguage_mem_SigmaP_two hq_pt hr_pt (by polytime) hD_pt
    rw [← EXP_eq_SigmaP_two_of_EXP_subset_PPoly fun L hL =>
      mem_PPolyOn_encBits_iff.1 (hEXP hL)] at hA_sig2
    exact hA_notEXP hA_sig2
  refine ⟨A, q, r_v, D, hA_nexp, hq_pt, hr_pt, hD_pt, hqr, hA_sat, fun s M₀ => ?_⟩
  let S : Finset (List Bool) := (Finset.range M₀).biUnion fun n => (BitString.enumList n).toFinset
  let B_fin : ℕ := S.sup fun x => 2 ^ r_v x * (2 * r_v x + 3) + 1
  obtain ⟨x, hxA, hx_hard⟩ := hfail (s + Polynomial.C B_fin)
  have hx_ge : M₀ ≤ x.length := by
    by_contra! hlt
    obtain ⟨f, hf⟩ := (hA_sat x).1 hxA
    have hxS : x ∈ S := Finset.mem_biUnion.2
      ⟨x.length, Finset.mem_range.2 hlt, List.mem_toFinset.2 (BitString.mem_enumList.2 rfl)⟩
    have hle := (complexity_le_two_pow_mul_add_one f).trans
      (Finset.le_sup (f := fun z => 2 ^ r_v z * (2 * r_v z + 3) + 1) hxS)
    have hgt := hx_hard f hf
    simp only [Polynomial.eval_add, Polynomial.eval_C] at hgt; omega
  exact ⟨x, hxA, hx_ge, fun f hf => by
    have hgt := hx_hard f hf; simp only [Polynomial.eval_add, Polynomial.eval_C] at hgt; omega⟩

/-- Check whether literal `j ∈ {0, 1, 2}` decoded in `outBits` (of length `3 * (r + 1)`) is
satisfied by the truth table `w`. -/
private def litSat (r : ℕ) (w outBits : List Bool) (j : ℕ) : Bool :=
  MCSP.tableValue w ((outBits.drop (j * (r + 1))).take r) == outBits.getD (j * (r + 1) + r) false

/-- Check whether the 3-CNF clause decoded from `code` at clause address `idxList` is satisfied by
the truth table `w`. -/
private def clauseSat (code : CircuitCode) (r : ℕ) (w idxList : List Bool) : Bool :=
  let outBits := evalCircuitOutputs code idxList
  litSat r w outBits 0 || litSat r w outBits 1 || litSat r w outBits 2

private theorem clauseSat_ofFn_iff {q r : ℕ} (D : Circuit Boolean.signature q (3 * (r + 1)))
    (w : List Bool) (idx : BitString q) :
    clauseSat D.code r w (List.ofFn idx) = true ↔
      (SuccinctVerifier.clause D idx).eval (MCSP.tableFunction r w) = true := by
  rw [clauseSat, evalCircuitOutputs_code, SuccinctVerifier.eval_clause_eq_true_iff]
  have hlit (j : Fin 3) :
      litSat r w (List.ofFn (D.eval Boolean.interpretation idx)) j.val = true ↔
        MCSP.tableFunction r w
          (fun i => D.eval Boolean.interpretation idx (SuccinctVerifier.addressWire r j i)) =
          D.eval Boolean.interpretation idx (SuccinctVerifier.signWire r j) := by
    simp only [litSat, beq_iff_eq, MCSP.tableFunction]
    have haddr :
        ((List.ofFn (D.eval Boolean.interpretation idx)).drop (j.val * (r + 1))).take r =
          List.ofFn fun i : Fin r =>
            D.eval Boolean.interpretation idx (SuccinctVerifier.addressWire r j i) := by
      refine List.ext_getElem ?_ fun k h₁ h₂ => ?_
      · simp only [List.length_take, List.length_drop, List.length_ofFn]
        have := Nat.mul_le_mul_right (r + 1) j.isLt
        rw [Nat.succ_mul] at this; omega
      · simp only [List.length_ofFn] at h₂
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn,
          SuccinctVerifier.addressWire]
    have hsign :
        (List.ofFn (D.eval Boolean.interpretation idx)).getD (j.val * (r + 1) + r) false =
          D.eval Boolean.interpretation idx (SuccinctVerifier.signWire r j) := by
      have hlt : j.val * (r + 1) + r < 3 * (r + 1) := (SuccinctVerifier.signWire r j).isLt
      rw [List.getD_ofFn_of_lt _ hlt]; rfl
    rw [haddr, hsign]
  rw [Bool.or_eq_true, Bool.or_eq_true]
  have h0 := hlit ⟨0, by decide⟩
  have h1 := hlit ⟨1, by decide⟩
  have h2 := hlit ⟨2, by decide⟩
  dsimp only at h0 h1 h2
  rw [h0, h1, h2]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨⟨0, by decide⟩, h⟩
    · exact ⟨⟨1, by decide⟩, h⟩
    · exact ⟨⟨2, by decide⟩, h⟩
  · rintro ⟨⟨j, hj⟩, h⟩
    interval_cases j
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

private theorem all_clauseSat_iff {q r : ℕ} (D : Circuit Boolean.signature q (3 * (r + 1)))
    (w : List Bool) :
    (BitString.enumList q).all (clauseSat D.code r w) = true ↔
      (SuccinctVerifier.toCNF D).eval (MCSP.tableFunction r w) = true := by
  rw [SuccinctVerifier.eval_toCNF_eq_true_iff, List.all_eq_true]
  constructor
  · intro h idx
    exact (clauseSat_ofFn_iff D w idx).1 (h _ (BitString.mem_enumList.2 List.length_ofFn))
  · intro h z hz
    have hlen := BitString.mem_enumList.1 hz
    have hof : List.ofFn (BitString.ofList q z) = z := BitString.ofFn_ofList hlen
    rw [← hof]
    exact (clauseSat_ofFn_iff D w _).2 (h _)

private theorem polyBounded_two_pow_min_of_bound {α : Type} {enc : α ↪ List Bool}
    {cap bound : α → ℕ} (hbound : ComputableInPolyTime bound enc encUnary)
    (hcap_le : ∀ p, 2 ^ cap p ≤ bound p) (f : α → ℕ) :
    PolyBounded (fun p => (enc p).length) (fun p => 2 ^ min (f p) (cap p)) :=
  hbound.polyBounded.mono fun p =>
    (Nat.pow_le_pow_right Nat.two_pos (min_le_right _ _)).trans (hcap_le p)

private def cnfCheckCore (q_D r_D : List Bool → ℕ)
    (D : ∀ x, Circuit Boolean.signature (q_D x) (3 * (r_D x + 1)))
    (x tbl : List Bool) (cap : ℕ) : Bool :=
  (BitString.enumList (min (q_D x) cap)).all (clauseSat (D x).code (r_D x) tbl)

private theorem computableInPolyTime_cnfCheckCore {α : Type} {enc : α ↪ List Bool}
    {q_D r_D : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q_D x) (3 * (r_D x + 1)))
    (hq : ComputableInPolyTime q_D encBits encUnary)
    (hr : ComputableInPolyTime r_D encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode)
    {inst tbl : α → List Bool} {cap bound : α → ℕ}
    (hinst : ComputableInPolyTime inst enc encBits)
    (htbl : ComputableInPolyTime tbl enc encBits)
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hbound : ComputableInPolyTime bound enc encUnary)
    (hcap_le : ∀ p, 2 ^ cap p ≤ bound p) :
    ComputableInPolyTime (fun p => cnfCheckCore q_D r_D D (inst p) (tbl p) (cap p))
      enc encBool := by
  open ComputableInPolyTime in
  have hlist := bitsEnumList_of_polyBounded
    (show ComputableInPolyTime (fun p => min (q_D (inst p)) (cap p)) enc encUnary by polytime)
    (polyBounded_two_pow_min_of_bound hbound hcap_le fun p => q_D (inst p))
  have htest : ComputableInPolyTime
      (fun p : α × List Bool => clauseSat (D (inst p.1)).code (r_D (inst p.1)) (tbl p.1) p.2)
      (encProd enc encBits) encBool := by
    let encQ := encProd enc encBits
    have _ := computableInPolyTime_evalCircuitOutputs (hD.comp (hinst.comp (fst enc encBits)))
      (snd enc encBits)
    have _ := MCSP.computableInPolyTime_tableValue
    have hlit (j : ℕ) : ComputableInPolyTime
        (fun p : α × List Bool =>
          litSat (r_D (inst p.1)) (tbl p.1) (evalCircuitOutputs (D (inst p.1)).code p.2) j)
        encQ encBool := by
      have _ := bitsGetDWithInput (encIn := encQ)
        (list := fun p : α × List Bool => evalCircuitOutputs (D (inst p.1)).code p.2)
        (index := fun p : α × List Bool => j * (r_D (inst p.1) + 1) + r_D (inst p.1))
        (by polytime) (by polytime) false
      polytime [litSat]
    have _ := hlit 0; have _ := hlit 1; have _ := hlit 2
    polytime [clauseSat]
  exact allWithInput hlist htest

private abbrev IKWPadIn := NondetCAPPInput Boolean.signature × ℕ

private abbrev encIKWPadIn : IKWPadIn ↪ List Bool :=
  encProd (encNondetCAPPInput Boolean.signature Boolean.encOp) encUnary

/-- Padded polynomial-time STV+NW `CAPP` verifier for `P/poly` given a succinct 3-CNF decoder `D`,
built directly on `NisanWigderson.tableGeneratorList`. -/
private def ikwCappPad (d : ℕ) {q r_v : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1))) (inp : IKWPadIn) : Option ℚ :=
  let m := inp.1.arity
  let x := inp.1.advice
  let c := inp.1.circuit
  let w := inp.1.witness
  let N := Nat.log 2 inp.2
  let S := (m + 1) ^ d
  let ℓ := tableSeedLength (r_v x) S m
  let ℓ' := min ℓ N
  let okPar := decide (q x ≤ N) && decide (r_v x ≤ N) &&
    decide (w.length = 2 ^ min (r_v x) N) && decide (ℓ ≤ N)
  let okCnf := cnfCheckCore q r_v D x w N
  if okPar && okCnf then
    let acc := ((BitString.enumList ℓ').filter fun seed =>
      c.2.eval Boolean.interpretation
        (BitString.ofList c.1 (tableGeneratorList S m w seed)) 0).length
    some ((acc : ℚ) / ((2 ^ ℓ' : ℕ) : ℚ))
  else none

private theorem computableInPolyTime_ikwCappPad (d : ℕ) {q r_v : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1)))
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r_v encBits encUnary)
    (hD : ComputableInPolyTime (fun x => (D x).code) encBits Boolean.encCode) :
    ComputableInPolyTime (ikwCappPad d D) encIKWPadIn (encOption encRat) := by
  open ComputableInPolyTime in
  have h1 := fst (encNondetCAPPInput Boolean.signature Boolean.encOp) encUnary
  have hm := encNondetCAPPInput_arity_polyTime Boolean.signature Boolean.encOp h1
  have hx := encNondetCAPPInput_advice_polyTime Boolean.signature Boolean.encOp h1
  have hc := encNondetCAPPInput_circuit_polyTime Boolean.signature Boolean.encOp h1
  have hw := encNondetCAPPInput_witness_polyTime Boolean.signature Boolean.encOp h1
  have hN : ComputableInPolyTime (fun inp : IKWPadIn => Nat.log 2 inp.2) encIKWPadIn encUnary := by
    polytime
  have hcap_le (inp : IKWPadIn) : 2 ^ Nat.log 2 inp.2 ≤ inp.2 + 1 :=
    (Nat.pow_le_pow_right Nat.two_pos (Nat.log_mono_right (Nat.le_succ _))).trans
      (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
  have hbound : ComputableInPolyTime (fun inp : IKWPadIn => inp.2 + 1) encIKWPadIn encUnary := by
    polytime
  have hS : ComputableInPolyTime (fun inp : IKWPadIn => (inp.1.arity + 1) ^ d)
      encIKWPadIn encUnary := by polytime
  have hℓ := computableInPolyTime_tableSeedLength (hr.comp hx) hS hm
  have hℓ' := unary_min' hℓ hN
  have h2r : ComputableInPolyTime
      (fun inp : IKWPadIn => 2 ^ min (r_v inp.1.advice) (Nat.log 2 inp.2)) encIKWPadIn encUnary :=
    binary_to_unary_bounded (binary_two_pow.comp (unary_min' (hr.comp hx) hN)) hbound
      fun inp => (Nat.pow_le_pow_right Nat.two_pos (min_le_right _ _)).trans (hcap_le inp)
  have hokPar : ComputableInPolyTime
      (fun inp : IKWPadIn =>
        decide (q inp.1.advice ≤ Nat.log 2 inp.2) && decide (r_v inp.1.advice ≤ Nat.log 2 inp.2) &&
          decide (inp.1.witness.length = 2 ^ min (r_v inp.1.advice) (Nat.log 2 inp.2)) &&
          decide (tableSeedLength (r_v inp.1.advice) ((inp.1.arity + 1) ^ d) inp.1.arity ≤
            Nat.log 2 inp.2)) encIKWPadIn encBool := by polytime
  have hcnf := computableInPolyTime_cnfCheckCore D hq hr hD hx hw hN hbound hcap_le
  have hgen := computableInPolyTime_tableGeneratorList
    (hS.comp (fst _ _)) (hm.comp (fst _ _)) (hw.comp (fst _ _)) (snd _ _)
  have hacc := (length encBits).comp (filterWithInput
    (test := fun inp seed => inp.1.circuit.2.eval Boolean.interpretation
      (BitString.ofList inp.1.circuit.1
        (tableGeneratorList ((inp.1.arity + 1) ^ d) inp.1.arity inp.1.witness seed)) 0)
    (bitsEnumList_of_polyBounded hℓ' (polyBounded_two_pow_min_of_bound hbound hcap_le _))
    (Boolean.computableInPolyTime_evalCircuit (hc.comp (fst _ _)) hgen))
  have hrat := rat_div' (rat_natCast.comp (unary_to_binary.comp hacc))
    (rat_natCast.comp (binary_two_pow.comp hℓ'))
  exact ((bool_and' hokPar hcnf).ite ((optionSome encRat).comp hrat) (const none)).of_enc_eq
    fun _ => congrArg (encOption encRat) (by simp only [ikwCappPad, Function.comp_apply])

/-- Standalone arithmetic threshold for IKW hard-witness parameter domination under
`NisanWigderson.tableSeedLength_le`. -/
private theorem eventually_ikw_params {d c_seed c_r d_r K_pad E M_time : ℕ}
    (hc_seed : 1 ≤ c_seed) (hc_r : 1 ≤ c_r) (hd_r : 1 ≤ d_r) (hK : 1 ≤ K_pad)
    (hE : 2 * d_r + 2 ≤ E) :
    ∀ᶠ k : ℕ in atTop,
      M_time ≤ (k + 2) ^ E ∧
      c_r * (k + 1) ^ d_r ≤ (k + 2) ^ E ∧
      c_seed * (c_r * (k + 1) ^ d_r +
          Nat.log 2 (c_r * (k + 1) ^ d_r + ((k + 2) ^ E + 1) ^ d + (k + 2) ^ E + 1) + 1) ^ 2 +
        (c_r * (k + 1) ^ d_r + 2) ≤ (k + 2) ^ (2 * d_r + 2) / K_pad := by
  let C_log : ℕ := E * (d + 1) + 4
  let B_all : ℕ := c_r + C_log + 2
  filter_upwards [eventually_ge_atTop (max M_time (K_pad * (c_seed * B_all ^ 2 + c_r + 4) + 16))]
    with k hk
  have hk_big : K_pad * (c_seed * B_all ^ 2 + c_r + 4) + 16 ≤ k := (le_max_right _ _).trans hk
  have hk2 : k + 2 ≤ (k + 2) ^ E := Nat.le_self_pow (by omega) _
  have hpow_d : k + 2 ≤ (k + 2) ^ d_r := Nat.le_self_pow (by omega) _
  have hpow_k1 : (k + 1) ^ d_r ≤ (k + 2) ^ d_r := Nat.pow_le_pow_left (by omega) d_r
  have hcr_le : c_r ≤ k + 2 := by
    have := Nat.mul_le_mul hK (show c_r ≤ c_seed * B_all ^ 2 + c_r + 4 by omega)
    omega
  have hcr_m : c_r * (k + 1) ^ d_r ≤ (k + 2) ^ E :=
    ((Nat.mul_le_mul hcr_le hpow_k1).trans_eq (pow_succ' _ _).symm).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hlog_bd : Nat.log 2 (c_r * (k + 1) ^ d_r + ((k + 2) ^ E + 1) ^ d + (k + 2) ^ E + 1) ≤
      C_log * (k + 2) ^ d_r := by
    have h1 : (k + 2) ^ E ≤ 2 ^ (E * (k + 2)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le E
    have h2' : ((k + 2) ^ E + 1) ^ d ≤ 2 ^ (d * (E * (k + 2)) + d) := by
      have hm1 : (k + 2) ^ E + 1 ≤ 2 * (k + 2) ^ E := by
        have : 1 ≤ (k + 2) ^ E := Nat.one_le_pow _ _ (by omega)
        omega
      calc ((k + 2) ^ E + 1) ^ d ≤ (2 * 2 ^ (E * (k + 2))) ^ d :=
            Nat.pow_le_pow_left (hm1.trans (Nat.mul_le_mul_left 2 h1)) d
        _ = 2 ^ (d * (E * (k + 2)) + d) := by
            rw [mul_pow, ← pow_mul, mul_comm (E * (k + 2)) d, ← pow_add, add_comm]
    have harg : c_r * (k + 1) ^ d_r + ((k + 2) ^ E + 1) ^ d + (k + 2) ^ E + 1 ≤
        2 ^ ((d + 1) * (E * (k + 2)) + d + 3) := by
      have hbig1 : 2 ^ (E * (k + 2)) ≤ 2 ^ ((d + 1) * (E * (k + 2)) + d) :=
        Nat.pow_le_pow_right Nat.two_pos (by rw [Nat.add_mul, one_mul]; omega)
      have hbig2 : 2 ^ (d * (E * (k + 2)) + d) ≤ 2 ^ ((d + 1) * (E * (k + 2)) + d) :=
        Nat.pow_le_pow_right Nat.two_pos (by rw [Nat.add_mul, one_mul]; omega)
      have hbig3 : 1 ≤ 2 ^ ((d + 1) * (E * (k + 2)) + d) := Nat.one_le_two_pow
      have h8 : 2 ^ ((d + 1) * (E * (k + 2)) + d + 3) =
          8 * 2 ^ ((d + 1) * (E * (k + 2)) + d) := by
        rw [pow_add]
        ring
      omega
    have hlog1 := (Nat.log_mono_right harg).trans_eq (Nat.log_pow Nat.one_lt_two _)
    have hd_le : d + 3 ≤ 4 * (k + 2) := by
      have hB_cs : B_all ≤ c_seed * B_all ^ 2 :=
        (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ hc_seed)
      have hB_k := Nat.mul_le_mul hK (show B_all ≤ c_seed * B_all ^ 2 + c_r + 4 by omega)
      have hB_le : B_all ≤ k := by omega
      have : d + 1 ≤ E * (d + 1) := Nat.le_mul_of_pos_left _ (by omega)
      dsimp only [B_all, C_log] at hB_le
      omega
    have hmul_eq : (d + 1) * (E * (k + 2)) + 4 * (k + 2) = C_log * (k + 2) := by
      dsimp only [C_log]
      ring
    exact (show _ ≤ C_log * (k + 2) by omega).trans (Nat.mul_le_mul_left C_log hpow_d)
  refine ⟨((le_max_left _ _).trans hk).trans (by omega), hcr_m, (Nat.le_div_iff_mul_le hK).2 ?_⟩
  have h1p : 1 ≤ (k + 2) ^ d_r := Nat.one_le_pow _ _ (by omega)
  have h1p2 : 1 ≤ (k + 2) ^ (2 * d_r) := Nat.one_le_pow _ _ (by omega)
  have hinner : c_r * (k + 1) ^ d_r +
      Nat.log 2 (c_r * (k + 1) ^ d_r + ((k + 2) ^ E + 1) ^ d + (k + 2) ^ E + 1) + 1 ≤
      B_all * (k + 2) ^ d_r := by
    have := Nat.mul_le_mul_left c_r hpow_k1
    have hBexp : B_all * (k + 2) ^ d_r =
        c_r * (k + 2) ^ d_r + C_log * (k + 2) ^ d_r + 2 * (k + 2) ^ d_r := by
      dsimp only [B_all]
      ring
    omega
  have hsq : (c_r * (k + 1) ^ d_r +
      Nat.log 2 (c_r * (k + 1) ^ d_r + ((k + 2) ^ E + 1) ^ d + (k + 2) ^ E + 1) + 1) ^ 2 ≤
      B_all ^ 2 * (k + 2) ^ (2 * d_r) :=
    (Nat.pow_le_pow_left hinner 2).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm d_r 2])
  have hsum : c_seed * (c_r * (k + 1) ^ d_r +
      Nat.log 2 (c_r * (k + 1) ^ d_r + ((k + 2) ^ E + 1) ^ d + (k + 2) ^ E + 1) + 1) ^ 2 +
      (c_r * (k + 1) ^ d_r + 2) ≤
      (c_seed * B_all ^ 2 + c_r + 4) * (k + 2) ^ (2 * d_r) := by
    have hA := Nat.mul_le_mul_left c_seed hsq
    have hB : c_r * (k + 1) ^ d_r ≤ c_r * (k + 2) ^ (2 * d_r) :=
      Nat.mul_le_mul_left c_r (hpow_k1.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    have hr : (c_seed * B_all ^ 2 + c_r + 4) * (k + 2) ^ (2 * d_r) =
        c_seed * (B_all ^ 2 * (k + 2) ^ (2 * d_r)) + c_r * (k + 2) ^ (2 * d_r) +
          4 * (k + 2) ^ (2 * d_r) := by ring
    omega
  have hbig : K_pad * (c_seed * B_all ^ 2 + c_r + 4) ≤ (k + 2) ^ 2 := by
    have : k + 2 ≤ (k + 2) ^ 2 := Nat.le_self_pow (by decide) _
    omega
  calc _ ≤ (K_pad * (c_seed * B_all ^ 2 + c_r + 4)) * (k + 2) ^ (2 * d_r) := by
        rw [mul_comm, mul_assoc]
        exact Nat.mul_le_mul_left K_pad hsum
    _ ≤ (k + 2) ^ 2 * (k + 2) ^ (2 * d_r) := Nat.mul_le_mul_right _ hbig
    _ = (k + 2) ^ (2 * d_r + 2) := by rw [← pow_add, Nat.add_comm 2 (2 * d_r)]

/-- Standalone padding-threshold lemma for `hasIOSubexpNondetCAPP_PPoly`. -/
private theorem eventually_ikw_plen {r C_cap d_cap C_pad D_p K_pad : ℕ}
    {P_len : ℕ → ℕ} (hP_pb : PolynomiallyBounded P_len)
    (hr0 : r ≠ 0) (hK4 : 4 ≤ K_pad) :
    ∀ᶠ m : ℕ in atTop,
      C_cap * (m + 1) ^ d_cap + P_len m + (C_pad + 1) * 8 ^ D_p ≤
        2 ^ (Nat.nthRoot r m / K_pad) ∧
      2 ^ (Nat.nthRoot r m / K_pad + 1) * (Nat.nthRoot r m + 2) ≤ 2 ^ Nat.nthRoot r m := by
  have h1 := (QuasipolynomiallyBounded.of_polynomiallyBounded (f := fun m =>
    (2 * (C_cap * (m + 1) ^ d_cap + P_len m + (C_pad + 1) * 8 ^ D_p)) ^ K_pad)
    (by fun_prop)).eventually_le_two_pow_nthRoot (Nat.pos_of_ne_zero hr0)
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.1
    (PolynomiallyBounded.eventually_lt_two_pow (f := fun a => 2 * a + 4) (by fun_prop))
  filter_upwards [h1, eventually_ge_atTop ((2 * A₀ + 8) ^ r)] with m hm hmA
  have hnr_ge : 2 * A₀ + 8 ≤ Nat.nthRoot r m := (Nat.le_nthRoot_iff hr0).2 hmA
  constructor
  · have hdiv_up : Nat.nthRoot r m ≤ K_pad * (Nat.nthRoot r m / K_pad + 1) := by
      have := Nat.div_add_mod (Nat.nthRoot r m) K_pad
      have := Nat.mod_lt (Nat.nthRoot r m) (by omega : 0 < K_pad)
      rw [mul_add, mul_one]
      omega
    have hpow := hm.trans ((Nat.pow_le_pow_right Nat.two_pos hdiv_up).trans_eq
      (by rw [mul_comm, pow_mul, pow_succ']))
    have h2le := (Nat.pow_le_pow_iff_left (by omega : K_pad ≠ 0)).1 hpow
    omega
  · have hq : Nat.nthRoot r m / K_pad + 1 + Nat.nthRoot r m / 2 ≤ Nat.nthRoot r m := by
      have := Nat.div_le_div_left (a := Nat.nthRoot r m) hK4 (by decide : 0 < 4)
      omega
    have hlog_nr : Nat.nthRoot r m + 2 ≤ 2 ^ (Nat.nthRoot r m / 2) := by
      have := hA₀ (Nat.nthRoot r m / 2) (by omega)
      omega
    exact ((Nat.mul_le_mul_left _ hlog_nr).trans_eq (pow_add 2 _ _).symm).trans
      (Nat.pow_le_pow_right Nat.two_pos hq)

/-- Standalone completeness and soundness helper for `ikwCappPad` on a hard succinct 3-CNF
instance `x` and bounded-size De Morgan circuit `c`. -/
private theorem ikwCappPad_complete_and_sound {d m N c_G : ℕ}
    (hfool_G : TableGeneratorFoolsWith (1 / 12) c_G)
    {q r_v : List Bool → ℕ}
    (D : ∀ x, Circuit Boolean.signature (q x) (3 * (r_v x + 1)))
    (x : List Bool) (c : Circuit Boolean.signature m 1) (hc : c.size ≤ (m + 1) ^ d)
    (hhard : ∀ f : BitString (r_v x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
      c_G * (r_v x + (m + 1) ^ d + m + 1) ^ c_G <
        complexity Boolean.interpretation (single f))
    (hq_N : q x ≤ N) (hr_N : r_v x ≤ N)
    (hℓ_N : tableSeedLength (r_v x) ((m + 1) ^ d) m ≤ N) :
    (∀ f : BitString (r_v x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
      (ikwCappPad d D (⟨m, x, ⟨m, c⟩, List.ofFn (MCSP.truthTable (r_v x) f)⟩, 2 ^ N)).isSome) ∧
    (∀ w : List Bool, ∀ μ : ℚ,
      ikwCappPad d D (⟨m, x, ⟨m, c⟩, w⟩, 2 ^ N) = some μ →
        |μ - (c.satCount Boolean.interpretation : ℚ) / (2 : ℚ) ^ m| ≤ 1 / 12) := by
  have hpar_eq (w : List Bool) :
      ikwCappPad d D (⟨m, x, ⟨m, c⟩, w⟩, 2 ^ N) =
        if w.length = 2 ^ r_v x ∧
            (BitString.enumList (q x)).all (clauseSat (D x).code (r_v x) w) = true then
          let acc := ((BitString.enumList (tableSeedLength (r_v x) ((m + 1) ^ d) m)).filter
            fun seed => c.eval Boolean.interpretation
              (BitString.ofList m (tableGeneratorList ((m + 1) ^ d) m w seed)) 0).length
          some ((acc : ℚ) / ((2 ^ tableSeedLength (r_v x) ((m + 1) ^ d) m : ℕ) : ℚ))
        else none := by
    unfold ikwCappPad cnfCheckCore; dsimp only
    rw [Nat.log_pow Nat.one_lt_two N]
    simp only [hq_N, hr_N, hℓ_N, decide_true, Bool.true_and, Bool.and_true,
      min_eq_left hq_N, min_eq_left hr_N, min_eq_left hℓ_N, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro f hf_sat
    rw [hpar_eq, ite_eq_left ⟨List.length_ofFn,
      (all_clauseSat_iff (D x) _).2 (by rwa [MCSP.tableFunction_ofFn_truthTable])⟩]; rfl
  · intro w μ hμ
    rw [hpar_eq] at hμ
    by_cases hcond : w.length = 2 ^ r_v x ∧
        (BitString.enumList (q x)).all (clauseSat (D x).code (r_v x) w) = true
    · rw [ite_eq_left hcond] at hμ
      obtain rfl := Option.some.inj hμ
      have htest : complexity Boolean.interpretation
          (single fun r_bits : BitString m => c.eval Boolean.interpretation r_bits 0) ≤
          (m + 1) ^ d :=
        (complexity_le_of_computes c fun _ => funext fun o => by
          rw [Subsingleton.elim o 0]; rfl).trans hc
      have hfoil := hfool_G (r_v x) ((m + 1) ^ d) m (MCSP.tableFunction (r_v x) w)
        (hhard _ ((all_clauseSat_iff (D x) w).1 hcond.2))
        (fun r_bits => c.eval Boolean.interpretation r_bits 0) htest
      have hcnt : ((BitString.enumList (tableSeedLength (r_v x) ((m + 1) ^ d) m)).filter
            fun seed => c.eval Boolean.interpretation
              (BitString.ofList m (tableGeneratorList ((m + 1) ^ d) m w seed)) 0).length =
          #{z : BitString (tableSeedLength (r_v x) ((m + 1) ^ d) m) |
            c.eval Boolean.interpretation
              (tableGenerator (r_v x) ((m + 1) ^ d) m (MCSP.tableFunction (r_v x) w) z) 0 =
              true} := by
        rw [← List.countP_eq_length_filter, BitString.countP_enumList]
        exact congrArg Finset.card (Finset.filter_congr fun z _ => by
          rw [tableGeneratorList_eq ((m + 1) ^ d) m w hcond.1 z, BitString.ofList_ofFn])
      rw [hcnt]
      exact Rat.cast_le (K := ℝ).1 (by
        simpa only [Circuit.satCount, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast,
          Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          hfoil.le)
    · rw [ite_eq_right hcond] at hμ; cases hμ

/-- **IKW hard-witness `NondetCAPP` necessity branch**: if `EXP ⊆ P/poly` and `NEXP ⊄ P/poly`,
then `P/poly` admits infinitely-often subexponential nondeterministic `CAPP` with `≤ m^{1/r}`
bits of advice. -/
private theorem hasIOSubexpNondetCAPP_PPoly_of_EXP_subset_PPoly_of_not_NEXP_subset_PPoly
    (hEXP : EXP encBits ⊆ PPolyOn encBits) (hNEXP : ¬ (NEXP encBits ⊆ PPolyOn encBits)) :
    HasIOSubexpNondetCAPPForPPoly := by
  classical
  obtain ⟨A, q, r_v, D, _, hq_pt, hr_pt, hD_pt, hqr, hA_sat, hHard⟩ :=
    exists_hard_succinctDecoder_of_EXP_subset_PPoly_of_not_NEXP_subset_PPoly hEXP hNEXP
  obtain ⟨c_G, hfool_G⟩ := exists_tableGenerator_foolsWith (ε := (1 : ℝ) / 12) (by norm_num)
  obtain ⟨c_seed0, hc_seed0⟩ := tableSeedLength_le
  obtain ⟨c_r0, d_r0, hcr0⟩ := hr_pt.polyBounded.exists_le
  let c_seed := max c_seed0 1
  let c_r := max c_r0 1
  let d_r := max d_r0 1
  have hc_seed (n S m : ℕ) :=
    (hc_seed0 n S m).trans (Nat.mul_le_mul_right _ (le_max_left c_seed0 1))
  have hcr (x : List Bool) : r_v x ≤ c_r * (x.length + 1) ^ d_r :=
    (hcr0 x).trans (Nat.mul_le_mul (le_max_left _ _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
  intro d r hr
  have hr0 : r ≠ 0 := by omega
  obtain ⟨E_c, hEc_pb, hEc⟩ := Boolean.exists_polynomiallyBounded_length_encCircuit 1
    (q := id) (g := fun m => (m + 1) ^ d) (by fun_prop) (by fun_prop)
  obtain ⟨T_pad, _, hT_pb, _, hpadO⟩ :=
    (computableInPolyTime_ikwCappPad d D hq_pt hr_pt hD_pt).exists_computableInO
  obtain ⟨C_pad, D_pad, hC_pad⟩ := hT_pb.exists_le
  let D_p := max D_pad 2
  let K_pad := 2 * D_p + 4
  let cap_exp (m : ℕ) : ℕ := Nat.nthRoot r m / K_pad
  have hcap_pt : ComputableInPolyTime cap_exp encUnary encUnary := by
    have _ : ComputableInPolyTime (fun m => Nat.nthRoot r m) encUnary encUnary :=
      ComputableInPolyTime.binary_to_unary_bounded
        (ComputableInPolyTime.binary_nthRoot' (.const r) (by polytime)) (by polytime) fun _ =>
          (Nat.le_self_pow hr0 _).trans (Nat.pow_nthRoot_le (Or.inl hr0))
    have _ := ComputableInPolyTime.unary_div_const K_pad
    polytime [cap_exp]
  obtain ⟨T_cap, _, hTcap_pb, _, hcapO⟩ := hcap_pt.exists_computableInO
  obtain ⟨C_cap, d_cap, hCcap⟩ := hTcap_pb.exists_le
  let encIn := encNondetCAPPInput Boolean.signature Boolean.encOp
  have hAr := encNondetCAPPInput_arity_inO Boolean.signature Boolean.encOp
  have hPuO := ComputableInOWithOutput.unary_two_pow.comp (hcapO.comp hAr)
  have hVO := hpadO.comp ((encNondetCAPPInput_mk_inO Boolean.signature Boolean.encOp hAr
    (encNondetCAPPInput_advice_inO Boolean.signature Boolean.encOp)
    (encNondetCAPPInput_circuit_inO Boolean.signature Boolean.encOp)
    (ComputableInDegree.listToBits.inO_one.comp_linear (ComputableInOWithOutput.take'
      (ComputableInDegree.bitsToList.inO_one.comp_linear
        (encNondetCAPPInput_witness_inO Boolean.signature Boolean.encOp)) hPuO))).prod hPuO)
  let E : ℕ := r * (2 * d_r + 2) + 1
  let P_len (m : ℕ) : ℕ := 12 * m + 2 * E_c m + 32
  obtain ⟨M_time, hM_time⟩ := eventually_atTop.1 (eventually_ikw_plen
    (C_cap := C_cap) (d_cap := d_cap) (C_pad := C_pad) (D_p := D_p) (K_pad := K_pad)
    (by fun_prop : PolynomiallyBounded P_len) hr0 (by omega))
  obtain ⟨M_big, hM_big⟩ := eventually_atTop.1 (eventually_ikw_params
    (d := d) (c_seed := c_seed) (c_r := c_r) (d_r := d_r) (K_pad := K_pad) (E := E)
    (M_time := M_time) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    (by omega) (by dsimp only [E]; nlinarith))
  let s_star : Polynomial ℕ :=
    Polynomial.C c_G * (Polynomial.C 4 * ((Polynomial.X + 2) ^ E + 1) ^ (max d 1)) ^ c_G
  let goodX (m : ℕ) : Prop :=
    ∃ x ∈ A, m = (x.length + 2) ^ E ∧ M_big ≤ x.length ∧
      ∀ f : BitString (r_v x) → Bool, (SuccinctVerifier.toCNF (D x)).eval f = true →
        s_star.eval x.length < complexity Boolean.interpretation (single f)
  let α (m : ℕ) : List Bool := if h : goodX m then Classical.choose h else []
  have hα_len (m : ℕ) : (α m).length ≤ Nat.nthRoot r m := by
    dsimp only [α]
    split_ifs with h
    · obtain ⟨_, hm_eq, _, _⟩ := Classical.choose_spec h
      have hE_ge : r ≤ E := by
        dsimp only [E]
        nlinarith
      exact (Nat.le_nthRoot_iff hr0).2 (((Nat.pow_le_pow_left (by omega) r).trans
        (Nat.pow_le_pow_right (by omega) hE_ge)).trans_eq hm_eq.symm)
    · simp
  refine ⟨_, _, _, α, 40, hVO, hα_len, frequently_atTop.2 fun M₀ => ?_⟩
  obtain ⟨x₀, hx₀A, hx₀_ge, hx₀_hard⟩ := hHard s_star (max M₀ M_big)
  let m := (x₀.length + 2) ^ E
  have hgm : goodX m := ⟨x₀, hx₀A, rfl, (le_max_right _ _).trans hx₀_ge, hx₀_hard⟩
  refine ⟨m, ((le_max_left _ _).trans hx₀_ge).trans ((Nat.le_add_right _ 2).trans
    (Nat.le_self_pow (by omega : E ≠ 0) _)), fun c hc => ?_⟩
  set x := Classical.choose hgm
  obtain ⟨hxA, hm_eq, hx_big, hx_hard⟩ := Classical.choose_spec hgm
  have hαm : α m = x := dite_eq_left hgm
  obtain ⟨hm_time, hrx_m, hparam_div⟩ := hM_big x.length hx_big
  rw [← hm_eq] at hm_time hrx_m
  have hnr_ge : (x.length + 2) ^ (2 * d_r + 2) ≤ Nat.nthRoot r m := by
    refine (Nat.le_nthRoot_iff hr0).2 ?_
    rw [hm_eq, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by dsimp only [E]; nlinarith)
  set N := cap_exp m with hN_def
  have hrx_le : r_v x ≤ c_r * (x.length + 1) ^ d_r := hcr x
  have hseed_le : tableSeedLength (r_v x) ((m + 1) ^ d) m ≤
      c_seed * (c_r * (x.length + 1) ^ d_r +
        Nat.log 2 (c_r * (x.length + 1) ^ d_r + ((x.length + 2) ^ E + 1) ^ d +
          (x.length + 2) ^ E + 1) + 1) ^ 2 := by
    refine (hc_seed (r_v x) ((m + 1) ^ d) m).trans ?_
    rw [hm_eq]
    gcongr
  have hparam_N : c_seed * (c_r * (x.length + 1) ^ d_r +
      Nat.log 2 (c_r * (x.length + 1) ^ d_r + ((x.length + 2) ^ E + 1) ^ d +
        (x.length + 2) ^ E + 1) + 1) ^ 2 + (c_r * (x.length + 1) ^ d_r + 2) ≤ N :=
    hparam_div.trans (Nat.div_le_div_right hnr_ge)
  have hhard_le : c_G * (r_v x + (m + 1) ^ d + m + 1) ^ c_G ≤ s_star.eval x.length := by
    have hbase : r_v x + (m + 1) ^ d + m + 1 ≤ 4 * (m + 1) ^ (max d 1) := by
      have h1 : m + 1 ≤ (m + 1) ^ (max d 1) := Nat.le_self_pow (by omega) _
      have h2 : (m + 1) ^ d ≤ (m + 1) ^ (max d 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left _ _)
      omega
    simp only [s_star, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    rw [← hm_eq]
    exact Nat.mul_le_mul_left c_G (Nat.pow_le_pow_left hbase c_G)
  have hq_N : q x ≤ N := by
    have := hqr x
    omega
  obtain ⟨hComp, hSound⟩ := ikwCappPad_complete_and_sound (N := N) hfool_G D x c hc
    (fun f hf => hhard_le.trans_lt (hx_hard f hf)) hq_N (by omega) (by omega)
  constructor
  · obtain ⟨f, hf_sat⟩ := (hA_sat x).1 hxA
    have hπ_cap : (List.ofFn (MCSP.truthTable (r_v x) f)).length ≤ 2 ^ N :=
      List.length_ofFn ▸ Nat.pow_le_pow_right Nat.two_pos (by omega)
    refine ⟨_, hπ_cap.trans (Nat.pow_le_pow_right Nat.two_pos (Nat.div_le_self _ _)), ?_⟩
    dsimp only [Function.comp_apply]
    rw [hαm, List.take_of_length_le hπ_cap]
    exact hComp f hf_sat
  · intro π hπ
    refine ⟨?_, fun μ hμ => hSound (π.take (2 ^ N)) μ (by rwa [hαm] at hμ)⟩
    obtain ⟨hPlen_bd, h2q_bd⟩ := hM_time m hm_time
    have hN_eq : Nat.nthRoot r m / K_pad = N := hN_def.symm
    rw [hN_eq] at hPlen_bd h2q_bd
    have hclen : (Boolean.encCircuit 1 ⟨m, c⟩).length ≤ E_c m := hEc m ⟨m, c⟩ le_rfl hc
    have hα_m : (α m).length ≤ m :=
      (hα_len m).trans ((Nat.le_self_pow hr0 _).trans (Nat.pow_nthRoot_le (Or.inl hr0)))
    have hinp_bd (w : List Bool) : (encIn ⟨m, α m, ⟨m, c⟩, w⟩).length ≤ P_len m + w.length := by
      dsimp only [Boolean.encCircuit] at hclen
      enc_len [encIn, encNondetCAPPInput_apply, encNondetCAPPInputFields, P_len]
    have hinp_le := (hinp_bd π).trans (Nat.add_le_add_left hπ _)
    have htrunc_le : (encIKWPadIn (⟨m, α m, ⟨m, c⟩, π.take (2 ^ N)⟩, 2 ^ N)).length + 1 ≤
        8 * 2 ^ N := by
      have ht := List.length_take_le (2 ^ N) π
      have hsub := hinp_bd (π.take (2 ^ N))
      have h1 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
      dsimp only [encIn] at hsub
      enc_len [encIKWPadIn]
    have hTpad_le : T_pad (⟨m, α m, ⟨m, c⟩, π.take (2 ^ N)⟩, 2 ^ N) ≤ 2 ^ Nat.nthRoot r m := by
      have hDle : D_pad ≤ D_p := le_max_left _ _
      have hC8 : C_pad * 8 ^ D_p ≤ 2 ^ N :=
        (Nat.mul_le_mul_right _ (Nat.le_add_right C_pad 1)).trans (by omega)
      have hDN : N + D_p * N ≤ Nat.nthRoot r m := by
        have hmul : K_pad * N ≤ Nat.nthRoot r m := hN_eq ▸ Nat.mul_div_le _ _
        have hle : (1 + D_p) * N ≤ K_pad * N := Nat.mul_le_mul_right N (by omega)
        rw [Nat.add_mul, one_mul] at hle
        omega
      calc T_pad _ ≤ C_pad * (8 * 2 ^ N) ^ D_pad :=
            (hC_pad _).trans (Nat.mul_le_mul_left C_pad (Nat.pow_le_pow_left htrunc_le D_pad))
        _ ≤ C_pad * (8 ^ D_p * 2 ^ (D_p * N)) := Nat.mul_le_mul_left C_pad <| by
            rw [mul_pow, ← pow_mul, mul_comm N D_pad]
            exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hDle)
              (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right N hDle))
        _ ≤ 2 ^ N * 2 ^ (D_p * N) := (Nat.mul_assoc _ _ _).symm ▸ Nat.mul_le_mul_right _ hC8
        _ ≤ 2 ^ Nat.nthRoot r m := (pow_add 2 _ _).symm ▸ Nat.pow_le_pow_right Nat.two_pos hDN
    have hTcap_le : T_cap m ≤ 2 ^ N := by
      have hc := hCcap m
      enc_len at hc
    have h2N_le : 2 ^ N ≤ 2 ^ Nat.nthRoot r m :=
      Nat.pow_le_pow_right Nat.two_pos (hN_eq ▸ Nat.div_le_self _ _)
    have he_le : (N + 1) * 2 ^ N ≤ 2 ^ Nat.nthRoot r m := by
      have : N ≤ Nat.nthRoot r m := hN_eq ▸ Nat.div_le_self _ _
      rw [mul_comm]
      exact (Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ N)) (by omega)).trans
        h2q_bd
    dsimp only [Function.comp_apply]
    rw [← hN_def]
    dsimp only [encIn] at hinp_le
    have hPlen_2 : P_len m ≤ 2 ^ Nat.nthRoot r m := (by omega : P_len m ≤ 2 ^ N).trans h2N_le
    enc_len [length_encList_encBool]

end IKWNondetCAPP

/-! ### 5. `NEXP` lower bounds and infinitely-often nondeterministic additive CAPP -/

section ExactEquivalences

/-- **Exact two-way `NEXP ⊄ P/poly` equivalence** ([ImpagliazzoKabanetsWigderson2002];
[Williams2016]): `NEXP` fails to have polynomial-size Boolean circuits if and only if `P/poly`
admits infinitely-often subexponential nondeterministic `±1/12`-`CAPP` with
`≤ m^{1/r}` bits of advice. -/
theorem not_NEXP_subset_PPoly_iff_ioSubexpNondetCAPP :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) ↔
      HasIOSubexpNondetCAPPForPPoly := by
  constructor
  · rintro ⟨L, hL, hnotL⟩
    have hNEXP : ¬ (NEXP encBits ⊆ PPolyOn encBits) := fun hsub =>
      hnotL (mem_PPolyOn_encBits_iff.mp (hsub hL))
    by_cases hEXP : EXP encBits ⊆ PPolyOn encBits
    · exact hasIOSubexpNondetCAPP_PPoly_of_EXP_subset_PPoly_of_not_NEXP_subset_PPoly hEXP hNEXP
    · have hnotEXP : ¬ (∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ PPoly) :=
        fun h => hEXP fun L hL => mem_PPolyOn_encBits_iff.mpr (h L hL)
      exact (hasIOSubexpDetCAPP_PPoly_of_not_EXP_subset_PPoly hnotEXP).toNondet
  · exact exists_mem_NEXP_notMem_PPoly_of_ioSubexpNondetCAPP

/-- **Exact two-way `NEXP ⊄ TC⁰` equivalence** ([Williams2016]): `NEXP` fails to lie in `TC⁰` if
and only if Muroga-normalized `TC⁰` circuits admit infinitely-often subexponential
nondeterministic `±1/12`-`CAPP` with `≤ m^{1/r}` bits of advice. -/
theorem not_NEXP_subset_TC0_iff_ioSubexpNondetCAPP :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ TC0) ↔
      HasIOSubexpNondetCAPPForTC0 := by
  constructor
  · rintro ⟨L, hL, hnotL⟩
    by_cases hPPoly : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly
    · have hnotEXP : ¬ (∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ TC0) :=
        fun h => hnotL (h L ((NEXP_eq_EXP_of_NEXP_subset_PPoly hPPoly encBits).subset hL))
      exact (hasIOSubexpDetCAPP_TC0_of_not_EXP_subset_TC0 hnotEXP).toNondet
    · push Not at hPPoly
      exact hasIOSubexpNondetCAPP_TC0_of_PPoly
        (not_NEXP_subset_PPoly_iff_ioSubexpNondetCAPP.1 hPPoly)
  · exact exists_mem_NEXP_notMem_TC0_of_ioSubexpNondetCAPP

/-- **Exact two-way `NEXP ⊄ NCᵏ` equivalence** (`k ≥ 1`, [Williams2016]): `NEXP` fails to lie in
`NCᵏ` if and only if `NCᵏ` circuits admit infinitely-often subexponential
nondeterministic `±1/12`-`CAPP` with `≤ m^{1/r}` bits of advice. -/
theorem not_NEXP_subset_NC_iff_ioSubexpNondetCAPP {k : ℕ} (hk : 1 ≤ k) :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ NC k) ↔
      HasIOSubexpNondetCAPPForNC k := by
  constructor
  · rintro ⟨L, hL, hnotL⟩
    by_cases hPPoly : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly
    · have hnotEXP : ¬ (∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ NC k) :=
        fun h => hnotL (h L ((NEXP_eq_EXP_of_NEXP_subset_PPoly hPPoly encBits).subset hL))
      exact (hasIOSubexpDetCAPP_NC_of_not_EXP_subset_NC hk hnotEXP).toNondet
    · push Not at hPPoly
      exact hasIOSubexpNondetCAPP_NC_of_PPoly k
        (not_NEXP_subset_PPoly_iff_ioSubexpNondetCAPP.1 hPPoly)
  · exact exists_mem_NEXP_notMem_NC_of_ioSubexpNondetCAPP hk

/-- **Exact two-way `NEXP ⊄ NC/poly` (`⋃ k, NC k`) equivalence** ([Williams2016]): `NEXP` fails to
lie in `⋃ k, NC k` if and only if every level `NCᵏ` (`k ≥ 1`) admits infinitely-often
subexponential nondeterministic `CAPP`. -/
theorem not_NEXP_subset_iUnion_NC_iff_forall_ioSubexpNondetCAPP :
    (∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ ⋃ k, NC k) ↔
      ∀ k : ℕ, 1 ≤ k → HasIOSubexpNondetCAPPForNC k := by
  constructor
  · rintro ⟨L, hL, hnotL⟩ k hk
    exact (not_NEXP_subset_NC_iff_ioSubexpNondetCAPP hk).1
      ⟨L, hL, fun hNC => hnotL (Set.mem_iUnion.2 ⟨k, hNC⟩)⟩
  · intro hCAPP
    by_contra hAll; push Not at hAll
    have hEval_u : circuitEvalLanguage ∈ ⋃ k, NC k :=
      hAll circuitEvalLanguage
        (EXP_subset_NEXP (E_subset_EXP (P_subset_E circuitEvalLanguage_mem_P)))
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 hEval_u
    have hEq : NCPoly = NC (max k₀ 1) :=
      (PPoly_eq_NC_of_circuitEvalLanguage_mem_NC (NC_mono (le_max_left k₀ 1) hk₀)).2
    obtain ⟨L, hL, hnotL⟩ := (not_NEXP_subset_NC_iff_ioSubexpNondetCAPP (le_max_right k₀ 1)).2
      (hCAPP (max k₀ 1) (le_max_right k₀ 1))
    exact hnotL (hEq ▸ mem_NCPoly_iff.mpr (Set.mem_iUnion.1 (hAll L hL)))

end ExactEquivalences

end Cslib.Complexity
