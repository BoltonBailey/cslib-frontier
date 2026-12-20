/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.PP
public import CslibFrontier.Computability.Complexity.Problems.CountingSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Classes.PH.Kannan
import CslibFrontier.Computability.Complexity.Classes.PP.SumCheck
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.SharpP.Threshold
import CslibFrontier.Computability.Complexity.Classes.Sparse.Meyer
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.SumBounds
import CslibFrontier.Computability.Complexity.Classes.Toda
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Vinodchandran's theorem: `PP ⊄ SIZE(n^k)` for every fixed `k`

For every fixed `k`, some language in `PP` requires circuits of super-`O(n ^ k)` size
(`Cslib.Complexity.exists_mem_PP_notMem_SIZE`) [Vinodchandran][Vinodchandran2005].

The proof combines five steps:

1. **`MA ⊆ PP`** (`MA_subset_PP`, [Vereshchagin][Vereshchagin1992]): transitive through `SBP`.
2. **Oracle closure of `P/poly`** (`PWithOracle_subset_PPolyOn_of_mem_PPolyOn`): via Meyer's
   `P/poly = P^SPARSE`, any `A ∈ P/poly` satisfies `P^A ⊆ P/poly`. Under `PP ⊆ P/poly`, `#P`
   threshold sets lie in `P/poly` (`mem_PP_image`), so binary search places every polynomial-time
   Boolean postprocessing of a `#P` function into `P/poly`.
3. **LFKN checkability of `#SAT` under `PP ⊆ P/poly`**
   (`SharpSATExact_mem_MA_of_PP_subset_PPolyOn`,
   [Lund, Fortnow, Karloff and Nisan][LundFortnowKarloffNisan1992]): unreduced CNF partial sums
   modulo a unary prime `p` lie in `#P`, putting the bits of reduced partial sums in `P/poly`.
   Merlin sends advice circuits for those bits; Arthur samples `p` from `SumCheck.primeList` and
   runs `SumCheck.sumCheckVerify` over `ZMod p`.
4. **`PH ⊆ MA ⊆ PP` under `PP ⊆ P/poly`** (`PH_subset_MA_of_PP_subset_PPolyOn`,
   `PH_subset_PP_of_PP_subset_PPolyOn`): by Toda's theorem [Toda1991] and parsimonious Cook–Levin,
   membership in any `PH` language reduces to one bit of `SharpSAT (r a)`, which Merlin certifies
   via `SharpSATExact`.
5. **Win–win with Kannan's theorem** (`exists_mem_PP_notMem_SIZE`): either `PP ⊄ P/poly` directly
   gives a hard `PP` language, or `PP ⊆ P/poly` collapses `PH ⊆ PP` and imports Kannan's `Σ₃`
   lower bound [Kannan1982].

## Main results

* `Cslib.Complexity.MA_subset_PP`: **`MA ⊆ PP`** [Vereshchagin][Vereshchagin1992].
* `Cslib.Complexity.mem_PP_image`: images of `PP` problems under encodings with decoders lie in
  `PP` on bit strings.
* `Cslib.Complexity.PWithOracle_subset_PPolyOn_of_mem_PPolyOn`: `P^A ⊆ P/poly` whenever
  `A ∈ P/poly`.
* `Cslib.Complexity.SharpSATExact_mem_MA_of_PP_subset_PPolyOn`: if `PP ⊆ P/poly`, then
  `SharpSATExact ∈ MA`.
* `Cslib.Complexity.PH_subset_MA_of_PP_subset_PPolyOn`: if `PP ⊆ P/poly`, then `PH ⊆ MA`.
* `Cslib.Complexity.PH_subset_PP_of_PP_subset_PPolyOn`: if `PP ⊆ P/poly`, then `PH ⊆ PP`.
* `Cslib.Complexity.exists_mem_PP_notMem_SIZE`: **Vinodchandran's theorem**: for every `k`, some
  language in `PP` lies in no class `SIZE (c (n + 1) ^ k)` [Vinodchandran][Vinodchandran2005].

## References

* [N. K. Vereshchagin, *On the power of PP*][Vereshchagin1992]
* [C. Lund, L. Fortnow, H. Karloff, N. Nisan, *Algebraic methods for interactive proof
  systems*][LundFortnowKarloffNisan1992]
* [S. Toda, *PP is as hard as the polynomial-time hierarchy*][Toda1991]
* [R. Kannan, *Circuit-size lower bounds and non-reducibility to sparse sets*][Kannan1982]
* [N. V. Vinodchandran, *A note on the circuit complexity of PP*][Vinodchandran2005]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Cslib.Logic.PL Finset Turing.MultiTapeTM

/-! ### `MA ⊆ PP`, images of `PP`, and `P/poly` oracle closure -/

/-- **`MA ⊆ PP`** [Vereshchagin][Vereshchagin1992], via `MA ⊆ SBP ⊆ PP`. -/
theorem MA_subset_PP {α : Type} {enc : α ↪ List Bool} : MA enc ⊆ PP enc :=
  MA_subset_SBP.trans SBP_subset_PP

/-- **Images of problems in `PP`**: when `encB` has a decoder, `encB '' B ∈ PP encBits` by
rejecting malformed encodings (`0` accepting paths) and running the `PP` verifier on valid ones. -/
theorem mem_PP_image {β : Type} {encB : β ↪ List Bool} (D : Decoder encB) {B : Set β}
    (hB : B ∈ PP encB) : encB '' B ∈ PP encBits := by
  obtain ⟨p, V, hV, hBV⟩ := mem_PP.mp hB
  let V' (x : List Bool × List Bool) : Bool :=
    decide (encB (D.decode x.1) = x.1) && V (D.decode x.1, x.2)
  have hV' : ComputableInPolyTime V' (encProd encBits encBits) encBool := by
    have := D.computableInPolyTime
    have : ComputableInPolyTime (fun b => encB b) encB encBits := .of_eq fun _ => rfl
    polytime [V']
  have hacc (b : β) :
      acceptCount V' (encB b) (p.eval (encB b).length) = acceptCount V b (p.eval (encB b).length) :=
    congrArg Finset.card (Finset.filter_congr fun _ _ => by simp [V', D.decode_enc])
  refine mem_PP.mpr ⟨p, V', hV', fun w => ⟨fun ⟨b, hb, hw⟩ => hw ▸ by
    simpa only [encBits_apply, hacc b] using (hBV b).1 hb, fun hgt => ?_⟩⟩
  have hpos : 0 < acceptCount V' w (p.eval w.length) := by
    have : 0 < 2 ^ p.eval w.length := by positivity
    simp only [encBits_apply] at hgt
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.1 hpos
  have ⟨hw, _⟩ : encB (D.decode w) = w ∧ V (D.decode w, List.ofFn r) = true := by
    simpa [V'] using (Finset.mem_filter.1 hr).2
  rw [encBits_apply, ← hw, hacc] at hgt
  exact ⟨D.decode w, (hBV _).2 hgt, hw⟩

/-- **`P/poly` is closed under polynomial-time Turing reductions**: `A ∈ P/poly → P^A ⊆ P/poly`
via `P/poly = P^SPARSE`. -/
theorem PWithOracle_subset_PPolyOn_of_mem_PPolyOn {α : Type} {A : Set (List Bool)}
    (hA : A ∈ PPolyOn encBits) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ PPolyOn enc := by
  obtain ⟨S, hS, hAS⟩ := mem_PPolyOn_iff_exists_mem_SPARSE_mem_PWithOracle.mp hA
  exact (PWithOracle_subset_of_mem_PWithOracle hAS enc).trans (PWithOracle_subset_PPolyOn hS enc)

/-- Under `PP ⊆ P/poly`, polynomial-time Boolean postprocessing of a `#P` function on a decodable
encoding lies in `P/poly` via binary search over its `PP` threshold oracle. -/
private theorem sharpP_post_mem_PPolyOn_of_PP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hPP : PP encBits ⊆ PPolyOn encBits) (D : Decoder enc) {f : α → ℕ} (hf : f ∈ SharpP enc)
    {g : α × ℕ → Bool} (hg : ComputableInPolyTime g (encProd enc encNat) encBool) :
    {a | g (a, f a) = true} ∈ PPolyOn enc := by
  have hT_PP : {q : α × ℕ | q.2 ≤ f q.1} ∈ PP (encProd enc encNat) := by
    rw [mem_PP_iff_exists_GapP]
    have hf1 := SharpP.comp_mem hf (ComputableInPolyTime.fst enc encNat)
    have hf2 := mem_SharpP_of_polyTime (ComputableInPolyTime.snd enc encNat)
    exact ⟨fun q => ((f q.1 + f q.1 + 1 : ℕ) : ℤ) - ((q.2 + q.2 : ℕ) : ℤ),
      ⟨_, SharpP.add_one_mem (SharpP.add_mem hf1 hf1), _, SharpP.add_mem hf2 hf2, fun _ => rfl⟩,
      fun q => by
        simp only [Set.mem_ofPred_eq, sub_pos, Nat.cast_lt]
        omega⟩
  obtain ⟨p, hp⟩ := SharpP.exists_le_two_pow hf
  exact PWithOracle_subset_PPolyOn_of_mem_PPolyOn (hPP (mem_PP_image (D.pair .nat) hT_PP)) enc
    ⟨_, (computableInPolyTimeWithOracle_threshold hp).map_with (g := fun a v => g (a, v)) hg,
      fun _ => Iff.rfl⟩

/-! ### Sum-check prover queries and `P/poly` bit oracle -/

/-- A query to the sum-check prover: the formula, unary prime modulus, unary assigned prefix, and
unary bit index to read from the reduced partial sum modulo `modulus`. -/
private structure SumCheckQuery where
  /-- The CNF formula being summed. -/
  formula : CNF ℕ
  /-- The modulus `p` (encoded in unary). -/
  modulus : ℕ
  /-- The field values already assigned to the first variables (encoded in unary). -/
  prefixVals : List ℕ
  /-- Which binary bit of `honestSum q.formula q.modulus q.prefixVals % q.modulus` to return
  (encoded in unary). -/
  bitIdx : ℕ
  deriving DecidableEq, Repr

/-- Encoding of `SumCheckQuery` as `encCNF` paired with unary `modulus`, `prefixVals`, and
`bitIdx`. -/
private enc_structure encSumCheckQuery : SumCheckQuery where
  formula : encCNF,
  modulus : encUnary,
  prefixVals : (encList encUnary),
  bitIdx : encUnary

private def sumCheckQueryDecoder : Decoder encSumCheckQuery :=
  (cnfDecoder.pair (Decoder.unary.pair ((Decoder.list Decoder.unary).pair Decoder.unary))).map
    (fun ⟨φ, p, r, i⟩ => ⟨φ, p, r, i⟩)
    (fun q => (q.formula, q.modulus, q.prefixVals, q.bitIdx))
    (fun ⟨_, _, _, _⟩ => rfl)
    (fun ⟨_, _, _, _⟩ => rfl)

/-- Unreduced sum of `SumCheck.evalMod` over all Boolean assignments to the remaining variables
(zero at degenerate modulus `p = 0`). -/
private def honestSum (φ : CNF ℕ) (p : ℕ) (r : List ℕ) : ℕ :=
  if p = 0 then 0
  else ∑ b : Fin (φ.numVars - r.length) → Bool,
    SumCheck.evalMod p φ (r ++ (List.ofFn b).map Bool.toNat)

/-- The `#P` counting verifier for `honestSum`: given `(q, b ++ s)`, checks `0 < q.modulus` and
that the binary value of `s` is strictly below
`SumCheck.evalMod q.modulus q.formula (q.prefixVals ++ b.map Bool.toNat)`. -/
private def honestSumVerifier (x : SumCheckQuery × List Bool) : Bool :=
  let q := x.1
  let rem := q.formula.numVars - q.prefixVals.length
  let b := x.2.take rem
  let s := x.2.drop rem
  let val := SumCheck.evalMod q.modulus q.formula (q.prefixVals ++ b.map Bool.toNat)
  decide (0 < q.modulus) && decide (BitString.boundedBinaryValue (q.modulus + 1) s < val)

private theorem honestSumVerifier_pt :
    ComputableInPolyTime honestSumVerifier (encProd encSumCheckQuery encBits) encBool := by
  have : ComputableInPolyTime
      (fun x : SumCheckQuery × List Bool =>
        (x.2.take (x.1.formula.numVars - x.1.prefixVals.length)).map Bool.toNat)
      (encProd encSumCheckQuery encBits) (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (f := fun _ => Bool.toNat)
      (ComputableInPolyTime.bitsToList.comp' (by polytime))
      ((ComputableInPolyTime.ite' (.snd _ _) (.const 1) (.const 0)).of_enc_eq
        fun ⟨_, b⟩ => by cases b <;> rfl)
  polytime [honestSumVerifier]

private theorem honestSum_mem_SharpP :
    (fun q : SumCheckQuery => honestSum q.formula q.modulus q.prefixVals) ∈
      SharpP encSumCheckQuery := by
  convert mem_SharpP_of_polyTime_length honestSumVerifier_pt (by polytime :
      ComputableInPolyTime (fun q : SumCheckQuery =>
        (q.formula.numVars - q.prefixVals.length) + (Nat.log 2 (q.modulus + 1) + 1))
        encSumCheckQuery encUnary) using 1
  funext q
  symm
  by_cases hmod0 : q.modulus = 0
  · simp [acceptCount, honestSumVerifier, honestSum, hmod0]
  · set w := Nat.log 2 (q.modulus + 1) + 1
    have hpos : 0 < q.modulus := Nat.pos_of_ne_zero hmod0
    have hw_gt : q.modulus + 1 < 2 ^ w := Nat.lt_pow_succ_log_self one_lt_two (q.modulus + 1)
    simp only [acceptCount, honestSum, honestSumVerifier, hmod0, ↓reduceIte, hpos, decide_true,
      Bool.true_and]
    rw [BitString.card_filter_ofFn_add (q.formula.numVars - q.prefixVals.length) w fun u s =>
      decide (BitString.boundedBinaryValue (q.modulus + 1) s <
        SumCheck.evalMod q.modulus q.formula (q.prefixVals ++ u.map Bool.toNat)) = true]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hval_lt : SumCheck.evalMod q.modulus q.formula
        (q.prefixVals ++ (List.ofFn b).map Bool.toNat) < q.modulus := SumCheck.evalMod_lt hpos _ _
    rw [Finset.filter_congr (q := fun s : Fin w → Bool => BitString.binaryValue (List.ofFn s) < _)
      fun s _ => by
        simp only [decide_eq_true_eq, BitString.boundedBinaryValue_eq, min_lt_iff]
        exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩,
      BitString.card_filter_binaryValue_lt (by omega)]

/-- Bit `q.bitIdx` of `honestSum q.formula q.modulus q.prefixVals % q.modulus`. -/
private def proverBitSet : Set SumCheckQuery :=
  {q | (honestSum q.formula q.modulus q.prefixVals % q.modulus).testBit q.bitIdx = true}

private theorem proverBitSet_mem_PPolyOn (hPP : PP encBits ⊆ PPolyOn encBits) :
    proverBitSet ∈ PPolyOn encSumCheckQuery :=
  sharpP_post_mem_PPolyOn_of_PP_subset_PPolyOn hPP sumCheckQueryDecoder honestSum_mem_SharpP
    (g := fun p : SumCheckQuery × ℕ => (p.2 % p.1.modulus).testBit p.1.bitIdx)
    (ComputableInPolyTime.binary_testBit
      (ComputableInPolyTime.binary_mod' (.snd _ _)
        (ComputableInPolyTime.unary_to_binary.comp (by polytime))) (by polytime))

/-! ### Sum-check parameters and length bounds -/

private def scPrimeLower (φ : CNF ℕ) : ℕ :=
  12 * (φ.numVars + 1) * (φ.vars.length + 1)

private def scPrimeBits (φ : CNF ℕ) : ℕ :=
  Nat.log 2 (6 * (φ.numVars + 1)) + 1

private def scPrimeCount (φ : CNF ℕ) : ℕ :=
  2 ^ scPrimeBits φ

private def scPrimeUpper (φ : CNF ℕ) : ℕ :=
  SumCheck.primeSearchBound (scPrimeLower φ) (scPrimeCount φ)

private def scFieldBits (φ : CNF ℕ) : ℕ :=
  Nat.log 2 (scPrimeUpper φ) + 1

private def scPrimeOf (φ : CNF ℕ) (idx : ℕ) : ℕ :=
  (SumCheck.primeList (scPrimeLower φ) (scPrimeCount φ)).getD idx 2

private theorem scPrimeCount_le (φ : CNF ℕ) : scPrimeCount φ ≤ 12 * (φ.numVars + 1) := by
  have := Nat.pow_log_le_self 2 (by omega : 6 * (φ.numVars + 1) ≠ 0)
  rw [scPrimeCount, scPrimeBits, pow_succ]
  omega

private theorem scPrimeUpper_pos (φ : CNF ℕ) : 0 < scPrimeUpper φ :=
  Nat.mul_pos (by decide) (sq_pos_of_pos (Nat.succ_pos _))

private theorem scPrimeUpper_lt_two_pow_scFieldBits (φ : CNF ℕ) :
    scPrimeUpper φ < 2 ^ scFieldBits φ :=
  Nat.lt_pow_succ_log_self one_lt_two _

private theorem two_pow_scFieldBits_le (φ : CNF ℕ) :
    2 ^ scFieldBits φ ≤ 2 * scPrimeUpper φ := by
  rw [scFieldBits, pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (scPrimeUpper_pos φ).ne')

private theorem scPrimeLower_expand (φ : CNF ℕ) :
    scPrimeLower φ =
      12 * φ.numVars * φ.vars.length + 12 * φ.numVars + 12 * φ.vars.length + 12 := by
  unfold scPrimeLower
  ring

private theorem scPrimeUpper_le_poly {φ : CNF ℕ} {n : ℕ} (hD : φ.vars.length ≤ n) :
    scPrimeUpper φ ≤ 19600 * (n + 1) ^ 4 := by
  have hm : φ.numVars ≤ n := (CNF.numVars_le_length_vars φ).trans hD
  have h1 : scPrimeLower φ ≤ 12 * (n + 1) ^ 2 := by
    rw [scPrimeLower, mul_assoc, sq]
    exact Nat.mul_le_mul_left 12 (Nat.mul_le_mul (by omega) (by omega))
  have h2 : scPrimeCount φ ≤ 12 * (n + 1) ^ 2 :=
    (scPrimeCount_le φ).trans <| Nat.mul_le_mul_left 12 <|
      (by omega : φ.numVars + 1 ≤ n + 1).trans (Nat.le_self_pow two_ne_zero _)
  have : 0 < (n + 1) ^ 2 := by positivity
  exact (Nat.mul_le_mul_left 4
    (Nat.pow_le_pow_left (by omega : _ ≤ 70 * (n + 1) ^ 2) 2)).trans_eq (by ring)

private theorem scFieldBits_le_linear {φ : CNF ℕ} {n : ℕ} (hD : φ.vars.length ≤ n) :
    scFieldBits φ ≤ 4 * n + 20 := by
  have hpow : scPrimeUpper φ < 2 ^ (4 * n + 19) :=
    (scPrimeUpper_le_poly hD).trans_lt <|
      (Nat.mul_lt_mul_of_pos_right (by decide : 19600 < 2 ^ 15) (by positivity)).trans_le <|
        (Nat.mul_le_mul_left _ <| by
          simpa only [← pow_mul, show (n + 1) * 4 = 4 * n + 4 by omega] using
            Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n + 1)).le 4).trans_eq <| by
          rw [← pow_add, show 15 + (4 * n + 4) = 4 * n + 19 by omega]
  have := (Nat.log_lt_iff_lt_pow one_lt_two (scPrimeUpper_pos φ).ne').2 hpow
  unfold scFieldBits
  omega

private noncomputable def scQueryBoundPoly : Polynomial ℕ :=
  Polynomial.C 120000 * (Polynomial.X + 1) ^ 5

private noncomputable def scRandPoly : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 26 * Polynomial.X + Polynomial.C 7

private theorem scRandLen_le (x : SharpSATTarget) :
    scPrimeBits x.formula + x.formula.numVars * scFieldBits x.formula ≤
      scRandPoly.eval (encSharpSATTarget x).length := by
  set n := (encSharpSATTarget x).length
  have hD : x.formula.vars.length ≤ n :=
    (SAT.length_vars_le x.formula).trans (encSharpSATTarget_formula_length_le x)
  have hm : x.formula.numVars ≤ n := (CNF.numVars_le_length_vars x.formula).trans hD
  have hpb : scPrimeBits x.formula ≤ 6 * n + 7 := by
    have := Nat.log_lt_self 2 (by omega : 6 * (x.formula.numVars + 1) ≠ 0)
    unfold scPrimeBits
    omega
  refine (Nat.add_le_add hpb (Nat.mul_le_mul hm (scFieldBits_le_linear hD))).trans_eq ?_
  simp only [scRandPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  ring

private theorem length_encSumCheckQuery_le {x : SharpSATTarget} {p : ℕ} {r : List ℕ} {u t : ℕ}
    (hp : p < scPrimeUpper x.formula) (hrlen : r.length ≤ x.formula.numVars)
    (hr : ∀ a ∈ r, a < scPrimeUpper x.formula) (hu : u ≤ x.formula.vars.length)
    (ht : t < scFieldBits x.formula) :
    (encSumCheckQuery ⟨x.formula, p, r ++ [u], t⟩).length ≤
      scQueryBoundPoly.eval (encSharpSATTarget x).length := by
  set n := (encSharpSATTarget x).length
  have hcnf : (encCNF x.formula).length ≤ n := encSharpSATTarget_formula_length_le x
  have hD : x.formula.vars.length ≤ n := (SAT.length_vars_le x.formula).trans hcnf
  have hm : x.formula.numVars ≤ n := (CNF.numVars_le_length_vars x.formula).trans hD
  have hW := scFieldBits_le_linear hD
  have hu_lt : u < scPrimeUpper x.formula := by
    have := scPrimeLower_expand x.formula
    have := Nat.le_self_pow two_ne_zero (scPrimeLower x.formula + scPrimeCount x.formula + 46)
    unfold scPrimeUpper SumCheck.primeSearchBound
    omega
  have hlist : (encList encUnary (r ++ [u])).length ≤
      2 * ((n + 1) * scPrimeUpper x.formula) + (n + 1) :=
    (length_encList encUnary _).trans_le <|
      (List.sum_map_le_length_mul (c := 2 * scPrimeUpper x.formula + 1) fun a ha => by
        have := (List.mem_append.1 ha).elim (hr a) fun h => List.mem_singleton.1 h ▸ hu_lt
        simp only [encUnary_apply, List.length_replicate]
        omega).trans <|
        (Nat.mul_le_mul_right _ (by
          simp only [List.length_append, List.length_singleton]
          omega : (r ++ [u]).length ≤ n + 1)).trans_eq (by ring)
  have hU_mul : (n + 1) * scPrimeUpper x.formula ≤ 19600 * (n + 1) ^ 5 :=
    (Nat.mul_le_mul_left _ (scPrimeUpper_le_poly hD)).trans_eq (by ring)
  have : scPrimeUpper x.formula ≤ (n + 1) * scPrimeUpper x.formula :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have : n + 1 ≤ (n + 1) ^ 5 := Nat.le_self_pow (by decide) (n + 1)
  simp only [encSumCheckQuery_apply, encSumCheckQueryFields, length_encProd, encUnary_apply,
    List.length_replicate, scQueryBoundPoly, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  omega

private theorem scPrimeOf_props (φ : CNF ℕ) {idx : ℕ} (hidx : idx < scPrimeCount φ) :
    (scPrimeOf φ idx).Prime ∧ scPrimeLower φ < scPrimeOf φ idx ∧
      scPrimeOf φ idx < scPrimeUpper φ ∧ scPrimeOf φ idx ≤ 2 ^ scFieldBits φ := by
  have hi : idx < (SumCheck.primeList (scPrimeLower φ) (scPrimeCount φ)).length :=
    hidx.trans_le (SumCheck.le_length_primeList _ _)
  obtain ⟨hpr, hgt, hlt⟩ :=
    SumCheck.mem_primeList.1 (List.getD_eq_getElem _ 2 hi ▸ List.getElem_mem hi)
  exact ⟨hpr, hgt, hlt, (hlt.trans (scPrimeUpper_lt_two_pow_scFieldBits φ)).le⟩

/-! ### LFKN checkability of `SharpSATExact` under `PP ⊆ P/poly` -/

@[fun_prop]
private theorem scPrimeLower_pt {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => scPrimeLower (φ x)) encIn encUnary := by
  polytime [scPrimeLower]

@[fun_prop]
private theorem scPrimeBits_pt {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => scPrimeBits (φ x)) encIn encUnary := by
  polytime [scPrimeBits]

@[fun_prop]
private theorem scPrimeCount_pt {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => scPrimeCount (φ x)) encIn encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded
    (ComputableInPolyTime.binary_two_pow.comp (scPrimeBits_pt hφ)) (by polytime)
    fun x => scPrimeCount_le (φ x)

@[fun_prop]
private theorem scPrimeUpper_pt {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => scPrimeUpper (φ x)) encIn encUnary :=
  SumCheck.computableInPolyTime_primeSearchBound (scPrimeLower_pt hφ) (scPrimeCount_pt hφ)

@[fun_prop]
private theorem scFieldBits_pt {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => scFieldBits (φ x)) encIn encUnary := by
  polytime [scFieldBits]

/-- The prime selected by Arthur's first `scPrimeBits x.1.formula` random coins. -/
private def scPrimeAt (P_adv : Polynomial ℕ) (x : SharpSATTarget × List Bool) : ℕ :=
  let φ := x.1.formula
  let coins := x.2.drop (P_adv.eval (encSharpSATTarget x.1).length)
  let idx := BitString.boundedBinaryValue (scPrimeCount φ) (coins.take (scPrimeBits φ))
  scPrimeOf φ idx

/-- The stateless prover oracle decoded from Merlin's advice string `adv` for modulus `p`. -/
private def scOracleOf (S W_blk : Polynomial ℕ) (x : SharpSATTarget) (adv : List Bool) (p : ℕ)
    (rPref : List ℕ) (u : ℕ) : ℕ :=
  let n := (encSharpSATTarget x).length
  let bits := (List.range (scFieldBits x.formula)).map fun t =>
    evalAdvice (S.eval n) (W_blk.eval n) adv
      (encSumCheckQuery ⟨x.formula, p, rPref ++ [u], t⟩)
  BitString.boundedBinaryValue (2 * scPrimeUpper x.formula) bits.reverse

/-- The `φ.numVars` field challenges extracted from Arthur's remaining coins modulo `p`. -/
private def scChallengesAt (P_adv : Polynomial ℕ) (x : SharpSATTarget × List Bool) : List ℕ :=
  let φ := x.1.formula
  let p := scPrimeAt P_adv x
  let coins := x.2.drop (P_adv.eval (encSharpSATTarget x.1).length)
  (BitString.listRows φ.numVars (scFieldBits φ) (coins.drop (scPrimeBits φ))).map fun row =>
    BitString.boundedBinaryValue (2 * scPrimeUpper φ) row % p

/-- The `MA` verifier for `SharpSATExact` parameterized by advice circuit size `S`, block width
`W_blk`, and proof length `P_adv`. -/
private def sharpSATExactMAVerifier (S W_blk P_adv : Polynomial ℕ)
    (x : SharpSATTarget × List Bool) : Bool :=
  let n := (encSharpSATTarget x.1).length
  let adv := x.2.take (P_adv.eval n)
  let p := scPrimeAt P_adv x
  decide (x.1.target ≤ 2 ^ x.1.formula.numVars) &&
    SumCheck.sumCheckVerify x.1.formula p (min p (x.1.target % p))
      (scOracleOf S W_blk x.1 adv p) (scChallengesAt P_adv x)

@[fun_prop]
private theorem scPrimeAt_pt (P_adv : Polynomial ℕ) :
    ComputableInPolyTime (scPrimeAt P_adv) (encProd encSharpSATTarget encBits) encUnary := by
  unfold scPrimeAt scPrimeOf
  exact ComputableInPolyTime.listGetDWithInput
    (SumCheck.computableInPolyTime_primeList (by polytime) (by polytime)) (by polytime) 2

private theorem computableInPolyTime_sharpSATExactMAVerifier (S W_blk P_adv : Polynomial ℕ) :
    ComputableInPolyTime (sharpSATExactMAVerifier S W_blk P_adv)
      (encProd encSharpSATTarget encBits) encBool := by
  unfold sharpSATExactMAVerifier scChallengesAt scOracleOf
  dsimp only
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.binary_le' (by polytime)
      (ComputableInPolyTime.binary_two_pow.comp' (by polytime)))
    (SumCheck.computableInPolyTime_sumCheckVerify (by polytime) (scPrimeAt_pt P_adv)
      (ComputableInPolyTime.binary_min_unary' (scPrimeAt_pt P_adv)
        (ComputableInPolyTime.binary_mod' (by polytime)
          (ComputableInPolyTime.unary_to_binary.comp' (scPrimeAt_pt P_adv))))
      (ComputableInPolyTime.mapWithInput (by polytime) (by polytime))
      (ComputableInPolyTime.bitsBoundedBinaryValueWithInput (by polytime)
        (ComputableInPolyTime.bitsReverse.comp'
          (ComputableInPolyTime.mapToBitsWithInput
            (ComputableInPolyTime.range.comp' (by polytime))
            (computableInPolyTime_evalAdvice_eval S W_blk (by polytime) (by polytime)
              (ComputableInPolyTime.encoding_comp (by polytime)))))))

private theorem sharpSATExactMAVerifier_append (S W_blk P_adv : Polynomial ℕ)
    (x : SharpSATTarget) {adv coins : List Bool}
    (hadv : adv.length = P_adv.eval (encSharpSATTarget x).length) :
    sharpSATExactMAVerifier S W_blk P_adv (x, adv ++ coins) =
      (decide (x.target ≤ 2 ^ x.formula.numVars) &&
        let p := scPrimeOf x.formula
          (BitString.boundedBinaryValue (scPrimeCount x.formula)
            (coins.take (scPrimeBits x.formula)))
        SumCheck.sumCheckVerify x.formula p (min p (x.target % p))
          (scOracleOf S W_blk x adv p)
          ((BitString.listRows x.formula.numVars (scFieldBits x.formula)
              (coins.drop (scPrimeBits x.formula))).map fun row =>
            BitString.boundedBinaryValue (2 * scPrimeUpper x.formula) row % p)) := by
  unfold sharpSATExactMAVerifier scChallengesAt scPrimeAt
  simp only [List.take_left' hadv, List.drop_left' hadv]

/-- On valid advice for `proverBitSet`, `scOracleOf` reproduces `SumCheck.partialSum` in `ZMod p`.
-/
private theorem scOracleOf_eq_partialSum {L_prover : Language Bool}
    (hL_spec : ∀ q : SumCheckQuery, q ∈ proverBitSet ↔ encSumCheckQuery q ∈ L_prover)
    {S W_blk : Polynomial ℕ} {α_adv : ℕ → List Bool}
    (hα_eval : ∀ n (w : List Bool), w.length ≤ scQueryBoundPoly.eval n →
      (evalAdvice (S.eval n) (W_blk.eval n) (α_adv n) w = true ↔ w ∈ L_prover))
    {x : SharpSATTarget} {p : ℕ} [Fact p.Prime] (hp_lt : p < scPrimeUpper x.formula)
    {rPref : List ℕ} (hrPref : rPref.length < x.formula.numVars)
    (hltPref : ∀ a ∈ rPref, a < p) {u : ℕ} (hu : u ≤ x.formula.vars.length) :
    ((scOracleOf S W_blk x (α_adv (encSharpSATTarget x).length) p rPref u : ℕ) : ZMod p) =
      SumCheck.partialSum x.formula ((rPref ++ [u]).map (Nat.cast : ℕ → ZMod p)) := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have hv_lt : honestSum x.formula p (rPref ++ [u]) % p < 2 ^ scFieldBits x.formula :=
    (Nat.mod_lt _ hp_prime.pos).trans (hp_lt.trans (scPrimeUpper_lt_two_pow_scFieldBits x.formula))
  have hbits_eq : ((List.range (scFieldBits x.formula)).map fun t =>
      evalAdvice (S.eval (encSharpSATTarget x).length) (W_blk.eval (encSharpSATTarget x).length)
        (α_adv (encSharpSATTarget x).length)
        (encSumCheckQuery ⟨x.formula, p, rPref ++ [u], t⟩)) =
      BitString.lowBits (scFieldBits x.formula) (honestSum x.formula p (rPref ++ [u]) % p) :=
    List.map_congr_left fun t ht => by
      rw [Bool.eq_iff_iff, hα_eval _ _ (length_encSumCheckQuery_le hp_lt hrPref.le
        (fun a ha => (hltPref a ha).trans hp_lt) hu (List.mem_range.1 ht)), ← hL_spec]
      rfl
  unfold scOracleOf
  dsimp only
  rw [hbits_eq, BitString.boundedBinaryValue_eq,
    ← BitString.binaryWord_reverse_eq_lowBits hv_lt, List.reverse_reverse,
    BitString.binaryValue_binaryWord,
    Nat.min_eq_right (hv_lt.le.trans (two_pow_scFieldBits_le x.formula))]
  simp only [ZMod.natCast_mod, honestSum, hp_prime.ne_zero, ↓reduceIte]
  exact SumCheck.natCast_sum_evalMod_eq_partialSum x.formula (rPref ++ [u])

private theorem sharpSATExactMAVerifier_complete {L_prover : Language Bool}
    (hL_spec : ∀ q : SumCheckQuery, q ∈ proverBitSet ↔ encSumCheckQuery q ∈ L_prover)
    {S W_blk P_adv : Polynomial ℕ} {α_adv : ℕ → List Bool}
    (hα_len : ∀ n, (α_adv n).length = P_adv.eval n)
    (hα_eval : ∀ n (w : List Bool), w.length ≤ scQueryBoundPoly.eval n →
      (evalAdvice (S.eval n) (W_blk.eval n) (α_adv n) w = true ↔ w ∈ L_prover))
    {x : SharpSATTarget} (hx : x ∈ SharpSATExact) :
    ∃ y : Fin (P_adv.eval (encSharpSATTarget x).length) → Bool,
      BoundedErrorAt encSharpSATTarget scRandPoly
        (fun z => sharpSATExactMAVerifier S W_blk P_adv (z.1, List.ofFn y ++ z.2)) x true := by
  have hK_le : x.target ≤ 2 ^ x.formula.numVars := hx ▸ CNF.modelCount_le_two_pow_numVars x.formula
  have hrand_le := scRandLen_le x
  refine ⟨BitString.ofList _ (α_adv (encSharpSATTarget x).length), ?_⟩
  dsimp only [BoundedErrorAt]
  rw [Finset.filter_true_of_mem fun coins _ => ?_, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  · omega
  · rw [BitString.ofFn_ofList (hα_len _), sharpSATExactMAVerifier_append S W_blk P_adv x (hα_len _)]
    simp only [hK_le, decide_true, Bool.true_and]
    have hidx_lt : BitString.binaryValue ((List.ofFn coins).take (scPrimeBits x.formula)) <
        scPrimeCount x.formula := by
      simpa only [scPrimeCount, List.length_take, List.length_ofFn,
        Nat.min_eq_left ((Nat.le_add_right _ _).trans hrand_le)] using
        BitString.binaryValue_lt_two_pow ((List.ofFn coins).take (scPrimeBits x.formula))
    rw [BitString.boundedBinaryValue_eq, Nat.min_eq_right hidx_lt.le]
    obtain ⟨hp_prime, hp_gt, hp_lt, -⟩ := scPrimeOf_props x.formula hidx_lt
    have : Fact (scPrimeOf x.formula _).Prime := ⟨hp_prime⟩
    have := scPrimeLower_expand x.formula
    rw [Nat.min_eq_right (Nat.mod_lt x.target hp_prime.pos).le]
    exact SumCheck.sumCheckVerify_complete x.formula (by omega) _ (by rw [ZMod.natCast_mod, hx]) _
      (fun _ hr hlt _ hu => scOracleOf_eq_partialSum hL_spec hα_eval hp_lt hr hlt hu)
      _ (by rw [List.length_map, BitString.length_listRows])

/-- Number of `(m * W)`-bit challenge strings accepted for the prime chosen by `u`. -/
private def scRowAcc (S W_blk : Polynomial ℕ) (x : SharpSATTarget) (adv : List Bool)
    (u : Fin (scPrimeBits x.formula) → Bool) : ℕ :=
  let p := scPrimeOf x.formula (BitString.binaryValue (List.ofFn u))
  #{v : Fin (x.formula.numVars * scFieldBits x.formula) → Bool |
    SumCheck.sumCheckVerify x.formula p (x.target % p) (scOracleOf S W_blk x adv p)
      ((BitString.listRows x.formula.numVars (scFieldBits x.formula) (List.ofFn v)).map
        fun row => BitString.binaryValue row % p) = true}

/-- Prime-index coin string `u` selects a prime dividing `Δ`. -/
private def scBadPrime (φ : CNF ℕ) (Δ : ℕ) (u : Fin (scPrimeBits φ) → Bool) : Bool :=
  decide (scPrimeOf φ (BitString.binaryValue (List.ofFn u)) ∣ Δ)

/-- The number of accepting `(r + m * W)`-bit coin strings splits across the sampled prime `p`
and removes the `boundedBinaryValue` clamps once each row has width `W`. -/
private theorem scSound_split (S W_blk : Polynomial ℕ) (x : SharpSATTarget) (adv : List Bool) :
    #{w : Fin (scPrimeBits x.formula + x.formula.numVars * scFieldBits x.formula) → Bool |
      (let p := scPrimeOf x.formula
        (BitString.boundedBinaryValue (scPrimeCount x.formula)
          ((List.ofFn w).take (scPrimeBits x.formula)))
      SumCheck.sumCheckVerify x.formula p (min p (x.target % p)) (scOracleOf S W_blk x adv p)
        ((BitString.listRows x.formula.numVars (scFieldBits x.formula)
            ((List.ofFn w).drop (scPrimeBits x.formula))).map fun row =>
          BitString.boundedBinaryValue (2 * scPrimeUpper x.formula) row % p)) = true} =
      ∑ u : Fin (scPrimeBits x.formula) → Bool, scRowAcc S W_blk x adv u := by
  rw [BitString.card_filter_ofFn_add (scPrimeBits x.formula) _ fun u w =>
    (let p := scPrimeOf x.formula (BitString.boundedBinaryValue (scPrimeCount x.formula) u)
    SumCheck.sumCheckVerify x.formula p (min p (x.target % p)) (scOracleOf S W_blk x adv p)
      ((BitString.listRows x.formula.numVars (scFieldBits x.formula) w).map fun row =>
        BitString.boundedBinaryValue (2 * scPrimeUpper x.formula) row % p)) = true]
  refine Finset.sum_congr rfl fun u _ => congrArg Finset.card <| Finset.filter_congr fun _ _ => ?_
  have hu_lt : BitString.binaryValue (List.ofFn u) < scPrimeCount x.formula := by
    simpa only [scPrimeCount, List.length_ofFn] using BitString.binaryValue_lt_two_pow (List.ofFn u)
  dsimp only
  rw [BitString.boundedBinaryValue_eq, Nat.min_eq_right hu_lt.le,
    Nat.min_eq_right (Nat.mod_lt x.target (scPrimeOf_props _ hu_lt).1.pos).le,
    List.map_congr_left fun row hr => by
      have hrow_lt : BitString.binaryValue row < 2 ^ scFieldBits x.formula := by
        simpa only [BitString.length_of_mem_listRows hr] using BitString.binaryValue_lt_two_pow row
      rw [BitString.boundedBinaryValue_eq,
        Nat.min_eq_right (hrow_lt.le.trans (two_pow_scFieldBits_le x.formula))]]

/-- At most `φ.numVars` sampled primes divide a nonzero difference `Δ ≤ 2 ^ φ.numVars`, contributing
at most `1/6` of the coin space to false acceptances. -/
private theorem scSound_badPrime_sum {φ : CNF ℕ} {Δ : ℕ} (hΔ_pos : 0 < Δ)
    (hΔ_le : Δ ≤ 2 ^ φ.numVars) {f : (Fin (scPrimeBits φ) → Bool) → ℕ}
    (hf_le : ∀ u, f u ≤ 2 ^ (φ.numVars * scFieldBits φ)) :
    6 * ∑ u ∈ Finset.univ.filter (fun u => scBadPrime φ Δ u = true), f u ≤
      2 ^ (scPrimeBits φ + φ.numVars * scFieldBits φ) := by
  have hu (u : Fin (scPrimeBits φ) → Bool) :
      BitString.binaryValue (List.ofFn u) < scPrimeCount φ := by
    simpa only [scPrimeCount, List.length_ofFn] using BitString.binaryValue_lt_two_pow (List.ofFn u)
  have hbad_card : #{u | scBadPrime φ Δ u = true} ≤ φ.numVars :=
    (Finset.card_le_card_of_injOn (fun u => (⟨BitString.binaryValue (List.ofFn u), hu u⟩ : Fin _))
      (fun u h => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, scBadPrime,
          decide_eq_true_eq] at h ⊢
        rwa [List.getD_congr_default ((hu u).trans_le (SumCheck.le_length_primeList _ _)) _ 2])
      fun _ _ _ _ huv => List.ofFn_injective (BitString.binaryValue_injective_of_length_eq
        (by simp) (congrArg Fin.val huv))).trans
      (SumCheck.card_prime_dvd_le_of_le_two_pow (SumCheck.nodup_primeList _ _)
        (fun _ hp => (SumCheck.mem_primeList.1 hp).1) hΔ_pos hΔ_le)
  have h6m : 6 * φ.numVars ≤ 2 ^ scPrimeBits φ := by
    have : 6 * (φ.numVars + 1) < 2 ^ scPrimeBits φ := Nat.lt_pow_succ_log_self one_lt_two _
    omega
  exact ((Nat.mul_le_mul_left 6 (Finset.sum_le_card_nsmul _ f _ fun u _ => hf_le u)).trans_eq
    (mul_assoc _ _ _).symm).trans <|
    (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 6 hbad_card).trans h6m)).trans_eq
      (pow_add 2 _ _).symm

/-- For every prime `p` not dividing `|SharpSAT φ - K|`, fixed-prime sum-check soundness bounds
the false-acceptance probability by `1/6`. -/
private theorem scSound_goodPrime_sum (S W_blk : Polynomial ℕ) {x : SharpSATTarget}
    (adv : List Bool) :
    6 * ∑ u ∈ Finset.univ.filter (fun u => ¬scBadPrime x.formula
        (if x.target ≤ SharpSAT x.formula then SharpSAT x.formula - x.target
         else x.target - SharpSAT x.formula) u = true),
        scRowAcc S W_blk x adv u ≤
      2 ^ (scPrimeBits x.formula + x.formula.numVars * scFieldBits x.formula) := by
  set φ := x.formula
  set Δ := if x.target ≤ SharpSAT φ then SharpSAT φ - x.target else x.target - SharpSAT φ
  have := scPrimeLower_expand φ
  rw [Finset.mul_sum, pow_add]
  refine (Finset.sum_le_card_nsmul _ _ (2 ^ (φ.numVars * scFieldBits φ)) fun u hu => ?_).trans
    (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq (by simp)))
  have hnot : ¬scPrimeOf φ (BitString.binaryValue (List.ofFn u)) ∣ Δ := by
    simpa only [scBadPrime, decide_eq_true_eq] using (Finset.mem_filter.1 hu).2
  have hu_lt : BitString.binaryValue (List.ofFn u) < scPrimeCount φ := by
    simpa only [scPrimeCount, List.length_ofFn] using BitString.binaryValue_lt_two_pow (List.ofFn u)
  obtain ⟨hp_prime, hp_gt, -, hp_leW⟩ := scPrimeOf_props φ hu_lt
  dsimp only [scRowAcc]
  generalize scPrimeOf φ (BitString.binaryValue (List.ofFn u)) = p at hnot hp_prime hp_gt hp_leW ⊢
  have : Fact p.Prime := ⟨hp_prime⟩
  have hc_ne : ((x.target % p : ℕ) : ZMod p) ≠ (SharpSAT φ : ZMod p) := fun he => hnot <| by
    have hm := (ZMod.natCast_eq_natCast_iff' x.target (SharpSAT φ) p).1 (ZMod.natCast_mod .. ▸ he)
    dsimp only [Δ]
    split_ifs with hle
    · exact (Nat.modEq_iff_dvd' hle).1 hm
    · exact (Nat.modEq_iff_dvd' (Nat.le_of_not_ge hle)).1 hm.symm
  refine Nat.le_of_mul_le_mul_left ((by ring : p * (6 * _) = 6 * (p * _)).trans_le <|
    (Nat.mul_le_mul_left 6 (SumCheck.sumCheckVerify_sound φ (by omega) hp_leW _ hc_ne _)).trans <|
      (by ring : 6 * (2 * φ.numVars * φ.vars.length * 2 ^ (φ.numVars * scFieldBits φ)) =
        (12 * φ.numVars * φ.vars.length) * 2 ^ (φ.numVars * scFieldBits φ)).trans_le
        (Nat.mul_le_mul_right _ (by omega))) hp_prime.pos

private theorem sharpSATExactMAVerifier_sound (S W_blk P_adv : Polynomial ℕ)
    {x : SharpSATTarget} (hx : x ∉ SharpSATExact) :
    ∀ y : Fin (P_adv.eval (encSharpSATTarget x).length) → Bool,
      BoundedErrorAt encSharpSATTarget scRandPoly
        (fun z => sharpSATExactMAVerifier S W_blk P_adv (z.1, List.ofFn y ++ z.2)) x false := by
  set φ := x.formula
  intro y
  dsimp only [BoundedErrorAt]
  by_cases hK_le : x.target ≤ 2 ^ φ.numVars
  · let Vcoins (w : List Bool) : Bool :=
      let p := scPrimeOf φ (BitString.boundedBinaryValue (scPrimeCount φ) (w.take (scPrimeBits φ)))
      SumCheck.sumCheckVerify φ p (min p (x.target % p)) (scOracleOf S W_blk x (List.ofFn y) p)
        ((BitString.listRows φ.numVars (scFieldBits φ) (w.drop (scPrimeBits φ))).map fun row =>
          BitString.boundedBinaryValue (2 * scPrimeUpper φ) row % p)
    have hV_eq (coins : Fin (scRandPoly.eval (encSharpSATTarget x).length) → Bool) :
        sharpSATExactMAVerifier S W_blk P_adv (x, List.ofFn y ++ List.ofFn coins) =
          Vcoins ((List.ofFn coins).take (scPrimeBits φ + φ.numVars * scFieldBits φ)) := by
      rw [sharpSATExactMAVerifier_append S W_blk P_adv x List.length_ofFn]
      change (decide (x.target ≤ 2 ^ φ.numVars) && Vcoins (List.ofFn coins)) = _
      simp only [hK_le, decide_true, Bool.true_and, Vcoins, List.take_take,
        Nat.min_eq_left (Nat.le_add_right (scPrimeBits φ) _), List.drop_take,
        Nat.add_sub_cancel_left, BitString.listRows_take]
    simp_rw [hV_eq]
    have hrand_le : scPrimeBits φ + φ.numVars * scFieldBits φ ≤
        scRandPoly.eval (encSharpSATTarget x).length := scRandLen_le x
    refine BitString.mul_two_pow_le_mul_card_filter_take hrand_le (fun w => Vcoins w = false) ?_
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun w : Fin (scPrimeBits φ + φ.numVars * scFieldBits φ) → Bool =>
        Vcoins (List.ofFn w) = false)
    simp only [Bool.not_eq_false, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at htot
    suffices 6 * #{w : Fin (scPrimeBits φ + φ.numVars * scFieldBits φ) → Bool |
          Vcoins (List.ofFn w) = true} ≤
        2 * 2 ^ (scPrimeBits φ + φ.numVars * scFieldBits φ) by omega
    set Δ := if x.target ≤ SharpSAT φ then SharpSAT φ - x.target else x.target - SharpSAT φ
    have hΔ : 0 < Δ ∧ Δ ≤ 2 ^ φ.numVars := by
      have : SharpSAT φ ≠ x.target := hx
      have : SharpSAT φ ≤ 2 ^ φ.numVars := CNF.modelCount_le_two_pow_numVars φ
      dsimp only [Δ]
      split_ifs <;> omega
    rw [scSound_split S W_blk x (List.ofFn y),
      ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (fun u => scBadPrime φ Δ u = true),
      mul_add]
    exact (Nat.add_le_add
      (scSound_badPrime_sum hΔ.1 hΔ.2 fun _ => by
        simpa only [scRowAcc] using (Finset.card_filter_le _ _).trans_eq (by simp [φ]))
      (scSound_goodPrime_sum S W_blk (List.ofFn y))).trans_eq (by ring)
  · rw [Finset.filter_true_of_mem fun coins _ => by
        rw [sharpSATExactMAVerifier_append S W_blk P_adv x List.length_ofFn]
        simp [φ, hK_le],
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega

/-- **LFKN checkability of `#SAT` under `PP ⊆ P/poly`**
[Lund, Fortnow, Karloff and Nisan][LundFortnowKarloffNisan1992],
[Vinodchandran][Vinodchandran2005]: if `PP ⊆ P/poly`, then `SharpSATExact ∈ MA`. -/
theorem SharpSATExact_mem_MA_of_PP_subset_PPolyOn (hPP : PP encBits ⊆ PPolyOn encBits) :
    SharpSATExact ∈ MA encSharpSATTarget := by
  obtain ⟨L_prover, hL_PPoly, hL_spec⟩ := proverBitSet_mem_PPolyOn hPP
  obtain ⟨S, W_blk, P_adv, α_adv, hα_len, -, hα_eval⟩ :=
    PPoly.exists_evalAdvice hL_PPoly scQueryBoundPoly
  exact ⟨P_adv, scRandPoly, sharpSATExactMAVerifier S W_blk P_adv,
    computableInPolyTime_sharpSATExactMAVerifier S W_blk P_adv, fun x =>
      ⟨sharpSATExactMAVerifier_complete hL_spec hα_len hα_eval,
        sharpSATExactMAVerifier_sound S W_blk P_adv⟩⟩

/-! ### Collapse `PP ⊆ P/poly → PH ⊆ MA ⊆ PP` and Vinodchandran's theorem -/

private noncomputable def bitSharpSATTargetPoly (B_len : Polynomial ℕ) : Polynomial ℕ :=
  2 * B_len + 1 + (B_len + 1)

private noncomputable def bitSharpSATProofPoly (B_len q_e : Polynomial ℕ) : Polynomial ℕ :=
  (B_len + 1) + q_e.comp (bitSharpSATTargetPoly B_len)

/-- `MA` verifier deciding one bit `p_bit(|enc a|)` of `SharpSAT (r a)`: Merlin sends the claimed
count `K` in `K_bits(|enc a|)` bits together with an `MA` certificate for `(r a, K) ∈ SharpSATExact`
under `(q_e, p_e, V_e)`. -/
private def bitSharpSATVerifier {α : Type} (enc : α ↪ List Bool) (r : α → CNF ℕ)
    (K_bits Q p_bit q_e p_e : Polynomial ℕ) (V_e : SharpSATTarget × List Bool → Bool)
    (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  let K := BitString.binaryValue (x.2.take (K_bits.eval n))
  let inst : SharpSATTarget := ⟨r x.1, K⟩
  let m := (encSharpSATTarget inst).length
  let y_e := (x.2.drop (K_bits.eval n)).take (q_e.eval m)
  let coins_e := (x.2.drop (Q.eval n)).take (p_e.eval m)
  K.testBit (p_bit.eval n) && V_e (inst, y_e ++ coins_e)

private theorem bitSharpSATVerifier_pt {α : Type} {enc : α ↪ List Bool} {r : α → CNF ℕ}
    (hr : ComputableInPolyTime r enc encCNF)
    (K_bits Q p_bit q_e p_e : Polynomial ℕ) {V_e : SharpSATTarget × List Bool → Bool}
    (hV_e : ComputableInPolyTime V_e (encProd encSharpSATTarget encBits) encBool) :
    ComputableInPolyTime (bitSharpSATVerifier enc r K_bits Q p_bit q_e p_e V_e)
      (encProd enc encBits) encBool := by
  have : ComputableInPolyTime
      (fun x : α × List Bool => BitString.binaryValue (x.2.take (K_bits.eval (enc x.1).length)))
      (encProd enc encBits) encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp' (by polytime)
  polytime [bitSharpSATVerifier]

private theorem bitSharpSATTarget_poly_le {α : Type} {enc : α ↪ List Bool} {r : α → CNF ℕ}
    {B_len : Polynomial ℕ} (p : Polynomial ℕ) {a : α}
    (hB_len : (encCNF (r a)).length ≤ B_len.eval (enc a).length)
    {w_K : List Bool} (hw_K : w_K.length = (B_len + 1).eval (enc a).length) :
    p.eval (encSharpSATTarget ⟨r a, BitString.binaryValue w_K⟩).length ≤
      (p.comp (bitSharpSATTargetPoly B_len)).eval (enc a).length := by
  refine Polynomial.eval_comp (p := p) ▸ Polynomial.eval_mono p ?_
  have hbits : (encNat (BitString.binaryValue w_K)).length ≤ (B_len + 1).eval (enc a).length := by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
    simpa only [hw_K] using BitString.binaryValue_lt_two_pow w_K
  simp only [encSharpSATTarget_apply, encSharpSATTargetFields, length_encProd,
    bitSharpSATTargetPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_one] at hbits ⊢
  omega

private theorem bitSharpSATVerifier_run {α : Type} {enc : α ↪ List Bool} {r : α → CNF ℕ}
    {B_len p_bit q_e p_e : Polynomial ℕ} {V_e : SharpSATTarget × List Bool → Bool}
    {a : α} (hB_len : (encCNF (r a)).length ≤ B_len.eval (enc a).length)
    (y : Fin ((bitSharpSATProofPoly B_len q_e).eval (enc a).length) → Bool)
    (coins : Fin ((p_e.comp (bitSharpSATTargetPoly B_len)).eval (enc a).length) → Bool) :
    bitSharpSATVerifier enc r (B_len + 1) (bitSharpSATProofPoly B_len q_e) p_bit q_e p_e V_e
        (a, List.ofFn y ++ List.ofFn coins) =
      ((BitString.binaryValue ((List.ofFn y).take ((B_len + 1).eval (enc a).length))).testBit
          (p_bit.eval (enc a).length) &&
        V_e (⟨r a, BitString.binaryValue ((List.ofFn y).take ((B_len + 1).eval (enc a).length))⟩,
          ((List.ofFn y).drop ((B_len + 1).eval (enc a).length)).take
              (q_e.eval (encSharpSATTarget
                ⟨r a, BitString.binaryValue
                  ((List.ofFn y).take ((B_len + 1).eval (enc a).length))⟩).length) ++
            (List.ofFn coins).take
              (p_e.eval (encSharpSATTarget
                ⟨r a, BitString.binaryValue
                  ((List.ofFn y).take ((B_len + 1).eval (enc a).length))⟩).length))) := by
  have hQ_eval : (bitSharpSATProofPoly B_len q_e).eval (enc a).length =
      (B_len + 1).eval (enc a).length +
        (q_e.comp (bitSharpSATTargetPoly B_len)).eval (enc a).length := Polynomial.eval_add
  have hle : (B_len + 1).eval (enc a).length ≤ (List.ofFn y).length := by
    rw [List.length_ofFn]
    omega
  have hq' := bitSharpSATTarget_poly_le q_e hB_len (by rw [List.length_take, Nat.min_eq_left hle])
  dsimp only [bitSharpSATVerifier]
  rw [List.take_append_of_le_length hle, List.drop_append_of_le_length hle,
    List.take_append_of_le_length (by
      rw [List.length_drop, List.length_ofFn]
      omega),
    List.drop_left' List.length_ofFn]

private theorem bitSharpSATVerifier_complete {α : Type} {enc : α ↪ List Bool} {r : α → CNF ℕ}
    {B_len p_bit q_e p_e : Polynomial ℕ} {V_e : SharpSATTarget × List Bool → Bool}
    (hMA_e : IsMerlinArthurVerifier encSharpSATTarget q_e p_e V_e SharpSATExact)
    {a : α} (hB_len : (encCNF (r a)).length ≤ B_len.eval (enc a).length)
    (hbit : (SharpSAT (r a)).testBit (p_bit.eval (enc a).length) = true) :
    ∃ y : Fin ((bitSharpSATProofPoly B_len q_e).eval (enc a).length) → Bool,
      BoundedErrorAt enc (p_e.comp (bitSharpSATTargetPoly B_len))
        (fun z => bitSharpSATVerifier enc r (B_len + 1) (bitSharpSATProofPoly B_len q_e)
          p_bit q_e p_e V_e (z.1, List.ofFn y ++ z.2))
        a true := by
  set K := SharpSAT (r a)
  have hK_lt : K < 2 ^ (B_len + 1).eval (enc a).length := by
    have := ((CNF.numVars_le_length_vars (r a)).trans (SAT.length_vars_le (r a))).trans hB_len
    simp only [Polynomial.eval_add, Polynomial.eval_one]
    exact (CNF.modelCount_le_two_pow_numVars (r a)).trans_lt
      (Nat.pow_lt_pow_right one_lt_two (by omega))
  obtain ⟨u_K, hu_K⟩ := BitString.exists_binaryValue_eq hK_lt
  obtain ⟨y₀, hy₀⟩ := (hMA_e ⟨r a, K⟩).1 rfl
  have hq_le := hu_K ▸ bitSharpSATTarget_poly_le q_e hB_len (w_K := List.ofFn u_K) List.length_ofFn
  have hp_le := hu_K ▸ bitSharpSATTarget_poly_le p_e hB_len (w_K := List.ofFn u_K) List.length_ofFn
  have hQ_eval : (bitSharpSATProofPoly B_len q_e).eval (enc a).length =
      (B_len + 1).eval (enc a).length +
        (q_e.comp (bitSharpSATTargetPoly B_len)).eval (enc a).length := Polynomial.eval_add
  let y : Fin ((bitSharpSATProofPoly B_len q_e).eval (enc a).length) → Bool :=
    BitString.ofList _ (List.ofFn u_K ++ List.ofFn y₀)
  have hy_take : (List.ofFn y).take ((B_len + 1).eval (enc a).length) = List.ofFn u_K := by
    rw [BitString.ofFn_ofList_eq_take, List.take_take, Nat.min_eq_left (by omega),
      List.append_assoc, List.take_left' List.length_ofFn]
  have hy_drop : ((List.ofFn y).drop ((B_len + 1).eval (enc a).length)).take
      (q_e.eval (encSharpSATTarget ⟨r a, K⟩).length) = List.ofFn y₀ := by
    rw [BitString.ofFn_ofList_eq_take, List.drop_take, List.append_assoc,
      List.drop_left' List.length_ofFn, List.take_take, Nat.min_eq_left (by omega),
      List.take_left' List.length_ofFn]
  exact ⟨y, by
    simpa only [BoundedErrorAt, bitSharpSATVerifier_run hB_len y, hy_take, hu_K, hy_drop, hbit,
      Bool.true_and] using BitString.mul_two_pow_le_mul_card_filter_take hp_le
        (fun w => V_e (⟨r a, K⟩, List.ofFn y₀ ++ w) = true) hy₀⟩

private theorem bitSharpSATVerifier_sound {α : Type} {enc : α ↪ List Bool} {r : α → CNF ℕ}
    {B_len p_bit q_e p_e : Polynomial ℕ} {V_e : SharpSATTarget × List Bool → Bool}
    (hMA_e : IsMerlinArthurVerifier encSharpSATTarget q_e p_e V_e SharpSATExact)
    {a : α} (hB_len : (encCNF (r a)).length ≤ B_len.eval (enc a).length)
    (hbit_false : (SharpSAT (r a)).testBit (p_bit.eval (enc a).length) ≠ true) :
    ∀ y : Fin ((bitSharpSATProofPoly B_len q_e).eval (enc a).length) → Bool,
      BoundedErrorAt enc (p_e.comp (bitSharpSATTargetPoly B_len))
        (fun z => bitSharpSATVerifier enc r (B_len + 1) (bitSharpSATProofPoly B_len q_e)
          p_bit q_e p_e V_e (z.1, List.ofFn y ++ z.2))
        a false := by
  have hQ_eval : (bitSharpSATProofPoly B_len q_e).eval (enc a).length =
      (B_len + 1).eval (enc a).length +
        (q_e.comp (bitSharpSATTargetPoly B_len)).eval (enc a).length := Polynomial.eval_add
  intro y
  dsimp only [BoundedErrorAt]
  let w_K := (List.ofFn y).take ((B_len + 1).eval (enc a).length)
  have hwK_len : w_K.length = (B_len + 1).eval (enc a).length := by
    rw [List.length_take, List.length_ofFn, Nat.min_eq_left (by omega)]
  let K := BitString.binaryValue w_K
  by_cases hbit : K.testBit (p_bit.eval (enc a).length) = true
  · have hq_le := bitSharpSATTarget_poly_le q_e hB_len hwK_len
    let y_e := ((List.ofFn y).drop ((B_len + 1).eval (enc a).length)).take
      (q_e.eval (encSharpSATTarget ⟨r a, K⟩).length)
    have hye_len : y_e.length = q_e.eval (encSharpSATTarget ⟨r a, K⟩).length := by
      dsimp only [y_e, K]
      rw [List.length_take, List.length_drop, List.length_ofFn, Nat.min_eq_left (by omega)]
    have hrej := (hMA_e ⟨r a, K⟩).2 (fun heq => hbit_false (heq ▸ hbit)) (BitString.ofList _ y_e)
    rw [BitString.ofFn_ofList hye_len] at hrej
    dsimp only [y_e, K, w_K] at hbit hrej ⊢
    simpa only [bitSharpSATVerifier_run hB_len y, hbit, Bool.true_and] using
      BitString.mul_two_pow_le_mul_card_filter_take (bitSharpSATTarget_poly_le p_e hB_len hwK_len)
        (fun w => V_e (⟨r a,
            BitString.binaryValue ((List.ofFn y).take ((B_len + 1).eval (enc a).length))⟩,
          ((List.ofFn y).drop ((B_len + 1).eval (enc a).length)).take _ ++ w) = false) hrej
  · rw [Finset.filter_true_of_mem fun coins _ => by
      rw [bitSharpSATVerifier_run hB_len y coins]
      change (K.testBit (p_bit.eval (enc a).length) && _) = false
      rw [Bool.eq_false_iff.2 hbit, Bool.false_and]]
    simp

/-- **Collapse of `PH` into `MA` under `PP ⊆ P/poly`** [Vinodchandran][Vinodchandran2005]:
by Toda's theorem and parsimonious Cook–Levin, every `PH` problem reduces to one bit of
`SharpSAT (r a)`, certified in `MA` via `SharpSATExact`. -/
theorem PH_subset_MA_of_PP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hPP : PP encBits ⊆ PPolyOn encBits) : PH enc ⊆ MA enc := by
  intro L hL
  obtain ⟨f, hf, p_bit, hL_bit⟩ :=
    exists_SharpP_testBit_of_mem_BPOp_ParityP (PH_subset_BPOp_ParityP hL)
  obtain ⟨r, hr, hfr⟩ := CookLevin.SharpSAT_sharpPHard enc f hf
  obtain ⟨q_e, p_e, V_e, hV_e, hMA_e⟩ := SharpSATExact_mem_MA_of_PP_subset_PPolyOn hPP
  obtain ⟨B_len, hB_len⟩ :=
    ((ComputableInPolyTime.encoding_length encCNF).comp' hr).polyBounded.exists_polynomial
  exact ⟨bitSharpSATProofPoly B_len q_e, p_e.comp (bitSharpSATTargetPoly B_len),
    bitSharpSATVerifier enc r (B_len + 1) (bitSharpSATProofPoly B_len q_e) p_bit q_e p_e V_e,
    bitSharpSATVerifier_pt hr (B_len + 1) (bitSharpSATProofPoly B_len q_e) p_bit q_e p_e hV_e,
    fun a => ⟨fun ha => bitSharpSATVerifier_complete hMA_e (hB_len a) (hfr a ▸ (hL_bit a).1 ha),
      fun ha => bitSharpSATVerifier_sound hMA_e (hB_len a) fun hbit =>
        ha ((hL_bit a).2 ((hfr a).symm ▸ hbit))⟩⟩

/-- **Collapse of `PH` into `PP` under `PP ⊆ P/poly`**, combining `PH ⊆ MA` and `MA ⊆ PP`. -/
theorem PH_subset_PP_of_PP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hPP : PP encBits ⊆ PPolyOn encBits) : PH enc ⊆ PP enc :=
  (PH_subset_MA_of_PP_subset_PPolyOn hPP).trans MA_subset_PP

/-- **Vinodchandran's theorem** [Vinodchandran][Vinodchandran2005]: for every fixed `k`, some
language in `PP` lies in no circuit-size class `SIZE (c (n + 1) ^ k)` (either `PP ⊄ P/poly`, or
`PP ⊆ P/poly` collapses `PH ⊆ PP` and imports Kannan's `Σ₃` lower bound). -/
theorem exists_mem_PP_notMem_SIZE (k : ℕ) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ PP encBits ∧
      ∀ c, L ∉ SIZE fun n => c * (n + 1) ^ k := by
  by_cases hPP : PP encBits ⊆ PPolyOn encBits
  · exact ⟨Kannan.language k,
      PH_subset_PP_of_PP_subset_PPolyOn hPP
        (SigmaP_subset_PH 3 (Kannan.language_mem_SigmaP_three k)),
      Kannan.language_notMem_SIZE k⟩
  · obtain ⟨L, hLPP, hLnP⟩ := Set.not_subset.1 hPP
    exact ⟨L, hLPP, fun c hc => hLnP (mem_PPolyOn_encBits_iff.2
      (mem_PPoly_iff_exists_mem_SIZE.2 ⟨max c k, SIZE_mono (fun n => Nat.mul_le_mul
        (le_max_left c k) (Nat.pow_le_pow_right n.succ_pos (le_max_right c k))) hc⟩))⟩

end Cslib.Complexity
