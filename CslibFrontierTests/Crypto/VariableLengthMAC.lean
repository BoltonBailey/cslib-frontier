/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Computational.WeakPRF
import CslibFrontier.Crypto.Protocols.MAC.PolynomialEvaluation
import CslibFrontier.Crypto.Protocols.MAC.VariableLength
import CslibFrontier.Tactic.PolyTime.Init
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Algebra.Field.ZMod

/-!
# Variable-length MAC, weak PRF, and polynomial MAC tests
-/

set_option linter.privateModule false

/-!
## Tests for the blockwise variable-length MAC

Concrete evaluations of the block encoding and API checks for
`CslibFrontier.Crypto.Protocols.MAC.VariableLength`.
-/

section

namespace Cslib.Crypto.VariableLengthMACTests
open Cslib.Crypto Cslib.Crypto.BlockwiseMAC

/-- A `3`-bit identifier. -/
def ident : List Bool := [true, false, false]

/-- The block `000`. -/
def zeros : List Bool := [false, false, false]

/-- The block `111`. -/
def ones : List Bool := [true, true, true]

/-- `BitString.lowBits` writes the low bit first: `5 = 101₂`. -/
example : BitString.lowBits 3 5 = [true, false, true] := by decide

/-- A `12`-bit fixed-length input has `3`-bit fields. -/
example : fieldWidth 12 = 3 := by decide

/-- A `4`-bit message has two `3`-bit blocks; the second is padded with zeros. -/
example : blockCount 3 4 = 2 ∧ messageBlock 3 [true, false, true, true] 1 = [true, false, false] :=
  by decide

/-- Each block input of the construction is `12` bits long. -/
example : (blockInputs fullEncoder 12 ident (zeros ++ ones)).map List.length = [12, 12] := by
  decide

/-- Messages of length `0` or `2 ^ 3` are outside the domain and get no block inputs. -/
example : blockInputs fullEncoder 12 ident [] = [] ∧
    blockInputs fullEncoder 12 ident (List.replicate 8 true) = [] := by
  decide

/-- Without the index, swapping the two blocks only reverses the block inputs. -/
example : blockInputs noIndexEncoder 12 ident (ones ++ zeros) =
    (blockInputs noIndexEncoder 12 ident (zeros ++ ones)).reverse := by
  decide

/-- With the index, swapping the two blocks changes the block inputs. -/
example : blockInputs fullEncoder 12 ident (ones ++ zeros) ≠
    (blockInputs fullEncoder 12 ident (zeros ++ ones)).reverse := by
  decide

/-- Without the length, the one-block message `zeros` reuses the first block input of
`zeros ++ ones`. -/
example : blockInputs noLengthEncoder 12 ident zeros =
    (blockInputs noLengthEncoder 12 ident (zeros ++ ones)).take 1 := by
  decide

/-- Without the identifier, block inputs of different queries can be combined. -/
example : blockInputs noIdentifierEncoder 12 ident (zeros ++ ones) =
    (blockInputs noIdentifierEncoder 12 [false, true, true] (zeros ++ zeros)).take 1 ++
      (blockInputs noIdentifierEncoder 12 ones (ones ++ ones)).drop 1 := by
  decide

open Probability in
/-- The concrete bound applies to any adversary with at most `Q` signing queries. -/
example (M : MACScheme) (A : BlockwiseMACAdversary) (n Q : ℕ)
    (hA : ProbOracleComp.IsQueryBounded (A n) Q) :
    Pr[M.blockwiseGame fullEncoder A n] ≤
      Pr[M.eufCmaGame (M.blockwiseReduction fullEncoder A) n] +
        ((∑ i ∈ Finset.range Q, i : ℕ) : ℝ) / 2 ^ fieldWidth (M.msgLen n) :=
  M.blockwiseGame_le A n Q hA

open Probability in
/-- At `L = 12` the separations apply, since `fieldWidth 12 = 3`. -/
example (M : MACScheme) (n : ℕ) (hL : M.msgLen n = 12) :
    Pr[M.blockwiseGame noIndexEncoder M.swapBlocksAdversary n] = 1 :=
  M.blockwiseGame_noIndex n (by rw [hL]; decide)

open Probability Turing.MultiTapeTM in
/-- Honest blockwise signing, verification, and the blockwise EUF-CMA game are polynomial-time. -/
example (M : MACScheme) (F : BlockwiseMACForger) (hF : IsOraclePPT encForgerOutput F) :
    IsPPTOn encSignInput encTag
      (fun p : ℕ × List Bool × List Bool => M.blockwiseSign fullEncoder p.1 p.2.1 p.2.2) ∧
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool × Tag =>
        M.blockwiseVerify fullEncoder p.1 p.2.1 p.2.2.1 p.2.2.2)
      encVerifyInput encBool ∧
    IsPPT encBool (fun n _ => M.blockwiseGame fullEncoder F.toAdversary n) :=
  ⟨M.isPPTOn_blockwiseSign isPolyTimeEncoder_fullEncoder,
    M.computableInPolyTime_blockwiseVerify isPolyTimeEncoder_fullEncoder,
    M.isPPT_blockwiseGame isPolyTimeEncoder_fullEncoder hF⟩

open Probability Turing.MultiTapeTM in
/-- The truncated reduction `blockwiseBoundedReduction` is uniformly strict oracle PPT. -/
example (M : MACScheme) (tagBound : ℕ → ℕ)
    (htagBound : ComputableInPolyTime tagBound encUnary encUnary)
    (F : BlockwiseMACForger) (hF : IsOraclePPT encForgerOutput F) :
    IsOraclePPT (encProd encBits encBits)
      (M.blockwiseBoundedReduction fullEncoder tagBound F) :=
  M.isOraclePPT_blockwiseBoundedReduction isPolyTimeEncoder_fullEncoder htagBound hF

/-- Uniform EUF-CMA security lifts to `BlockwiseEUFCMA fullEncoder` when `M.msgLen` is
polynomially lower-bounded. -/
example (M : MACScheme) (h : M.EUFCMA) (hmsgLen : PolynomiallyLowerBounded M.msgLen) :
    M.BlockwiseEUFCMA fullEncoder :=
  h.blockwiseEUFCMA hmsgLen

/-- Omitting any field breaks uniform `BlockwiseEUFCMA` once `3 ≤ fieldWidth (M.msgLen n)`
eventually. -/
example (M : MACScheme) (hw : ∀ᶠ n in Filter.atTop, 3 ≤ fieldWidth (M.msgLen n)) :
    ¬ M.BlockwiseEUFCMA noIndexEncoder ∧
      ¬ M.BlockwiseEUFCMA noLengthEncoder ∧
      ¬ M.BlockwiseEUFCMA noIdentifierEncoder :=
  ⟨M.not_blockwiseEUFCMA_noIndexEncoder hw,
    M.not_blockwiseEUFCMA_noLengthEncoder hw,
    M.not_blockwiseEUFCMA_noIdentifierEncoder hw⟩

open Probability Turing.MultiTapeTM in
/-- Concrete `MACScheme` (`msgLen = id`, message-echo tag) instantiating the blockwise nonvacuity
separations without universally quantified scheme hypotheses. -/
noncomputable def echoBlockMAC : MACScheme :=
  prfMAC (fun _ msg => msg) (ComputableInPolyTime.snd _ _)

/-- **`BlockwiseEUFCMA` fails unconditionally on `echoBlockMAC`** when any of the block index,
message length, or message identifier is omitted (`3 ≤ n / 4 = fieldWidth n` for all `n ≥ 12`). -/
theorem not_blockwiseEUFCMA_echoBlockMAC :
    ¬ echoBlockMAC.BlockwiseEUFCMA noIndexEncoder ∧
      ¬ echoBlockMAC.BlockwiseEUFCMA noLengthEncoder ∧
      ¬ echoBlockMAC.BlockwiseEUFCMA noIdentifierEncoder := by
  have hw : ∀ᶠ n in Filter.atTop, 3 ≤ fieldWidth (echoBlockMAC.msgLen n) :=
    Filter.eventually_atTop.mpr ⟨12, fun n hn => by
      change 3 ≤ n / 4
      omega⟩
  exact ⟨echoBlockMAC.not_blockwiseEUFCMA_noIndexEncoder hw,
    echoBlockMAC.not_blockwiseEUFCMA_noLengthEncoder hw,
    echoBlockMAC.not_blockwiseEUFCMA_noIdentifierEncoder hw⟩

open Probability Turing.MultiTapeTM in
/-- Concrete strict oracle-PPT certificates for the three 2-query attack forgers. -/
example (M : MACScheme) :
    IsOraclePPT encForgerOutput (M.swapBlocksAdversary.toForger fun n _ => n) ∧
      IsOraclePPT encForgerOutput (M.truncateAdversary.toForger fun n _ => n) ∧
      IsOraclePPT encForgerOutput (M.mixBlocksAdversary.toForger fun n _ => n) :=
  ⟨M.isOraclePPT_toForger_swapBlocksAdversary (by fun_prop),
    M.isOraclePPT_toForger_truncateAdversary (by fun_prop),
    M.isOraclePPT_toForger_mixBlocksAdversary (by fun_prop)⟩

open Probability Turing.MultiTapeTM in
/-- An ordinary `module` client can establish `IsPolyTimeEncoder` for a custom block encoder from
a machine certificate and apply the generic blockwise efficiency rules. -/
example (M : MACScheme) :
    let zeroEncoder : Encoder := fun _ L _ _ _ _ => List.replicate L false
    IsPolyTimeEncoder zeroEncoder ∧
      IsPPTOn encSignInput encTag
        (fun p : ℕ × List Bool × List Bool => M.blockwiseSign zeroEncoder p.1 p.2.1 p.2.2) ∧
      ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool × Tag =>
          M.blockwiseVerify zeroEncoder p.1 p.2.1 p.2.2.1 p.2.2.2)
        encVerifyInput encBool := by
  intro zeroEncoder
  have hE : IsPolyTimeEncoder zeroEncoder := by
    unfold IsPolyTimeEncoder zeroEncoder
    fun_prop
  exact ⟨hE, M.isPPTOn_blockwiseSign hE, M.computableInPolyTime_blockwiseVerify hE⟩

/-! ### External `module` checks for `@[expose]` blockwise MAC API -/

open Probability Turing.MultiTapeTM in
private noncomputable def idMAC : MACScheme :=
  { msgLen := fun _ => 12
    msgLen_polyTime := by realize_ppt
    keyGen := fun _ => pure []
    sign := fun _ m => pure m
    verify := fun _ m t => decide (t = m)
    keyGen_ppt := by realize_ppt
    sign_ppt := by realize_ppt
    verify_polyTime := by realize_ppt
    verify_sign := fun _ _ _ _ _ t ht => by
      rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at ht
      simp [ht] }

open Probability Turing.MultiTapeTM in
/-- Unfolding checks across the `module` boundary for `@[expose]` `tagDecoder`, `freshBlockPair`,
and (transitively) `authenticatedInputs`. -/
example :
    tagDecoder.decode (encTag (ident, [zeros, ones])) = (ident, [zeros, ones]) ∧
    freshBlockPair fullEncoder 12 [(zeros ++ ones, (ident, [zeros, ones]))]
      (zeros ++ ones) (ident, [zeros, ones]) = ([], []) ∧
    freshBlockPair fullEncoder 12 [(zeros ++ ones, (ident, [zeros, ones]))]
      (ones ++ zeros) (ident, [ones, zeros]) =
        (fullEncoder 3 12 ident 6 1 ones, ones) := by
  refine ⟨?_, by decide, by decide⟩
  simp only [tagDecoder, encTag, encProd, Decoder.pair, Decoder.list, Decoder.bits,
    Function.Embedding.coeFn_mk, undelimit_delimit_append, dropDelimited_delimit_append,
    frames_encList, List.map_id, id_eq, List.map_cons, List.map_nil, encBits_apply]

open Probability Turing.MultiTapeTM in
/-- Cross-`module` unfolding of `BlockwiseMACForger.toAdversary`, `blockwiseWordSigningOracle`,
`blockwiseSimulator`, and `blockwiseReduction`. -/
example (F : BlockwiseMACForger) (n : ℕ) (sk m : List Bool) (log : List (List Bool × Tag)) :
    (F.toAdversary n = ProbOracleComp.simulate
        (fun request : Unit × List Bool => do
          let tag ← ProbOracleComp.query (spec := fun _ : List Bool => Tag) request.2
          return encTag tag)
        (F n [])) ∧
    (idMAC.blockwiseWordSigningOracle fullEncoder n sk ((), m) log = do
      let tag ← idMAC.blockwiseSign fullEncoder n sk m
      return (encTag tag, (m, tag) :: log)) ∧
    (idMAC.blockwiseSimulator fullEncoder n m log = do
      let r ← ProbOracleComp.sample (BitString.sampleList (fieldWidth (idMAC.msgLen n)))
      let tags ← (blockInputs fullEncoder (idMAC.msgLen n) r m).mapM fun x =>
        (ProbOracleComp.query ((), x) : FunctionOracleComp Unit (List Bool))
      return ((r, tags), (m, (r, tags)) :: log)) ∧
    (idMAC.blockwiseReduction fullEncoder F.toAdversary n [] = do
      let ((msg, tag), log') ← (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (idMAC.blockwiseSimulator fullEncoder n)) (F.toAdversary n)).run []
      return freshBlockPair fullEncoder (idMAC.msgLen n) log' msg tag) :=
  ⟨rfl, rfl, rfl, rfl⟩

open Probability in
/-- Positive and negative `blockwiseVerify` witnesses on `idMAC` at `L = 12` together with an
`eval_blockwiseSigningOracle` support witness. -/
example :
    let tag1 : Tag := (ident, blockInputs fullEncoder 12 ident (zeros ++ ones))
    let badTag : Tag := (ident, [zeros])
    idMAC.blockwiseVerify fullEncoder 0 [] (zeros ++ ones) tag1 = true ∧
    idMAC.blockwiseVerify fullEncoder 0 [] (zeros ++ ones) badTag = false ∧
    idMAC.blockwiseVerify fullEncoder 0 [] [] (ident, []) = false ∧
    ((tag1, [(zeros ++ ones, tag1)]) ∈
      (ProbComp.eval
        (idMAC.blockwiseSigningOracle fullEncoder 0 [] (zeros ++ ones) [])).support) := by
  intro tag1 badTag
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine idMAC.blockwiseVerify_of_forall₂ fullEncoder (by decide) (by decide) ?_
    dsimp only [tag1, idMAC]
    rw [List.forall₂_same]
    intro x _
    simp
  · decide
  · decide
  · rw [idMAC.eval_blockwiseSigningOracle]
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    refine ⟨ident, BitString.mem_support_uniformList_iff.mpr (by decide), tag1.2, ?_, rfl⟩
    dsimp only [idMAC, tag1]
    rw [List.mapM_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff]
    simp

open Probability in
/-- Concrete 1-query non-forging adversary fails `blockwiseGame` and `blockwiseRepeatGame`
on `idMAC`, exercising `eval_blockwiseGame` and `eval_blockwiseRepeatGame`. -/
example :
    let singleQueryAdv : BlockwiseMACAdversary := fun _ => do
      let tag ← ProbOracleComp.query (spec := fun _ : List Bool => Tag) (zeros ++ ones)
      return (zeros ++ ones, tag)
    ProbComp.eval (idMAC.blockwiseGame fullEncoder singleQueryAdv 0) true = 0 ∧
      ProbComp.eval (idMAC.blockwiseRepeatGame fullEncoder singleQueryAdv 0) true = 0 := by
  intro singleQueryAdv
  have hsupp : ∀ sk out,
      out ∈ (idMAC.blockwiseRun fullEncoder singleQueryAdv 0 sk).support →
      ∃ r tags, out = ((zeros ++ ones, (r, tags)), [(zeros ++ ones, (r, tags))]) := by
    intro sk out hout
    simp only [MACScheme.blockwiseRun, singleQueryAdv, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      idMAC.eval_blockwiseSigningOracle, PMF.bind_bind, PMF.pure_bind,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hout
    rcases hout with ⟨r, _, tags, _, rfl⟩
    exact ⟨r, tags, rfl⟩
  have hzero : ∀ (f : List Bool → (List Bool × Tag) × List (List Bool × Tag) → PMF Bool),
      (∀ sk r tags,
        f sk ((zeros ++ ones, (r, tags)), [(zeros ++ ones, (r, tags))]) = PMF.pure false) →
      ((ProbComp.eval (idMAC.keyGen 0)).bind fun sk =>
        (idMAC.blockwiseRun fullEncoder singleQueryAdv 0 sk).bind (f sk)) true = 0 := by
    intro f hf
    simp only [PMF.bind_apply, tsum_eq_zero_iff, mul_eq_zero]
    intro sk
    by_cases hsk : sk ∈ (ProbComp.eval (idMAC.keyGen 0)).support
    · right
      rintro ⟨⟨msg, tag⟩, log⟩
      by_cases hout :
          ((msg, tag), log) ∈ (idMAC.blockwiseRun fullEncoder singleQueryAdv 0 sk).support
      · obtain ⟨r, tags, heq⟩ := hsupp sk _ hout
        right
        rw [heq, hf sk r tags, PMF.pure_apply]
        simp
      · left; exact (PMF.apply_eq_zero_iff _ _).mpr hout
    · left; exact (PMF.apply_eq_zero_iff _ _).mpr hsk
  refine ⟨?_, ?_⟩
  · rw [idMAC.eval_blockwiseGame]
    refine hzero _ fun sk r tags => ?_
    simp
  · rw [idMAC.eval_blockwiseRepeatGame]
    refine hzero _ fun sk r tags => ?_
    simp

end Cslib.Crypto.VariableLengthMACTests

end

/-!
## Tests for weak pseudorandom functions and polynomial-evaluation hashes

The zero patch is evaluated on small inputs, the forger is run against the MAC built from a
patched toy family, and the zero-patch bound is instantiated for an adversary making one call.
The polynomial-evaluation hashes are evaluated over `ZMod 5` with messages of length below `2`.
One length code is injective and never zero, so all three positive results apply; another is
injective but codes length one as zero, so the two counterexamples apply, and the resulting
key-independent collision is checked directly.
-/

namespace CslibFrontierTests.Crypto.WeakPRFAndPolyMAC

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Zero patching -/

/-- Bitwise negation of the query, ignoring the key. -/
def negate (_ query : List Bool) : List Bool := query.map not

example : zeroPatch negate [true, true] [false, false] = [false, false] := by decide

example : zeroPatch negate [true, true] [true, false] = [false, true] := by decide

/-- The key, answered on every query. -/
def keyFamily (key _ : List Bool) : List Bool := key

theorem computableInPolyTime_keyFamily :
    ComputableInPolyTime (fun pair : List Bool × List Bool => keyFamily pair.1 pair.2)
      (encProd encBits encBits) encBits := by
  unfold keyFamily
  fun_prop

/-- The forger wins outright against the MAC built from the patched key family. -/
example (n : ℕ) :
    ProbComp.eval ((prfMAC (zeroPatch keyFamily)
      (computableInPolyTime_zeroPatch computableInPolyTime_keyFamily)).eufCmaGame
        zeroForger n) = PMF.pure true :=
  eval_eufCmaGame_prfMAC_zeroPatch_zeroForger _ n

example : ¬ (prfMAC (zeroPatch keyFamily)
    (computableInPolyTime_zeroPatch computableInPolyTime_keyFamily)).EUFCMA :=
  not_eufCma_prfMAC_zeroPatch _

example : ¬ PseudorandomFunction (zeroPatch keyFamily) :=
  not_pseudorandomFunction_zeroPatch keyFamily

/-- Ask for one weak sample and accept when it is all-zero. -/
noncomputable def zeroSampleTest : OracleDistinguisher := fun n _ => do
  let sample ← ProbOracleComp.query ((), [])
  return sample == List.replicate (2 * n) false

theorem isQueryBounded_zeroSampleTest (n : ℕ) : (zeroSampleTest n []).IsQueryBounded 1 := by
  simpa only [zeroSampleTest, Nat.add_zero] using
    (ProbOracleComp.IsQueryBounded.query ((), [])).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0

/-- Against one call, zero patching moves the weak real game by at most `2⁻ⁿ`. -/
example (n : ℕ) :
    (Game.advantage (ProbComp.eval (weakPrfRealGame (zeroPatch negate) zeroSampleTest n))
      (ProbComp.eval (weakPrfRealGame negate zeroSampleTest n)) : ℝ) ≤ 1 / 2 ^ n := by
  simpa only [Nat.cast_one] using
    advantage_weakPrfRealGame_zeroPatch_le negate zeroSampleTest n 1
      (isQueryBounded_zeroSampleTest n)

example {family : List Bool → List Bool → List Bool} (hprf : PseudorandomFunction family) :
    WeakPseudorandomFunction (zeroPatch family) :=
  hprf.weakPseudorandomFunction.zeroPatch

/-! ### Polynomial-evaluation hashes over `ZMod 5` -/

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

open PolynomialEvaluation

/-- Length code `d ↦ d + 1`: injective and never zero. -/
def shiftedLength (d : Fin 2) : ZMod 5 := d.val + 1

/-- Length code `d ↦ 1 - d`: injective, but codes length one as zero. -/
def flippedLength (d : Fin 2) : ZMod 5 := ((1 - d.val : ℕ) : ZMod 5)

theorem shiftedLength_injective : Function.Injective shiftedLength := by decide

theorem shiftedLength_ne_zero (d : Fin 2) (hd : d.val ≠ 0) : shiftedLength d ≠ 0 := by
  revert d; decide

theorem flippedLength_injective : Function.Injective flippedLength := by decide

theorem flippedLength_one : flippedLength ⟨1, by norm_num⟩ = 0 := by decide

/-- The empty message. -/
def empty : Message (ZMod 5) 2 := ⟨[], by simp⟩

/-- A one-letter message. -/
def letter (c : ZMod 5) : Message (ZMod 5) 2 := ⟨[c], by simp⟩

-- With `shiftedLength`, `letter 3` has coefficients `[3, 2]`; at `k = 2` the four hashes are
-- `3·4 + 2·2`, `2⁰·(3·4 + 2·2)`, `3·2 + 2` and `3·2 + 2·4`.
example : PolynomialEvaluation.hash shiftedLength 2 (letter 3) = 1 := by decide
example : fixedTopHash shiftedLength 2 (letter 3) = 1 := by decide
example : constantTermHash shiftedLength 2 (letter 3) = 3 := by decide
example : ascendingHash shiftedLength 2 (letter 3) = 4 := by decide

example : IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 5))
    (PolynomialEvaluation.hash shiftedLength) (2 / 5) := by
  simpa [ZMod.card] using isDeltaUniversalHash_hash shiftedLength_injective

example : IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 5)) (fixedTopHash shiftedLength)
    (2 / 5) := by
  simpa [ZMod.card] using isDeltaUniversalHash_fixedTopHash shiftedLength_ne_zero

example : IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 5)) (ascendingHash shiftedLength)
    (2 / 5) := by
  simpa [ZMod.card] using isDeltaUniversalHash_ascendingHash shiftedLength_ne_zero

/-- With `flippedLength`, the empty message and `letter 1` collide under every key. -/
example : ∀ k : ZMod 5, ascendingHash flippedLength k empty =
    ascendingHash flippedLength k (letter 1) := by decide

theorem two_fifths_lt_one : (2 / 5 : ENNReal) < 1 :=
  (ENNReal.div_lt_iff (by norm_num) (by norm_num)).2 (by norm_num)

example : ¬ IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 5)) (fixedTopHash flippedLength)
    (2 / 5) :=
  not_isDeltaUniversalHash_fixedTopHash (by norm_num) flippedLength_one two_fifths_lt_one

example : ¬ IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 5)) (ascendingHash flippedLength)
    (2 / 5) :=
  not_isDeltaUniversalHash_ascendingHash (by norm_num) flippedLength_one two_fifths_lt_one

example : ¬ IsDeltaUniversalHash (PMF.uniformOfFintype (ZMod 5))
    (constantTermHash shiftedLength) (2 / 5) :=
  not_isDeltaUniversalHash_constantTermHash shiftedLength (by norm_num) two_fifths_lt_one

end CslibFrontierTests.Crypto.WeakPRFAndPolyMAC
