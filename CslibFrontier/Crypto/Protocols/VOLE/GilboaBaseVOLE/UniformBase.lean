/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Protocols.VOLE.GilboaBaseVOLE
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Sharing
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Game.PiHybrid
import CslibFrontier.Crypto.Protocols.OT.BaseOT.Uniform
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Shared Word-Level VOLE Correlation Record and Bit-Ring Families

Provides the shared uniform-complexity VOLE encoding and ring infrastructure consumed by
semi-honest Forward and Reverse Gilboa Base-VOLE security formalizations under #5293 and #13167:

1. **Word-level VOLE records and encodings:** `WordVOLECorr`, its framed structure encoding
   `encWordVOLECorr`, and the shared word-level ring-vector input encoding `encWordVecInput`.
2. **Growing dyadic commutative-ring family (`BitRingFamily`):** pairs
   `Carrier n ≃ BitString (bitLen n)` with length-bounded polynomial-time word arithmetic
   (`wordZero`, `wordAdd`, `wordNeg`, `wordMul`), giving exact fair-coin uniform sampling
   (`BitString.sampleList (bitLen n)`), polynomial-time list sums (`wordSum`), basis-dot-bit
   decoding (`wordToDelta`), vector canonicalization (`wordCanonVec`), and uniform strict-PPT
   additive secret sharing (`wordSampleAdditiveShares`, matching `ProbComp.sampleAdditiveShares`).
3. **Canonical growing product-ring inhabitants (`bitVecRingFamilyOf`, `bitVecRingFamily`):**
   `Fin (len n) → ZMod 2` with coordinate bitwise XOR/AND arithmetic for any `len : ℕ → ℕ`,
   together with its `(· + 1)` specialization `bitVecRingFamily` whose standard coordinate
   𝔽₂-basis encodes directly to `BitString.listSingles (n + 1)`.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.WordVOLECorr`,
  `Cslib.Crypto.Protocols.VOLE.encWordVOLECorr`,
  `Cslib.Crypto.Protocols.VOLE.encWordVecInput`: word-level VOLE correlation record and shared
  framed multi-tape encodings.
* `Cslib.Crypto.Protocols.VOLE.BitRingFamily`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.IsEfficient`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.encodeElem`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.decodeElem`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.encodeVec`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.decodeVec`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.encodeVOLECorr`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordCanonVec`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordSub`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordSum`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordToDelta`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordSampleAdditiveShares`: growing dyadic commutative
  ring family and word-level ring/sharing combinators.
* `Cslib.Crypto.Protocols.VOLE.bitVecRingFamilyOf`,
  `Cslib.Crypto.Protocols.VOLE.bitVecRingFamily`: growing product ring family
  `Fin (len n) → ZMod 2` parameterized by `len : ℕ → ℕ`, and its `(· + 1)` specialization
  inhabiting `BitRingFamily`.

## Main results

* `Cslib.Crypto.Protocols.VOLE.BitRingFamily.decodeVec_encodeVec`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordCanonVec_eq`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordSum_encodeVec`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordSum_map_range_eq`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.wordToDelta_eq`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.eval_sampleList_eq_uniform`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.eval_sampleVec_eq_uniform`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.eval_wordSampleAdditiveShares_eq`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.poly_wordCanonVec`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.poly_wordSum`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.poly_wordToDelta`,
  `Cslib.Crypto.Protocols.VOLE.BitRingFamily.isPPTOn_wordSampleAdditiveShares`: correctness,
  uniform sampling, and polynomial-time / strict-PPT certificates for word-level ring operations
  and additive sharing.
* `Cslib.Crypto.Protocols.VOLE.bitVecRingFamilyOf_isEfficient`,
  `Cslib.Crypto.Protocols.VOLE.bitVecRingFamilyOf_charTwo`,
  `Cslib.Crypto.Protocols.VOLE.bitVecRingFamilyOf_encodeVec_single`,
  `Cslib.Crypto.Protocols.VOLE.bitVecRingFamily_isEfficient`,
  `Cslib.Crypto.Protocols.VOLE.bitVecRingFamily_charTwo`,
  `Cslib.Crypto.Protocols.VOLE.bitVecRingFamily_encodeVec_single`: efficiency, characteristic-2,
  and standard coordinate 𝔽₂-basis encoding lemmas for `bitVecRingFamilyOf` and
  `bitVecRingFamily`.
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.OT Cslib.Probability
open Turing.MultiTapeTM
open scoped BigOperators

/-! ## 1. Word-Level VOLE Correlation Record and Framed Encoding -/

section WordRecords

/-- Word-encoded VOLE correlation `(u, v, delta, w)`. -/
@[ext] structure WordVOLECorr where
  /-- Sender vector `u`. -/
  u : List (List Bool)
  /-- Sender share `v`. -/
  v : List (List Bool)
  /-- Receiver scalar `Δ`. -/
  delta : List Bool
  /-- Receiver share `w`. -/
  w : List (List Bool)
  deriving DecidableEq

/-- Framed encoding of `WordVOLECorr` in field order `u, v, delta, w`: `u`, `v`, and `delta` are
length-framed via `encProd`, and `w` is the trailing `encList encBits` field. -/
enc_structure encWordVOLECorr : WordVOLECorr where
  u : (encList encBits), v : (encList encBits), delta : encBits, w : (encList encBits)

/-- Framed encoding of `(1ⁿ, vec)` for word-level ring vectors (`u`, `v`, `w`, PRG outputs, or
regular ring dual-LPN challenges): `n` (`encUnary`) is length-framed via `encProd`, and `vec`
(`encList encBits`) is trailing. -/
abbrev encWordVecInput : ℕ × List (List Bool) ↪ List Bool :=
  encProd encUnary (encList encBits)

end WordRecords

/-! ## 2. Bit-String Commutative Ring Family (`BitRingFamily`) -/

section BitRing

/-- Growing family of finite commutative rings `Carrier n` in bijection with `BitString (bitLen n)`
equipped with length-bounded word-level ring operations. -/
structure BitRingFamily where
  /-- Ring carrier at security parameter `n`. -/
  Carrier : ℕ → Type
  /-- Commutative ring structure on `Carrier n`. -/
  [ring : ∀ n, CommRing (Carrier n)]
  /-- Finiteness of `Carrier n`. -/
  [fintype : ∀ n, Fintype (Carrier n)]
  /-- Bit length representing elements of `Carrier n`. -/
  bitLen : ℕ → ℕ
  /-- Canonical bijection between `Carrier n` and `BitString (bitLen n)`. -/
  equiv : ∀ n, Carrier n ≃ BitString (bitLen n)
  /-- Word encoding of `0 : Carrier n`. -/
  wordZero : ℕ → List Bool
  /-- Word-level addition. -/
  wordAdd : ℕ → List Bool → List Bool → List Bool
  /-- Word-level negation. -/
  wordNeg : ℕ → List Bool → List Bool
  /-- Word-level multiplication. -/
  wordMul : ℕ → List Bool → List Bool → List Bool
  /-- Length bound on `wordAdd` (preserving the `bitLen n` accumulator invariant). -/
  wordAdd_length : ∀ n a b, (wordAdd n a b).length ≤ bitLen n
  /-- Length bound on `wordNeg`. -/
  wordNeg_length : ∀ n a, (wordNeg n a).length ≤ bitLen n
  /-- Length bound on `wordMul`. -/
  wordMul_length : ∀ n a b, (wordMul n a b).length ≤ bitLen n
  /-- `wordZero` encodes `0`. -/
  wordZero_eq : ∀ n, wordZero n = List.ofFn (equiv n 0)
  /-- `wordAdd` matches ring addition on canonical words. -/
  wordAdd_eq : ∀ n (x y : Carrier n),
    wordAdd n (List.ofFn (equiv n x)) (List.ofFn (equiv n y)) = List.ofFn (equiv n (x + y))
  /-- `wordNeg` matches ring negation on canonical words. -/
  wordNeg_eq : ∀ n (x : Carrier n),
    wordNeg n (List.ofFn (equiv n x)) = List.ofFn (equiv n (-x))
  /-- `wordMul` matches ring multiplication on canonical words. -/
  wordMul_eq : ∀ n (x y : Carrier n),
    wordMul n (List.ofFn (equiv n x)) (List.ofFn (equiv n y)) = List.ofFn (equiv n (x * y))

attribute [instance] BitRingFamily.ring BitRingFamily.fintype

namespace BitRingFamily

/-- `R.wordZero n` has length `R.bitLen n`. -/
theorem wordZero_length (R : BitRingFamily) (n : ℕ) : (R.wordZero n).length = R.bitLen n := by
  rw [R.wordZero_eq, List.length_ofFn]

/-- Canonical bit-list encoding of a ring element. -/
@[expose] def encodeElem (R : BitRingFamily) (n : ℕ) (x : R.Carrier n) : List Bool :=
  List.ofFn (R.equiv n x)

/-- Decoding a bit list to `R.Carrier n` via `BitString.ofList` and `(R.equiv n).symm`. -/
@[expose] def decodeElem (R : BitRingFamily) (n : ℕ) (w : List Bool) : R.Carrier n :=
  (R.equiv n).symm (BitString.ofList (R.bitLen n) w)

/-- Canonical bit-list encoding of a `Fin k`-indexed vector of ring elements. -/
@[expose] def encodeVec (R : BitRingFamily) (n : ℕ) {k : ℕ} (v : Fin k → R.Carrier n) :
    List (List Bool) :=
  List.ofFn fun i => R.encodeElem n (v i)

/-- Decoding a list of bit-lists to `Fin k → R.Carrier n`. -/
@[expose] def decodeVec (R : BitRingFamily) (n k : ℕ) (ws : List (List Bool)) :
    Fin k → R.Carrier n :=
  fun i => R.decodeElem n (ws.getD i.val [])

/-- Encode a typed `VOLECorrelation` over `R.Carrier n` into `WordVOLECorr`. -/
@[expose] def encodeVOLECorr (R : BitRingFamily) (n : ℕ) {m : ℕ}
    (c : VOLECorrelation (R.Carrier n) m) : WordVOLECorr :=
  ⟨R.encodeVec n c.u, R.encodeVec n c.v, R.encodeElem n c.delta, R.encodeVec n c.w⟩

/-- Canonicalize a list of bit-lists to `k` words of length `R.bitLen n`. -/
@[expose] def wordCanonVec (R : BitRingFamily) (n k : ℕ) (ws : List (List Bool)) :
    List (List Bool) :=
  (List.range k).map fun j => BitString.listRow (R.bitLen n) 0 (ws.getD j [])

/-- Word-level subtraction `a - b` via `wordAdd n a (wordNeg n b)`. -/
@[expose] def wordSub (R : BitRingFamily) (n : ℕ) (a b : List Bool) : List Bool :=
  R.wordAdd n a (R.wordNeg n b)

/-- Word-level sum of a list of ring elements via `List.foldl`. -/
@[expose] def wordSum (R : BitRingFamily) (n : ℕ) (xs : List (List Bool)) : List Bool :=
  xs.foldl (R.wordAdd n) (R.wordZero n)

/-- Word-level `toDelta`, matching `toDelta pow2 δ`. -/
@[expose] def wordToDelta (R : BitRingFamily) (n d : ℕ) (pow2W : List (List Bool))
    (δ : List Bool) : List Bool :=
  R.wordSum n ((List.range d).map fun i =>
    if δ.getD i false then pow2W.getD i (R.wordZero n) else R.wordZero n)

/-- Word-level additive secret sharing of `target` into `d` shares, matching
`ProbComp.sampleAdditiveShares d`. -/
@[expose] noncomputable def wordSampleAdditiveShares (R : BitRingFamily) (n d : ℕ)
    (target : List Bool) : ProbComp (List (List Bool)) := do
  let init ← (List.range (d - 1)).mapM fun _ => BitString.sampleList (R.bitLen n)
  let last := R.wordSub n target (R.wordSum n init)
  return (List.range d).map fun i => if i < d - 1 then init.getD i [] else last

/-- Polynomial-time computability bundle for a `BitRingFamily`. -/
structure IsEfficient (R : BitRingFamily) : Prop where
  /-- `bitLen` is unary-polytime computable. -/
  bitLen : ComputableInPolyTime R.bitLen encUnary encUnary
  /-- `wordZero` is polytime computable. -/
  wordZero : ComputableInPolyTime R.wordZero encUnary encBits
  /-- `wordAdd` is polytime computable. -/
  wordAdd : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
    R.wordAdd p.1.1 p.1.2 p.2) (encProd (encProd encUnary encBits) encBits) encBits
  /-- `wordNeg` is polytime computable. -/
  wordNeg : ComputableInPolyTime (fun p : ℕ × List Bool => R.wordNeg p.1 p.2)
    (encProd encUnary encBits) encBits
  /-- `wordMul` is polytime computable. -/
  wordMul : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
    R.wordMul p.1.1 p.1.2 p.2) (encProd (encProd encUnary encBits) encBits) encBits

/-- Decoding `R.encodeElem n x` recovers `x`. -/
theorem decodeElem_encodeElem (R : BitRingFamily) (n : ℕ) (x : R.Carrier n) :
    R.decodeElem n (R.encodeElem n x) = x := by
  simp only [decodeElem, encodeElem, BitString.ofList_ofFn, Equiv.symm_apply_apply]

/-- Re-encoding a decoded word equals `BitString.listRow (R.bitLen n) 0 w`. -/
theorem encodeElem_decodeElem_eq_listRow (R : BitRingFamily) (n : ℕ) (w : List Bool) :
    R.encodeElem n (R.decodeElem n w) = BitString.listRow (R.bitLen n) 0 w := by
  simp only [encodeElem, decodeElem, Equiv.apply_symm_apply, BitString.listRow_zero]

/-- Decoding `R.encodeVec n v` recovers `v`. -/
theorem decodeVec_encodeVec (R : BitRingFamily) (n k : ℕ) (v : Fin k → R.Carrier n) :
    R.decodeVec n k (R.encodeVec n v) = v := by
  funext i
  simp only [decodeVec, encodeVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some, decodeElem_encodeElem]

/-- `R.wordCanonVec n k ws` equals the canonical encoding of `R.decodeVec n k ws`. -/
theorem wordCanonVec_eq (R : BitRingFamily) (n k : ℕ) (ws : List (List Bool)) :
    R.wordCanonVec n k ws = R.encodeVec n (R.decodeVec n k ws) := by
  apply List.ext_getElem (by simp [wordCanonVec, encodeVec])
  intro j hj _
  simp only [wordCanonVec, List.length_map, List.length_range] at hj
  simp [wordCanonVec, encodeVec, decodeVec, encodeElem_decodeElem_eq_listRow]

/-- `R.wordSub` matches ring subtraction on canonical words. -/
theorem wordSub_eq (R : BitRingFamily) (n : ℕ) (x y : R.Carrier n) :
    R.wordSub n (R.encodeElem n x) (R.encodeElem n y) = R.encodeElem n (x - y) := by
  simp only [wordSub, encodeElem, R.wordNeg_eq, R.wordAdd_eq, sub_eq_add_neg]

private theorem foldl_wordAdd_eq (R : BitRingFamily) (n : ℕ) :
    ∀ (xs : List (R.Carrier n)) (acc : R.Carrier n),
      (xs.map (R.encodeElem n)).foldl (R.wordAdd n) (R.encodeElem n acc) =
        R.encodeElem n (acc + xs.sum)
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    have hadd : R.wordAdd n (R.encodeElem n acc) (R.encodeElem n x) = R.encodeElem n (acc + x) :=
      R.wordAdd_eq n acc x
    rw [hadd, foldl_wordAdd_eq R n xs (acc + x), add_assoc]

/-- `R.wordSum n (R.encodeVec n v)` encodes the finite ring sum `∑ i, v i`. -/
theorem wordSum_encodeVec (R : BitRingFamily) (n : ℕ) {k : ℕ} (v : Fin k → R.Carrier n) :
    R.wordSum n (R.encodeVec n v) = R.encodeElem n (∑ i : Fin k, v i) := by
  have hmap : R.encodeVec n v = (List.ofFn v).map (R.encodeElem n) := by
    simp [encodeVec, List.map_ofFn, Function.comp_def]
  rw [wordSum, hmap, R.wordZero_eq]
  change ((List.ofFn v).map (R.encodeElem n)).foldl (R.wordAdd n) (R.encodeElem n 0) = _
  rw [foldl_wordAdd_eq, zero_add, List.sum_ofFn]

/-- `R.wordSum n ((List.range k).map f)` encodes `∑ j : Fin k, g j` whenever `f j.val` encodes
`g j` for each `j`. -/
theorem wordSum_map_range_eq (R : BitRingFamily) (n k : ℕ)
    (f : ℕ → List Bool) (g : Fin k → R.Carrier n)
    (h : ∀ j : Fin k, f j.val = R.encodeElem n (g j)) :
    R.wordSum n ((List.range k).map f) = R.encodeElem n (∑ j : Fin k, g j) := by
  rw [show (List.range k).map f = R.encodeVec n g by
    apply List.ext_getElem (by simp [encodeVec])
    intro j hj _
    simp only [List.length_map, List.length_range] at hj
    simpa [encodeVec] using h ⟨j, hj⟩, R.wordSum_encodeVec]

/-- `R.wordToDelta` matches `toDelta pow2 δ` on canonical basis and choice encodings. -/
theorem wordToDelta_eq (R : BitRingFamily) (n d : ℕ) (pow2 : Fin d → R.Carrier n)
    (δ : Fin d → Bool) :
    R.wordToDelta n d (R.encodeVec n pow2) (List.ofFn δ) = R.encodeElem n (toDelta pow2 δ) := by
  have hvec : ((List.range d).map fun i =>
      if (List.ofFn δ).getD i false then (R.encodeVec n pow2).getD i (R.wordZero n)
      else R.wordZero n) =
      R.encodeVec n (fun i : Fin d => if δ i then pow2 i else 0) := by
    apply List.ext_getElem (by simp [encodeVec])
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp only [encodeVec, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
    cases δ ⟨i, hi⟩ <;> simp [encodeElem, R.wordZero_eq]
  rw [wordToDelta, hvec, R.wordSum_encodeVec]
  rfl

/-- Fair-coin bit sampling `BitString.sampleList (R.bitLen n)` matches uniform sampling in
`R.Carrier n` pushed forward along `R.encodeElem n`. -/
theorem eval_sampleList_eq_uniform (R : BitRingFamily) (n : ℕ) :
    ProbComp.eval (BitString.sampleList (R.bitLen n)) =
      (ProbComp.eval (ProbComp.uniform (R.Carrier n))).map (R.encodeElem n) := by
  rw [BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform]
  relabel_uniform (R.equiv n) with x

/-- Sampling `k` fair-coin words of length `R.bitLen n` matches uniform sampling in
`Fin k → R.Carrier n` pushed forward along `R.encodeVec n`. -/
theorem eval_sampleVec_eq_uniform (R : BitRingFamily) (n k : ℕ) :
    ProbComp.eval ((List.range k).mapM fun _ => BitString.sampleList (R.bitLen n)) =
      (ProbComp.eval (ProbComp.uniform (Fin k → R.Carrier n))).map (R.encodeVec n) := by
  rw [Game.eval_mapM_range_eq_pi_map _ (fun _ : Fin k => ProbComp.uniform (R.Carrier n))
    (R.encodeElem n) fun _ => R.eval_sampleList_eq_uniform n]
  simp only [ProbComp.eval_pi, ProbComp.eval_uniform, PMF.pi_uniformOfFintype]
  rfl

/-- `R.wordSampleAdditiveShares` agrees distributionally with `ProbComp.sampleAdditiveShares`
under `R.encodeVec n`. -/
theorem eval_wordSampleAdditiveShares_eq (R : BitRingFamily) (n d : ℕ) (target : R.Carrier n) :
    ProbComp.eval (R.wordSampleAdditiveShares n d (R.encodeElem n target)) =
      (ProbComp.eval (ProbComp.sampleAdditiveShares d target)).map (R.encodeVec n) := by
  unfold wordSampleAdditiveShares ProbComp.sampleAdditiveShares
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    R.eval_sampleVec_eq_uniform n (d - 1), PMF.bind_map, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun init => ?_)
  dsimp only [Function.comp_def]
  rw [R.wordSum_encodeVec, R.wordSub_eq]
  apply List.ext_getElem (by simp [encodeVec])
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, encodeVec, List.getElem_ofFn,
    ProbComp.completeShares]
  by_cases hlt : i < d - 1
  · simp [hlt, List.getD_eq_getElem?_getD]
  · simp [hlt]

/-- `R.wordCanonVec` is polynomial-time computable when `R` is efficient. -/
theorem poly_wordCanonVec {R : BitRingFamily} (hR : R.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param k : α → ℕ} {ws : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hws : ComputableInPolyTime ws encIn (encList encBits)) :
    ComputableInPolyTime (fun a => R.wordCanonVec (param a) (k a) (ws a))
      encIn (encList encBits) := by
  have _ := hR.bitLen
  have hstep : ComputableInPolyTime (fun p : α × ℕ =>
      BitString.listRow (R.bitLen (param p.1)) 0 ((ws p.1).getD p.2 []))
      (encProd encIn encUnary) encBits := by polytime
  exact ComputableInPolyTime.mapWithInput (by polytime) hstep

/-- `R.wordSum` is polynomial-time computable when `R` is efficient. -/
theorem poly_wordSum {R : BitRingFamily} (hR : R.IsEfficient) {α : Type} {encIn : α ↪ List Bool}
    {param : α → ℕ} {xs : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hxs : ComputableInPolyTime xs encIn (encList encBits)) :
    ComputableInPolyTime (fun a => R.wordSum (param a) (xs a)) encIn encBits := by
  have hbitLen_poly : PolyBounded (fun a => (encIn a).length) (fun a => R.bitLen (param a)) := by
    simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
      (hR.bitLen.comp hparam).polyBounded_length
  exact ComputableInPolyTime.foldlWith_inv hparam hxs (hR.wordZero.comp hparam) hR.wordAdd
    (fun a acc => acc.length ≤ R.bitLen (param a))
    (fun a => (R.wordZero_length (param a)).le)
    (fun a _ _ _ _ => R.wordAdd_length (param a) _ _)
    hbitLen_poly (fun _ _ h => h)

/-- `R.wordToDelta` is polynomial-time computable when `R` is efficient. -/
theorem poly_wordToDelta {R : BitRingFamily} (hR : R.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param d : α → ℕ} {pow2W : α → List (List Bool)} {δ : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hpow2 : ComputableInPolyTime pow2W encIn (encList encBits))
    (hδ : ComputableInPolyTime δ encIn encBits) :
    ComputableInPolyTime (fun a => R.wordToDelta (param a) (d a) (pow2W a) (δ a))
      encIn encBits := by
  have _ := hR.wordZero
  have hterms : ComputableInPolyTime (fun a => (List.range (d a)).map fun i =>
      if (δ a).getD i false then (pow2W a).getD i (R.wordZero (param a))
      else R.wordZero (param a)) encIn (encList encBits) := by
    have hstep : ComputableInPolyTime (fun p : α × ℕ =>
        if (δ p.1).getD p.2 false then (pow2W p.1).getD p.2 (R.wordZero (param p.1))
        else R.wordZero (param p.1)) (encProd encIn encUnary) encBits := by polytime
    exact ComputableInPolyTime.mapWithInput (by polytime) hstep
  exact poly_wordSum hR hparam hterms

/-- `R.wordSampleAdditiveShares` is uniform strict-PPT when `R` is efficient. -/
theorem isPPTOn_wordSampleAdditiveShares {R : BitRingFamily} (hR : R.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param d : α → ℕ} {target : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (htarget : ComputableInPolyTime target encIn encBits) :
    IsPPTOn encIn (encList encBits) fun a =>
      R.wordSampleAdditiveShares (param a) (d a) (target a) := by
  have _ := hR.bitLen
  have _ := hR.wordAdd
  have _ := hR.wordNeg
  have hinit : IsPPTOn encIn (encList encBits) fun a =>
      (List.range (d a - 1)).mapM fun _ => BitString.sampleList (R.bitLen (param a)) := by
    have hs : IsPPTOn (encProd encIn encUnary) encBits fun p =>
        BitString.sampleList (R.bitLen (param p.1)) := by realize_ppt
    exact hs.mapMWith (by polytime)
  have hsum : ComputableInPolyTime (fun p : α × List (List Bool) =>
      R.wordSum (param p.1) p.2) (encProd encIn (encList encBits)) encBits :=
    poly_wordSum hR (by polytime) (by polytime)
  have _ : ComputableInPolyTime (fun q : (α × List (List Bool)) × ℕ =>
      R.wordSub (param q.1.1) (target q.1.1) (R.wordSum (param q.1.1) q.1.2))
      (encProd (encProd encIn (encList encBits)) encUnary) encBits := by
    unfold BitRingFamily.wordSub
    have _ := hsum
    polytime
  realize_ppt [wordSampleAdditiveShares]

end BitRingFamily

/-! ## 3. Canonical Growing Product-Ring Families `(ZMod 2)^(len n)` -/

/-- Growing product ring family `Carrier n := Fin (len n) → ZMod 2` with coordinate bitwise XOR/AND
arithmetic, parameterized by the coordinate count `len : ℕ → ℕ` (characteristic `2` whenever
`0 < len n`), providing a canonical inhabitant of `BitRingFamily`. -/
@[expose] def bitVecRingFamilyOf (len : ℕ → ℕ) : BitRingFamily where
  Carrier n := Fin (len n) → ZMod 2
  bitLen n := len n
  equiv n := Equiv.piCongrRight fun _ => BitString.bitEquiv.toEquiv
  wordZero n := List.replicate (len n) false
  wordAdd n a b := BitString.listXor (len n) [a, b]
  wordNeg n a := BitString.listRow (len n) 0 a
  wordMul n a b := (List.range (len n)).map fun i => a.getD i false && b.getD i false
  wordAdd_length n _ _ := by simp
  wordNeg_length n _ := by simp
  wordMul_length n _ _ := by simp
  wordZero_eq n := by
    change List.replicate (len n) false = List.ofFn (fun _ : Fin (len n) => false)
    exact (List.ofFn_const (len n) false).symm
  wordAdd_eq n x y := by
    rw [BitString.listXor_pair, BitString.ofList_ofFn, BitString.ofList_ofFn]
    exact congrArg List.ofFn (funext fun i => by simp [Pi.add_apply, map_add])
  wordNeg_eq n x := by
    rw [BitString.listRow_zero, BitString.ofList_ofFn]
    exact congrArg List.ofFn (funext fun i => by simp [CharTwo.neg_eq])
  wordMul_eq n x y := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some, List.getElem_ofFn,
      Equiv.piCongrRight_apply, Pi.map_apply, Pi.mul_apply]
    exact (BitString.bitEquiv.map_mul _ _).symm

/-- `bitVecRingFamilyOf len` has polynomial-time word arithmetic whenever `len` is
unary-polynomial-time computable. -/
theorem bitVecRingFamilyOf_isEfficient {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    (bitVecRingFamilyOf len).IsEfficient where
  bitLen := hlen
  wordZero := by dsimp only [bitVecRingFamilyOf]; polytime
  wordAdd := by dsimp only [bitVecRingFamilyOf]; polytime
  wordNeg := by dsimp only [bitVecRingFamilyOf]; polytime
  wordMul := by
    dsimp only [bitVecRingFamilyOf]
    have hs : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × ℕ =>
          q.1.1.2.getD q.2 false && q.1.2.getD q.2 false)
        (encProd (encProd (encProd encUnary encBits) encBits) encUnary) encBool := by polytime
    exact ComputableInPolyTime.mapToBitsWithInput (by polytime) hs

/-- Each coordinate ring `(bitVecRingFamilyOf len).Carrier n` has characteristic `2` whenever
`0 < len n`. -/
theorem bitVecRingFamilyOf_charTwo {len : ℕ → ℕ} {n : ℕ} (h : 0 < len n) :
    CharP ((bitVecRingFamilyOf len).Carrier n) 2 := ⟨fun k => by
  change ((k : Fin (len n) → ZMod 2) = 0) ↔ 2 ∣ k
  rw [funext_iff]
  simp only [Pi.natCast_apply, Pi.zero_apply, ZMod.natCast_eq_zero_iff]
  exact ⟨fun hk => hk ⟨0, h⟩, fun hk _ => hk⟩⟩

/-- Encoding the standard coordinate 𝔽₂-basis `fun i => Pi.single i (1 : ZMod 2)` in
`bitVecRingFamilyOf len` yields `BitString.listSingles (len n)`. -/
theorem bitVecRingFamilyOf_encodeVec_single (len : ℕ → ℕ) (n : ℕ) :
    (bitVecRingFamilyOf len).encodeVec n (fun i : Fin (len n) => Pi.single i (1 : ZMod 2)) =
      BitString.listSingles (len n) := by
  rw [BitString.listSingles_eq_ofFn]
  simp only [BitRingFamily.encodeVec, BitRingFamily.encodeElem, bitVecRingFamilyOf]
  refine congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_))
  change BitString.bitEquiv (Pi.single (M := fun _ => ZMod 2) i 1 j) =
    Pi.single (M := fun _ => Bool) i true j
  by_cases h : j = i
  · subst h; simp only [Pi.single_eq_same]; rfl
  · simp only [Pi.single_eq_of_ne h]; rfl

/-- Growing characteristic-2 product ring family `Carrier n := Fin (n + 1) → ZMod 2` (the
`(· + 1)` instance of `bitVecRingFamilyOf`, shifted so characteristic `2` holds at `n = 0`). -/
@[expose] def bitVecRingFamily : BitRingFamily := bitVecRingFamilyOf (· + 1)

/-- `bitVecRingFamily` has polynomial-time word arithmetic. -/
theorem bitVecRingFamily_isEfficient : bitVecRingFamily.IsEfficient :=
  bitVecRingFamilyOf_isEfficient (by polytime)

/-- Each coordinate ring `bitVecRingFamily.Carrier n` has characteristic `2`. -/
theorem bitVecRingFamily_charTwo (n : ℕ) : CharP (bitVecRingFamily.Carrier n) 2 :=
  bitVecRingFamilyOf_charTwo (Nat.succ_pos n)

/-- Encoding the standard coordinate 𝔽₂-basis `fun i => Pi.single i (1 : ZMod 2)` in
`bitVecRingFamily` yields `BitString.listSingles (n + 1)`. -/
theorem bitVecRingFamily_encodeVec_single (n : ℕ) :
    bitVecRingFamily.encodeVec n (fun i : Fin (n + 1) => Pi.single i (1 : ZMod 2)) =
      BitString.listSingles (n + 1) :=
  bitVecRingFamilyOf_encodeVec_single (· + 1) n

end BitRing

/-! ## 4. Growing-Parameter Non-Vacuity Witness -/

section Witness

private noncomputable def witnessIdealExecOT :
    ExecBaseOTFamily bitVecRingFamily.Carrier bitVecRingFamily.bitLen bitVecRingFamily.equiv where
  d n := n + 1
  ot n := idealBaseOTScheme (n + 1) [] []
  simOTS _ _ := pure []
  simOTR _ _ _ := pure []
  wordSimOTS _ _ := pure []
  wordSimOTR _ _ _ := pure []
  eval_wordSimOTS_eq _ _ := rfl
  eval_wordSimOTR_eq _ _ _ := rfl
  wordExec n ws bs := pure ⟨[], (List.range (n + 1)).map fun i =>
    let p := ws.getD i ⟨[], []⟩; if bs.getD i false then p.m1 else p.m0, []⟩
  eval_wordExec_eq n m γ := by
    simp only [idealBaseOTScheme, ProbComp.eval_pure, PMF.pure_map]
    congr 1; ext1
    · rfl
    · apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
        List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]
      cases γ ⟨i, hi⟩ <;> rfl
    · rfl

/-- Growing-parameter non-vacuity witness exercising `bitVecRingFamily`, `BitString.listSingles`,
`idealBaseOTScheme`, `ExecBaseOTFamily.IsEfficient`, `gilboaBaseVole_correct`, and
`revGilboaBaseVole_correct` simultaneously across all `n : ℕ`. -/
private example :
    bitVecRingFamily.IsEfficient ∧
    ComputableInPolyTime (fun n => BitString.listSingles (n + 1)) encUnary (encList encBits) ∧
    witnessIdealExecOT.IsEfficient ∧
    (∀ n, bitVecRingFamily.encodeVec n (fun i : Fin (n + 1) => Pi.single i (1 : ZMod 2)) =
      BitString.listSingles (n + 1)) ∧
    (∀ (n : ℕ) (δ : Fin (n + 1) → Bool) (u : Fin (n + 1) → bitVecRingFamily.Carrier n) out,
      out ∈ (ProbComp.eval (gilboaBaseVoleExec
        (fun i : Fin (n + 1) => Pi.single i (1 : ZMod 2))
        ⟨fun s _ => s⟩ (witnessIdealExecOT.ot n) δ u)).support → out.corr.Valid) ∧
    (∀ (n : ℕ) (Δ : bitVecRingFamily.Carrier n) (γ : Fin (n + 1) → Fin (n + 1) → Bool) out,
      out ∈ (ProbComp.eval (revGilboaBaseVoleExec
        (fun i : Fin (n + 1) => Pi.single i (1 : ZMod 2))
        (witnessIdealExecOT.ot n) Δ γ)).support → out.corr.Valid) := by
  refine ⟨bitVecRingFamily_isEfficient, by polytime, ?_, bitVecRingFamily_encodeVec_single,
    fun n δ u _ hout => ?_,
    fun n Δ γ _ hout => revGilboaBaseVole_correct _ (witnessIdealExecOT.ot n) rfl Δ γ hout⟩
  · refine ⟨⟨by dsimp only [witnessIdealExecOT]; polytime, bitVecRingFamily_isEfficient.bitLen,
      by dsimp only [witnessIdealExecOT]; realize_ppt,
      by dsimp only [witnessIdealExecOT]; realize_ppt⟩, ?_⟩
    have hstep : ComputableInPolyTime
        (fun q : (ℕ × List WordMsgPair × List Bool) × ℕ =>
          let pr := q.1.2.1.getD q.2 ⟨[], []⟩
          if q.1.2.2.getD q.2 false then pr.m1 else pr.m0)
        (encProd encWordBaseOTExecInput encUnary) encBits := by polytime
    have hmap : ComputableInPolyTime
        (fun p : ℕ × List WordMsgPair × List Bool => (List.range (p.1 + 1)).map fun i =>
          let pr := p.2.1.getD i ⟨[], []⟩
          if p.2.2.getD i false then pr.m1 else pr.m0)
        encWordBaseOTExecInput (encList encBits) :=
      ComputableInPolyTime.mapWithInput (by polytime) hstep
    dsimp only [witnessIdealExecOT]; realize_ppt
  · have := bitVecRingFamily_charTwo n
    exact gilboaBaseVole_correct _ ⟨fun s _ => s⟩ (witnessIdealExecOT.ot n) rfl δ u hout

end Witness

end Cslib.Crypto.Protocols.VOLE
