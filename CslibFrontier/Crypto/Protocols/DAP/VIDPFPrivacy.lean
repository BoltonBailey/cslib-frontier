/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Protocols.DAP.VIDPF
public import CslibFrontier.Crypto.Protocols.MPC.DPF.Tree
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Restricted Bijective-Node-Hash Step for Mastic VIDPF Single-Server Privacy

This module proves a restricted step of single-server key indistinguishability for the Mastic
Verifiable Incremental Distributed Point Function (VIDPF, `draft-mouris-cfrg-mastic`, locator not
verified; tracking issue `#18410`) defined in `CslibFrontier.Crypto.Protocols.DAP.VIDPF`, reducing
to standard uniform `PseudorandomGenerator generator (fun κ => 4 * κ + 2)`.

**Scope gap (falls short of full Mastic VIDPF privacy, open under `#18410`):**
The reduction assumes the unregistered uniformity premise `hNodeUnif`:
`(PMF.uniformOfFintype (BitString κ)).map (wordVIDPFNodeHash hNode κ pref o)` equals
`PMF.uniformOfFintype (BitString κ)` for every `(κ, pref, o)`. On the finite type `BitString κ`,
`hNodeUnif` holds if and only if `p ↦ wordVIDPFNodeHash hNode κ pref o p` is an exact
per-`(pref, o)` bijection on `BitString κ`, which excludes standard cryptographic hash functions,
XOFs, fixed random-oracle realizations, and Davies-Meyer constructions. In addition, `hNode` is
unkeyed and fixes `ν = κ` (ruling out `ν = 2κ` birthday-bound CRHF digests), `Out = BitString κ`,
and `convert = id`, so this step does not jointly instantiate with the keyed `CollisionResistant`
same-control-bit pad-consistency reduction in `CslibFrontier.Crypto.Protocols.DAP.VIDPFSecurity` or
with `masticVDAF` over `Fin inputLen → F`.

## Reduction structure

For a depth-`d` VIDPF (`d ≥ 1`) with `Out = BitString κ`, `convert = id`, and `ν = κ`, party `b`'s
encoded key (`encodeVIDPFKey`) has flat bit length `κ + d * (3 * κ + 2)`, comprising the `κ`-bit
root seed followed by `d` triples `(dpfCW, outCW, proofCW)` of `3 * κ + 2` bits each.

Across the active path `α`, the other server's `d + 1` seeds `(sOther₀, …, sOther_d)` are each
expanded once by the `(4 * κ + 2)`-bit PRG:

1. `G(sOther₀)` determines `(cw₀, sOther₁)` via the first `2 * κ + 2` bits.
2. For each interior level `1 ≤ k < d`, `G(sOther_k)` simultaneously determines
   `(outCW_{k-1}, proofCW_{k-1})` (from the `outPad` and `proofPad` slices) and
   `(cw_k, sOther_{k+1})` (from the `2 * κ + 2`-bit tree slice).
3. `G(sOther_d)` determines `(outCW_{d-1}, proofCW_{d-1})` (from `outPad` and `proofPad`).

Factoring the key into `(cw₀, ShiftedTail)` makes all `d + 1` hybrid hops structurally uniform.
Under the per-`(pref, o)` bijectivity premise `hNodeUnif`, replacing `G(sOther_k)` with a uniform
`(4 * κ + 2)`-bit word makes each hop's emitted correction words and next other-party seed jointly
uniform and independent, yielding an explicit uniform strict-PPT PRG distinguisher
`vidpfWordPRGReduction` (`isPPT_vidpfWordPRGReduction`) and the restricted asymptotic step
`vidpf_word_indistinguishable_of_prg_of_bijectiveNodeHash`.

## Main definitions and theorems

* `vidpfPRGOutEquiv`, `wordVIDPFPRG`, `wordVIDPFNodeHash`: bridge between flat `(4 * κ + 2)`-bit
  PRG words / unkeyed word-level node hashes and typed `VIDPFPRG κ` / `VIDPFNodeHash κ κ`.
* `encodeVIDPFLevelCW`, `encodeVIDPFKey`: flat bit-list encodings of `VIDPFLevelCW` and `VIDPFKey`.
* `vidpfKeyWord`: uniform word-level single-server VIDPF key sampler matching `vidpfGen`
  (`eval_vidpfKeyWord`) for `Out = BitString κ`, `convert = id`, and `ν = κ`.
* `vidpfWordPRGReduction`, `isPPT_vidpfWordPRGReduction`: explicit uniform strict-PPT PRG
  distinguisher with padded dyadic hop index `ω ← ProbComp.sampleDyadicIndex (depth κ + 1)`.
* `vidpf_word_gap_of_bijectiveNodeHash`, `vidpf_word_advantage_eq_of_bijectiveNodeHash`,
  `vidpf_word_indistinguishable_of_prg_of_bijectiveNodeHash`: concrete hybrid identities and
  restricted bijective-node-hash asymptotic step from `PseudorandomGenerator` (full Mastic VIDPF
  privacy remains open under `#18410`).
-/

public section

namespace Cslib.Crypto.Protocols.DAP

open Cslib.Crypto Probability
open Cslib.Crypto.Protocols.MPC
open Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Word-Level VIDPF PRG Bridge and Flat Key Encodings -/

/-- Equivalence between a flat `(4 * κ + 2)`-bit word and a structured 4-part VIDPF PRG output
`(((sL, tL), (sR, tR)), outPad, proofPad)`. -/
@[expose] def vidpfPRGOutEquiv (κ : ℕ) :
    BitString (4 * κ + 2) ≃
      (((BitString κ × Bool) × (BitString κ × Bool)) × BitString κ × BitString κ) :=
  let splitEquiv :
      BitString (4 * κ + 2) ≃ BitString (2 * κ + 2) × BitString κ × BitString κ :=
    { toFun := fun u =>
        (BitString.ofList (2 * κ + 2) ((List.ofFn u).take (2 * κ + 2)),
         BitString.ofList κ (((List.ofFn u).drop (2 * κ + 2)).take κ),
         BitString.ofList κ (((List.ofFn u).drop (3 * κ + 2)).take κ))
      invFun := fun ⟨t, o, p⟩ =>
        BitString.ofList (4 * κ + 2) (List.ofFn t ++ List.ofFn o ++ List.ofFn p)
      left_inv := fun u => by
        ext i
        simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_append,
          List.length_append, List.length_ofFn, List.getElem?_ofFn, List.getElem?_take,
          List.getElem?_drop]
        by_cases h1 : i.val < 2 * κ + 2
        · simp [h1, show i.val < 2 * κ + 2 + κ by omega, i.isLt]
        · by_cases h2 : i.val < 3 * κ + 2
          · simp [h1, show i.val < 2 * κ + 2 + κ by omega,
              show i.val - (2 * κ + 2) < κ by omega,
              show 2 * κ + 2 + (i.val - (2 * κ + 2)) = i.val by omega, i.isLt]
          · simp [show ¬ i.val < 2 * κ + 2 + κ by omega,
              show i.val - (2 * κ + 2 + κ) < κ by omega,
              show 3 * κ + 2 + (i.val - (2 * κ + 2 + κ)) = i.val by omega, i.isLt]
      right_inv := fun ⟨t, o, p⟩ => by
        have hlen : (List.ofFn t ++ List.ofFn o ++ List.ofFn p).length = 4 * κ + 2 := by
          simp; omega
        have hof := BitString.ofFn_ofList hlen
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          (dsimp only; rw [hof]; ext i
           simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take,
             List.getElem?_drop, List.getElem?_append, List.length_append, List.length_ofFn,
             List.getElem?_ofFn, i.isLt, ↓reduceIte, ↓reduceDIte])
        · simp [show i.val < 2 * κ + 2 + κ by omega]
        · simp [show ¬ 2 * κ + 2 + i.val < 2 * κ + 2 by omega,
            show 2 * κ + 2 + i.val < 2 * κ + 2 + κ by omega,
            show 2 * κ + 2 + i.val - (2 * κ + 2) = i.val by omega]
        · simp [show ¬ 3 * κ + 2 + i.val < 2 * κ + 2 + κ by omega,
            show 3 * κ + 2 + i.val - (2 * κ + 2 + κ) = i.val by omega] }
  splitEquiv.trans (Equiv.prodCongr (prgOutEquiv κ) (Equiv.refl _))

/-- Typed 4-part `VIDPFPRG κ` induced by a word-level generator stretching `κ` bits to
`4 * κ + 2` bits. -/
@[expose] def wordVIDPFPRG (generator : List Bool → List Bool) (κ : ℕ) : VIDPFPRG κ where
  tree := ⟨fun s =>
    let (treeOut, _, _) :=
      vidpfPRGOutEquiv κ (BitString.ofList (4 * κ + 2) (generator (List.ofFn s)))
    treeOut⟩
  outPad := fun s =>
    let (_, oPad, _) :=
      vidpfPRGOutEquiv κ (BitString.ofList (4 * κ + 2) (generator (List.ofFn s)))
    oPad
  proofPad := fun s =>
    let (_, _, pPad) :=
      vidpfPRGOutEquiv κ (BitString.ofList (4 * κ + 2) (generator (List.ofFn s)))
    pPad

/-- Typed `VIDPFNodeHash κ κ` induced by a word-level node hash `hNode pref outPad proofPad`. -/
@[expose] def wordVIDPFNodeHash (hNode : List Bool → List Bool → List Bool → List Bool) (κ : ℕ) :
    VIDPFNodeHash κ κ :=
  fun pref outPad proofPad =>
    BitString.ofList κ (hNode pref (List.ofFn outPad) (List.ofFn proofPad))

/-- Flat `(3 * κ + 2)`-bit encoding of a single `VIDPFLevelCW κ (BitString κ) κ`. -/
@[expose] def encodeVIDPFLevelCW {κ : ℕ} (lv : VIDPFLevelCW κ (BitString κ) κ) : List Bool :=
  encodeDPFCW lv.dpfCW ++ List.ofFn lv.outCW ++ List.ofFn lv.proofCW

/-- Every encoded `VIDPFLevelCW` has exact length `3 * κ + 2`. -/
@[simp, scoped grind =]
theorem length_encodeVIDPFLevelCW {κ : ℕ} (lv : VIDPFLevelCW κ (BitString κ) κ) :
    (encodeVIDPFLevelCW lv).length = 3 * κ + 2 := by
  simp only [encodeVIDPFLevelCW, encodeDPFCW, List.length_append, List.length_ofFn,
    List.length_cons, List.length_nil]
  omega

/-- Flat `(κ + n * (3 * κ + 2))`-bit encoding of a party's `VIDPFKey κ n (BitString κ) κ`. -/
@[expose] def encodeVIDPFKey {κ n : ℕ} (k : VIDPFKey κ n (BitString κ) κ) : List Bool :=
  List.ofFn k.initSeed ++ (List.ofFn fun i => encodeVIDPFLevelCW (k.pub.levels i)).flatten

/-- Every encoded `VIDPFKey` has exact length `κ + n * (3 * κ + 2)`. -/
@[simp, scoped grind =]
theorem length_encodeVIDPFKey {κ n : ℕ} (k : VIDPFKey κ n (BitString κ) κ) :
    (encodeVIDPFKey k).length = κ + n * (3 * κ + 2) := by
  simp only [encodeVIDPFKey, List.length_append, List.length_ofFn, List.length_flatten,
    List.map_ofFn, Function.comp_def, length_encodeVIDPFLevelCW, List.sum_ofFn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Unpack a flattened `(n * κ)`-bit payload word `βFlat` into per-level `BitString κ` payloads. -/
@[expose] def unpackVIDPFPayloads (κ n : ℕ) (βFlat : List Bool) : Fin n → BitString κ :=
  fun i => BitString.ofList κ ((βFlat.drop (i.val * κ)).take κ)

/-! ### 2. Pure Word-Level VIDPF Generation and Strict-PPT PRG Reduction -/

private def vidpfTreeStepWordOut (κ : ℕ) (out : List Bool) (ctrl : Bool) (cw : List Bool)
    (dir : Bool) : List Bool × Bool :=
  if dir then
    (if ctrl then List.zipWith xor ((out.drop (κ + 1)).take κ) (cw.take κ)
      else (out.drop (κ + 1)).take κ,
     xor (out.getD (2 * κ + 1) false) (ctrl && cw.getD (κ + 1) false))
  else
    (if ctrl then List.zipWith xor (out.take κ) (cw.take κ) else out.take κ,
     xor (out.getD κ false) (ctrl && cw.getD κ false))

private def vidpfCWWordFromOut (κ : ℕ) (outB outOther : List Bool) (keep : Bool) : List Bool :=
  (if keep then List.zipWith xor (outB.take κ) (outOther.take κ)
    else List.zipWith xor ((outB.drop (κ + 1)).take κ) ((outOther.drop (κ + 1)).take κ)) ++
  [if keep then xor (outB.getD κ false) (outOther.getD κ false)
    else xor (xor (outB.getD κ false) (outOther.getD κ false)) true,
   if keep then xor (xor (outB.getD (2 * κ + 1) false) (outOther.getD (2 * κ + 1) false)) true
    else xor (outB.getD (2 * κ + 1) false) (outOther.getD (2 * κ + 1) false)]

private def vidpfOutPadWord (κ : ℕ) (out : List Bool) : List Bool :=
  (out.drop (2 * κ + 2)).take κ

private def vidpfProofPadWord (κ : ℕ) (out : List Bool) : List Bool :=
  (out.drop (3 * κ + 2)).take κ

private def vidpfLevelPayloadsWord (hNode : List Bool → List Bool → List Bool → List Bool)
    (κ : ℕ) (pref : List Bool) (ctrlB ctrlO : Bool) (βi outB outO : List Bool) : List Bool :=
  let oB := vidpfOutPadWord κ outB
  let oO := vidpfOutPadWord κ outO
  let pB := vidpfProofPadWord κ outB
  let pO := vidpfProofPadWord κ outO
  List.zipWith xor (List.zipWith xor βi oB) oO ++
    List.zipWith xor ((hNode (pref ++ [ctrlB]) oB pB).take κ)
      ((hNode (pref ++ [ctrlO]) oO pO).take κ)

private def vidpfGenStepWord (generator : List Bool → List Bool)
    (hNode : List Bool → List Bool → List Bool → List Bool)
    (par : ℕ × List Bool × List Bool)
    (st : (List Bool × Bool) × (List Bool × Bool) × List Bool) (i : ℕ) :
    (List Bool × Bool) × (List Bool × Bool) × List Bool :=
  let κ := par.1
  let α := par.2.1
  let βFlat := par.2.2
  let keep := α.getD i false
  let outB := generator st.1.1
  let outO := generator st.2.1.1
  let cw := vidpfCWWordFromOut κ outB outO keep
  let nextB := vidpfTreeStepWordOut κ outB st.1.2 cw keep
  let nextO := vidpfTreeStepWordOut κ outO st.2.1.2 cw keep
  let payloads := vidpfLevelPayloadsWord hNode κ (α.take (i + 1)) nextB.2 nextO.2
    ((βFlat.drop (i * κ)).take κ) (generator nextB.1) (generator nextO.1)
  (nextB, nextO, st.2.2 ++ cw ++ payloads)

private def vidpfGenTailFromWord (generator : List Bool → List Bool)
    (hNode : List Bool → List Bool → List Bool → List Bool) (κ : ℕ)
    (stB stO : List Bool × Bool) (α βFlat : List Bool) (start : ℕ) : List Bool :=
  ((List.range (α.length - start)).foldl
    (fun st j => vidpfGenStepWord generator hNode (κ, α, βFlat) st (start + j))
    (stB, stO, [])).2.2

private def vidpfAdvanceStepWord (generator : List Bool → List Bool)
    (par : ℕ × List Bool × List Bool) (st : List Bool × Bool) (i : ℕ) : List Bool × Bool :=
  vidpfTreeStepWordOut par.1 (generator st.1) st.2
    ((par.2.2.drop (i * (3 * par.1 + 2))).take (par.1 + 2))
    (par.2.1.getD i false)

private def vidpfAdvanceWord (generator : List Bool → List Bool) (κ : ℕ)
    (sB : List Bool) (tB : Bool) (α prefixBits : List Bool) (ω : ℕ) : List Bool × Bool :=
  (List.range ω).foldl (vidpfAdvanceStepWord generator (κ, α, prefixBits)) (sB, tB)

private def vidpfAssembleWord (generator : List Bool → List Bool)
    (hNode : List Bool → List Bool → List Bool → List Bool) (κ : ℕ) (b : Bool)
    (α βFlat : List Bool) (ω : ℕ) (sB prefixBits prgOut : List Bool) : List Bool :=
  if ω = 0 then
    let outB := generator sB
    let keep := α.getD 0 false
    let cw := vidpfCWWordFromOut κ outB prgOut keep
    let nextB := vidpfTreeStepWordOut κ outB b cw keep
    let nextO := vidpfTreeStepWordOut κ prgOut (!b) cw keep
    let p0 := vidpfLevelPayloadsWord hNode κ (α.take 1) nextB.2 nextO.2 (βFlat.take κ)
      (generator nextB.1) (generator nextO.1)
    sB ++ cw ++ p0 ++ vidpfGenTailFromWord generator hNode κ nextB nextO α βFlat 1
  else
    let k := ω - 1
    let curB := vidpfAdvanceWord generator κ sB b α prefixBits ω
    let outB := generator curB.1
    let payloads := vidpfLevelPayloadsWord hNode κ (α.take ω) curB.2 (!curB.2)
      ((βFlat.drop (k * κ)).take κ) outB prgOut
    if ω < α.length then
      let keep := α.getD ω false
      let cw := vidpfCWWordFromOut κ outB prgOut keep
      let nextB := vidpfTreeStepWordOut κ outB curB.2 cw keep
      let nextO := vidpfTreeStepWordOut κ prgOut (!curB.2) cw keep
      let pNext := vidpfLevelPayloadsWord hNode κ (α.take (ω + 1)) nextB.2 nextO.2
        ((βFlat.drop (ω * κ)).take κ) (generator nextB.1) (generator nextO.1)
      sB ++ prefixBits ++ payloads ++ cw ++ pNext ++
        vidpfGenTailFromWord generator hNode κ nextB nextO α βFlat (ω + 1)
    else
      sB ++ prefixBits ++ payloads

/-- Word-level single-server VIDPF key sampler for party `b` at security parameter `κ`
(`Out = BitString κ`, `convert = id`, `ν = κ`, unkeyed `hNode`), matching `encodeVIDPFKey` of
`vidpfGen` (`eval_vidpfKeyWord`). -/
noncomputable def vidpfKeyWord (generator : List Bool → List Bool)
    (hNode : List Bool → List Bool → List Bool → List Bool) (b : Bool)
    (α βFlat : ℕ → List Bool) (κ : ℕ) : ProbComp (List Bool) := do
  let s₀ ← BitString.sampleList κ
  let s₁ ← BitString.sampleList κ
  let sB := if b then s₁ else s₀
  let sO := if b then s₀ else s₁
  pure (sB ++ vidpfGenTailFromWord generator hNode κ (sB, b) (sO, !b) (α κ) (βFlat κ) 0)

/-- Uniform strict-PPT PRG distinguisher implementing the `(depth κ + 1)`-hop bijective-node-hash
VIDPF privacy reduction step (`Out = BitString κ`, `convert = id`, `ν = κ`, unkeyed `hNode`) with
padded dyadic hop index `ω ← ProbComp.sampleDyadicIndex (depth κ + 1)`. -/
noncomputable def vidpfWordPRGReduction (generator : List Bool → List Bool)
    (hNode : List Bool → List Bool → List Bool → List Bool) (b : Bool)
    (depth : ℕ → ℕ) (α βFlat : ℕ → List Bool) (D : Distinguisher) : Distinguisher :=
  fun κ prgOut => do
    if depth κ = 0 then
      pure false
    else
      let ω ← ProbComp.sampleDyadicIndex (depth κ + 1)
      if ω < depth κ + 1 then
        let sB ← BitString.sampleList κ
        let prefLen := if ω = 0 then 0 else (ω - 1) * (3 * κ + 2) + (κ + 2)
        let prefixBits ← BitString.sampleList prefLen
        D κ (vidpfAssembleWord generator hNode κ b (α κ) (βFlat κ) ω sB prefixBits prgOut)
      else
        pure false

/-! ### 3. Strict-PPT Certificate for `vidpfWordPRGReduction` -/

private theorem length_vidpfTreeStepWordOut_le (κ : ℕ) (out : List Bool) (ctrl : Bool)
    (cw : List Bool) (dir : Bool) :
    (vidpfTreeStepWordOut κ out ctrl cw dir).1.length ≤ κ := by
  dsimp only [vidpfTreeStepWordOut]
  cases dir <;> cases ctrl <;> simp

private theorem length_vidpfCWWordFromOut_le (κ : ℕ) (outB outO : List Bool) (keep : Bool) :
    (vidpfCWWordFromOut κ outB outO keep).length ≤ κ + 2 := by
  dsimp only [vidpfCWWordFromOut]
  cases keep <;> simp

private theorem length_vidpfLevelPayloadsWord_le
    (hNode : List Bool → List Bool → List Bool → List Bool)
    (κ : ℕ) (pref : List Bool) (ctrlB ctrlO : Bool) (βi outB outO : List Bool) :
    (vidpfLevelPayloadsWord hNode κ pref ctrlB ctrlO βi outB outO).length ≤ 2 * κ := by
  dsimp only [vidpfLevelPayloadsWord, vidpfOutPadWord]
  rw [List.length_append, List.length_zipWith, List.length_zipWith, List.length_zipWith]
  have h1 : min (min βi.length ((outB.drop (2 * κ + 2)).take κ).length)
      ((outO.drop (2 * κ + 2)).take κ).length ≤ κ :=
    le_trans (Nat.min_le_right _ _) (by simp)
  have h2 : min ((hNode (pref ++ [ctrlB]) ((outB.drop (2 * κ + 2)).take κ)
      (vidpfProofPadWord κ outB)).take κ).length
      ((hNode (pref ++ [ctrlO]) ((outO.drop (2 * κ + 2)).take κ)
      (vidpfProofPadWord κ outO)).take κ).length ≤ κ :=
    le_trans (Nat.min_le_left _ _) (by simp)
  omega

private abbrev encVIDPFTailState :
    ((List Bool × Bool) × (List Bool × Bool) × List Bool) ↪ List Bool :=
  encProd (encProd encBits encBool) (encProd (encProd encBits encBool) encBits)

private theorem vidpfGenStepWord_polyTime {generator : List Bool → List Bool}
    {hNode : List Bool → List Bool → List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hHNode : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      hNode p.1 p.2.1 p.2.2) (encProd encBits (encProd encBits encBits)) encBits) :
    ComputableInPolyTime
      (fun p : (((ℕ × List Bool × List Bool) × ℕ) ×
          ((List Bool × Bool) × (List Bool × Bool) × List Bool)) × ℕ =>
        vidpfGenStepWord generator hNode p.1.1.1 p.1.2 (p.1.1.2 + p.2))
      (encProd (encProd (encProd (encProd encUnary (encProd encBits encBits)) encUnary)
        encVIDPFTailState) encUnary)
      encVIDPFTailState := by
  realize_ppt [vidpfGenStepWord, vidpfCWWordFromOut, vidpfTreeStepWordOut,
    vidpfLevelPayloadsWord, vidpfOutPadWord, vidpfProofPadWord]

private theorem vidpfGenTailFromWord_polyTime {generator : List Bool → List Bool}
    {hNode : List Bool → List Bool → List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hHNode : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      hNode p.1 p.2.1 p.2.2) (encProd encBits (encProd encBits encBits)) encBits) :
    ComputableInPolyTime
      (fun x : ((ℕ × List Bool × List Bool) × ℕ) ×
          ((List Bool × Bool) × (List Bool × Bool)) =>
        vidpfGenTailFromWord generator hNode x.1.1.1 x.2.1 x.2.2
          x.1.1.2.1 x.1.1.2.2 x.1.2)
      (encProd (encProd (encProd encUnary (encProd encBits encBits)) encUnary)
        (encProd (encProd encBits encBool) (encProd encBits encBool)))
      encBits := by
  let encIn := encProd (encProd (encProd encUnary (encProd encBits encBits)) encUnary)
    (encProd (encProd encBits encBool) (encProd encBits encBool))
  have _ := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encProd (encProd encUnary (encProd encBits encBits)) encUnary)
    (encL := encList encUnary) (encB := encVIDPFTailState) (encA := encUnary) (encIn := encIn)
    (par := Prod.fst) (list := fun x => List.range (x.1.1.2.1.length - x.1.2))
    (init := fun x => (x.2.1, x.2.2, ([] : List Bool)))
    (step := fun p st j => vidpfGenStepWord generator hNode p.1 st (p.2 + j))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (vidpfGenStepWord_polyTime hgen hHNode)
    (growth := fun x => 16 * x.1.1.1 + 16)
    (by simpa only [encUnary_apply, List.length_replicate] using
      (by realize_ppt : ComputableInPolyTime (fun x => 16 * x.1.1.1 + 16) encIn encUnary)
        |>.polyBounded_length)
    (fun x st j _ => by
      simp only [encVIDPFTailState, vidpfGenStepWord, length_encProd, encBits_apply,
        List.length_append]
      set k := x.1.1.2.1.getD (x.1.2 + j) false
      set cw := vidpfCWWordFromOut x.1.1.1 (generator st.1.1) (generator st.2.1.1) k
      have h1 := length_vidpfTreeStepWordOut_le x.1.1.1 (generator st.1.1) st.1.2 cw k
      have h2 := length_vidpfTreeStepWordOut_le x.1.1.1 (generator st.2.1.1) st.2.1.2 cw k
      have h3 : cw.length ≤ x.1.1.1 + 2 :=
        length_vidpfCWWordFromOut_le x.1.1.1 (generator st.1.1) (generator st.2.1.1) k
      have h4 := length_vidpfLevelPayloadsWord_le hNode x.1.1.1
        (x.1.1.2.1.take (x.1.2 + j + 1))
        (vidpfTreeStepWordOut x.1.1.1 (generator st.1.1) st.1.2 cw k).2
        (vidpfTreeStepWordOut x.1.1.1 (generator st.2.1.1) st.2.1.2 cw k).2
        ((x.1.1.2.2.drop ((x.1.2 + j) * x.1.1.1)).take x.1.1.1)
        (generator (vidpfTreeStepWordOut x.1.1.1 (generator st.1.1) st.1.2 cw k).1)
        (generator (vidpfTreeStepWordOut x.1.1.1 (generator st.2.1.1) st.2.1.2 cw k).1)
      have hb1 : ∀ u : Bool, (encBool u).length = 1 := fun u => by cases u <;> rfl
      simp only [hb1]
      omega)
  realize_ppt [vidpfGenTailFromWord]

private theorem vidpfAdvanceStepWord_polyTime {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool × List Bool) × (List Bool × Bool)) × ℕ =>
        vidpfAdvanceStepWord generator p.1.1 p.1.2 p.2)
      (encProd (encProd (encProd encUnary (encProd encBits encBits)) (encProd encBits encBool))
        encUnary)
      (encProd encBits encBool) := by
  realize_ppt [vidpfAdvanceStepWord, vidpfTreeStepWordOut]

private theorem vidpfAdvanceWord_polyTime {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool × List Bool) × ((List Bool × Bool) × ℕ) =>
        vidpfAdvanceWord generator x.1.1 x.2.1.1 x.2.1.2 x.1.2.1 x.1.2.2 x.2.2)
      (encProd (encProd encUnary (encProd encBits encBits))
        (encProd (encProd encBits encBool) encUnary))
      (encProd encBits encBool) := by
  let encIn := encProd (encProd encUnary (encProd encBits encBits))
    (encProd (encProd encBits encBool) encUnary)
  unfold vidpfAdvanceWord
  exact ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encProd encUnary (encProd encBits encBits)) (encL := encList encUnary)
    (encB := encProd encBits encBool) (encA := encUnary) (encIn := encIn)
    (par := Prod.fst) (list := fun x => List.range x.2.2) (init := fun x => x.2.1)
    (step := fun p st i => vidpfAdvanceStepWord generator p st i)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (vidpfAdvanceStepWord_polyTime hgen)
    (growth := fun x => 2 * x.1.1 + 2)
    (by simpa only [encUnary_apply, List.length_replicate] using
      (by realize_ppt : ComputableInPolyTime (fun x => 2 * x.1.1 + 2) encIn encUnary)
        |>.polyBounded_length)
    (fun x st i _ => by
      have h1 := length_vidpfTreeStepWordOut_le x.1.1 (generator st.1) st.2
        ((x.1.2.2.drop (i * (3 * x.1.1 + 2))).take (x.1.1 + 2))
        (x.1.2.1.getD i false)
      simp only [vidpfAdvanceStepWord, length_encProd, encBits_apply]
      have hb1 : ∀ u : Bool, (encBool u).length = 1 := fun u => by cases u <;> rfl
      simp only [hb1]
      omega)

/-- **Uniform strict-PPT certificate for `vidpfWordPRGReduction`**: whenever `generator`, `hNode`,
`depth`, `α`, and `βFlat` are polynomial-time and `D` is a uniform strict-PPT distinguisher,
`vidpfWordPRGReduction` is a uniform strict-PPT PRG distinguisher. -/
@[program_certificate]
theorem isPPT_vidpfWordPRGReduction {generator : List Bool → List Bool}
    {hNode : List Bool → List Bool → List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {α βFlat : ℕ → List Bool} {D : Distinguisher}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hHNode : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      hNode p.1 p.2.1 p.2.2) (encProd encBits (encProd encBits encBits)) encBits)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hβFlat : ComputableInPolyTime βFlat encUnary encBits)
    (hD : IsPPT encBool D) :
    IsPPT encBool (vidpfWordPRGReduction generator hNode b depth α βFlat D) := by
  have _ := vidpfAdvanceWord_polyTime hgen
  have _ := vidpfGenTailFromWord_polyTime hgen hHNode
  realize_ppt [vidpfWordPRGReduction, vidpfAssembleWord, vidpfCWWordFromOut,
    vidpfTreeStepWordOut, vidpfLevelPayloadsWord, vidpfOutPadWord, vidpfProofPadWord]

/-! ### 4. Typed Shifted-Tail Hybrid Argument (Private) -/

private abbrev VIDPFOut (κ : ℕ) :=
  ((BitString κ × Bool) × (BitString κ × Bool)) × BitString κ × BitString κ

private abbrev ShiftedTail (κ m : ℕ) :=
  BitString κ × BitString κ × (Fin m → VIDPFLevelCW κ (BitString κ) κ)

private def vidpfLevelCWEquiv (κ : ℕ) :
    VIDPFLevelCW κ (BitString κ) κ ≃ DPFCW κ × BitString κ × BitString κ where
  toFun lv := (lv.dpfCW, lv.outCW, lv.proofCW)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def vidpfKeyEquivProd (κ n : ℕ) :
    VIDPFKey κ n (BitString κ) κ ≃ BitString κ × (Fin n → VIDPFLevelCW κ (BitString κ) κ) where
  toFun k := (k.initSeed, k.pub.levels)
  invFun p := ⟨p.1, ⟨p.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (κ : ℕ) : Fintype (VIDPFLevelCW κ (BitString κ) κ) :=
  Fintype.ofEquiv _ (vidpfLevelCWEquiv κ).symm

private instance (κ n : ℕ) : Fintype (VIDPFKey κ n (BitString κ) κ) :=
  Fintype.ofEquiv _ (vidpfKeyEquivProd κ n).symm

private instance (κ : ℕ) : Nonempty (VIDPFLevelCW κ (BitString κ) κ) :=
  ⟨⟨⟨0, false, false⟩, 0, 0⟩⟩

private instance (κ n : ℕ) : Nonempty (VIDPFKey κ n (BitString κ) κ) :=
  ⟨⟨0, ⟨fun _ => ⟨⟨0, false, false⟩, 0, 0⟩⟩⟩⟩

private def shiftedTailEquivLevels (κ m : ℕ) :
    DPFCW κ × ShiftedTail κ m ≃ (Fin (m + 1) → VIDPFLevelCW κ (BitString κ) κ) where
  toFun p := Fin.cons ⟨p.1, p.2.1, p.2.2.1⟩ p.2.2.2
  invFun f := ((f 0).dpfCW, (f 0).outCW, (f 0).proofCW, Fin.tail f)
  left_inv p := by
    rcases p with ⟨cw, o, pr, rest⟩
    ext <;> simp [Fin.cons_zero, Fin.tail_cons]
  right_inv f := by
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> rfl

private theorem uniform_outCW_proofCW {κ : ℕ} (nodeHash : VIDPFNodeHash κ κ)
    (hUnif : ∀ pref o,
      (PMF.uniformOfFintype (BitString κ)).map (nodeHash pref o) =
        PMF.uniformOfFintype (BitString κ))
    (pref : List Bool) (cOut cProof : BitString κ) :
    (PMF.uniformOfFintype (BitString κ × BitString κ)).map
        (fun p => (cOut + p.1, cProof + nodeHash pref p.1 p.2)) =
      PMF.uniformOfFintype (BitString κ × BitString κ) := by
  rw [← PMF.uniformOfFintype_prod, PMF.map]
  simp only [pmf_norm]
  have hinner (o : BitString κ) :
      (PMF.uniformOfFintype (BitString κ)).bind
          (fun p => PMF.pure (cOut + o, cProof + nodeHash pref o p)) =
        (PMF.uniformOfFintype (BitString κ)).map (fun y => (cOut + o, y)) := by
    change (PMF.uniformOfFintype (BitString κ)).map
        ((fun y => (cOut + o, cProof + y)) ∘ nodeHash pref o) = _
    rw [← PMF.map_comp, hUnif pref o]
    relabel_uniform (Equiv.addLeft cProof)
  simp_rw [hinner]
  relabel_uniform (Equiv.prodCongr (Equiv.addLeft cOut) (Equiv.refl _))

section TypedHybrid

variable {κ : ℕ} (prg : VIDPFPRG κ) (nodeHash : VIDPFNodeHash κ κ)

/-- Shifted-tail VIDPF generation starting from `(stB, stO)` ALREADY advanced past `cw₀` (so `pref`
already contains `α 0`). Symmetric in `(stB, stO)` for `Out = BitString κ`, `convert = id`. -/
private def vidpfFromNext :
    {m : ℕ} → DPFNode κ → DPFNode κ → List Bool → BitString κ →
      (Fin m → Bool) → (Fin m → BitString κ) → ShiftedTail κ m
  | 0, stB, stO, pref, β₀, _, _ =>
    let outCW := β₀ + prg.outPad stB.seed + prg.outPad stO.seed
    let proofCW := nodeHash (pref ++ [stB.ctrl]) (prg.outPad stB.seed) (prg.proofPad stB.seed) +
      nodeHash (pref ++ [stO.ctrl]) (prg.outPad stO.seed) (prg.proofPad stO.seed)
    (outCW, proofCW, Fin.elim0)
  | _ + 1, stB, stO, pref, β₀, αRest, βRest =>
    let outCW := β₀ + prg.outPad stB.seed + prg.outPad stO.seed
    let proofCW := nodeHash (pref ++ [stB.ctrl]) (prg.outPad stB.seed) (prg.proofPad stB.seed) +
      nodeHash (pref ++ [stO.ctrl]) (prg.outPad stO.seed) (prg.proofPad stO.seed)
    let cw := dpfCWFromOut prg.tree stB.seed (prg.tree stO.seed) (αRest 0)
    let stB' := dpfStep prg.tree stB cw (αRest 0)
    let stO' := dpfStep prg.tree stO cw (αRest 0)
    let sub := vidpfFromNext stB' stO' (pref ++ [αRest 0]) (βRest 0)
      (Fin.tail αRest) (Fin.tail βRest)
    (outCW, proofCW, Fin.cons ⟨cw, sub.1, sub.2.1⟩ sub.2.2)

private theorem dpfCWOut_bitString_symm (a b β : BitString κ) (c₀ c₁ : Bool) :
    dpfCWOut id ⟨a, c₀⟩ ⟨b, c₁⟩ β = β + a + b := by
  dsimp only [dpfCWOut, id_eq]
  cases c₁ <;> simp only [↓reduceIte, Bool.false_eq_true, BitString.neg_eq_self, sub_eq_add_neg]

private theorem dpfGenCW_symm
    (tPrg : PRG.Generator (BitString κ) ((BitString κ × Bool) × (BitString κ × Bool)))
    (s₀ s₁ : BitString κ) (keep : Bool) :
    dpfGenCW tPrg s₀ s₁ keep = dpfCWFromOut tPrg s₁ (tPrg s₀) keep := by
  dsimp only [dpfGenCW, dpfCWFromOut]
  rcases tPrg s₀ with ⟨⟨s₀L, t₀L⟩, ⟨s₀R, t₀R⟩⟩
  rcases tPrg s₁ with ⟨⟨s₁L, t₁L⟩, ⟨s₁R, t₁R⟩⟩
  cases keep <;> simp only [↓reduceIte, add_comm, Bool.xor_comm]

private theorem vidpfGenLevels_eq_shifted (b : Bool) :
    ∀ {m : ℕ} (pref : List Bool) (stB stO : DPFNode κ)
      (α : Fin (m + 1) → Bool) (β : Fin (m + 1) → BitString κ),
      (if b then vidpfGenLevels prg id nodeHash pref stO stB α β
        else vidpfGenLevels prg id nodeHash pref stB stO α β) =
      let cw₀ := dpfCWFromOut prg.tree stB.seed (prg.tree stO.seed) (α 0)
      let stB₁ := dpfStep prg.tree stB cw₀ (α 0)
      let stO₁ := dpfStep prg.tree stO cw₀ (α 0)
      shiftedTailEquivLevels κ m
        (cw₀, vidpfFromNext prg nodeHash stB₁ stO₁ (pref ++ [α 0]) (β 0)
          (Fin.tail α) (Fin.tail β))
  | 0, pref, stB, stO, α, β => by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, vidpfGenLevels, vidpfFromNext,
        shiftedTailEquivLevels, Equiv.coe_fn_mk, dpfCWOut_bitString_symm]
      rfl
    · simp only [↓reduceIte, vidpfGenLevels, vidpfFromNext, shiftedTailEquivLevels,
        Equiv.coe_fn_mk, dpfGenCW_symm, dpfCWOut_bitString_symm]
      congr 1; apply VIDPFLevelCW.ext
      · rfl
      · exact add_right_comm _ _ _
      · exact add_comm _ _
  | m + 1, pref, stB, stO, α, β => by
    have ih := vidpfGenLevels_eq_shifted b (pref ++ [α 0])
      (dpfStep prg.tree stB (dpfCWFromOut prg.tree stB.seed (prg.tree stO.seed) (α 0)) (α 0))
      (dpfStep prg.tree stO (dpfCWFromOut prg.tree stB.seed (prg.tree stO.seed) (α 0)) (α 0))
      (Fin.tail α) (Fin.tail β)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
      dsimp only [vidpfGenLevels, vidpfFromNext, shiftedTailEquivLevels, Equiv.coe_fn_mk] at ih ⊢
      have hcw : dpfGenCW prg.tree stB.seed stO.seed (α 0) =
          dpfCWFromOut prg.tree stB.seed (prg.tree stO.seed) (α 0) := rfl
      rw [hcw, ih, dpfCWOut_bitString_symm]
    · simp only [↓reduceIte] at ih ⊢
      dsimp only [vidpfGenLevels, vidpfFromNext, shiftedTailEquivLevels, Equiv.coe_fn_mk] at ih ⊢
      rw [dpfGenCW_symm, ih, dpfCWOut_bitString_symm]
      congr 1; apply VIDPFLevelCW.ext
      · rfl
      · exact add_right_comm _ _ _
      · exact add_comm _ _

/-- Shifted-tail hybrid distributions `j = 0, …, m + 1`. -/
private noncomputable def vidpfShiftedHybrid :
    {m : ℕ} → ℕ → DPFNode κ → List Bool → BitString κ →
      (Fin m → Bool) → (Fin m → BitString κ) → PMF (ShiftedTail κ m)
  | _, 0, stB, pref, β₀, αRest, βRest =>
    (PMF.uniformOfFintype (BitString κ)).map fun sO =>
      vidpfFromNext prg nodeHash stB ⟨sO, !stB.ctrl⟩ pref β₀ αRest βRest
  | 0, _ + 1, _, _, _, _, _ =>
    PMF.uniformOfFintype (ShiftedTail κ 0)
  | _ + 1, j + 1, stB, pref, _, αRest, βRest =>
    (PMF.uniformOfFintype ((BitString κ × BitString κ) × DPFCW κ)).bind fun p =>
      (vidpfShiftedHybrid j (dpfStep prg.tree stB p.2 (αRest 0))
        (pref ++ [αRest 0]) (βRest 0) (Fin.tail αRest) (Fin.tail βRest)).map fun sub =>
        (p.1.1, p.1.2, Fin.cons ⟨p.2, sub.1, sub.2.1⟩ sub.2.2)

private theorem vidpfShiftedHybrid_full_eq_uniform :
    ∀ {m : ℕ} (stB : DPFNode κ) (pref : List Bool) (_ : BitString κ)
      (αRest : Fin m → Bool) (βRest : Fin m → BitString κ),
      vidpfShiftedHybrid prg nodeHash (m + 1) stB pref ‹_› αRest βRest =
        PMF.uniformOfFintype (ShiftedTail κ m)
  | 0, _, _, _, _, _ => rfl
  | m + 1, stB, pref, _, αRest, βRest => by
    dsimp only [vidpfShiftedHybrid]
    simp_rw [vidpfShiftedHybrid_full_eq_uniform]
    let e : ((BitString κ × BitString κ) × DPFCW κ) × ShiftedTail κ m ≃
        ShiftedTail κ (m + 1) :=
      { toFun := fun q => (q.1.1.1, q.1.1.2, Fin.cons ⟨q.1.2, q.2.1, q.2.2.1⟩ q.2.2.2)
        invFun := fun t => (((t.1, t.2.1), (t.2.2 0).dpfCW),
          ((t.2.2 0).outCW, (t.2.2 0).proofCW, Fin.tail t.2.2))
        left_inv := fun ⟨⟨⟨o, pr⟩, cw⟩, ⟨o1, pr1, rest⟩⟩ => by
          refine Prod.ext (Prod.ext (Prod.ext rfl rfl) rfl)
            (Prod.ext rfl (Prod.ext rfl (funext fun i => rfl)))
        right_inv := fun ⟨o, pr, f⟩ => by
          refine Prod.ext rfl (Prod.ext rfl ?_)
          funext i; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> rfl }
    relabel_uniform e

/-- Single-coordinate PRG adversary on `ShiftedTail κ m` for hop index `ω : Fin (m + 1)`. -/
private noncomputable def vidpfShiftedStepAdv :
    {m : ℕ} → Fin (m + 1) → DPFNode κ → List Bool → BitString κ →
      (Fin m → Bool) → (Fin m → BitString κ) → (ShiftedTail κ m → PMF Bool) →
      PRG.Adversary (VIDPFOut κ)
  | 0, _, stB, pref, β₀, _, _, D, prgOut =>
    let outCW := β₀ + prg.outPad stB.seed + prgOut.2.1
    let proofCW := nodeHash (pref ++ [stB.ctrl]) (prg.outPad stB.seed) (prg.proofPad stB.seed) +
      nodeHash (pref ++ [!stB.ctrl]) prgOut.2.1 prgOut.2.2
    D (outCW, proofCW, Fin.elim0)
  | _ + 1, ω, stB, pref, β₀, αRest, βRest, D, prgOut =>
    Fin.cases
      (let outCW := β₀ + prg.outPad stB.seed + prgOut.2.1
       let proofCW := nodeHash (pref ++ [stB.ctrl]) (prg.outPad stB.seed) (prg.proofPad stB.seed) +
         nodeHash (pref ++ [!stB.ctrl]) prgOut.2.1 prgOut.2.2
       let cw := dpfCWFromOut prg.tree stB.seed prgOut.1 (αRest 0)
       let stB' := dpfStep prg.tree stB cw (αRest 0)
       let stO' := dpfStepOut prgOut.1 (!stB.ctrl) cw (αRest 0)
       let sub := vidpfFromNext prg nodeHash stB' stO' (pref ++ [αRest 0]) (βRest 0)
         (Fin.tail αRest) (Fin.tail βRest)
       D (outCW, proofCW, Fin.cons ⟨cw, sub.1, sub.2.1⟩ sub.2.2))
      (fun ω' =>
        (PMF.uniformOfFintype ((BitString κ × BitString κ) × DPFCW κ)).bind fun p =>
          vidpfShiftedStepAdv ω' (dpfStep prg.tree stB p.2 (αRest 0))
            (pref ++ [αRest 0]) (βRest 0) (Fin.tail αRest) (Fin.tail βRest)
            (fun sub => D (p.1.1, p.1.2, Fin.cons ⟨p.2, sub.1, sub.2.1⟩ sub.2.2)) prgOut)
      ω

private def vidpfFullPRG : PRG.Generator (BitString κ) (VIDPFOut κ) :=
  ⟨fun s => (prg.tree s, prg.outPad s, prg.proofPad s)⟩

private theorem eval_vidpfShiftedStepAdv_zero_ideal
    (hUnif : ∀ pref o,
      (PMF.uniformOfFintype (BitString κ)).map (nodeHash pref o) =
        PMF.uniformOfFintype (BitString κ))
    (stB : DPFNode κ) (pref : List Bool) (β₀ : BitString κ)
    (αRest : Fin 0 → Bool) (βRest : Fin 0 → BitString κ) (D : ShiftedTail κ 0 → PMF Bool) :
    PRG.Generator.idealExperiment
        (vidpfShiftedStepAdv prg nodeHash 0 stB pref β₀ αRest βRest D) =
      (vidpfShiftedHybrid prg nodeHash 1 stB pref β₀ αRest βRest).bind D := by
  simp only [PRG.Generator.idealExperiment, vidpfShiftedStepAdv, vidpfShiftedHybrid]
  rw [← PMF.uniformOfFintype_prod]
  simp only [pmf_norm, PMF.bind_const]
  let e0 : (BitString κ × BitString κ) ≃ ShiftedTail κ 0 :=
    { toFun := fun q => (q.1, q.2, Fin.elim0)
      invFun := fun t => (t.1, t.2.1)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _, _⟩ => Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)) }
  have h2 : (PMF.uniformOfFintype (BitString κ × BitString κ)).map
      (e0 ∘ fun p => (β₀ + prg.outPad stB.seed + p.1,
        nodeHash (pref ++ [stB.ctrl]) (prg.outPad stB.seed) (prg.proofPad stB.seed) +
          nodeHash (pref ++ [!stB.ctrl]) p.1 p.2)) = PMF.uniformOfFintype (ShiftedTail κ 0) := by
    rw [← PMF.map_comp, uniform_outCW_proofCW nodeHash hUnif (pref ++ [!stB.ctrl])]
    relabel_uniform e0
  rw [← h2, PMF.bind_map]
  rfl

private theorem eval_vidpfShiftedStepAdv_succ_zero_ideal {m : ℕ}
    (hUnif : ∀ pref o,
      (PMF.uniformOfFintype (BitString κ)).map (nodeHash pref o) =
        PMF.uniformOfFintype (BitString κ))
    (stB : DPFNode κ) (pref : List Bool) (β₀ : BitString κ)
    (αRest : Fin (m + 1) → Bool) (βRest : Fin (m + 1) → BitString κ)
    (D : ShiftedTail κ (m + 1) → PMF Bool) :
    PRG.Generator.idealExperiment
        (vidpfShiftedStepAdv prg nodeHash 0 stB pref β₀ αRest βRest D) =
      (vidpfShiftedHybrid prg nodeHash 1 stB pref β₀ αRest βRest).bind D := by
  simp only [PRG.Generator.idealExperiment, vidpfShiftedStepAdv, Fin.cases_zero, vidpfShiftedHybrid]
  rw [← PMF.uniformOfFintype_prod]
  simp only [pmf_norm]
  have hstep1 :
      (PMF.uniformOfFintype ((BitString κ × Bool) × (BitString κ × Bool))).bind (fun uT =>
        (PMF.uniformOfFintype (BitString κ × BitString κ)).bind fun uOP =>
          let cw := dpfCWFromOut prg.tree stB.seed uT (αRest 0)
          let stB' := dpfStep prg.tree stB cw (αRest 0)
          let stO' := dpfStepOut uT (!stB.ctrl) cw (αRest 0)
          let sub := vidpfFromNext prg nodeHash stB' stO' (pref ++ [αRest 0]) (βRest 0)
            (Fin.tail αRest) (Fin.tail βRest)
          D (β₀ + prg.outPad stB.seed + uOP.1,
            nodeHash (pref ++ [stB.ctrl]) (prg.outPad stB.seed) (prg.proofPad stB.seed) +
              nodeHash (pref ++ [!stB.ctrl]) uOP.1 uOP.2,
            Fin.cons ⟨cw, sub.1, sub.2.1⟩ sub.2.2)) =
      (PMF.uniformOfFintype (DPFCW κ × BitString κ)).bind (fun q =>
        (PMF.uniformOfFintype (BitString κ × BitString κ)).bind fun pOP =>
          let stB' := dpfStep prg.tree stB q.1 (αRest 0)
          let sub := vidpfFromNext prg nodeHash stB' ⟨q.2, !stB'.ctrl⟩
            (pref ++ [αRest 0]) (βRest 0) (Fin.tail αRest) (Fin.tail βRest)
          D (pOP.1, pOP.2, Fin.cons ⟨q.1, sub.1, sub.2.1⟩ sub.2.2)) := by
    relabel_uniform (dpfHopEquiv prg.tree stB.seed stB.ctrl (αRest 0)).symm with q
    obtain ⟨hcw, hnode⟩ := dpfHopEquiv_symm_spec prg.tree stB (αRest 0) q.1 q.2
    simp only [hcw, hnode]
    conv_lhs =>
      rw [← uniform_outCW_proofCW nodeHash hUnif (pref ++ [!stB.ctrl])
        (β₀ + prg.outPad stB.seed)
        (nodeHash (pref ++ [stB.ctrl]) (prg.outPad stB.seed) (prg.proofPad stB.seed)),
        PMF.bind_map]
    rfl
  rw [hstep1, ← PMF.uniformOfFintype_prod]
  conv_rhs => rw [← PMF.uniformOfFintype_prod]
  pmf_swap

private theorem eval_vidpfShiftedStepAdv
    (hUnif : ∀ pref o,
      (PMF.uniformOfFintype (BitString κ)).map (nodeHash pref o) =
        PMF.uniformOfFintype (BitString κ)) :
    ∀ {m : ℕ} (ω : Fin (m + 1)) (stB : DPFNode κ) (pref : List Bool) (β₀ : BitString κ)
      (αRest : Fin m → Bool) (βRest : Fin m → BitString κ) (D : ShiftedTail κ m → PMF Bool),
      (vidpfFullPRG prg).realExperiment
          (vidpfShiftedStepAdv prg nodeHash ω stB pref β₀ αRest βRest D) =
        (vidpfShiftedHybrid prg nodeHash ω.val stB pref β₀ αRest βRest).bind D ∧
      PRG.Generator.idealExperiment
          (vidpfShiftedStepAdv prg nodeHash ω stB pref β₀ αRest βRest D) =
        (vidpfShiftedHybrid prg nodeHash (ω.val + 1) stB pref β₀ αRest βRest).bind D
  | 0, ω, stB, pref, β₀, αRest, βRest, D => by
    have hω : ω = 0 := Fin.eq_zero ω
    subst hω
    refine ⟨?_, eval_vidpfShiftedStepAdv_zero_ideal prg nodeHash hUnif stB pref β₀ αRest βRest D⟩
    simp only [PRG.Generator.realExperiment, PRG.Generator.outputDist, vidpfFullPRG,
      vidpfShiftedStepAdv, vidpfShiftedHybrid, vidpfFromNext, PMF.bind_map]
    rfl
  | m + 1, ω, stB, pref, β₀, αRest, βRest, D => by
    rcases Fin.eq_zero_or_eq_succ ω with rfl | ⟨ω', rfl⟩
    · refine ⟨?_,
        eval_vidpfShiftedStepAdv_succ_zero_ideal prg nodeHash hUnif stB pref β₀ αRest βRest D⟩
      simp only [PRG.Generator.realExperiment, PRG.Generator.outputDist, vidpfFullPRG,
        vidpfShiftedStepAdv, Fin.cases_zero, Fin.val_zero, vidpfShiftedHybrid, vidpfFromNext,
        PMF.bind_map]
      rfl
    · have ih (p : (BitString κ × BitString κ) × DPFCW κ) :=
        eval_vidpfShiftedStepAdv hUnif ω' (dpfStep prg.tree stB p.2 (αRest 0))
          (pref ++ [αRest 0]) (βRest 0) (Fin.tail αRest) (Fin.tail βRest)
          (fun sub => D (p.1.1, p.1.2, Fin.cons ⟨p.2, sub.1, sub.2.1⟩ sub.2.2))
      constructor
      · simp only [PRG.Generator.realExperiment, vidpfShiftedStepAdv, Fin.cases_succ,
          Fin.val_succ, vidpfShiftedHybrid]
        peel_binds p
        rw [PMF.bind_map]
        exact (ih p).1
      · simp only [PRG.Generator.idealExperiment, vidpfShiftedStepAdv, Fin.cases_succ,
          Fin.val_succ, vidpfShiftedHybrid]
        peel_binds p
        rw [PMF.bind_map]
        exact (ih p).2

/-- Top-level `(m + 2)`-hybrid distribution on `VIDPFKey κ (m + 1) (BitString κ) κ`. -/
private noncomputable def vidpfRootHybrid {m : ℕ} (b : Bool)
    (α : Fin (m + 1) → Bool) (β : Fin (m + 1) → BitString κ) :
    ℕ → PMF (VIDPFKey κ (m + 1) (BitString κ) κ)
  | 0 =>
    (PMF.uniformOfFintype (BitString κ)).bind fun sB =>
      (PMF.uniformOfFintype (BitString κ)).map fun sO =>
        let cw₀ := dpfCWFromOut prg.tree sB (prg.tree sO) (α 0)
        let stB₁ := dpfStep prg.tree ⟨sB, b⟩ cw₀ (α 0)
        let stO₁ := dpfStep prg.tree ⟨sO, !b⟩ cw₀ (α 0)
        let sh := vidpfFromNext prg nodeHash stB₁ stO₁ [α 0] (β 0) (Fin.tail α) (Fin.tail β)
        ⟨sB, ⟨shiftedTailEquivLevels κ m (cw₀, sh)⟩⟩
  | j + 1 =>
    (PMF.uniformOfFintype (BitString κ)).bind fun sB =>
      (PMF.uniformOfFintype (DPFCW κ)).bind fun cw₀ =>
        (vidpfShiftedHybrid prg nodeHash j (dpfStep prg.tree ⟨sB, b⟩ cw₀ (α 0))
          [α 0] (β 0) (Fin.tail α) (Fin.tail β)).map fun sh =>
          ⟨sB, ⟨shiftedTailEquivLevels κ m (cw₀, sh)⟩⟩

private theorem vidpfRootHybrid_zero_eq_real {m : ℕ} (b : Bool)
    (α : Fin (m + 1) → Bool) (β : Fin (m + 1) → BitString κ) :
    vidpfRootHybrid prg nodeHash b α β 0 =
      (ProbComp.eval (vidpfGen prg id nodeHash α β)).map fun ks => if b then ks.2 else ks.1 := by
  simp only [vidpfRootHybrid, vidpfGen, vidpfGenOfSeeds, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    congr 1; funext s₀; congr 1; funext s₁
    have h := vidpfGenLevels_eq_shifted prg nodeHash false [] ⟨s₀, false⟩ ⟨s₁, true⟩ α β
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
    exact congrArg (fun lv => (⟨s₀, ⟨lv⟩⟩ : VIDPFKey κ (m + 1) (BitString κ) κ)) h.symm
  · simp only [↓reduceIte, Bool.not_true]
    relabel_uniform (Equiv.prodComm (BitString κ) (BitString κ)) with p
    have h := vidpfGenLevels_eq_shifted prg nodeHash true [] ⟨p.1, true⟩ ⟨p.2, false⟩ α β
    simp only [↓reduceIte, List.nil_append] at h
    exact congrArg (fun lv => PMF.pure (⟨p.1, ⟨lv⟩⟩ : VIDPFKey κ (m + 1) (BitString κ) κ)) h.symm

private theorem vidpfRootHybrid_full_eq_uniform {m : ℕ} (b : Bool)
    (α : Fin (m + 1) → Bool) (β : Fin (m + 1) → BitString κ) :
    vidpfRootHybrid prg nodeHash b α β (m + 2) =
      PMF.uniformOfFintype (VIDPFKey κ (m + 1) (BitString κ) κ) := by
  dsimp only [vidpfRootHybrid]
  simp_rw [vidpfShiftedHybrid_full_eq_uniform prg nodeHash]
  let e : BitString κ × DPFCW κ × ShiftedTail κ m ≃ VIDPFKey κ (m + 1) (BitString κ) κ :=
    (Equiv.prodCongr (Equiv.refl _) (shiftedTailEquivLevels κ m)).trans
      (vidpfKeyEquivProd κ (m + 1)).symm
  relabel_uniform e

/-- Top-level single-coordinate PRG adversary for hop `ω : Fin (m + 2)`. -/
private noncomputable def vidpfRootStepAdv {m : ℕ} (b : Bool)
    (α : Fin (m + 1) → Bool) (β : Fin (m + 1) → BitString κ)
    (D : VIDPFKey κ (m + 1) (BitString κ) κ → PMF Bool) (ω : Fin (m + 2)) :
    PRG.Adversary (VIDPFOut κ) :=
  fun prgOut =>
    (PMF.uniformOfFintype (BitString κ)).bind fun sB =>
      Fin.cases
        (let cw₀ := dpfCWFromOut prg.tree sB prgOut.1 (α 0)
         let stB₁ := dpfStep prg.tree ⟨sB, b⟩ cw₀ (α 0)
         let stO₁ := dpfStepOut prgOut.1 (!b) cw₀ (α 0)
         let sh := vidpfFromNext prg nodeHash stB₁ stO₁ [α 0] (β 0) (Fin.tail α) (Fin.tail β)
         D ⟨sB, ⟨shiftedTailEquivLevels κ m (cw₀, sh)⟩⟩)
        (fun ω' =>
          (PMF.uniformOfFintype (DPFCW κ)).bind fun cw₀ =>
            vidpfShiftedStepAdv prg nodeHash ω' (dpfStep prg.tree ⟨sB, b⟩ cw₀ (α 0))
              [α 0] (β 0) (Fin.tail α) (Fin.tail β)
              (fun sh => D ⟨sB, ⟨shiftedTailEquivLevels κ m (cw₀, sh)⟩⟩) prgOut)
        ω

private theorem eval_vidpfRootStepAdv {m : ℕ}
    (hUnif : ∀ pref o,
      (PMF.uniformOfFintype (BitString κ)).map (nodeHash pref o) =
        PMF.uniformOfFintype (BitString κ))
    (b : Bool) (α : Fin (m + 1) → Bool) (β : Fin (m + 1) → BitString κ)
    (D : VIDPFKey κ (m + 1) (BitString κ) κ → PMF Bool) (ω : Fin (m + 2)) :
    (vidpfFullPRG prg).realExperiment (vidpfRootStepAdv prg nodeHash b α β D ω) =
      (vidpfRootHybrid prg nodeHash b α β ω.val).bind D ∧
    PRG.Generator.idealExperiment (vidpfRootStepAdv prg nodeHash b α β D ω) =
      (vidpfRootHybrid prg nodeHash b α β (ω.val + 1)).bind D := by
  rcases Fin.eq_zero_or_eq_succ ω with rfl | ⟨ω', rfl⟩
  · constructor
    · unfold vidpfRootStepAdv
      simp only [PRG.Generator.realExperiment, PRG.Generator.outputDist, vidpfFullPRG,
        Fin.cases_zero, Fin.val_zero, vidpfRootHybrid]
      relabel_uniform (Equiv.prodComm (BitString κ) (BitString κ))
    · unfold vidpfRootStepAdv
      simp only [PRG.Generator.idealExperiment, Fin.cases_zero, Fin.val_zero, vidpfRootHybrid,
        vidpfShiftedHybrid, pmf_norm]
      peel_binds sB
      rw [← PMF.uniformOfFintype_prod]
      simp only [pmf_norm, PMF.bind_const]
      relabel_uniform (dpfHopEquiv prg.tree sB b (α 0)).symm with q
      obtain ⟨hcw, hnode⟩ := dpfHopEquiv_symm_spec prg.tree ⟨sB, b⟩ (α 0) q.1 q.2
      simp only [hcw, hnode]
  · constructor
    · unfold vidpfRootStepAdv
      simp only [PRG.Generator.realExperiment, Fin.cases_succ, Fin.val_succ, vidpfRootHybrid,
        PMF.bind_bind]
      peel_binds sB
      peel_binds cw₀
      rw [PMF.bind_map]
      exact (eval_vidpfShiftedStepAdv prg nodeHash hUnif ω'
        (dpfStep prg.tree ⟨sB, b⟩ cw₀ (α 0)) [α 0] (β 0) (Fin.tail α) (Fin.tail β)
        (fun sh => D ⟨sB, ⟨shiftedTailEquivLevels κ m (cw₀, sh)⟩⟩)).1
    · unfold vidpfRootStepAdv
      simp only [PRG.Generator.idealExperiment, Fin.cases_succ, Fin.val_succ, vidpfRootHybrid,
        PMF.bind_bind]
      peel_binds sB
      peel_binds cw₀
      rw [PMF.bind_map]
      exact (eval_vidpfShiftedStepAdv prg nodeHash hUnif ω'
        (dpfStep prg.tree ⟨sB, b⟩ cw₀ (α 0)) [α 0] (β 0) (Fin.tail α) (Fin.tail β)
        (fun sh => D ⟨sB, ⟨shiftedTailEquivLevels κ m (cw₀, sh)⟩⟩)).2

private noncomputable def vidpfTypedReduction {m : ℕ} (b : Bool)
    (α : Fin (m + 1) → Bool) (β : Fin (m + 1) → BitString κ)
    (D : VIDPFKey κ (m + 1) (BitString κ) κ → PMF Bool) : PRG.Adversary (VIDPFOut κ) :=
  fun prgOut =>
    (PMF.uniformOfFintype (Fin (m + 2))).bind fun ω =>
      vidpfRootStepAdv prg nodeHash b α β D ω prgOut

private theorem vidpf_typed_privacy_gap {m : ℕ}
    (hUnif : ∀ pref o,
      (PMF.uniformOfFintype (BitString κ)).map (nodeHash pref o) =
        PMF.uniformOfFintype (BitString κ))
    (b : Bool) (α : Fin (m + 1) → Bool) (β : Fin (m + 1) → BitString κ)
    (D : VIDPFKey κ (m + 1) (BitString κ) κ → PMF Bool) :
    (Game.succProbability
        (((ProbComp.eval (vidpfGen prg id nodeHash α β)).map
            fun ks => if b then ks.2 else ks.1).bind D) : ℝ) -
      Game.succProbability
        ((PMF.uniformOfFintype (VIDPFKey κ (m + 1) (BitString κ) κ)).bind D) =
      (m + 2 : ℕ) *
        ((Game.succProbability ((vidpfFullPRG prg).realExperiment
            (vidpfTypedReduction prg nodeHash b α β D)) : ℝ) -
          Game.succProbability (PRG.Generator.idealExperiment
            (vidpfTypedReduction prg nodeHash b α β D))) := by
  let games : ℕ → Game := fun j => (vidpfRootHybrid prg nodeHash b α β j).bind D
  have havg := Game.succProbability_hybrid_average games (m + 2) (m + 2) le_rfl
  have hreal : (vidpfFullPRG prg).realExperiment (vidpfTypedReduction prg nodeHash b α β D) =
      (PMF.uniformOfFintype (Fin (m + 2))).bind fun ω =>
        if ω.val < m + 2 then games ω.val else PMF.pure false := by
    unfold vidpfTypedReduction; rw [PRG.Generator.realExperiment]
    peel_binds ω
    simp only [ω.isLt, ↓reduceIte, games]
    exact (eval_vidpfRootStepAdv prg nodeHash hUnif b α β D ω).1
  have hideal : PRG.Generator.idealExperiment (vidpfTypedReduction prg nodeHash b α β D) =
      (PMF.uniformOfFintype (Fin (m + 2))).bind fun ω =>
        if ω.val < m + 2 then games (ω.val + 1) else PMF.pure false := by
    unfold vidpfTypedReduction; rw [PRG.Generator.idealExperiment]
    peel_binds ω
    simp only [ω.isLt, ↓reduceIte, games]
    exact (eval_vidpfRootStepAdv prg nodeHash hUnif b α β D ω).2
  simpa only [games, vidpfRootHybrid_zero_eq_real, vidpfRootHybrid_full_eq_uniform,
    ← hreal, ← hideal] using havg

end TypedHybrid

/-! ### 5. Exact Word-to-Typed Bridge and Public Privacy Theorems -/

private theorem map_encodeVIDPFLevelCW_unif (κ : ℕ) :
    (PMF.uniformOfFintype (VIDPFLevelCW κ (BitString κ) κ)).map encodeVIDPFLevelCW =
      BitString.uniformList (3 * κ + 2) := by
  rw [show 3 * κ + 2 = (κ + 2) + κ + κ by omega, BitString.uniformList_add,
    BitString.uniformList_add, ← map_encodeDPFCW_uniform κ, BitString.uniformList]
  relabel_uniform (vidpfLevelCWEquiv κ) with lv

private theorem map_encodeVIDPFKey_unif (κ n : ℕ) :
    (PMF.uniformOfFintype (VIDPFKey κ n (BitString κ) κ)).map encodeVIDPFKey =
      BitString.uniformList (κ + n * (3 * κ + 2)) := by
  have hflat : ∀ m : ℕ,
      (PMF.uniformOfFintype (Fin m → VIDPFLevelCW κ (BitString κ) κ)).map
          (fun lvs => (List.ofFn fun i => encodeVIDPFLevelCW (lvs i)).flatten) =
        BitString.uniformList (m * (3 * κ + 2)) := fun m => by
    induction m with
    | zero =>
      simp only [PMF.map, Nat.zero_mul, BitString.uniformList_zero, List.ofFn_zero,
        List.flatten_nil, Function.comp_def]
      exact PMF.bind_const _ _
    | succ m ih =>
      rw [show (m + 1) * (3 * κ + 2) = (3 * κ + 2) + m * (3 * κ + 2) by ring,
        BitString.uniformList_add, ← map_encodeVIDPFLevelCW_unif κ, ← ih]
      let eCons : VIDPFLevelCW κ (BitString κ) κ × (Fin m → VIDPFLevelCW κ (BitString κ) κ) ≃
          (Fin (m + 1) → VIDPFLevelCW κ (BitString κ) κ) :=
        ⟨fun p => Fin.cons p.1 p.2, fun f => (f 0, Fin.tail f),
         fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl),
         fun f => funext fun i => by rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> rfl⟩
      relabel_uniform eCons with p
      simp [eCons, List.ofFn_succ]
  rw [BitString.uniformList_add, ← hflat n, BitString.uniformList]
  relabel_uniform (vidpfKeyEquivProd κ n) with k

private theorem vidpfPRGOutEquiv_fst {κ : ℕ} (u : BitString (4 * κ + 2)) :
    (vidpfPRGOutEquiv κ u).1 =
      ((BitString.ofList κ ((List.ofFn u).take κ), (List.ofFn u).getD κ false),
       (BitString.ofList κ (((List.ofFn u).drop (κ + 1)).take κ),
        (List.ofFn u).getD (2 * κ + 1) false)) := by
  have ht2 : List.ofFn (BitString.ofList (2 * κ + 2) ((List.ofFn u).take (2 * κ + 2))) =
      (List.ofFn u).take (2 * κ + 2) :=
    BitString.ofFn_ofList (by rw [List.length_take, List.length_ofFn]; omega)
  have htk : ((List.ofFn u).take (2 * κ + 2)).take κ = (List.ofFn u).take κ := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hdk : (((List.ofFn u).take (2 * κ + 2)).drop (κ + 1)).take κ =
      ((List.ofFn u).drop (κ + 1)).take κ := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hgk : ((List.ofFn u).take (2 * κ + 2)).getD κ false = (List.ofFn u).getD κ false := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show κ < 2 * κ + 2 by omega,
      ↓reduceIte]
  have hg2k : ((List.ofFn u).take (2 * κ + 2)).getD (2 * κ + 1) false =
      (List.ofFn u).getD (2 * κ + 1) false := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show 2 * κ + 1 < 2 * κ + 2 by omega,
      ↓reduceIte]
  change prgOutEquiv κ (BitString.ofList (2 * κ + 2) ((List.ofFn u).take (2 * κ + 2))) = _
  dsimp only [prgOutEquiv, Equiv.coe_fn_mk]
  rw [ht2, htk, hdk, hgk, hg2k]

private theorem vidpfTreeStepWordOut_eq {κ : ℕ} (out : BitString (4 * κ + 2)) (ctrl : Bool)
    (cw : DPFCW κ) (dir : Bool) :
    vidpfTreeStepWordOut κ (List.ofFn out) ctrl (encodeDPFCW cw) dir =
      (List.ofFn (dpfStepOut (vidpfPRGOutEquiv κ out).1 ctrl cw dir).seed,
       (dpfStepOut (vidpfPRGOutEquiv κ out).1 ctrl cw dir).ctrl) := by
  have hcw_take : (encodeDPFCW cw).take κ = List.ofFn cw.seedCW := by simp [encodeDPFCW]
  have hcw_l : (encodeDPFCW cw).getD κ false = cw.ctrlL := by
    simp [encodeDPFCW, List.getD_eq_getElem?_getD]
  have hcw_r : (encodeDPFCW cw).getD (κ + 1) false = cw.ctrlR := by
    simp [encodeDPFCW, List.getD_eq_getElem?_getD]
  have htake : (List.ofFn out).take κ =
      List.ofFn (BitString.ofList κ ((List.ofFn out).take κ)) :=
    (BitString.ofFn_ofList (by rw [List.length_take, List.length_ofFn]; omega)).symm
  have hdrop : ((List.ofFn out).drop (κ + 1)).take κ =
      List.ofFn (BitString.ofList κ (((List.ofFn out).drop (κ + 1)).take κ)) :=
    (BitString.ofFn_ofList
      (by rw [List.length_take, List.length_drop, List.length_ofFn]; omega)).symm
  rw [vidpfPRGOutEquiv_fst]
  dsimp only [vidpfTreeStepWordOut, dpfStepOut]
  rw [hcw_take, hcw_l, hcw_r]
  cases dir <;> cases ctrl <;>
    simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq, and_true]
  · exact htake
  · rw [BitString.ofFn_add, ← htake]
  · exact hdrop
  · rw [BitString.ofFn_add, ← hdrop]

private theorem ofFn_generator_eq {κ : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2) (s : BitString κ) :
    generator (List.ofFn s) =
      List.ofFn (BitString.ofList (4 * κ + 2) (generator (List.ofFn s))) :=
  (BitString.ofFn_ofList (by simp [hlen])).symm

private theorem take_add_one_eq_append_getD (α : List Bool) (k : ℕ) (hlt : k < α.length) :
    α.take (k + 1) = α.take k ++ [α.getD k false] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

private theorem length_drop_take_payload {κ start m : ℕ} (βFlat : List Bool)
    (hβ : βFlat.length = (start + m + 1) * κ) :
    ((βFlat.drop (start * κ)).take κ).length = κ := by
  rw [List.length_take, List.length_drop, hβ,
    show (start + m + 1) * κ = start * κ + (m + 1) * κ by ring, Nat.add_sub_cancel_left]
  exact Nat.min_eq_left (Nat.le_mul_of_pos_left κ (by omega))

private theorem fin_tail_getD_add {m : ℕ} (α : List Bool) (start : ℕ) :
    Fin.tail (fun j : Fin (m + 1) => α.getD (start + j.val) false) =
      (fun j : Fin m => α.getD (start + 1 + j.val) false) := by
  funext j; simp only [Fin.tail, Fin.val_succ]; congr 1; omega

private theorem fin_tail_drop_take_add {κ m : ℕ} (βFlat : List Bool) (start : ℕ) :
    Fin.tail (fun j : Fin (m + 1) =>
        BitString.ofList κ ((βFlat.drop ((start + j.val) * κ)).take κ)) =
      (fun j : Fin m =>
        BitString.ofList κ ((βFlat.drop ((start + 1 + j.val) * κ)).take κ)) := by
  funext j; simp only [Fin.tail, Fin.val_succ]
  rw [show start + (j.val + 1) = start + 1 + j.val by omega]

private theorem fin_tail_ofList_getD {m : ℕ} (α : List Bool) :
    Fin.tail (BitString.ofList (m + 1) α) = (fun j : Fin m => α.getD (1 + j.val) false) := by
  funext j; simp only [Fin.tail, BitString.ofList, Fin.val_succ]; congr 1; omega

private theorem fin_tail_unpack_drop {κ m : ℕ} (βFlat : List Bool) :
    Fin.tail (unpackVIDPFPayloads κ (m + 1) βFlat) =
      (fun j : Fin m => BitString.ofList κ ((βFlat.drop ((1 + j.val) * κ)).take κ)) := by
  funext j; simp only [Fin.tail, unpackVIDPFPayloads, Fin.val_succ]
  rw [show j.val + 1 = 1 + j.val by omega]

private theorem vidpfCWWordFromOut_eq {κ : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2)
    (sB : BitString κ) (outO : BitString (4 * κ + 2)) (keep : Bool) :
    vidpfCWWordFromOut κ (generator (List.ofFn sB)) (List.ofFn outO) keep =
      encodeDPFCW (dpfCWFromOut (wordVIDPFPRG generator κ).tree sB
        (vidpfPRGOutEquiv κ outO).1 keep) := by
  set outB : BitString (4 * κ + 2) := BitString.ofList (4 * κ + 2) (generator (List.ofFn sB))
  have htake (u : BitString (4 * κ + 2)) :
      (List.ofFn u).take κ = List.ofFn (BitString.ofList κ ((List.ofFn u).take κ)) :=
    (BitString.ofFn_ofList (by rw [List.length_take, List.length_ofFn]; omega)).symm
  have hdrop (u : BitString (4 * κ + 2)) :
      ((List.ofFn u).drop (κ + 1)).take κ =
        List.ofFn (BitString.ofList κ (((List.ofFn u).drop (κ + 1)).take κ)) :=
    (BitString.ofFn_ofList
      (by rw [List.length_take, List.length_drop, List.length_ofFn]; omega)).symm
  have hword : (wordVIDPFPRG generator κ).tree sB = (vidpfPRGOutEquiv κ outB).1 := rfl
  rw [ofFn_generator_eq generator hlen sB, vidpfPRGOutEquiv_fst outO]
  dsimp only [vidpfCWWordFromOut, dpfCWFromOut, encodeDPFCW]
  rw [hword, vidpfPRGOutEquiv_fst outB]
  cases keep <;> simp only [↓reduceIte, Bool.false_eq_true]
  · rw [BitString.ofFn_add, ← hdrop outB, ← hdrop outO]
  · rw [BitString.ofFn_add, ← htake outB, ← htake outO]

private theorem vidpfLevelPayloadsWord_eq {κ : ℕ}
    (hNode : List Bool → List Bool → List Bool → List Bool)
    (hNodeLen : ∀ pref o p, o.length = κ → p.length = κ → (hNode pref o p).length = κ)
    (pref : List Bool) (ctrlB ctrlO : Bool) (βi : BitString κ) (outB outO : BitString (4 * κ + 2)) :
    vidpfLevelPayloadsWord hNode κ pref ctrlB ctrlO (List.ofFn βi)
        (List.ofFn outB) (List.ofFn outO) =
      List.ofFn (βi + (vidpfPRGOutEquiv κ outB).2.1 + (vidpfPRGOutEquiv κ outO).2.1) ++
      List.ofFn (wordVIDPFNodeHash hNode κ (pref ++ [ctrlB]) (vidpfPRGOutEquiv κ outB).2.1
          (vidpfPRGOutEquiv κ outB).2.2 +
        wordVIDPFNodeHash hNode κ (pref ++ [ctrlO]) (vidpfPRGOutEquiv κ outO).2.1
          (vidpfPRGOutEquiv κ outO).2.2) := by
  have ho (u : BitString (4 * κ + 2)) :
      vidpfOutPadWord κ (List.ofFn u) = List.ofFn (vidpfPRGOutEquiv κ u).2.1 :=
    (BitString.ofFn_ofList (by simp [vidpfOutPadWord]; omega)).symm
  have hp (u : BitString (4 * κ + 2)) :
      vidpfProofPadWord κ (List.ofFn u) = List.ofFn (vidpfPRGOutEquiv κ u).2.2 :=
    (BitString.ofFn_ofList (by simp [vidpfProofPadWord]; omega)).symm
  have hh (c : Bool) (u : BitString (4 * κ + 2)) :
      (hNode (pref ++ [c]) (vidpfOutPadWord κ (List.ofFn u))
        (vidpfProofPadWord κ (List.ofFn u))).take κ =
        List.ofFn (wordVIDPFNodeHash hNode κ (pref ++ [c]) (vidpfPRGOutEquiv κ u).2.1
          (vidpfPRGOutEquiv κ u).2.2) := by
    rw [ho u, hp u, List.take_of_length_le (le_of_eq (hNodeLen _ _ _ (by simp) (by simp)))]
    exact (BitString.ofFn_ofList (hNodeLen _ _ _ (by simp) (by simp))).symm
  dsimp only [vidpfLevelPayloadsWord]
  rw [hh ctrlB outB, hh ctrlO outO, ho outB, ho outO, BitString.ofFn_add, BitString.ofFn_add,
    BitString.ofFn_add]

private theorem vidpfGenStepWord_foldl_acc (generator : List Bool → List Bool)
    (hNode : List Bool → List Bool → List Bool → List Bool)
    (κ start : ℕ) (α βFlat : List Bool) :
    ∀ (l : List ℕ) (s1 s2 : List Bool × Bool) (acc : List Bool),
      (l.foldl (fun st j => vidpfGenStepWord generator hNode (κ, α, βFlat) st (start + j))
        (s1, s2, acc)).2.2 =
      acc ++ (l.foldl (fun st j => vidpfGenStepWord generator hNode (κ, α, βFlat) st (start + j))
        (s1, s2, [])).2.2 := by
  intro l
  induction l with
  | nil => intro _ _ acc; simp
  | cons h t ih =>
    intro s1 s2 acc
    let keep := α.getD (start + h) false
    let cw := vidpfCWWordFromOut κ (generator s1.1) (generator s2.1) keep
    let nB := vidpfTreeStepWordOut κ (generator s1.1) s1.2 cw keep
    let nO := vidpfTreeStepWordOut κ (generator s2.1) s2.2 cw keep
    let pay := vidpfLevelPayloadsWord hNode κ (α.take (start + h + 1)) nB.2 nO.2
      ((βFlat.drop ((start + h) * κ)).take κ) (generator nB.1) (generator nO.1)
    have h1 : vidpfGenStepWord generator hNode (κ, α, βFlat) (s1, s2, acc) (start + h) =
        (nB, nO, acc ++ (cw ++ pay)) := by
      simp only [vidpfGenStepWord, keep, cw, nB, nO, pay, List.append_assoc]
    have h0 : vidpfGenStepWord generator hNode (κ, α, βFlat) (s1, s2, []) (start + h) =
        (nB, nO, cw ++ pay) := by
      simp only [vidpfGenStepWord, keep, cw, nB, nO, pay, List.nil_append]
    rw [List.foldl_cons, List.foldl_cons, h1, h0, ih nB nO (acc ++ (cw ++ pay)),
      ih nB nO (cw ++ pay), List.append_assoc]

private theorem vidpfGenTailFromWord_succ (generator : List Bool → List Bool)
    (hNode : List Bool → List Bool → List Bool → List Bool)
    (κ start m : ℕ) (stB stO : List Bool × Bool) (α βFlat : List Bool)
    (hα : α.length = start + (m + 1)) :
    let keep := α.getD start false
    let cw := vidpfCWWordFromOut κ (generator stB.1) (generator stO.1) keep
    let nextB := vidpfTreeStepWordOut κ (generator stB.1) stB.2 cw keep
    let nextO := vidpfTreeStepWordOut κ (generator stO.1) stO.2 cw keep
    let pay := vidpfLevelPayloadsWord hNode κ (α.take (start + 1)) nextB.2 nextO.2
      ((βFlat.drop (start * κ)).take κ) (generator nextB.1) (generator nextO.1)
    vidpfGenTailFromWord generator hNode κ stB stO α βFlat start =
      cw ++ pay ++ vidpfGenTailFromWord generator hNode κ nextB nextO α βFlat (start + 1) := by
  intro keep cw nextB nextO pay
  dsimp only [vidpfGenTailFromWord]
  rw [show α.length - start = m + 1 by omega, show α.length - (start + 1) = m by omega,
    List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  have hcongr : (fun st j => vidpfGenStepWord generator hNode (κ, α, βFlat) st (start + (j + 1))) =
      (fun st j => vidpfGenStepWord generator hNode (κ, α, βFlat) st (start + 1 + j)) := by
    funext st j; congr 1; omega
  have h0 : vidpfGenStepWord generator hNode (κ, α, βFlat) (stB, stO, []) (start + 0) =
      (nextB, nextO, cw ++ pay) := by
    simp only [Nat.add_zero, vidpfGenStepWord, List.nil_append, keep, cw, nextB, nextO, pay]
  change ((List.range m).foldl
    (fun st j => vidpfGenStepWord generator hNode (κ, α, βFlat) st (start + (j + 1)))
    (vidpfGenStepWord generator hNode (κ, α, βFlat) (stB, stO, []) (start + 0))).2.2 = _
  rw [hcongr, h0, vidpfGenStepWord_foldl_acc]

private theorem vidpfGenTailFromWord_eq_levels {κ : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2)
    (hNode : List Bool → List Bool → List Bool → List Bool)
    (hNodeLen : ∀ pref o p, o.length = κ → p.length = κ → (hNode pref o p).length = κ) :
    ∀ {m : ℕ} (start : ℕ) (stB stO : DPFNode κ) (α βFlat : List Bool),
      α.length = start + m → βFlat.length = (start + m) * κ →
      vidpfGenTailFromWord generator hNode κ
        (List.ofFn stB.seed, stB.ctrl) (List.ofFn stO.seed, stO.ctrl) α βFlat start =
      (List.ofFn fun i : Fin m =>
        encodeVIDPFLevelCW
          (vidpfGenLevels (wordVIDPFPRG generator κ) id (wordVIDPFNodeHash hNode κ)
            (α.take start) stB stO
            (fun j : Fin m => α.getD (start + j.val) false)
            (fun j : Fin m => BitString.ofList κ ((βFlat.drop ((start + j.val) * κ)).take κ))
            i)).flatten
  | 0, start, _, _, α, _, hα, _ => by
    simp [vidpfGenTailFromWord, hα]
  | m + 1, start, stB, stO, α, βFlat, hα, hβ => by
    have htake := take_add_one_eq_append_getD α start (by omega)
    set keep := α.getD start false
    set cw := dpfGenCW (wordVIDPFPRG generator κ).tree stB.seed stO.seed keep
    set stB' := dpfStep (wordVIDPFPRG generator κ).tree stB cw keep
    set stO' := dpfStep (wordVIDPFPRG generator κ).tree stO cw keep
    have hcw : vidpfCWWordFromOut κ (generator (List.ofFn stB.seed))
        (generator (List.ofFn stO.seed)) keep = encodeDPFCW cw := by
      rw [ofFn_generator_eq generator hlen stO.seed]
      exact vidpfCWWordFromOut_eq generator hlen stB.seed _ keep
    have hstB' : vidpfTreeStepWordOut κ (generator (List.ofFn stB.seed)) stB.ctrl
        (encodeDPFCW cw) keep = (List.ofFn stB'.seed, stB'.ctrl) := by
      rw [ofFn_generator_eq generator hlen stB.seed]
      exact vidpfTreeStepWordOut_eq _ stB.ctrl cw keep
    have hstO' : vidpfTreeStepWordOut κ (generator (List.ofFn stO.seed)) stO.ctrl
        (encodeDPFCW cw) keep = (List.ofFn stO'.seed, stO'.ctrl) := by
      rw [ofFn_generator_eq generator hlen stO.seed]
      exact vidpfTreeStepWordOut_eq _ stO.ctrl cw keep
    have hβ0Len : ((βFlat.drop (start * κ)).take κ).length = κ :=
      length_drop_take_payload (m := m) βFlat (by rw [hβ]; ring)
    rw [vidpfGenTailFromWord_succ generator hNode κ start m _ _ α βFlat hα]
    dsimp only
    rw [hcw, hstB', hstO',
      vidpfGenTailFromWord_eq_levels (m := m) generator hlen hNode hNodeLen (start + 1) stB' stO'
        α βFlat (by omega) (by rw [hβ]; ring)]
    conv_lhs =>
      rw [← BitString.ofFn_ofList hβ0Len, ofFn_generator_eq generator hlen stB'.seed,
        ofFn_generator_eq generator hlen stO'.seed]
    rw [vidpfLevelPayloadsWord_eq hNode hNodeLen, List.ofFn_succ, List.flatten_cons]
    simp only [vidpfGenLevels, encodeVIDPFLevelCW, dpfCWOut_bitString_symm, Fin.cons_zero,
      Fin.cons_succ, Fin.val_zero, Nat.add_zero, htake, List.append_assoc,
      fin_tail_getD_add, fin_tail_drop_take_add]
    rfl

/-- `vidpfKeyWord` evaluates identically to `encodeVIDPFKey` applied to party `b`'s key from
`vidpfGen`. -/
theorem eval_vidpfKeyWord (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2)
    (hNode : List Bool → List Bool → List Bool → List Bool)
    (hNodeLen : ∀ κ pref o p, o.length = κ → p.length = κ → (hNode pref o p).length = κ)
    (b : Bool) (α βFlat : ℕ → List Bool) (κ d : ℕ)
    (hα : (α κ).length = d) (hβ : (βFlat κ).length = d * κ) :
    ProbComp.eval (vidpfKeyWord generator hNode b α βFlat κ) =
      (ProbComp.eval (vidpfGen (wordVIDPFPRG generator κ) id (wordVIDPFNodeHash hNode κ)
        (BitString.ofList d (α κ)) (unpackVIDPFPayloads κ d (βFlat κ)))).map
        (fun ks => encodeVIDPFKey (if b then ks.2 else ks.1)) := by
  simp only [vidpfKeyWord, vidpfGen, vidpfGenOfSeeds, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map]
  change ((PMF.uniformOfFintype (BitString κ)).map List.ofFn).bind _ = _
  rw [PMF.bind_map]
  refine congrArg _ (funext fun s₀ => ?_)
  change ((PMF.uniformOfFintype (BitString κ)).map List.ofFn).bind _ = _
  rw [PMF.bind_map]
  refine congrArg _ (funext fun s₁ => ?_)
  dsimp only [Function.comp_def]
  apply congrArg PMF.pure
  have hgen := vidpfGenTailFromWord_eq_levels (m := d) generator hlen hNode (hNodeLen κ) 0
    (if b then ⟨s₁, true⟩ else ⟨s₀, false⟩) (if b then ⟨s₀, false⟩ else ⟨s₁, true⟩)
    (α κ) (βFlat κ) (by omega) (by simpa using hβ)
  have hαeq : (fun j : Fin d => (α κ).getD (0 + j.val) false) = BitString.ofList d (α κ) := by
    ext j; simp [BitString.ofList]
  have hβeq : (fun j : Fin d =>
      BitString.ofList κ (((βFlat κ).drop ((0 + j.val) * κ)).take κ)) =
      unpackVIDPFPayloads κ d (βFlat κ) := by
    ext j k; simp [unpackVIDPFPayloads]
  have hsymm : ∀ (st₀ st₁ : DPFNode κ) (α' : Fin d → Bool) (β' : Fin d → BitString κ),
      vidpfGenLevels (wordVIDPFPRG generator κ) id (wordVIDPFNodeHash hNode κ) [] st₁ st₀ α' β' =
        vidpfGenLevels (wordVIDPFPRG generator κ) id (wordVIDPFNodeHash hNode κ) []
          st₀ st₁ α' β' := by
    intro st₀ st₁ α' β'
    cases d with
    | zero => exact Subsingleton.elim _ _
    | succ m =>
      have h1 := vidpfGenLevels_eq_shifted (wordVIDPFPRG generator κ) (wordVIDPFNodeHash hNode κ)
        true [] st₁ st₀ α' β'
      have h2 := vidpfGenLevels_eq_shifted (wordVIDPFPRG generator κ) (wordVIDPFNodeHash hNode κ)
        false [] st₁ st₀ α' β'
      simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
      exact h2.trans h1.symm
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.take_zero] at hgen ⊢
    rw [hgen, hαeq, hβeq]
    rfl
  · simp only [↓reduceIte, Bool.not_true, List.take_zero] at hgen ⊢
    rw [hgen, hαeq, hβeq, hsymm]
    rfl

private def vidpfAdvanceShiftedStep (generator : List Bool → List Bool)
    (par : ℕ × List Bool × List Bool) (st : List Bool × Bool) (i : ℕ) : List Bool × Bool :=
  vidpfTreeStepWordOut par.1 (generator st.1) st.2
    ((par.2.2.drop (2 * par.1 + i * (3 * par.1 + 2))).take (par.1 + 2))
    (par.2.1.getD i false)

private def vidpfAdvanceShiftedWord (generator : List Bool → List Bool) (κ : ℕ)
    (sB : List Bool) (tB : Bool) (α shiftedPrefix : List Bool) (k : ℕ) : List Bool × Bool :=
  (List.range k).foldl (vidpfAdvanceShiftedStep generator (κ, α, shiftedPrefix)) (sB, tB)

private theorem vidpfAdvanceWord_eq_shifted {κ : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2)
    (st : DPFNode κ) (a₀ : Bool) (αtl : List Bool) (cw₀ : DPFCW κ)
    (shiftedPrefix : List Bool) (k : ℕ) :
    vidpfAdvanceWord generator κ (List.ofFn st.seed) st.ctrl (a₀ :: αtl)
        (encodeDPFCW cw₀ ++ shiftedPrefix) (k + 1) =
      vidpfAdvanceShiftedWord generator κ
        (List.ofFn (dpfStep (wordVIDPFPRG generator κ).tree st cw₀ a₀).seed)
        (dpfStep (wordVIDPFPRG generator κ).tree st cw₀ a₀).ctrl αtl shiftedPrefix k := by
  dsimp only [vidpfAdvanceWord, vidpfAdvanceShiftedWord]
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  have hcwLen : (encodeDPFCW cw₀).length = κ + 2 := by simp [encodeDPFCW]
  have hhead : vidpfAdvanceStepWord generator (κ, a₀ :: αtl, encodeDPFCW cw₀ ++ shiftedPrefix)
      (List.ofFn st.seed, st.ctrl) 0 =
      (List.ofFn (dpfStep (wordVIDPFPRG generator κ).tree st cw₀ a₀).seed,
       (dpfStep (wordVIDPFPRG generator κ).tree st cw₀ a₀).ctrl) := by
    simp only [vidpfAdvanceStepWord, Nat.zero_mul, List.drop_zero, List.getD_cons_zero,
      List.take_left' hcwLen]
    rw [ofFn_generator_eq generator hlen st.seed]; exact vidpfTreeStepWordOut_eq _ st.ctrl cw₀ a₀
  rw [hhead]
  congr 1; funext s i
  simp only [vidpfAdvanceStepWord, vidpfAdvanceShiftedStep, List.getD_cons_succ]
  rw [show (i + 1) * (3 * κ + 2) = (κ + 2) + (2 * κ + i * (3 * κ + 2)) by ring, ← List.drop_drop,
    List.drop_left' hcwLen]

private theorem vidpfAdvanceShiftedWord_step {κ : ℕ} (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2)
    (st : DPFNode κ) (a₀ : Bool) (αtl : List Bool)
    (o₀ pr₀ : BitString κ) (cw₁ : DPFCW κ) (restBits : List Bool) (k : ℕ) :
    vidpfAdvanceShiftedWord generator κ (List.ofFn st.seed) st.ctrl (a₀ :: αtl)
        (List.ofFn o₀ ++ List.ofFn pr₀ ++ encodeDPFCW cw₁ ++ restBits) (k + 1) =
      vidpfAdvanceShiftedWord generator κ
        (List.ofFn (dpfStep (wordVIDPFPRG generator κ).tree st cw₁ a₀).seed)
        (dpfStep (wordVIDPFPRG generator κ).tree st cw₁ a₀).ctrl αtl restBits k := by
  dsimp only [vidpfAdvanceShiftedWord]
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  have hcwLen : (encodeDPFCW cw₁).length = κ + 2 := by simp [encodeDPFCW]
  have hopLen : (List.ofFn o₀ ++ List.ofFn pr₀).length = 2 * κ := by simp; omega
  have hchunkLen : (List.ofFn o₀ ++ List.ofFn pr₀ ++ encodeDPFCW cw₁).length = 3 * κ + 2 := by
    simp [hcwLen]; omega
  have hhead : vidpfAdvanceShiftedStep generator
      (κ, a₀ :: αtl, List.ofFn o₀ ++ List.ofFn pr₀ ++ encodeDPFCW cw₁ ++ restBits)
      (List.ofFn st.seed, st.ctrl) 0 =
      (List.ofFn (dpfStep (wordVIDPFPRG generator κ).tree st cw₁ a₀).seed,
       (dpfStep (wordVIDPFPRG generator κ).tree st cw₁ a₀).ctrl) := by
    simp only [vidpfAdvanceShiftedStep, Nat.zero_mul, Nat.add_zero, List.getD_cons_zero]
    rw [List.append_assoc (List.ofFn o₀ ++ List.ofFn pr₀), List.drop_left' hopLen,
      List.take_left' hcwLen, ofFn_generator_eq generator hlen st.seed]
    exact vidpfTreeStepWordOut_eq _ st.ctrl cw₁ a₀
  rw [hhead]
  congr 1; funext s i
  simp only [vidpfAdvanceShiftedStep, List.getD_cons_succ]
  rw [show 2 * κ + (i + 1) * (3 * κ + 2) = (3 * κ + 2) + (2 * κ + i * (3 * κ + 2)) by ring,
    ← List.drop_drop, List.drop_left' hchunkLen]

section WordBridge

variable {κ : ℕ} (generator : List Bool → List Bool)
  (hlen : ∀ w, (generator w).length = 4 * w.length + 2)
  (hNode : List Bool → List Bool → List Bool → List Bool)
  (hNodeLen : ∀ pref o p, o.length = κ → p.length = κ → (hNode pref o p).length = κ)

include hlen hNodeLen

private theorem vidpfGenTailFromWord_eq_shifted
    {m : ℕ} (start : ℕ) (stB stO : DPFNode κ) (α βFlat : List Bool)
    (hα : α.length = start + m + 1) (hβ : βFlat.length = (start + m + 1) * κ) :
    let outB := generator (List.ofFn stB.seed)
    let outO := generator (List.ofFn stO.seed)
    let p0 := vidpfLevelPayloadsWord hNode κ (α.take (start + 1)) stB.ctrl stO.ctrl
      ((βFlat.drop (start * κ)).take κ) outB outO
    let sh := vidpfFromNext (wordVIDPFPRG generator κ) (wordVIDPFNodeHash hNode κ)
      stB stO (α.take (start + 1)) (BitString.ofList κ ((βFlat.drop (start * κ)).take κ))
      (fun j : Fin m => α.getD (start + 1 + j.val) false)
      (fun j : Fin m => BitString.ofList κ ((βFlat.drop ((start + 1 + j.val) * κ)).take κ))
    p0 ++ vidpfGenTailFromWord generator hNode κ
        (List.ofFn stB.seed, stB.ctrl) (List.ofFn stO.seed, stO.ctrl) α βFlat (start + 1) =
      List.ofFn sh.1 ++ List.ofFn sh.2.1 ++
        (List.ofFn fun i : Fin m => encodeVIDPFLevelCW (sh.2.2 i)).flatten := by
  intro outB outO p0 sh
  have hβ0Len := length_drop_take_payload βFlat hβ
  have hp0 : p0 = List.ofFn sh.1 ++ List.ofFn sh.2.1 := by
    have hsh12 : sh.1 = BitString.ofList κ ((βFlat.drop (start * κ)).take κ) +
          (wordVIDPFPRG generator κ).outPad stB.seed +
          (wordVIDPFPRG generator κ).outPad stO.seed ∧
        sh.2.1 = wordVIDPFNodeHash hNode κ (α.take (start + 1) ++ [stB.ctrl])
          ((wordVIDPFPRG generator κ).outPad stB.seed)
          ((wordVIDPFPRG generator κ).proofPad stB.seed) +
          wordVIDPFNodeHash hNode κ (α.take (start + 1) ++ [stO.ctrl])
            ((wordVIDPFPRG generator κ).outPad stO.seed)
            ((wordVIDPFPRG generator κ).proofPad stO.seed) := by
      cases m <;> exact ⟨rfl, rfl⟩
    rw [hsh12.1, hsh12.2]
    dsimp only [p0, outB, outO]
    conv_lhs =>
      rw [← BitString.ofFn_ofList hβ0Len, ofFn_generator_eq generator hlen stB.seed,
        ofFn_generator_eq generator hlen stO.seed]
    rw [vidpfLevelPayloadsWord_eq hNode hNodeLen]
    rfl
  rw [hp0, List.append_assoc, List.append_assoc,
    vidpfGenTailFromWord_eq_levels (m := m) generator hlen hNode hNodeLen
    (start + 1) stB stO α βFlat (by omega) (by rw [hβ]; ring)]
  congr 2
  cases m with
  | zero => simp
  | succ m' =>
    have heq := vidpfGenLevels_eq_shifted (wordVIDPFPRG generator κ) (wordVIDPFNodeHash hNode κ)
      false (α.take (start + 1)) stB stO
      (fun j : Fin (m' + 1) => α.getD (start + 1 + j.val) false)
      (fun j : Fin (m' + 1) => BitString.ofList κ ((βFlat.drop ((start + 1 + j.val) * κ)).take κ))
    simp only [Bool.false_eq_true, ↓reduceIte] at heq
    rw [heq]
    rfl

private theorem eval_shifted_bind_eq_succ_zero {m : ℕ}
    (prgOut : BitString (4 * κ + 2)) (stB : DPFNode κ) (start : ℕ) (α βFlat : List Bool)
    (hα : α.length = start + (m + 1) + 1) (hβ : βFlat.length = (start + (m + 1) + 1) * κ)
    (f : List Bool → PMF Bool) (pref : List Bool) :
    let outB := generator (List.ofFn stB.seed)
    let payloads := vidpfLevelPayloadsWord hNode κ (α.take (start + 1)) stB.ctrl (!stB.ctrl)
      ((βFlat.drop (start * κ)).take κ) outB (List.ofFn prgOut)
    let keep := α.getD (start + 1) false
    let cw := vidpfCWWordFromOut κ outB (List.ofFn prgOut) keep
    let nextB := vidpfTreeStepWordOut κ outB stB.ctrl cw keep
    let nextO := vidpfTreeStepWordOut κ (List.ofFn prgOut) (!stB.ctrl) cw keep
    let pNext := vidpfLevelPayloadsWord hNode κ (α.take (start + 2)) nextB.2 nextO.2
      ((βFlat.drop ((start + 1) * κ)).take κ) (generator nextB.1) (generator nextO.1)
    f (pref ++ payloads ++ cw ++ pNext ++
        vidpfGenTailFromWord generator hNode κ nextB nextO α βFlat (start + 2)) =
      vidpfShiftedStepAdv (wordVIDPFPRG generator κ) (wordVIDPFNodeHash hNode κ) 0 stB
        (α.take (start + 1)) (BitString.ofList κ ((βFlat.drop (start * κ)).take κ))
        (fun j : Fin (m + 1) => α.getD (start + 1 + j.val) false)
        (fun j : Fin (m + 1) => BitString.ofList κ ((βFlat.drop ((start + 1 + j.val) * κ)).take κ))
        (fun sh => f (pref ++ List.ofFn sh.1 ++ List.ofFn sh.2.1 ++
          (List.ofFn fun i : Fin (m + 1) => encodeVIDPFLevelCW (sh.2.2 i)).flatten))
        (vidpfPRGOutEquiv κ prgOut) := by
  dsimp only [vidpfShiftedStepAdv, Fin.cases_zero, Fin.val_zero]
  set keep := α.getD (start + 1) false
  set cw := dpfCWFromOut (wordVIDPFPRG generator κ).tree stB.seed (vidpfPRGOutEquiv κ prgOut).1 keep
  set nextB := dpfStep (wordVIDPFPRG generator κ).tree stB cw keep
  set nextO := dpfStepOut (vidpfPRGOutEquiv κ prgOut).1 (!stB.ctrl) cw keep
  have hstB : vidpfTreeStepWordOut κ (generator (List.ofFn stB.seed)) stB.ctrl
      (encodeDPFCW cw) keep = (List.ofFn nextB.seed, nextB.ctrl) := by
    rw [ofFn_generator_eq generator hlen stB.seed]; exact vidpfTreeStepWordOut_eq _ stB.ctrl cw keep
  have hsh := vidpfGenTailFromWord_eq_shifted (m := m) generator hlen hNode hNodeLen (start + 1)
    nextB nextO α βFlat (by omega) (by rw [hβ]; ring)
  have htake : α.take (start + 1) ++ [keep] = α.take (start + 2) :=
    (take_add_one_eq_append_getD α (start + 1) (by omega)).symm
  rw [vidpfCWWordFromOut_eq generator hlen stB.seed prgOut keep, hstB,
    vidpfTreeStepWordOut_eq prgOut (!stB.ctrl) cw keep]
  conv_lhs =>
    rw [← BitString.ofFn_ofList (length_drop_take_payload βFlat hβ),
      ofFn_generator_eq generator hlen stB.seed, vidpfLevelPayloadsWord_eq hNode hNodeLen]
  simp only [Nat.add_zero, show start + 1 + 1 = start + 2 by omega, htake, fin_tail_getD_add,
    fin_tail_drop_take_add, List.ofFn_succ, List.flatten_cons, Fin.cons_zero, Fin.cons_succ,
    List.append_assoc] at hsh ⊢
  rw [hsh]
  simp only [encodeVIDPFLevelCW, List.append_assoc]
  rfl

private theorem eval_shifted_bind_eq (prgOut : BitString (4 * κ + 2)) :
    ∀ {m : ℕ} (ω' : Fin (m + 1)) (stB : DPFNode κ) (start : ℕ) (α βFlat : List Bool),
      α.length = start + m + 1 → βFlat.length = (start + m + 1) * κ →
      ∀ (f : List Bool → PMF Bool) (pref : List Bool),
      (BitString.uniformList (ω'.val * (3 * κ + 2))).bind (fun shPrefix =>
        let curB := vidpfAdvanceShiftedWord generator κ (List.ofFn stB.seed) stB.ctrl
          (α.drop (start + 1)) shPrefix ω'.val
        let outB := generator curB.1
        let k := start + ω'.val
        let payloads := vidpfLevelPayloadsWord hNode κ (α.take (k + 1)) curB.2 (!curB.2)
          ((βFlat.drop (k * κ)).take κ) outB (List.ofFn prgOut)
        if ω'.val < m then
          let keep := α.getD (k + 1) false
          let cw := vidpfCWWordFromOut κ outB (List.ofFn prgOut) keep
          let nextB := vidpfTreeStepWordOut κ outB curB.2 cw keep
          let nextO := vidpfTreeStepWordOut κ (List.ofFn prgOut) (!curB.2) cw keep
          let pNext := vidpfLevelPayloadsWord hNode κ (α.take (k + 2)) nextB.2 nextO.2
            ((βFlat.drop ((k + 1) * κ)).take κ) (generator nextB.1) (generator nextO.1)
          f (pref ++ shPrefix ++ payloads ++ cw ++ pNext ++
            vidpfGenTailFromWord generator hNode κ nextB nextO α βFlat (k + 2))
        else
          f (pref ++ shPrefix ++ payloads)) =
      vidpfShiftedStepAdv (wordVIDPFPRG generator κ) (wordVIDPFNodeHash hNode κ) ω' stB
        (α.take (start + 1)) (BitString.ofList κ ((βFlat.drop (start * κ)).take κ))
        (fun j : Fin m => α.getD (start + 1 + j.val) false)
        (fun j : Fin m => BitString.ofList κ ((βFlat.drop ((start + 1 + j.val) * κ)).take κ))
        (fun sh => f (pref ++ List.ofFn sh.1 ++ List.ofFn sh.2.1 ++
          (List.ofFn fun i : Fin m => encodeVIDPFLevelCW (sh.2.2 i)).flatten))
        (vidpfPRGOutEquiv κ prgOut)
  | 0, ω', stB, start, α, βFlat, hα, hβ, f, pref => by
    obtain rfl : ω' = 0 := Fin.eq_zero ω'
    simp only [Fin.val_zero, Nat.zero_mul, BitString.uniformList_zero, PMF.pure_bind,
      vidpfAdvanceShiftedWord, List.range_zero, List.foldl_nil, Nat.add_zero, lt_self_iff_false,
      ↓reduceIte, List.append_nil, List.ofFn_zero, List.flatten_nil, vidpfShiftedStepAdv]
    conv_lhs =>
      rw [← BitString.ofFn_ofList (length_drop_take_payload (m := 0) βFlat hβ),
        ofFn_generator_eq generator hlen stB.seed, vidpfLevelPayloadsWord_eq hNode hNodeLen]
    simp only [List.append_assoc]
    rfl
  | m + 1, ω', stB, start, α, βFlat, hα, hβ, f, pref => by
    rcases Fin.eq_zero_or_eq_succ ω' with rfl | ⟨ω'', rfl⟩
    · simp only [Fin.val_zero, Nat.zero_mul, BitString.uniformList_zero, PMF.pure_bind,
        vidpfAdvanceShiftedWord, List.range_zero, List.foldl_nil, Nat.add_zero, Nat.zero_lt_succ,
        ↓reduceIte, List.append_nil]
      exact eval_shifted_bind_eq_succ_zero generator hlen hNode hNodeLen prgOut stB start α βFlat
        hα hβ f pref
    · have hlt_start : start + 1 < α.length := by omega
      have hdrop : α.drop (start + 1) = α.getD (start + 1) false :: α.drop (start + 2) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_start, Option.getD_some]
        exact List.drop_eq_getElem_cons hlt_start
      have htake : α.take (start + 1) ++ [α.getD (start + 1 + 0) false] = α.take (start + 2) :=
        (take_add_one_eq_append_getD α (start + 1) hlt_start).symm
      simp only [Fin.val_succ, vidpfShiftedStepAdv, Fin.cases_succ]
      rw [show (ω''.val + 1) * (3 * κ + 2) = (κ + κ) + (κ + 2) + ω''.val * (3 * κ + 2) by ring,
        BitString.uniformList_add, BitString.uniformList_add, BitString.uniformList_add,
        ← map_encodeDPFCW_uniform κ, BitString.uniformList]
      conv_rhs => rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod]
      simp only [pmf_norm]
      peel_binds o₀
      peel_binds pr₀
      peel_binds cw₁
      have hih := eval_shifted_bind_eq (m := m) prgOut ω''
        (dpfStep (wordVIDPFPRG generator κ).tree stB cw₁ (α.getD (start + 1) false))
        (start + 1) α βFlat (by omega) (by rw [hβ]; ring) f
        (pref ++ List.ofFn o₀ ++ List.ofFn pr₀ ++ encodeDPFCW cw₁)
      convert hih using 1
      · peel_binds rest
        have hadv := vidpfAdvanceShiftedWord_step generator hlen stB (α.getD (start + 1) false)
          (α.drop (start + 2)) o₀ pr₀ cw₁ rest ω''.val
        rw [hdrop]
        simp only [List.append_assoc] at hadv ⊢
        rw [hadv, show start + (ω''.val + 1) = start + 1 + ω''.val by omega]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl
      · simp only [Fin.val_zero, Nat.add_zero, htake, fin_tail_getD_add, fin_tail_drop_take_add,
          List.ofFn_succ, List.flatten_cons, Fin.cons_zero, Fin.cons_succ, encodeVIDPFLevelCW,
          List.append_assoc]

private theorem eval_vidpfAssemble_eq_rootStepAdv {m : ℕ}
    (b : Bool) (α βFlat : List Bool) (hα : α.length = m + 1) (hβ : βFlat.length = (m + 1) * κ)
    (D : List Bool → PMF Bool) (prgOut : BitString (4 * κ + 2)) (ω : Fin (m + 2)) :
    (BitString.uniformList κ).bind (fun sB =>
      (BitString.uniformList
        (if ω.val = 0 then 0 else (ω.val - 1) * (3 * κ + 2) + (κ + 2))).bind fun prefixBits =>
        D (vidpfAssembleWord generator hNode κ b α βFlat ω.val sB prefixBits (List.ofFn prgOut))) =
      vidpfRootStepAdv (wordVIDPFPRG generator κ) (wordVIDPFNodeHash hNode κ) b
        (BitString.ofList (m + 1) α) (unpackVIDPFPayloads κ (m + 1) βFlat)
        (fun k => D (encodeVIDPFKey k)) ω (vidpfPRGOutEquiv κ prgOut) := by
  have hαCons : α = α.getD 0 false :: α.drop 1 := by
    have hlt0 : 0 < α.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt0, Option.getD_some]
    simpa using List.drop_eq_getElem_cons hlt0
  have htake1 : α.take 1 = [α.getD 0 false] := congrArg (List.take 1) hαCons
  rw [BitString.uniformList, PMF.bind_map]
  dsimp only [vidpfRootStepAdv, Function.comp_def]
  peel_binds sB
  rcases Fin.eq_zero_or_eq_succ ω with rfl | ⟨ω', rfl⟩
  · simp only [Fin.val_zero, ↓reduceIte, BitString.uniformList_zero, PMF.pure_bind,
      vidpfAssembleWord, Fin.cases_zero]
    set cw₀ := dpfCWFromOut (wordVIDPFPRG generator κ).tree sB (vidpfPRGOutEquiv κ prgOut).1
      (α.getD 0 false)
    set nextB := dpfStep (wordVIDPFPRG generator κ).tree ⟨sB, b⟩ cw₀ (α.getD 0 false)
    have hstB : vidpfTreeStepWordOut κ (generator (List.ofFn sB)) b (encodeDPFCW cw₀)
        (α.getD 0 false) = (List.ofFn nextB.seed, nextB.ctrl) :=
      (ofFn_generator_eq generator hlen sB).symm ▸ vidpfTreeStepWordOut_eq _ b cw₀ (α.getD 0 false)
    have hsh := vidpfGenTailFromWord_eq_shifted (m := m) generator hlen hNode hNodeLen 0 nextB
      (dpfStepOut (vidpfPRGOutEquiv κ prgOut).1 (!b) cw₀ (α.getD 0 false))
      α βFlat (by omega) (by simpa using hβ)
    rw [vidpfCWWordFromOut_eq generator hlen sB prgOut (α.getD 0 false), hstB,
      vidpfTreeStepWordOut_eq prgOut (!b) cw₀ (α.getD 0 false)]
    simp only [Nat.zero_add, Nat.zero_mul, List.drop_zero, htake1, List.append_assoc] at hsh ⊢
    rw [hsh]
    simp only [encodeVIDPFKey, shiftedTailEquivLevels, Equiv.coe_fn_mk, fin_tail_ofList_getD,
      fin_tail_unpack_drop, List.ofFn_succ, List.flatten_cons, Fin.cons_zero, Fin.cons_succ,
      encodeVIDPFLevelCW, BitString.ofList, unpackVIDPFPayloads, Fin.val_zero, Nat.zero_mul,
      List.drop_zero, List.append_assoc]
    rfl
  · simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, vidpfAssembleWord, Fin.cases_succ]
    rw [show ω'.val * (3 * κ + 2) + (κ + 2) = (κ + 2) + ω'.val * (3 * κ + 2) by ring,
      BitString.uniformList_add, ← map_encodeDPFCW_uniform κ]
    simp only [pmf_norm]
    peel_binds cw₀
    convert eval_shifted_bind_eq (m := m) generator hlen hNode hNodeLen prgOut ω'
      (dpfStep (wordVIDPFPRG generator κ).tree ⟨sB, b⟩ cw₀ (α.getD 0 false)) 0 α βFlat
      (by omega) (by simpa using hβ) D (List.ofFn sB ++ encodeDPFCW cw₀) using 1
    · peel_binds shPrefix
      conv_lhs => rw [hαCons]
      rw [vidpfAdvanceWord_eq_shifted generator hlen ⟨sB, b⟩ _ _ cw₀ shPrefix ω'.val, ← hαCons]
      simp only [hα, Nat.zero_add, Nat.add_lt_add_iff_right]
      split_ifs with hlt <;> simp only [List.append_assoc]
    · simp only [fin_tail_ofList_getD, fin_tail_unpack_drop, Nat.zero_add, Nat.zero_mul,
        List.drop_zero, htake1, BitString.ofList, unpackVIDPFPayloads, Fin.val_zero,
        encodeVIDPFKey, shiftedTailEquivLevels, Equiv.coe_fn_mk, List.ofFn_succ,
        List.flatten_cons, Fin.cons_zero, Fin.cons_succ, encodeVIDPFLevelCW, List.append_assoc]

private theorem eval_vidpfWordPRGReduction_eq_typed {m : ℕ}
    (b : Bool) (depth : ℕ → ℕ) (α βFlat : ℕ → List Bool) (D : Distinguisher)
    (hdepth : depth κ = m + 1) (hα : (α κ).length = m + 1) (hβ : (βFlat κ).length = (m + 1) * κ)
    (prgOut : BitString (4 * κ + 2)) (r : Bool) :
    ProbComp.eval (vidpfWordPRGReduction generator hNode b depth α βFlat D κ (List.ofFn prgOut)) r =
      ((m + 2 : ENNReal) / (dyadicSize (m + 2) : ENNReal)) *
        vidpfTypedReduction (wordVIDPFPRG generator κ) (wordVIDPFNodeHash hNode κ) b
          (BitString.ofList (m + 1) (α κ)) (unpackVIDPFPayloads κ (m + 1) (βFlat κ))
          (fun k => ProbComp.eval (D κ (encodeVIDPFKey k)))
          (vidpfPRGOutEquiv κ prgOut) r +
      ((dyadicSize (m + 2) - (m + 2) : ℕ) : ENNReal) / (dyadicSize (m + 2) : ENNReal) *
        PMF.pure false r := by
  set M := dyadicSize (m + 2)
  let step : Fin (m + 2) → PMF Bool := fun ω =>
    vidpfRootStepAdv (wordVIDPFPRG generator κ) (wordVIDPFNodeHash hNode κ) b
      (BitString.ofList (m + 1) (α κ)) (unpackVIDPFPayloads κ (m + 1) (βFlat κ))
      (fun k => ProbComp.eval (D κ (encodeVIDPFKey k))) ω (vidpfPRGOutEquiv κ prgOut)
  have hlhs :
      ProbComp.eval
          (vidpfWordPRGReduction generator hNode b depth α βFlat D κ (List.ofFn prgOut)) r =
        (M : ENNReal)⁻¹ * ∑ j : Fin M,
          (if h : j.val < m + 2 then (step ⟨j.val, h⟩) r else PMF.pure false r) := by
    simp only [vidpfWordPRGReduction, hdepth, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_sampleDyadicIndex, PMF.bind_map,
      PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    split_ifs with h
    · simpa only [step, h, ↓reduceIte, Function.comp_def, ProbComp.eval_bind,
        BitString.eval_sampleList] using
        congrArg (· r) (eval_vidpfAssemble_eq_rootStepAdv generator hlen hNode hNodeLen b (α κ)
          (βFlat κ) hα hβ (fun w => ProbComp.eval (D κ w)) prgOut ⟨j.val, h⟩)
    · simp only [h, ↓reduceIte, Function.comp_def, ProbComp.eval_pure]
  rw [hlhs, sum_fin_dyadic_split (lt_dyadicSize (m + 2)).le (fun i => (step i) r)
    (PMF.pure false r), mul_add]
  congr 1
  · simp only [vidpfTypedReduction, step, PMF.bind_apply, PMF.uniformOfFintype_apply,
      tsum_fintype, Fintype.card_fin, ← Finset.mul_sum]
    rw [div_eq_mul_inv, show (m + 2 : ENNReal) = ((m + 2 : ℕ) : ENNReal) by norm_cast,
      mul_right_comm ((m + 2 : ℕ) : ENNReal), ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
        (ENNReal.natCast_ne_top (m + 2)), one_mul, mul_comm]
  · rw [div_eq_mul_inv, mul_right_comm, mul_comm (M : ENNReal)⁻¹]

private theorem eval_vidpfWordPRGReduction_on_map {γ : Type} {m : ℕ} (μ : PMF γ)
    (toWord : γ → BitString (4 * κ + 2))
    (b : Bool) (depth : ℕ → ℕ) (α βFlat : ℕ → List Bool) (D : Distinguisher)
    (hdepth : depth κ = m + 1) (hα : (α κ).length = m + 1) (hβ : (βFlat κ).length = (m + 1) * κ) :
    distinguishingGame (μ.map fun a => List.ofFn (toWord a))
        (vidpfWordPRGReduction generator hNode b depth α βFlat D κ) true =
      ((m + 2 : ENNReal) / (dyadicSize (m + 2) : ENNReal)) *
        (μ.bind fun a =>
          vidpfTypedReduction (wordVIDPFPRG generator κ) (wordVIDPFNodeHash hNode κ) b
            (BitString.ofList (m + 1) (α κ)) (unpackVIDPFPayloads κ (m + 1) (βFlat κ))
            (fun k => ProbComp.eval (D κ (encodeVIDPFKey k)))
            (vidpfPRGOutEquiv κ (toWord a))) true := by
  simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map, PMF.bind_apply]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => by
    rw [mul_left_comm]
    congr 1
    simpa only [Function.comp_def, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      mul_zero, add_zero] using eval_vidpfWordPRGReduction_eq_typed generator hlen hNode hNodeLen b
        depth α βFlat D hdepth hα hβ (toWord a) true

end WordBridge

/-- **Restricted step of Mastic VIDPF single-server privacy (signed hybrid gap identity):** falls
short of full Mastic VIDPF privacy (open under `#18410`) because `hNodeUnif` forces
`p ↦ wordVIDPFNodeHash hNode κ pref o p` to be a per-`(pref, o)` bijection on `BitString κ`
(excluding standard hashes, XOFs, fixed random-oracle realizations, and Davies-Meyer), uses an
unkeyed `hNode` with `ν = κ`, `Out = BitString κ`, and `convert = id`, and does not jointly
instantiate with `VIDPFSecurity`'s keyed `CollisionResistant` reduction or `masticVDAF`. Under
these restrictions, the signed distinguishing gap of `D` between `vidpfKeyWord` and a uniform
`(κ + depth κ * (3 * κ + 2))`-bit string equals `dyadicSize (depth κ + 1)` times the PRG
distinguishing gap of `vidpfWordPRGReduction`. -/
theorem vidpf_word_gap_of_bijectiveNodeHash (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2)
    (hNode : List Bool → List Bool → List Bool → List Bool)
    (hNodeLen : ∀ κ pref o p, o.length = κ → p.length = κ → (hNode pref o p).length = κ)
    (hNodeUnif : ∀ κ pref (o : BitString κ),
      (PMF.uniformOfFintype (BitString κ)).map (wordVIDPFNodeHash hNode κ pref o) =
        PMF.uniformOfFintype (BitString κ))
    (b : Bool) (depth : ℕ → ℕ) (α βFlat : ℕ → List Bool) (D : Distinguisher)
    (κ : ℕ) (hα : (α κ).length = depth κ) (hβ : (βFlat κ).length = depth κ * κ) :
    (Game.succProbability
        (distinguishingGame (ProbComp.eval (vidpfKeyWord generator hNode b α βFlat κ)) (D κ)) : ℝ) -
      Game.succProbability
        (distinguishingGame (BitString.uniformList (κ + depth κ * (3 * κ + 2))) (D κ)) =
      ((dyadicSize (depth κ + 1) : ℝ≥0) : ℝ) *
        ((Game.succProbability (distinguishingGame (generatorEnsemble generator κ)
            (vidpfWordPRGReduction generator hNode b depth α βFlat D κ)) : ℝ) -
          Game.succProbability (distinguishingGame (BitString.uniformList (4 * κ + 2))
            (vidpfWordPRGReduction generator hNode b depth α βFlat D κ))) := by
  cases hd : depth κ with
  | zero =>
    have heq : ProbComp.eval (vidpfKeyWord generator hNode b α βFlat κ) =
        BitString.uniformList (κ + 0 * (3 * κ + 2)) := by
      rw [show κ + 0 * (3 * κ + 2) = κ by omega,
        eval_vidpfKeyWord generator hlen hNode hNodeLen b α βFlat κ 0 (hα.trans hd)
          (by simpa [hd] using hβ)]
      simp only [vidpfGen, vidpfGenOfSeeds, ProbComp.eval_bind, ProbComp.eval_uniform,
        ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, encodeVIDPFKey, List.ofFn_zero,
        List.flatten_nil, List.append_nil, BitString.uniformList]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_const] <;> rfl
    simp [heq, vidpfWordPRGReduction, hd, distinguishingGame_eq_bind]
  | succ m =>
    set M := dyadicSize (m + 2)
    have hM_ne : (M : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (lt_dyadicSize (m + 2))))
    let D' : VIDPFKey κ (m + 1) (BitString κ) κ → PMF Bool :=
      fun k => ProbComp.eval (D κ (encodeVIDPFKey k))
    let adv := vidpfTypedReduction (wordVIDPFPRG generator κ) (wordVIDPFNodeHash hNode κ) b
      (BitString.ofList (m + 1) (α κ)) (unpackVIDPFPayloads κ (m + 1) (βFlat κ)) D'
    have hreal_true :
        distinguishingGame (generatorEnsemble generator κ)
            (vidpfWordPRGReduction generator hNode b depth α βFlat D κ) true =
          ((m + 2 : ENNReal) / (M : ENNReal)) *
            (vidpfFullPRG (wordVIDPFPRG generator κ)).realExperiment adv true := by
      have hgen : generatorEnsemble generator κ = (PMF.uniformOfFintype (BitString κ)).map fun s =>
          List.ofFn (BitString.ofList (4 * κ + 2) (generator (List.ofFn s))) := by
        simp only [generatorEnsemble, BitString.uniformList, PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun s => (BitString.ofFn_ofList (by simp [hlen])).symm)
      rw [hgen, PRG.Generator.realExperiment, PRG.Generator.outputDist, PMF.bind_map]
      exact eval_vidpfWordPRGReduction_on_map generator hlen hNode (hNodeLen κ) _ _
        b depth α βFlat D hd (hα.trans hd) (hβ.trans (by rw [hd]))
    have hideal_true :
        distinguishingGame (BitString.uniformList (4 * κ + 2))
            (vidpfWordPRGReduction generator hNode b depth α βFlat D κ) true =
          ((m + 2 : ENNReal) / (M : ENNReal)) * PRG.Generator.idealExperiment adv true := by
      have hideal : PRG.Generator.idealExperiment adv =
          (PMF.uniformOfFintype (BitString (4 * κ + 2))).bind (adv ∘ vidpfPRGOutEquiv κ) := by
        unfold PRG.Generator.idealExperiment
        relabel_uniform (vidpfPRGOutEquiv κ)
      exact hideal.symm ▸ eval_vidpfWordPRGReduction_on_map generator hlen hNode (hNodeLen κ)
        (PMF.uniformOfFintype (BitString (4 * κ + 2))) id b depth α βFlat D hd (hα.trans hd)
        (hβ.trans (by rw [hd]))
    rw [eval_vidpfKeyWord generator hlen hNode hNodeLen b α βFlat κ (m + 1) (hα.trans hd)
        (hβ.trans (by rw [hd])), ← map_encodeVIDPFKey_unif κ (m + 1),
      distinguishingGame_eq_bind, distinguishingGame_eq_bind]
    have htarget := vidpf_typed_privacy_gap (wordVIDPFPRG generator κ) (wordVIDPFNodeHash hNode κ)
      (hNodeUnif κ) b (BitString.ofList (m + 1) (α κ)) (unpackVIDPFPayloads κ (m + 1) (βFlat κ)) D'
    simp only [PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def] at htarget ⊢
    rw [htarget]
    simp only [Game.coe_succProbability, hreal_true, hideal_true, NNReal.coe_natCast]
    ennreal_to_real
    field_simp
    push_cast
    ring

/-- **Restricted step of Mastic VIDPF single-server privacy (unsigned hybrid advantage identity):**
falls short of full Mastic VIDPF privacy (open under `#18410`) because `hNodeUnif` forces a
per-`(pref, o)` bijection on `BitString κ` (excluding standard hashes, XOFs, and fixed random
oracles), uses an unkeyed `hNode` with `ν = κ`, `Out = BitString κ`, and `convert = id`, and does
not jointly instantiate with `VIDPFSecurity`'s keyed `CollisionResistant` reduction or
`masticVDAF`. Under these restrictions, the distinguishing advantage of `D` between `vidpfKeyWord`
and a uniform `(κ + depth κ * (3 * κ + 2))`-bit word equals `dyadicSize (depth κ + 1)` times the
PRG distinguishing advantage of `vidpfWordPRGReduction`. -/
theorem vidpf_word_advantage_eq_of_bijectiveNodeHash (generator : List Bool → List Bool)
    (hlen : ∀ w, (generator w).length = 4 * w.length + 2)
    (hNode : List Bool → List Bool → List Bool → List Bool)
    (hNodeLen : ∀ κ pref o p, o.length = κ → p.length = κ → (hNode pref o p).length = κ)
    (hNodeUnif : ∀ κ pref (o : BitString κ),
      (PMF.uniformOfFintype (BitString κ)).map (wordVIDPFNodeHash hNode κ pref o) =
        PMF.uniformOfFintype (BitString κ))
    (b : Bool) (depth : ℕ → ℕ) (α βFlat : ℕ → List Bool) (D : Distinguisher)
    (κ : ℕ) (hα : (α κ).length = depth κ) (hβ : (βFlat κ).length = depth κ * κ) :
    Game.advantage
        (distinguishingGame (ProbComp.eval (vidpfKeyWord generator hNode b α βFlat κ)) (D κ))
        (distinguishingGame (BitString.uniformList (κ + depth κ * (3 * κ + 2))) (D κ)) =
      dyadicSize (depth κ + 1) *
        Game.advantage
          (distinguishingGame (generatorEnsemble generator κ)
            (vidpfWordPRGReduction generator hNode b depth α βFlat D κ))
          (distinguishingGame (BitString.uniformList (4 * κ + 2))
            (vidpfWordPRGReduction generator hNode b depth α βFlat D κ)) :=
  Game.advantage_eq_mul_of_sub_eq
    (vidpf_word_gap_of_bijectiveNodeHash generator hlen hNode hNodeLen hNodeUnif b depth α βFlat D κ
      hα hβ)

/-- **Restricted step of Mastic VIDPF single-server privacy (bijective-node-hash PRG reduction):**
falls short of full Mastic VIDPF privacy (open under `#18410`) because `hNodeUnif` requires
`p ↦ wordVIDPFNodeHash hNode κ pref o p` to preserve uniformity on the finite type `BitString κ`,
which holds iff it is a per-`(pref, o)` bijection (excluding standard hashes, XOFs, fixed
random-oracle realizations, and Davies-Meyer); moreover `hNode` is unkeyed and fixes `ν = κ`
(ruling out `ν = 2κ` CRHF digests), `Out = BitString κ`, and `convert = id`, so it does not jointly
instantiate with `VIDPFSecurity`'s keyed `CollisionResistant` reduction or with `masticVDAF`.
Given a uniform `PseudorandomGenerator generator (fun κ => 4 * κ + 2)`, a polynomial-time
length-preserving node hash satisfying `hNodeUnif`, and deterministic polynomial-time
`(depth, α, βFlat)`, party `b`'s encoded key (`vidpfKeyWord`) is computationally indistinguishable
from a uniform `(κ + depth κ * (3 * κ + 2))`-bit string. -/
theorem vidpf_word_indistinguishable_of_prg_of_bijectiveNodeHash {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun κ => 4 * κ + 2))
    {hNode : List Bool → List Bool → List Bool → List Bool} (b : Bool)
    {depth : ℕ → ℕ} {α βFlat : ℕ → List Bool}
    (hHNode : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      hNode p.1 p.2.1 p.2.2) (encProd encBits (encProd encBits encBits)) encBits)
    (hNodeLen : ∀ κ pref o p, o.length = κ → p.length = κ → (hNode pref o p).length = κ)
    (hNodeUnif : ∀ κ pref (o : BitString κ),
      (PMF.uniformOfFintype (BitString κ)).map (wordVIDPFNodeHash hNode κ pref o) =
        PMF.uniformOfFintype (BitString κ))
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hα : ComputableInPolyTime α encUnary encBits)
    (hβFlat : ComputableInPolyTime βFlat encUnary encBits)
    (hα_len : ∀ κ, (α κ).length = depth κ)
    (hβ_len : ∀ κ, (βFlat κ).length = depth κ * κ) :
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (vidpfKeyWord generator hNode b α βFlat κ))
      (fun κ => BitString.uniformList (κ + depth κ * (3 * κ + 2))) := by
  intro D hD
  have hneg := hprg.indistinguishable
    (vidpfWordPRGReduction generator hNode b depth α βFlat D)
    (isPPT_vidpfWordPRGReduction b hprg.polyTime hHNode hdepth hα hβFlat hD)
  negligible using fun κ =>
    (vidpf_word_advantage_eq_of_bijectiveNodeHash generator hprg.length_eq hNode hNodeLen hNodeUnif
      b depth α βFlat D κ (hα_len κ) (hβ_len κ)).le

-- Positive witness for the renamed bijective-node-hash step only: XOR-masked `hNode` discharges
-- `hHNode`, `hNodeLen`, and `hNodeUnif`, though it is not collision-resistant (see below).
private example {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun κ => 4 * κ + 2)) (b : Bool) :
    let hNode : List Bool → List Bool → List Bool → List Bool := fun _ o p => List.zipWith xor o p
    ComputationallyIndistinguishable
      (fun κ => ProbComp.eval (vidpfKeyWord generator hNode b
        (fun _ => [true, false]) (fun κ => List.replicate (2 * κ) false) κ))
      (fun κ => BitString.uniformList (κ + 2 * (3 * κ + 2))) := by
  intro hNode
  refine vidpf_word_indistinguishable_of_prg_of_bijectiveNodeHash hprg b (depth := fun _ => 2)
    (by realize_ppt [hNode])
    (fun κ _ o p ho hp => by simp [hNode, ho, hp])
    (fun κ pref o => by
      have hfn : wordVIDPFNodeHash hNode κ pref o = (o + ·) := by
        funext p; ext i
        simp only [wordVIDPFNodeHash, hNode, BitString.ofList, List.getD_eq_getElem?_getD,
          List.getElem?_zipWith, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some]
        rfl
      rw [hfn]; relabel_uniform (Equiv.addLeft o))
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun _ => rfl) (fun _ => List.length_replicate)

-- Negative witness for `hNodeUnif` and the XOR-masked witness:
-- (1) a non-bijective hash (`fun _ _ _ => List.replicate 1 false`) fails `hNodeUnif` at `κ = 1`;
-- (2) the bijective XOR-masked hash `fun _ o p => List.zipWith xor o p` admits an explicit
--     collision on distinct 1-bit `(o, p)` pairs (`([false], [false]) ≠ ([true], [true])`).
private example :
    let hConst : List Bool → List Bool → List Bool → List Bool :=
      fun _ _ _ => List.replicate 1 false
    let hXor : List Bool → List Bool → List Bool → List Bool := fun _ o p => List.zipWith xor o p
    (¬ ∀ pref (o : BitString 1),
      (PMF.uniformOfFintype (BitString 1)).map (wordVIDPFNodeHash hConst 1 pref o) =
        PMF.uniformOfFintype (BitString 1)) ∧
    (([false], [false]) ≠ ([true], [true]) ∧
      hXor [] [false] [false] = hXor [] [true] [true]) := by
  intro hConst hXor
  refine ⟨fun h => ?_, by decide⟩
  have hAt := congrArg (fun μ : PMF (BitString 1) => μ (fun _ => true)) (h [] (fun _ => false))
  have hzero :
      ((PMF.uniformOfFintype (BitString 1)).map (wordVIDPFNodeHash hConst 1 [] (fun _ => false)))
        (fun _ => true) = 0 := by
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun p => ?_
    have hne : (fun _ : Fin 1 => true) ≠ wordVIDPFNodeHash hConst 1 [] (fun _ => false) p := by
      intro heq
      have h0 := congrArg (fun f : BitString 1 => f 0) heq
      simp [wordVIDPFNodeHash, hConst, BitString.ofList] at h0
    simp [hne]
  rw [hzero, PMF.uniformOfFintype_apply] at hAt
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_one, Nat.cast_ofNat] at hAt
  exact ENNReal.inv_ne_zero.mpr (by norm_num) hAt.symm

end Cslib.Crypto.Protocols.DAP
