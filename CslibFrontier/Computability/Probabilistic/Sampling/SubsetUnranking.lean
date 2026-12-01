/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Foundations.Data.BitString.Combination

import CslibFrontier.Computability.GenericRAM.Native.SubsetPairFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Probability.PMF.Map

/-!
# Approximate Uniform PPT Subset Sampling via Combination Unranking

This module builds a strict probabilistic polynomial-time (`Cslib.Probability.IsPPTOn`) approximate
uniform `n`-subset sampler over `Fin m` on top of the library's certified combination unranker
`Cslib.BitString.unrankCombination`, `Cslib.BitString.supportOfList`,
`Cslib.BitString.subsetEquiv`, and `Cslib.GenericRAM.SubsetPairFold.unrankCombination_polyTime`.

`sampleSubsetProgram m n width` draws `width` fair coin bits, reduces the resulting binary natural
modulo `m.choose n` via `Cslib.ProbComp.sampleModNat`, and applies
`Cslib.BitString.unrankCombination m n` (false-first lexicographic order; reversing valid ranks via
`m.choose n - 1 - r` recovers include-first order) to obtain a length-`m`, weight-`n` indicator bit
string.

## Main definitions

* `Cslib.Probability.sampleSubsetProgram`: strict PPT approximate uniform `n`-subset indicator
  sampler using `width` fair coin bits.

## Main results

* `Cslib.Probability.mem_support_sampleSubsetProgram`: every supported output has length `m` and
  Hamming weight `n` whenever `n ≤ m`.
* `Cslib.Probability.isPPTOn_sampleSubsetProgram`: uniform strict PPT certificate on unary
  `(m, n, width)` with bit-string output `encBits`.
* `Cslib.Probability.dist_eval_sampleSubsetProgram_le`: total variation distance at most
  `(m.choose n : ℝ) / 2 ^ width` from the exact uniform distribution on `n`-element subsets of
  `Fin m`.

## Tags

combinatorial unranking, subset sampling, PPT, statistical distance, derandomization
-/

public section

namespace Cslib.Probability

/-- Strict PPT sampler for an approximately uniform `n`-element subset of `Fin m`, represented as
its length-`m`, weight-`n` Boolean indicator word via `Cslib.BitString.unrankCombination` from
`width` fair coin bits reduced modulo `m.choose n`. -/
noncomputable def sampleSubsetProgram (m n width : ℕ) : ProbComp (List Bool) :=
  BitString.unrankCombination m n <$> ProbComp.sampleModNat width (m.choose n)

/-- The evaluation law of `sampleSubsetProgram` pushes `sampleModNat width (m.choose n)` forward
along `Cslib.BitString.unrankCombination m n`. -/
theorem eval_sampleSubsetProgram (m n width : ℕ) :
    ProbComp.eval (sampleSubsetProgram m n width) =
      (ProbComp.eval (ProbComp.sampleModNat width (m.choose n))).map
        (BitString.unrankCombination m n) := by
  simp [sampleSubsetProgram, ProbComp.eval_map]

/-- Whenever `n ≤ m`, every supported output of `sampleSubsetProgram m n width` is a length-`m`
Boolean indicator word of Hamming weight `n`. -/
theorem mem_support_sampleSubsetProgram {m n width : ℕ} (hn : n ≤ m) {w : List Bool}
    (hw : w ∈ (ProbComp.eval (sampleSubsetProgram m n width)).support) :
    w.length = m ∧ w.count true = n := by
  rw [eval_sampleSubsetProgram, ProbComp.eval_sampleModNat, PMF.map_comp,
    PMF.mem_support_map_iff] at hw
  obtain ⟨x, _, rfl⟩ := hw
  exact ⟨BitString.length_unrankCombination m n _,
    BitString.count_true_unrankCombination (Nat.mod_lt x.val (Nat.choose_pos hn))⟩

/-- `sampleSubsetProgram` is uniformly `IsPPTOn` with indicator bit-string output (`encBits`) for
polynomial-time unary `(m, n, width)`. -/
theorem isPPTOn_sampleSubsetProgram {α : Type} {input : α ↪ List Bool}
    {m n width : α → ℕ}
    (hm : Turing.MultiTapeTM.ComputableInPolyTime m input Turing.MultiTapeTM.encUnary)
    (hn : Turing.MultiTapeTM.ComputableInPolyTime n input Turing.MultiTapeTM.encUnary)
    (hwidth : Turing.MultiTapeTM.ComputableInPolyTime width input Turing.MultiTapeTM.encUnary) :
    IsPPTOn input Turing.MultiTapeTM.encBits
      (fun a => sampleSubsetProgram (m a) (n a) (width a)) := by
  open Turing.MultiTapeTM in
  have hmod : ComputableInPolyTime (fun a => (m a).choose (n a)) input encNat :=
    ComputableInPolyTime.binary_choose' hm hn
  have hsample := isPPTOn_sampleModNat hwidth hmod
  have hpair : ComputableInPolyTime (fun p : α × ℕ => ((m p.1, n p.1), p.2))
      (encPair input encNat) (encPair (encPair encUnary encUnary) encNat) :=
    ((hm.comp' (ComputableInPolyTime.fst input encNat)).prod
      (hn.comp' (ComputableInPolyTime.fst input encNat))).prod
      (ComputableInPolyTime.snd input encNat)
  have hcb : ComputableInPolyTime
      (fun p : α × ℕ => BitString.unrankCombination (m p.1) (n p.1) p.2)
      (encPair input encNat) encBits :=
    Cslib.GenericRAM.SubsetPairFold.unrankCombination_polyTime.comp' hpair
  unfold sampleSubsetProgram
  exact hsample.map_with (f := fun a r => BitString.unrankCombination (m a) (n a) r) hcb

open scoped Cslib.Probability.PMF in
/-- **Statistical-distance bound for `sampleSubsetProgram`**: mapped to subsets of `Fin m` via
`Cslib.BitString.supportOfList`, `sampleSubsetProgram m n width` is within total variation distance
`(m.choose n : ℝ) / 2 ^ width` of the exact uniform distribution on `n`-element subsets of
`Fin m`. -/
theorem dist_eval_sampleSubsetProgram_le {m n width : ℕ} (hn : n ≤ m) :
    dist ((ProbComp.eval (sampleSubsetProgram m n width)).map (BitString.supportOfList m))
      ((@PMF.uniformOfFintype {S : Finset (Fin m) // S.card = n} _
        ⟨(BitString.subsetEquiv m n).symm ⟨0, Nat.choose_pos hn⟩⟩).map Subtype.val) ≤
      (m.choose n : ℝ) / (2 : ℝ) ^ width := by
  have : NeZero (m.choose n) := ⟨(Nat.choose_pos hn).ne'⟩
  have : Nonempty {S : Finset (Fin m) // S.card = n} :=
    ⟨(BitString.subsetEquiv m n).symm ⟨0, Nat.choose_pos hn⟩⟩
  let f : ZMod (m.choose n) → Finset (Fin m) :=
    fun r => BitString.supportOfList m (BitString.unrankCombination m n r.val)
  have hμ :
      (ProbComp.eval (sampleSubsetProgram m n width)).map (BitString.supportOfList m) =
        ((ProbComp.eval (ProbComp.sampleModNat width (m.choose n))).map
          (Nat.cast : ℕ → ZMod (m.choose n))).map f := by
    rw [eval_sampleSubsetProgram, ProbComp.eval_sampleModNat,
      PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun x => ?_)
    dsimp [f, Function.comp_def]
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt x.val (Nat.choose_pos hn))]
  have hU :
      (PMF.uniformOfFintype {S : Finset (Fin m) // S.card = n}).map Subtype.val =
        (PMF.uniformOfFintype (ZMod (m.choose n))).map f := by
    let eZ : ZMod (m.choose n) ≃ Fin (m.choose n) :=
      { toFun := fun r => ⟨r.val, r.val_lt⟩
        invFun := fun i => (i.val : ZMod (m.choose n))
        left_inv := fun r => ZMod.natCast_zmod_val r
        right_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
    let e : ZMod (m.choose n) ≃ {S : Finset (Fin m) // S.card = n} :=
      eZ.trans (BitString.subsetEquiv m n).symm
    have h1 : PMF.uniformOfFintype {S : Finset (Fin m) // S.card = n} =
        (PMF.uniformOfFintype (ZMod (m.choose n))).map e :=
      (PMF.uniformOfFintype_map_equiv e).symm
    rw [h1, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    simp [e, eZ, f]
  rw [hμ, hU]
  exact (PMF.dist_map_le _ _ f).trans
    (ProbComp.dist_map_natCast_eval_sampleModNat_le width (m.choose n))

end Cslib.Probability
