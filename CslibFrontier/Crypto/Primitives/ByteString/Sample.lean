/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Uniform probabilistic sampling of fixed-length byte lists

Samples a uniformly random `m`-byte `List Cslib.Crypto.Byte` by drawing `8 * m` fair bits via
`Cslib.BitString.sampleList` and decoding them with `Turing.MultiTapeTM.Decoder.byteList`.

## Main definitions

* `Cslib.Crypto.sampleBytes`: sample a uniform `m`-byte list in `ProbComp (List Byte)`.

## Main results

* `Cslib.Crypto.length_of_mem_support_sampleBytes`: every byte list in the support of
  `sampleBytes m` has length `m`.
* `Cslib.Crypto.map_encByteList_sampleBytes`: pushing `sampleBytes m` forward along `encByteList`
  yields `BitString.uniformList (8 * m)`.
* `Cslib.Crypto.isPPTOn_sampleBytes`: uniform strict-PPT certificate (`@[fun_prop,
  program_certificate]`) for `sampleBytes`.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability Turing.MultiTapeTM

/-- Sample a uniform `m`-byte string by decoding `8 * m` fair bits via `Decoder.byteList`. -/
@[expose] noncomputable def sampleBytes (m : ℕ) : ProbComp (List Byte) :=
  Decoder.byteList.decode <$> BitString.sampleList (8 * m)

/-- Every byte string in the support of `sampleBytes m` has exact byte length `m`. -/
theorem length_of_mem_support_sampleBytes {m : ℕ} {bs : List Byte}
    (h : bs ∈ (ProbComp.eval (sampleBytes m)).support) : bs.length = m := by
  supp_cases h [sampleBytes, BitString.eval_sampleList] with ⟨w, hw, rfl⟩
  have hlen := BitString.length_of_mem_support_uniformList hw
  simp only [Decoder.byteList, FixedBytes.length_toList, hlen]
  omega

/-- Pushing `sampleBytes m` forward along `encByteList` recovers `BitString.uniformList (8 * m)`. -/
theorem map_encByteList_sampleBytes (m : ℕ) :
    (ProbComp.eval (sampleBytes m)).map encByteList = BitString.uniformList (8 * m) := by
  simp only [sampleBytes, ProbComp.eval_map, BitString.eval_sampleList, PMF.map_comp]
  refine (PMF.bind_congr_on_support _ _ _ fun w hw => ?_).trans (PMF.map_id _)
  simp only [Function.comp_def, id_eq, ← (decByteList_eq_some_iff w (Decoder.byteList.decode w)).mp
    (by simp [decByteList, BitString.length_of_mem_support_uniformList hw])]

/-- Uniform strict-PPT certificate for `sampleBytes`. -/
@[fun_prop, program_certificate] theorem isPPTOn_sampleBytes :
    IsPPTOn encUnary encByteList sampleBytes := by
  have _ := Decoder.byteList.computableInPolyTime
  realize_ppt [sampleBytes]

end Cslib.Crypto
