/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Uniform

/-!
# Independent blocks of uniform bit lists

Reading a uniform list of `count * width` bits as fixed-width rows gives exactly `count`
independent uniform bit strings. This includes zero-width rows and zero rows. Conversely,
concatenating prefixes of independent uniform strings, for example of the values of a uniform
function at distinct inputs, gives a uniform list.

## Main results

* `Cslib.BitString.uniformList_ofList`: a uniform list gives a uniform finite bit string.
* `Cslib.BitString.uniformList_blocks`: fixed-width blocks are jointly uniform.
* `Cslib.BitString.uniformList_listRows`: the same law for the ordinary list-of-lists program.
* `Cslib.BitString.uniformList_map_listRow_equiv`: rows read at enumerated positions form a
  uniform function.
* `Cslib.BitString.uniformList_map_listRow`: each single row is uniform.
* `Cslib.BitString.uniformList_replaceRow`: replacing one row with an independent uniform row
  preserves uniformity.
* `Cslib.BitString.uniformList_map_listXor`,
  `Cslib.BitString.uniformList_map_listXor_length`,
  `Cslib.BitString.uniformList_map_zipWith_xor`,
  `Cslib.BitString.uniformList_map_take_zipWith_xor`: XOR with a fixed word preserves uniformity
  (both in `listXor m [y, r]` and direct `List.zipWith Bool.xor y r` forms).
* `Cslib.BitString.uniformOfFintype_map_flatten_take`,
  `Cslib.BitString.uniformOfFintype_map_readPrefixes`: prefixes of independent uniform strings,
  or of the values of a uniform function at distinct inputs, form a uniform word.

## References

Adapted from Probability/WordBits.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, using the shared block representation.
-/

public section

namespace Cslib.BitString

open Probability

/-- A uniform list gives exactly a uniform finite bit string. -/
theorem uniformList_ofList (n : ℕ) :
    (uniformList n).map (ofList n) = PMF.uniformOfFintype (BitString n) := by
  simp only [uniformList, PMF.map_comp, Function.comp_def, ofList_ofFn]
  exact PMF.map_id _

/-- Disjoint fixed-width blocks of a uniform list are jointly uniform. -/
theorem uniformList_blocks (count width : ℕ) :
    (uniformList (count * width)).map (fun word => block (ofList (count * width) word)) =
      PMF.uniformOfFintype (Fin count → BitString width) := by
  simpa only [← uniformList_ofList, PMF.map_comp, Function.comp_def, blocksEquiv_apply] using
    PMF.uniformOfFintype_map_equiv (blocksEquiv (α := Bool) (m := count) (k := width))

/-- Extracting fixed-width rows realizes the joint law of independent uniform seeds. -/
theorem uniformList_listRows (count width : ℕ) :
    (uniformList (count * width)).map (listRows count width) =
      (PMF.uniformOfFintype (Fin count → BitString width)).map
        (fun rows => List.ofFn (fun i => List.ofFn (rows i))) := by
  rw [← uniformList_blocks count width, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext (listRows_eq_ofFn count width))

/-- Reading the fixed-width rows of a uniform list at the positions given by an enumeration `e`
gives a uniform function. -/
theorem uniformList_map_listRow_equiv {ι : Type*} [Fintype ι] [DecidableEq ι] {count : ℕ}
    (e : ι ≃ Fin count) (width : ℕ) :
    (uniformList (count * width)).map (fun word i => ofList width (listRow width (e i) word)) =
      PMF.uniformOfFintype (ι → BitString width) := by
  simpa [← uniformList_blocks count width, PMF.map_comp, Function.comp_def,
    listRow_eq_ofFn, Equiv.arrowCongr] using
    PMF.uniformOfFintype_map_equiv (e.arrowCongr (Equiv.refl (BitString width))).symm

/-- Each fixed-width row of a uniform list of `count` rows is uniform. -/
theorem uniformList_map_listRow {count width row : ℕ} (hrow : row < count) :
    (uniformList (count * width)).map (listRow width row) = uniformList width := by
  simpa only [← uniformList_blocks count width, PMF.map_comp, Function.comp_def,
    ← listRow_eq_ofFn width ⟨row, hrow⟩, uniformList] using
    congrArg (PMF.map List.ofFn)
      (PMF.uniformOfFintype_pi_map_eval (π := fun _ : Fin count => BitString width) ⟨row, hrow⟩)

/-- XORing a uniform `m`-bit word with any word `r` preserves the uniform distribution; see
`uniformList_map_zipWith_xor` and `uniformList_map_take_zipWith_xor` for the direct
`List.zipWith Bool.xor y r` form alongside `listXor m [y, r]`. -/
theorem uniformList_map_listXor (m : ℕ) (r : List Bool) :
    (uniformList m).map (fun y => listXor m [y, r]) = uniformList m := by
  simpa [uniformList, PMF.map_comp, Function.comp_def, listXor_pair] using
    congrArg (PMF.map List.ofFn) (PMF.uniformOfFintype_map_equiv (Equiv.addRight (ofList m r)))

/-- Pointwise `List.zipWith Bool.xor` of a uniform `msg.length`-bit word with a fixed word `msg`
preserves `uniformList msg.length` (the direct `List.zipWith Bool.xor y r` counterpart to
`uniformList_map_listXor`'s `listXor m [y, r]`). -/
theorem uniformList_map_zipWith_xor (msg : List Bool) :
    (uniformList msg.length).map (fun pad => List.zipWith Bool.xor pad msg) =
      uniformList msg.length := by
  simpa [uniformList, PMF.map_comp, Function.comp_def, listXor_pair, ofFn_add, ofFn_ofList rfl]
    using uniformList_map_listXor msg.length msg

/-- Pointwise `List.zipWith Bool.xor` of `pad.take n` for a uniform `n`-bit word `pad` with an
`n`-bit word `msg` preserves `uniformList n`. -/
theorem uniformList_map_take_zipWith_xor {n : ℕ} {msg : List Bool} (hmsg : msg.length = n) :
    (uniformList n).map (fun pad => List.zipWith Bool.xor (pad.take n) msg) =
      uniformList n := by
  subst hmsg
  simpa [uniformList, PMF.map_comp, Function.comp_def, List.take_of_length_le] using
    uniformList_map_zipWith_xor msg

/-- XORing a uniform `m`-bit word `pad` with any word `r` at width `pad.length` preserves the
uniform distribution `uniformList m`. -/
theorem uniformList_map_listXor_length (m : ℕ) (r : List Bool) :
    (uniformList m).map (fun pad => listXor pad.length [pad, r]) = uniformList m := by
  simpa [uniformList, PMF.map_comp, Function.comp_def] using uniformList_map_listXor m r

/-- Replacing row `j < count` of a uniform `count * width`-bit string with an independent uniform
`width`-bit string preserves the uniform distribution `uniformList (count * width)`. -/
theorem uniformList_replaceRow (width count : ℕ) (j : Fin count) :
    (uniformList width).bind (fun x =>
      (uniformList (count * width)).map (replaceRow width count j.val x)) =
      uniformList (count * width) := by
  have hrep (x : BitString width) (Z : List Bool) :
      replaceRow width count j.val (List.ofFn x) Z =
        List.ofFn (blocksEquiv.symm
          (Function.update (block (ofList (count * width) Z)) j x)) := by
    rw [ofFn_blocksEquiv_symm, replaceRow, List.flatMap_def]
    refine congrArg List.flatten (List.ext_getElem (by simp) fun i hi _ => ?_)
    simp only [List.length_map, List.length_range] at hi
    by_cases hij : i = j.val <;>
      simp [hij, Fin.ext_iff, listRow_eq_ofFn width ⟨i, hi⟩ Z]
  simpa [← uniformList_blocks count width, uniformList, PMF.bind_map, PMF.map_bind,
    PMF.map_comp, Function.comp_def, hrep] using
    congrArg (PMF.map (List.ofFn ∘ blocksEquiv.symm))
      (PMF.uniformOfFintype_update (γ := BitString width) j)

/-- **Prefixes of independent uniform strings form a uniform word.** Keeping the first `ℓ i ≤ w`
bits of each of `m` independent uniform `w`-bit strings and concatenating them gives a uniform word
of `∑ ℓ i` bits. -/
theorem uniformOfFintype_map_flatten_take {m w : ℕ} (ℓ : Fin m → ℕ) (hℓ : ∀ i, ℓ i ≤ w) :
    (PMF.uniformOfFintype (Fin m → BitString w)).map
        (fun values => (List.ofFn fun i => (List.ofFn (values i)).take (ℓ i)).flatten) =
      uniformList (∑ i, ℓ i) := by
  induction m with
  | zero => simp [PMF.map, Function.comp_def]
  | succ m ih =>
    rw [← PMF.uniformOfFintype_map_equiv (Fin.consEquiv fun _ : Fin (m + 1) => BitString w),
      PMF.map_comp, ← PMF.uniformOfFintype_prod, Fin.sum_univ_succ, uniformList_add,
      ← uniformList_take (hℓ 0), ← ih (fun i => ℓ i.succ) fun i => hℓ i.succ]
    simp [uniformList, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
      Fin.consEquiv, List.ofFn_succ]

/-- **A uniform function read at distinct inputs gives a uniform word.** Reading a uniform
function from `a`-bit to `w`-bit strings at the distinct inputs `x 0, …, x (m - 1)`, keeping the
first `ℓ i ≤ w` bits of the value at `x i` and concatenating them gives a uniform word of
`∑ ℓ i` bits. -/
theorem uniformOfFintype_map_readPrefixes {a w m : ℕ} (x : Fin m ↪ BitString a)
    (ℓ : Fin m → ℕ) (hℓ : ∀ i, ℓ i ≤ w) :
    (PMF.uniformOfFintype (BitString a → BitString w)).map
        (fun table => (List.ofFn fun i => (List.ofFn (table (x i))).take (ℓ i)).flatten) =
      uniformList (∑ i, ℓ i) := by
  simpa only [← PMF.uniformOfFintype_pi_map_comp_embedding x, PMF.map_comp, Function.comp_def]
    using uniformOfFintype_map_flatten_take ℓ hℓ

end Cslib.BitString
