/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofRange.Scheme.LeafExtract
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Bulletproofs Range Proof: Pure-Scalar Transcript-Tree Extractor

Word-level realization of the algebraic transcript-tree extractor
`Cslib.Crypto.Protocols.BulletproofRange.Tree.extractIPA` over any `F : PrimeOrderGroupFamily`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.rangeExtractIPAWord`: pure-scalar word-level extractor for a
  `RangeIPATreeWord` returning either an in-range opening `.opening v γ` of `V` or a unified
  `VectorRelWord` covering all three failure branches (`.baseRelation`, `.blindRelation`,
  `.collision`) of `Protocols.BulletproofRange.ExtractResult`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_rangeExtractIPAWord`: uniform
  polynomial-time certificate for `rangeExtractIPAWord` on arbitrary `RangeIPATreeWord` inputs.
* `Cslib.Crypto.PrimeOrderGroupFamily.rangeExtractIPAWord_opening_spec`: when
  `rangeExtractIPAWord` returns `.opening v γ` on an accepting range-proof tree, `v < 2 ^ 2 ^ k`,
  `γ < F.order d`, and `(v, γ)` opens `V`.
* `Cslib.Crypto.PrimeOrderGroupFamily.rangeExtractIPAWord_relation_spec`: when
  `rangeExtractIPAWord` returns `.relation relWord` on an accepting range-proof tree, `relWord`
  satisfies `IsVectorRelation d gens relWord`.
* `Cslib.Crypto.PrimeOrderGroupFamily.rangeExtractIPAWord_eq_relation_of_clear`,
  `Cslib.Crypto.PrimeOrderGroupFamily.rangeExtractIPAWord_eq_opening_of_clear`: explicit
  `.relation` vs `.opening` output characterization when every leaf extracts cleanly and every
  clear-tree discrepancy vanishes.

## Implementation notes

* The extractor performs only modular scalar arithmetic and delegates each leaf's two `4 ^ k`-leaf
  IPA subtrees to `rangeExtractLeafWord`, keeping all group operations outside the extractor.
* Little-endian bit reconstruction (`natOfBitsWord`) uses Horner evaluation over the reversed bit
  vector so intermediate bit lengths stay linear in the vector length on all inputs.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM Protocols.BulletproofIPA Protocols.BulletproofRange

/-! ### Private word-level opening helpers and tree indexing -/

private def natOfBitsWord (q : ℕ) (aL : List ℕ) : ℕ :=
  aL.reverse.foldl (fun acc v => 2 * acc + if v % q = 0 then 0 else 1) 0

private structure ASOpeningWord where
  aL : List ℕ
  aR : List ℕ
  sL : List ℕ
  sR : List ℕ
  α : ℕ
  ρ : ℕ
  deriving DecidableEq

private enc_structure encASOpeningWord : ASOpeningWord where
  aL : (encList encNat),
  aR : (encList encNat),
  sL : (encList encNat),
  sR : (encList encNat),
  α : encNat,
  ρ : encNat

private def openingOfTwoWord (q len y z x₀ x₁ μ₀ μ₁ : ℕ) (w₀ w₁ : IPAWitnessWord) :
    ASOpeningWord :=
  let dInv := invModNat q (subModNat q x₁ x₀)
  let yiPow := powVecWord q len (invModNat q y)
  let yPow := powVecWord q len y
  let twoPow := powVecWord q len 2
  let r₀ := vecMulMod q w₀.b yiPow
  let r₁ := vecMulMod q w₁.b yiPow
  let z2 := (z * z) % q
  let c := vecMulMod q (vecAddMod q (vecSMulMod q z yPow) (vecSMulMod q z2 twoPow)) yiPow
  let sL := vecSMulMod q dInv (vecSubMod q w₁.a w₀.a)
  let sR := vecSMulMod q dInv (vecSubMod q r₁ r₀)
  let ρ := (dInv * subModNat q μ₁ μ₀) % q
  { aL := vecSubMod q (vecAddMod q w₀.a (List.replicate len (z % q))) (vecSMulMod q x₀ sL)
    aR := vecSubMod q (vecSubMod q r₀ c) (vecSMulMod q x₀ sR)
    sL := sL
    sR := sR
    α := subModNat q μ₀ ((x₀ * ρ) % q)
    ρ := ρ }

private def discWord (q len : ℕ) (o : ASOpeningWord) (y z x μ : ℕ) (w : IPAWitnessWord) :
    IPABasisDecompWord :=
  let yiPow := powVecWord q len (invModNat q y)
  let yPow := powVecWord q len y
  let twoPow := powVecWord q len 2
  let zVec := List.replicate len (z % q)
  let z2 := (z * z) % q
  let l := vecAddMod q (vecSubMod q o.aL zVec) (vecSMulMod q x o.sL)
  let rInner := vecAddMod q (vecAddMod q o.aR zVec) (vecSMulMod q x o.sR)
  let r := vecAddMod q (vecMulMod q yPow rInner) (vecSMulMod q z2 twoPow)
  { a := vecSubMod q w.a l
    b := vecSubMod q (vecMulMod q w.b yiPow) (vecMulMod q r yiPow)
    z := subModNat q μ ((o.α + (o.ρ * x) % q) % q) }

private def vAtWord (q len : ℕ) (o : ASOpeningWord) (y z : ℕ) : ℕ :=
  let yPow := powVecWord q len y
  let twoPow := powVecWord q len 2
  let zVec := List.replicate len (z % q)
  let z2 := (z * z) % q
  let z3 := (z2 * z) % q
  let l0 := vecSubMod q o.aL zVec
  let r0 := vecAddMod q (vecMulMod q yPow (vecAddMod q o.aR zVec)) (vecSMulMod q z2 twoPow)
  let t0w := dotProductNat q l0 r0
  let ones := List.replicate len 1
  let sumY := dotProductNat q yPow ones
  let sum2 := dotProductNat q twoPow ones
  let del := subModNat q ((subModNat q z z2 * sumY) % q) ((z3 * sum2) % q)
  (invModNat q z2 * subModNat q t0w del) % q

private def defLeaf : RangeIPALeafWord := ⟨0, 0, 0, 0, 0, ⟨[], []⟩, ⟨[], []⟩⟩
private def defZNode : RangeIPAZNodeWord := ⟨[], [], [], []⟩
private def defYNode : RangeIPAYNodeWord := ⟨[], []⟩

private def γAtWord (q z : ℕ) (zn : RangeIPAZNodeWord) : ℕ :=
  let x0 := zn.xs.getD 0 0
  let x1 := zn.xs.getD 1 0
  let x2 := zn.xs.getD 2 0
  let τ0 := (zn.leaves.getD 0 defLeaf).τx
  let τ1 := (zn.leaves.getD 1 defLeaf).τx
  let τ2 := (zn.leaves.getD 2 defLeaf).τx
  let l0 := ((x1 * x2) % q * invModNat q ((subModNat q x0 x1 * subModNat q x0 x2) % q)) % q
  let l1 := ((x0 * x2) % q * invModNat q ((subModNat q x1 x0 * subModNat q x1 x2) % q)) % q
  let l2 := ((x0 * x1) % q * invModNat q ((subModNat q x2 x0 * subModNat q x2 x1) % q)) % q
  let num := (l0 * τ0 + l1 * τ1 + l2 * τ2) % q
  (invModNat q ((z * z) % q) * num) % q

private def treeYNode (tree : RangeIPATreeWord) (j : ℕ) : RangeIPAYNodeWord :=
  tree.yNodes.getD j defYNode

private def treeZNode (tree : RangeIPATreeWord) (j m : ℕ) : RangeIPAZNodeWord :=
  (treeYNode tree j).zNodes.getD m defZNode

private def treeLeaf (tree : RangeIPATreeWord) (j m s : ℕ) : RangeIPALeafWord :=
  (treeZNode tree j m).leaves.getD s defLeaf

private def indexPairs (len : ℕ) : List (ℕ × ℕ) :=
  (List.range len).flatMap fun j => [0, 1, 2].map fun m => (j, m)

private def indexTriples (len : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range len).flatMap fun j =>
    [0, 1, 2].flatMap fun m => [0, 1, 2].map fun s => (j, (m, s))

/-! ### Word-level tree extractor -/

variable (F : PrimeOrderGroupFamily)

private def rangeExtractClearWord (d : F.Desc) (len : ℕ) (tree : RangeIPATreeWord)
    (wits : List IPAWitnessWord) : RangeExtractResultWord :=
  let q := F.order d
  let y0 := tree.ys.getD 0 0
  let z0 := (treeYNode tree 0).zs.getD 0 0
  let zn0 := treeZNode tree 0 0
  let o := openingOfTwoWord q len y0 z0 (zn0.xs.getD 0 0) (zn0.xs.getD 1 0)
    (treeLeaf tree 0 0 0).μ (treeLeaf tree 0 0 1).μ
    (wits.getD 0 ⟨[], []⟩) (wits.getD 1 ⟨[], []⟩)
  let discs := ((indexTriples len).zip wits).map fun p =>
    discWord q len o (tree.ys.getD p.1.1 0) ((treeYNode tree p.1.1).zs.getD p.1.2.1 0)
      ((treeZNode tree p.1.1 p.1.2.1).xs.getD p.1.2.2 0)
      (treeLeaf tree p.1.1 p.1.2.1 p.1.2.2).μ p.2
  let badDisc? := discs.find? (decompIsNonzeroWord q)
  if badDisc?.isSome then
    let δ := badDisc?.getD ⟨[], [], 0⟩
    .relation ⟨0, δ.a ++ δ.b ++ [δ.z % q, 0]⟩
  else
    let opens := (indexPairs len).map fun p =>
      (vAtWord q len o (tree.ys.getD p.1 0) ((treeYNode tree p.1).zs.getD p.2 0),
       γAtWord q ((treeYNode tree p.1).zs.getD p.2 0) (treeZNode tree p.1 p.2))
    let open0 := opens.getD 0 (0, 0)
    let badOpen? := opens.find? fun op => decide (op ≠ open0)
    if badOpen?.isSome then
      let open1 := badOpen?.getD (0, 0)
      .relation ⟨subModNat q open1.1 open0.1,
        List.replicate (2 * len) 0 ++ [subModNat q open1.2 open0.2, 0]⟩
    else
      .opening (natOfBitsWord q o.aL) open0.2

private def leafAtTriple (d : F.Desc) (len : ℕ) (tree : RangeIPATreeWord)
    (p : ℕ × ℕ × ℕ) : IPAWitnessWord ⊕ VectorRelWord :=
  F.rangeExtractLeafWord d len (tree.ys.getD p.1 0) (treeLeaf tree p.1 p.2.1 p.2.2)

/-- Pure-scalar word-level extractor for a range-proof transcript tree with `4 ^ k`-leaf IPA
subtrees (word-level counterpart of `Tree.extractIPA`). -/
def rangeExtractIPAWord (d : F.Desc) (tree : RangeIPATreeWord) : RangeExtractResultWord :=
  let len := tree.ys.length
  let leafRes := (indexTriples len).map fun p => F.leafAtTriple d len tree p
  let badLeaf? := leafRes.find? fun r => r.getRight?.isSome
  if badLeaf?.isSome then
    .relation ((badLeaf?.getD (.inr ⟨0, []⟩)).getRight?.getD ⟨0, []⟩)
  else
    F.rangeExtractClearWord d len tree (leafRes.map fun r => r.getLeft?.getD ⟨[], []⟩)

/-! ### Polynomial-time certification -/

@[local fun_prop]
private theorem computableInPolyTime_natOfBitsWord {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {aL : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat)
    (haL : ComputableInPolyTime aL enc (encList encNat)) :
    ComputableInPolyTime (fun a => natOfBitsWord (q a) (aL a)) enc encNat := by
  refine ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encNat) (encP := encNat)
    (list := fun a => (aL a).reverse) (init := fun _ => 0)
    (step := fun q' acc v => 2 * acc + if v % q' = 0 then 0 else 1)
    hq (by realize_ppt) (by realize_ppt) (by realize_ppt) (growth := fun _ => 2) (.const 2)
    fun a acc v _ => ?_
  have hlt := Nat.lt_size_self acc
  have hle : (2 * acc + if v % q a = 0 then 0 else 1).size ≤ acc.size + 1 := by
    rw [Nat.size_le, Nat.pow_succ]
    split_ifs <;> omega
  simp only [encNat_apply, Nat.size_eq_bits_len] at hle ⊢
  omega

@[local fun_prop]
private theorem computableInPolyTime_openingOfTwoWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len y z x₀ x₁ μ₀ μ₁ : α → ℕ} {w₀ w₁ : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hy : ComputableInPolyTime y enc encNat) (hz : ComputableInPolyTime z enc encNat)
    (hx₀ : ComputableInPolyTime x₀ enc encNat) (hx₁ : ComputableInPolyTime x₁ enc encNat)
    (hμ₀ : ComputableInPolyTime μ₀ enc encNat) (hμ₁ : ComputableInPolyTime μ₁ enc encNat)
    (hw₀ : ComputableInPolyTime w₀ enc encIPAWitnessWord)
    (hw₁ : ComputableInPolyTime w₁ enc encIPAWitnessWord) :
    ComputableInPolyTime
      (fun a => openingOfTwoWord (F.order (d a)) (len a) (y a) (z a) (x₀ a) (x₁ a)
        (μ₀ a) (μ₁ a) (w₀ a) (w₁ a))
      enc encASOpeningWord := by
  realize_ppt [openingOfTwoWord]

@[local fun_prop]
private theorem computableInPolyTime_discWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len y z x μ : α → ℕ} {o : α → ASOpeningWord} {w : α → IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (ho : ComputableInPolyTime o enc encASOpeningWord)
    (hy : ComputableInPolyTime y enc encNat) (hz : ComputableInPolyTime z enc encNat)
    (hx : ComputableInPolyTime x enc encNat) (hμ : ComputableInPolyTime μ enc encNat)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord) :
    ComputableInPolyTime
      (fun a => discWord (F.order (d a)) (len a) (o a) (y a) (z a) (x a) (μ a) (w a))
      enc encIPABasisDecompWord := by
  realize_ppt [discWord]

@[local fun_prop]
private theorem computableInPolyTime_vAtWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len y z : α → ℕ} {o : α → ASOpeningWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (ho : ComputableInPolyTime o enc encASOpeningWord)
    (hy : ComputableInPolyTime y enc encNat) (hz : ComputableInPolyTime z enc encNat) :
    ComputableInPolyTime (fun a => vAtWord (F.order (d a)) (len a) (o a) (y a) (z a))
      enc encNat := by
  realize_ppt [vAtWord]

@[local fun_prop]
private theorem computableInPolyTime_γAtWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {z : α → ℕ} {zn : α → RangeIPAZNodeWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hz : ComputableInPolyTime z enc encNat)
    (hzn : ComputableInPolyTime zn enc encRangeIPAZNodeWord) :
    ComputableInPolyTime (fun a => γAtWord (F.order (d a)) (z a) (zn a)) enc encNat := by
  realize_ppt [γAtWord, defLeaf]

@[local fun_prop]
private theorem computableInPolyTime_indexPairs {α : Type} {enc : α ↪ List Bool}
    {len : α → ℕ} (hlen : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime (fun a => indexPairs (len a)) enc
      (encList (encProd encUnary encUnary)) :=
  ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hlen)
    (ComputableInPolyTime.mapConst [0, 1, 2] fun _ _ => by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_indexTriples {α : Type} {enc : α ↪ List Bool}
    {len : α → ℕ} (hlen : ComputableInPolyTime len enc encUnary) :
    ComputableInPolyTime (fun a => indexTriples (len a)) enc
      (encList (encProd encUnary (encProd encUnary encUnary))) :=
  ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hlen)
    (ComputableInPolyTime.flatMapConst [0, 1, 2] fun _ _ =>
      ComputableInPolyTime.mapConst [0, 1, 2] fun _ _ => by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_treeYNode {α : Type} {enc : α ↪ List Bool}
    {tree : α → RangeIPATreeWord} {j : α → ℕ}
    (htree : ComputableInPolyTime tree enc encRangeIPATreeWord)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => treeYNode (tree a) (j a)) enc encRangeIPAYNodeWord := by
  realize_ppt [treeYNode, defYNode]

@[local fun_prop]
private theorem computableInPolyTime_treeZNode {α : Type} {enc : α ↪ List Bool}
    {tree : α → RangeIPATreeWord} {j m : α → ℕ}
    (htree : ComputableInPolyTime tree enc encRangeIPATreeWord)
    (hj : ComputableInPolyTime j enc encUnary) (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun a => treeZNode (tree a) (j a) (m a)) enc encRangeIPAZNodeWord := by
  realize_ppt [treeZNode, defZNode]

@[local fun_prop]
private theorem computableInPolyTime_treeLeaf {α : Type} {enc : α ↪ List Bool}
    {tree : α → RangeIPATreeWord} {j m s : α → ℕ}
    (htree : ComputableInPolyTime tree enc encRangeIPATreeWord)
    (hj : ComputableInPolyTime j enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun a => treeLeaf (tree a) (j a) (m a) (s a))
      enc encRangeIPALeafWord := by
  realize_ppt [treeLeaf, defLeaf]

@[local fun_prop]
private theorem computableInPolyTime_rangeExtractClearWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {len : α → ℕ} {tree : α → RangeIPATreeWord}
    {wits : α → List IPAWitnessWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hlen : ComputableInPolyTime len enc encUnary)
    (htree : ComputableInPolyTime tree enc encRangeIPATreeWord)
    (hwits : ComputableInPolyTime wits enc (encList encIPAWitnessWord)) :
    ComputableInPolyTime (fun a => F.rangeExtractClearWord (d a) (len a) (tree a) (wits a))
      enc encRangeExtractResultWord := by
  let o a := openingOfTwoWord (F.order (d a)) (len a) ((tree a).ys.getD 0 0)
    ((treeYNode (tree a) 0).zs.getD 0 0) ((treeZNode (tree a) 0 0).xs.getD 0 0)
    ((treeZNode (tree a) 0 0).xs.getD 1 0) (treeLeaf (tree a) 0 0 0).μ
    (treeLeaf (tree a) 0 0 1).μ ((wits a).getD 0 ⟨[], []⟩) ((wits a).getD 1 ⟨[], []⟩)
  have _ : ComputableInPolyTime o enc encASOpeningWord := by realize_ppt [o]
  let opens a := (indexPairs (len a)).map fun p =>
    (vAtWord (F.order (d a)) (len a) (o a) ((tree a).ys.getD p.1 0)
        ((treeYNode (tree a) p.1).zs.getD p.2 0),
     γAtWord (F.order (d a)) ((treeYNode (tree a) p.1).zs.getD p.2 0)
        (treeZNode (tree a) p.1 p.2))
  have _ : ComputableInPolyTime opens enc (encList (encProd encNat encNat)) := by
    realize_ppt [opens]
  have hv : ComputableInPolyTime (fun a => natOfBitsWord (F.order (d a)) (o a).aL) enc encNat := by
    realize_ppt
  have hγ : ComputableInPolyTime (fun a => ((opens a).getD 0 (0, 0)).2) enc encNat := by
    realize_ppt
  exact ComputableInPolyTime.ite (by realize_ppt) (by realize_ppt)
    (ComputableInPolyTime.ite (by realize_ppt) (by realize_ppt)
      (computableInPolyTime_rangeExtractOpening.comp (hv.prod hγ)))

/-- `rangeExtractIPAWord` is uniformly computable in polynomial time on all `RangeIPATreeWord`
inputs. -/
@[fun_prop]
theorem computableInPolyTime_rangeExtractIPAWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {tree : α → RangeIPATreeWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (htree : ComputableInPolyTime tree enc encRangeIPATreeWord) :
    ComputableInPolyTime (fun a => F.rangeExtractIPAWord (d a) (tree a))
      enc encRangeExtractResultWord := by
  realize_ppt [rangeExtractIPAWord, leafAtTriple]

/-! ### Algebraic faithfulness and soundness specifications -/

private theorem natOfBitsWord_toWord {q : ℕ} [Fact q.Prime] :
    ∀ {n : ℕ} (aL : Fin n → ZMod q),
      natOfBitsWord q (List.ofFn fun i => (aL i).val) = natOfBits aL
  | 0, _ => by simp [natOfBitsWord, natOfBits]
  | n + 1, aL => by
    rw [natOfBitsWord, List.ofFn_succ, List.reverse_cons, List.foldl_append, ← natOfBitsWord,
      natOfBitsWord_toWord, List.foldl_cons, List.foldl_nil]
    simp only [Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.val_eq_zero, natOfBits, Fin.sum_univ_succ,
      Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
    rw [Nat.add_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private def asOpeningToWord {q k : ℕ} (o : ASOpening (ZMod q) k) : ASOpeningWord where
  aL := List.ofFn fun i => (o.aL i).val
  aR := List.ofFn fun i => (o.aR i).val
  sL := List.ofFn fun i => (o.sL i).val
  sR := List.ofFn fun i => (o.sR i).val
  α := o.α.val
  ρ := o.ρ.val

private theorem openingOfTwoWord_toWord (d : F.Desc) {k : ℕ}
    (y : (ZMod (F.order d))ˣ) (z x₀ x₁ μ₀ μ₁ : ZMod (F.order d)) (hx : x₀ ≠ x₁)
    (w₀ w₁ : IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    openingOfTwoWord (F.order d) (2 ^ k) y.val.val z.val x₀.val x₁.val μ₀.val μ₁.val
        w₀.toWord w₁.toWord =
      asOpeningToWord (openingOfTwo y z x₀ x₁ μ₀ μ₁ w₀ w₁) := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [openingOfTwoWord, openingOfTwo, asOpeningToWord, IPAWitness.toWord,
    subModNat_cast, invModNat_zmod_val (F.prime_order d) (sub_ne_zero.mpr hx.symm),
    Nat.mod_eq_of_lt (ZMod.val_lt _), ← List.ofFn_const, ← ZMod.val_mul, sq,
    powVecWord_inv_unit (F.prime_order d), powVecWord_ofFn, ZMod.natCast_zmod_val,
    Nat.cast_ofNat, vecSubMod_ofFn, vecAddMod_ofFn, vecMulMod_ofFn, vecSMulMod_ofFn]
  rfl

private theorem discWord_toWord (d : F.Desc) {k : ℕ}
    (o : ASOpening (ZMod (F.order d)) k) (y : (ZMod (F.order d))ˣ)
    (z x μ : ZMod (F.order d)) (w : IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    discWord (F.order d) (2 ^ k) (asOpeningToWord o) y.val.val z.val x.val μ.val w.toWord =
      (disc o y z x μ w).toWord := by
  simp only [discWord, disc, rVec, asOpeningToWord, IPAWitness.toWord,
    IPABasisDecomp.toWord, Nat.mod_eq_of_lt (ZMod.val_lt _), ← List.ofFn_const,
    ← ZMod.val_mul, ← ZMod.val_add, sq, powVecWord_inv_unit (F.prime_order d),
    powVecWord_ofFn, ZMod.natCast_zmod_val, Nat.cast_ofNat, vecSubMod_ofFn, vecAddMod_ofFn,
    vecMulMod_ofFn, vecSMulMod_ofFn, subModNat_cast]
  rfl

private theorem vAtWord_toWord (d : F.Desc) {k : ℕ}
    (o : ASOpening (ZMod (F.order d)) k) (y z : (ZMod (F.order d))ˣ) :
    vAtWord (F.order d) (2 ^ k) (asOpeningToWord o) y.val.val z.val.val =
      (((z : ZMod (F.order d)) ^ 2)⁻¹ *
        (t0 o.aL o.aR (y : ZMod (F.order d)) (z : ZMod (F.order d)) -
          delta (2 ^ k) (y : ZMod (F.order d)) (z : ZMod (F.order d)))).val := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have h1 : (1 : ℕ) = (1 : ZMod (F.order d)).val := (ZMod.val_one _).symm
  simp only [vAtWord, asOpeningToWord, Nat.mod_eq_of_lt (ZMod.val_lt _), h1, ← List.ofFn_const,
    ← ZMod.val_mul, invModNat_zmod_val (F.prime_order d) (mul_ne_zero z.ne_zero z.ne_zero),
    powVecWord_ofFn, ZMod.natCast_zmod_val, Nat.cast_ofNat, vecSubMod_ofFn, vecAddMod_ofFn,
    vecMulMod_ofFn, vecSMulMod_ofFn, dotProductNat_ofFn_val, subModNat_cast]
  congr 1
  simp only [t0, lVec, rVec, delta, powVec, dotProduct, pow_succ, pow_zero, one_mul, mul_one,
    zero_mul, add_zero]

private theorem γAtWord_toWord (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (j : Fin (2 ^ k)) (m : Fin 3) :
    γAtWord (F.order d) (t.z j m).val.val (treeZNode (t.toWord F d) j.val m.val) =
      (((t.z j m : ZMod (F.order d)) ^ 2)⁻¹ *
        ∑ s, lagrange (t.x j m) s * (t.leaf j m s).τx).val := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hinv {a b : ZMod (F.order d)} (ha : a ≠ 0) (hb : b ≠ 0) :
      invModNat (F.order d) ((a.val * b.val) % F.order d) = (a * b)⁻¹.val :=
    ZMod.val_mul a b ▸ invModNat_zmod_val (F.prime_order d) (mul_ne_zero ha hb)
  have hne {a b : Fin 3} (h : a ≠ b) := sub_ne_zero.mpr ((t.x_injective j m).ne h)
  have hmk : (⟨0, by decide⟩ : Fin 3) = 0 ∧ (⟨1, by decide⟩ : Fin 3) = 1 ∧
      (⟨2, by decide⟩ : Fin 3) = 2 := ⟨rfl, rfl, rfl⟩
  simp only [γAtWord, treeZNode, treeYNode, Tree.toWord, List.getD_ofFn,
    List.getD_ofFn_of_lt _ (by decide : 0 < 3), List.getD_ofFn_of_lt _ (by decide : 1 < 3),
    List.getD_ofFn_of_lt _ (by decide : 2 < 3), hmk.1, hmk.2.1, hmk.2.2, subModNat_cast]
  rw [hinv (hne (by decide : (0 : Fin 3) ≠ 1)) (hne (by decide : (0 : Fin 3) ≠ 2)),
    hinv (hne (by decide : (1 : Fin 3) ≠ 0)) (hne (by decide : (1 : Fin 3) ≠ 2)),
    hinv (hne (by decide : (2 : Fin 3) ≠ 0)) (hne (by decide : (2 : Fin 3) ≠ 1)),
    hinv (t.z j m).ne_zero (t.z j m).ne_zero]
  simp only [Fin.sum_univ_three, lagrange, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, div_eq_mul_inv, sq,
    ZMod.val_mul, ZMod.val_add, Nat.add_mod_mod, Nat.mod_add_mod]

private def finPairs (len : ℕ) : List (Fin len × Fin 3) :=
  (List.finRange len).flatMap fun j => (List.finRange 3).map fun m => (j, m)

private def finTriples (len : ℕ) : List (Fin len × Fin 3 × Fin 3) :=
  (List.finRange len).flatMap fun j =>
    (List.finRange 3).flatMap fun m => (List.finRange 3).map fun s => (j, (m, s))

private theorem indexPairs_eq_finPairs (len : ℕ) :
    indexPairs len = (finPairs len).map fun p => (p.1.val, p.2.val) := by
  rw [indexPairs, show List.range len = (List.finRange len).map Fin.val from
    List.ext_getElem (by simp) fun _ _ _ => by simp, List.flatMap_map]
  simp only [finPairs, List.map_flatMap, List.map_map, Function.comp_def]
  rfl

private theorem indexTriples_eq_finTriples (len : ℕ) :
    indexTriples len = (finTriples len).map fun p => (p.1.val, p.2.1.val, p.2.2.val) := by
  rw [indexTriples, show List.range len = (List.finRange len).map Fin.val from
    List.ext_getElem (by simp) fun _ _ _ => by simp, List.flatMap_map]
  simp only [finTriples, List.map_flatMap, List.map_map, Function.comp_def]
  rfl

private theorem finTriples_map_getD_01 {α : Type*} {n : ℕ} (hn : 0 < n)
    (f : Fin n × Fin 3 × Fin 3 → α) (d : α) :
    ((finTriples n).map f).getD 0 d = f (⟨0, hn⟩, 0, 0) ∧
    ((finTriples n).map f).getD 1 d = f (⟨0, hn⟩, 0, 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [finTriples, List.finRange_succ]

private theorem finPairs_map_getD_0 {α : Type*} {n : ℕ} (hn : 0 < n)
    (f : Fin n × Fin 3 → α) (d : α) :
    ((finPairs n).map f).getD 0 d = f (⟨0, hn⟩, 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [finPairs, List.finRange_succ]

private theorem leafAtTriple_toWord (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (j : Fin (2 ^ k)) (m s : Fin 3) :
    F.leafAtTriple d (2 ^ k) (t.toWord F d) (j.val, m.val, s.val) =
      F.rangeExtractLeafWord d (2 ^ k) (t.y j).val.val
        ⟨(t.leaf j m s).τx.val, (t.leaf j m s).μ.val, (t.leaf j m s).tHat.val,
          ((t.leaf j m s).vec.w 0).val.val, ((t.leaf j m s).vec.w 1).val.val,
          ((t.leaf j m s).vec.tree 0).toWord F d, ((t.leaf j m s).vec.tree 1).toWord F d⟩ := by
  simp only [leafAtTriple, treeLeaf, treeZNode, treeYNode, Tree.toWord, List.getD_ofFn]

private theorem asOpening_toWord (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    let wits := (finTriples (2 ^ k)).map fun p => (vec p.1 p.2.1 p.2.2).toWord
    openingOfTwoWord (F.order d) (2 ^ k) ((t.toWord F d).ys.getD 0 0)
        ((treeYNode (t.toWord F d) 0).zs.getD 0 0) ((treeZNode (t.toWord F d) 0 0).xs.getD 0 0)
        ((treeZNode (t.toWord F d) 0 0).xs.getD 1 0) (treeLeaf (t.toWord F d) 0 0 0).μ
        (treeLeaf (t.toWord F d) 0 0 1).μ (wits.getD 0 ⟨[], []⟩) (wits.getD 1 ⟨[], []⟩) =
      asOpeningToWord
        (({ t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } } :
          Tree (ZMod (F.order d)) (F.Carrier d) k _).asOpening) := by
  obtain ⟨hw0, hw1⟩ := finTriples_map_getD_01 (Nat.two_pow_pos k)
    (fun p => (vec p.1 p.2.1 p.2.2).toWord) ⟨[], []⟩
  simp only [hw0, hw1, treeLeaf, treeZNode, treeYNode, Tree.toWord,
    List.getD_ofFn_of_lt _ (Nat.two_pow_pos k), List.getD_ofFn_of_lt _ (by decide : 0 < 3),
    List.getD_ofFn_of_lt _ (by decide : 1 < 3)]
  exact F.openingOfTwoWord_toWord d (t.y _) (t.z _ 0) (t.x _ 0 0) (t.x _ 0 1)
    (t.leaf _ 0 0).μ (t.leaf _ 0 1).μ ((t.x_injective _ 0).ne (by decide)) _ _

private theorem discAt_map_toWord (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    let tC : Tree (ZMod (F.order d)) (F.Carrier d) k (IPAWitness (ZMod (F.order d)) (2 ^ k)) :=
      { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
    (((indexTriples (2 ^ k)).zip
        ((finTriples (2 ^ k)).map fun p => (vec p.1 p.2.1 p.2.2).toWord)).map fun p =>
      discWord (F.order d) (2 ^ k) (asOpeningToWord tC.asOpening) ((t.toWord F d).ys.getD p.1.1 0)
        ((treeYNode (t.toWord F d) p.1.1).zs.getD p.1.2.1 0)
        ((treeZNode (t.toWord F d) p.1.1 p.1.2.1).xs.getD p.1.2.2 0)
        (treeLeaf (t.toWord F d) p.1.1 p.1.2.1 p.1.2.2).μ p.2) =
      (finTriples (2 ^ k)).map fun p => (tC.discAt p.1 p.2.1 p.2.2).toWord := by
  intro tC
  rw [indexTriples_eq_finTriples]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_map, List.length_zip, min_self] at hi
  simp only [List.getElem_map, List.getElem_zip, treeLeaf, treeZNode, treeYNode, Tree.toWord,
    List.getD_ofFn]
  exact F.discWord_toWord d tC.asOpening (t.y _) (t.z _ _) (t.x _ _ _) (t.leaf _ _ _).μ (vec _ _ _)

private theorem opens_map_toWord (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    let tC : Tree (ZMod (F.order d)) (F.Carrier d) k (IPAWitness (ZMod (F.order d)) (2 ^ k)) :=
      { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
    ((indexPairs (2 ^ k)).map fun p =>
      (vAtWord (F.order d) (2 ^ k) (asOpeningToWord tC.asOpening) ((t.toWord F d).ys.getD p.1 0)
          ((treeYNode (t.toWord F d) p.1).zs.getD p.2 0),
       γAtWord (F.order d) ((treeYNode (t.toWord F d) p.1).zs.getD p.2 0)
          (treeZNode (t.toWord F d) p.1 p.2))) =
      (finPairs (2 ^ k)).map fun p => ((tC.vAt p.1 p.2).val, (tC.γAt p.1 p.2).val) := by
  intro tC
  rw [indexPairs_eq_finPairs, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_def, treeYNode, Tree.toWord, List.getD_ofFn]
  exact Prod.ext (F.vAtWord_toWord d _ (t.y _) (t.z _ _)) (F.γAtWord_toWord d t p.1 p.2)

private def clearTree {q k : ℕ} {G : Type*} [Fact q.Prime]
    (t : Tree (ZMod q) G k (IPALeaf (ZMod q) G k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod q) (2 ^ k)) :
    Tree (ZMod q) G k (IPAWitness (ZMod q) (2 ^ k)) :=
  { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }

private def findBadDisc {q k : ℕ} {G : Type*} [Fact q.Prime]
    (tC : Tree (ZMod q) G k (IPAWitness (ZMod q) (2 ^ k))) : Option IPABasisDecompWord :=
  ((finTriples (2 ^ k)).map fun p => (tC.discAt p.1 p.2.1 p.2.2).toWord).find?
    (decompIsNonzeroWord q)

private def findBadOpen {q k : ℕ} {G : Type*} [Fact q.Prime]
    (tC : Tree (ZMod q) G k (IPAWitness (ZMod q) (2 ^ k))) : Option (ℕ × ℕ) :=
  ((finPairs (2 ^ k)).map fun p => ((tC.vAt p.1 p.2).val, (tC.γAt p.1 p.2).val)).find?
    fun op => decide (op ≠ ((tC.vAt ⟨0, Nat.two_pow_pos k⟩ 0).val,
      (tC.γAt ⟨0, Nat.two_pow_pos k⟩ 0).val))

private theorem findBadDisc_eq_none {q k : ℕ} {G : Type*} [Fact q.Prime]
    {tC : Tree (ZMod q) G k (IPAWitness (ZMod q) (2 ^ k))} :
    findBadDisc tC = none ↔ ∀ j m s, tC.discAt j m s = ⟨0, 0, 0⟩ := by
  simp [findBadDisc, List.find?_eq_none, decompIsNonzeroWord_toWord, finTriples,
    IPABasisDecomp.ext_iff]

private theorem findBadOpen_eq_none {q k : ℕ} {G : Type*} [Fact q.Prime]
    {tC : Tree (ZMod q) G k (IPAWitness (ZMod q) (2 ^ k))} :
    findBadOpen tC = none ↔
      ∀ j m, (tC.vAt j m, tC.γAt j m) =
        (tC.vAt ⟨0, Nat.two_pow_pos k⟩ 0, tC.γAt ⟨0, Nat.two_pow_pos k⟩ 0) := by
  simp [findBadOpen, List.find?_eq_none, finPairs, Prod.mk.injEq, (ZMod.val_injective q).eq_iff]

private theorem rangeExtractClearWord_toWord (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k)) :
    let tC := clearTree t vec
    let open0 := ((tC.vAt ⟨0, Nat.two_pow_pos k⟩ 0).val, (tC.γAt ⟨0, Nat.two_pow_pos k⟩ 0).val)
    F.rangeExtractClearWord d (2 ^ k) (t.toWord F d)
        ((finTriples (2 ^ k)).map fun p => (vec p.1 p.2.1 p.2.2).toWord) =
      if (findBadDisc tC).isSome then
        let δ := (findBadDisc tC).getD ⟨[], [], 0⟩
        .relation ⟨0, δ.a ++ δ.b ++ [δ.z % F.order d, 0]⟩
      else if (findBadOpen tC).isSome then
        let open1 := (findBadOpen tC).getD (0, 0)
        .relation ⟨subModNat (F.order d) open1.1 open0.1,
          List.replicate (2 * 2 ^ k) 0 ++ [subModNat (F.order d) open1.2 open0.2, 0]⟩
      else
        .opening (natOfBitsWord (F.order d) (asOpeningToWord tC.asOpening).aL) open0.2 := by
  dsimp only [rangeExtractClearWord, findBadDisc, findBadOpen, clearTree]
  rw [F.asOpening_toWord d t vec, F.discAt_map_toWord d t vec,
    F.opens_map_toWord d t vec, finPairs_map_getD_0 (Nat.two_pow_pos k)]
  rfl

private theorem rangeExtractClearWord_spec (d : F.Desc) {k : ℕ}
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) (V : F.Carrier d)
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    (hclear : (clearTree t vec).Accepts
      (F.rangeParamsOfVec d k gens) V (F.rangeParamsOfVec d k gens).OpensVec) :
    match F.rangeExtractClearWord d (2 ^ k) (t.toWord F d)
        ((finTriples (2 ^ k)).map fun p => (vec p.1 p.2.1 p.2.2).toWord) with
    | .opening v γ =>
      v < 2 ^ 2 ^ k ∧ γ < F.order d ∧
        V = (v : ZMod (F.order d)) • (F.rangeParamsOfVec d k gens).g +
          (γ : ZMod (F.order d)) • (F.rangeParamsOfVec d k gens).h
    | .relation relWord => F.IsVectorRelation d gens relWord := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  set tC := clearTree t vec
  set j0 : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩
  rw [F.rangeExtractClearWord_toWord d t vec]
  dsimp only
  cases hbd : findBadDisc tC with
  | some δ =>
    obtain ⟨⟨j, m, s⟩, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hbd)
    simpa only [Option.isSome_some, ↓reduceIte, Option.getD_some, IPABasisDecomp.toWord,
      Nat.mod_eq_of_lt (ZMod.val_lt _), Bool.false_eq_true] using
      F.isVectorRelation_of_blindOrBase d gens false
        (fun h0 => by simpa [decompIsNonzeroWord_toWord, h0] using List.find?_some hbd)
        (tC.ipaBasisCommit_discAt hclear j m s)
  | none =>
    have hdisc0 := findBadDisc_eq_none.mp hbd
    cases hbo : findBadOpen tC with
    | some op1 =>
      obtain ⟨⟨j, m⟩, _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hbo)
      simpa only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
        Option.getD_some, subModNat_cast] using
        F.isVectorRelation_of_collision d gens
          (fun h => by
            have ⟨h1, h2⟩ := Prod.mk.inj h
            simpa [j0, h1, h2] using List.find?_some hbo)
          (tC.eq_vAt_γAt hclear (hdisc0 j m)) (tC.eq_vAt_γAt hclear (hdisc0 j0 0))
    | none =>
      have hspec := natOfBits_spec (tC.isBitDecomp_vAt fun j m =>
        (Prod.mk.inj (findBadOpen_eq_none.mp hbo j m)).1)
      simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, asOpeningToWord,
        natOfBitsWord_toWord] using
        ⟨hspec.1, ZMod.val_lt _, hspec.2.symm ▸ (ZMod.natCast_zmod_val (tC.γAt j0 0)).symm ▸
          tC.eq_vAt_γAt hclear (hdisc0 j0 0)⟩

private theorem rangeExtractIPAWord_eq_clearWord_of_all_inl (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    (hleaf : ∀ (j : Fin (2 ^ k)) (m s : Fin 3),
      F.leafAtTriple d (2 ^ k) (t.toWord F d) (j.val, m.val, s.val) = .inl (vec j m s).toWord) :
    F.rangeExtractIPAWord d (t.toWord F d) = F.rangeExtractClearWord d (2 ^ k) (t.toWord F d)
      ((finTriples (2 ^ k)).map fun p => (vec p.1 p.2.1 p.2.2).toWord) := by
  have hmap : ((indexTriples (2 ^ k)).map fun p => F.leafAtTriple d (2 ^ k) (t.toWord F d) p) =
      (finTriples (2 ^ k)).map fun p => .inl (vec p.1 p.2.1 p.2.2).toWord := by
    rw [indexTriples_eq_finTriples, List.map_map]
    exact List.map_congr_left fun p _ => hleaf p.1 p.2.1 p.2.2
  dsimp only [rangeExtractIPAWord]
  rw [show (t.toWord F d).ys.length = 2 ^ k by simp [Tree.toWord], hmap,
    List.find?_eq_none.mpr (by simp [Sum.getRight?])]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def,
    Sum.getLeft?_inl, Option.getD_some]

private theorem rangeExtractIPAWord_spec (d : F.Desc) {k : ℕ}
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) (V : F.Carrier d)
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (ht : t.Accepts (F.rangeParamsOfVec d k gens) V
      (F.rangeParamsOfVec d k gens).IPALeafAccepts) :
    match F.rangeExtractIPAWord d (t.toWord F d) with
    | .opening v γ =>
      v < 2 ^ 2 ^ k ∧ γ < F.order d ∧
        V = (v : ZMod (F.order d)) • (F.rangeParamsOfVec d k gens).g +
          (γ : ZMod (F.order d)) • (F.rangeParamsOfVec d k gens).h
    | .relation relWord => F.IsVectorRelation d gens relWord := by
  have hleafSpec (j : Fin (2 ^ k)) (m s : Fin 3) :=
    F.leafAtTriple_toWord d t j m s ▸
      F.rangeExtractLeafWord_spec d gens (t.leaf j m s).vec (ht j m s).2
  have hmap : ((indexTriples (2 ^ k)).map fun p => F.leafAtTriple d (2 ^ k) (t.toWord F d) p) =
      (finTriples (2 ^ k)).map fun p =>
        F.leafAtTriple d (2 ^ k) (t.toWord F d) (p.1.val, p.2.1.val, p.2.2.val) := by
    simp [indexTriples_eq_finTriples, Function.comp_def]
  match hbf : (((finTriples (2 ^ k)).map fun p =>
      F.leafAtTriple d (2 ^ k) (t.toWord F d) (p.1.val, p.2.1.val, p.2.2.val)).find?
        fun r => r.getRight?.isSome) with
  | some (.inl _) => exact absurd (List.find?_some hbf) (by simp)
  | some (.inr _) =>
    obtain ⟨⟨j, m, s⟩, _, hres⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hbf)
    have hsp := hleafSpec j m s
    rw [hres] at hsp
    simpa only [rangeExtractIPAWord, show (t.toWord F d).ys.length = 2 ^ k by simp [Tree.toWord],
      hmap, hbf, Option.isSome_some, ↓reduceIte, Option.getD_some, Sum.getRight?_inr] using hsp
  | none =>
    have hallInl (j : Fin (2 ^ k)) (m s : Fin 3) : ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ k),
        F.leafAtTriple d (2 ^ k) (t.toWord F d) (j.val, m.val, s.val) = .inl w.toWord ∧
          (F.rangeParamsOfVec d k gens).OpensVec ((F.rangeParamsOfVec d k gens).pVec t.A t.S
            (t.leaf j m s).μ (t.y j) (t.z j m) (t.x j m s)) (t.y j) (t.leaf j m s).tHat w := by
      have hf := List.find?_eq_none.mp hbf _ (List.mem_map_of_mem (by simp [finTriples] :
        (j, m, s) ∈ finTriples (2 ^ k)))
      have hsp := hleafSpec j m s
      cases hval : F.leafAtTriple d (2 ^ k) (t.toWord F d) (j.val, m.val, s.val) with
      | inr _ => simp [hval] at hf
      | inl _ =>
        rw [hval] at hsp
        exact hsp.imp fun _ ⟨heq, hw⟩ => ⟨congrArg Sum.inl heq.symm, hw⟩
    choose vec hvecEq hvecOpen using hallInl
    rw [F.rangeExtractIPAWord_eq_clearWord_of_all_inl d t vec hvecEq]
    exact F.rangeExtractClearWord_spec d gens V t vec fun j m s => ⟨(ht j m s).1, hvecOpen j m s⟩

/-- When `rangeExtractIPAWord` returns `.opening v γ` on an accepting range-proof transcript tree,
`v < 2 ^ 2 ^ k`, `γ < F.order d`, and `(v, γ)` opens `V` under `(pp.g, pp.h)`. -/
theorem rangeExtractIPAWord_opening_spec (d : F.Desc) {k : ℕ}
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) (V : F.Carrier d)
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (ht : t.Accepts (F.rangeParamsOfVec d k gens) V
      (F.rangeParamsOfVec d k gens).IPALeafAccepts)
    {v γ : ℕ} (hext : F.rangeExtractIPAWord d (t.toWord F d) = .opening v γ) :
    v < 2 ^ 2 ^ k ∧ γ < F.order d ∧
      V = (v : ZMod (F.order d)) • (F.rangeParamsOfVec d k gens).g +
        (γ : ZMod (F.order d)) • (F.rangeParamsOfVec d k gens).h := by
  simpa only [hext] using F.rangeExtractIPAWord_spec d gens V t ht

/-- When `rangeExtractIPAWord` returns `.relation relWord` on an accepting range-proof transcript
tree (covering `.baseRelation`, `.blindRelation`, and `.collision`), `relWord` satisfies
`IsVectorRelation d gens relWord`. -/
theorem rangeExtractIPAWord_relation_spec (d : F.Desc) {k : ℕ}
    (gens : Fin (2 * 2 ^ k + 2) → F.Carrier d) (V : F.Carrier d)
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (ht : t.Accepts (F.rangeParamsOfVec d k gens) V
      (F.rangeParamsOfVec d k gens).IPALeafAccepts)
    {relWord : VectorRelWord}
    (hext : F.rangeExtractIPAWord d (t.toWord F d) = .relation relWord) :
    F.IsVectorRelation d gens relWord := by
  simpa only [hext] using F.rangeExtractIPAWord_spec d gens V t ht

/-- When every leaf of `t.toWord F d` extracts cleanly to `vec` and two `(y, z)` branches disagree
on `(vAt, γAt)`, `rangeExtractIPAWord` outputs a `.relation` result. -/
theorem rangeExtractIPAWord_eq_relation_of_clear (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    (hleaf : ∀ (j : Fin (2 ^ k)) (m s : Fin 3),
      F.rangeExtractLeafWord d (2 ^ k) (t.y j).val.val
        ⟨(t.leaf j m s).τx.val, (t.leaf j m s).μ.val, (t.leaf j m s).tHat.val,
          ((t.leaf j m s).vec.w 0).val.val, ((t.leaf j m s).vec.w 1).val.val,
          ((t.leaf j m s).vec.tree 0).toWord F d, ((t.leaf j m s).vec.tree 1).toWord F d⟩ =
        .inl (vec j m s).toWord)
    {j₁ : Fin (2 ^ k)} {m₁ : Fin 3}
    (hne : let tC : Tree (ZMod (F.order d)) (F.Carrier d) k _ :=
        { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
      (tC.vAt j₁ m₁, tC.γAt j₁ m₁) ≠ (tC.vAt ⟨0, Nat.two_pow_pos k⟩ 0,
        tC.γAt ⟨0, Nat.two_pow_pos k⟩ 0)) :
    (F.rangeExtractIPAWord d (t.toWord F d)).relation?.isSome = true := by
  rw [F.rangeExtractIPAWord_eq_clearWord_of_all_inl d t vec
      (fun j m s => (F.leafAtTriple_toWord d t j m s).trans (hleaf j m s)),
    F.rangeExtractClearWord_toWord d t vec]
  dsimp only
  cases hbo : findBadOpen (clearTree t vec) with
  | none => exact absurd (findBadOpen_eq_none.mp hbo j₁ m₁) hne
  | some _ =>
    simp only [Option.isSome_some, ↓reduceIte]
    split_ifs <;> rfl

/-- When every leaf of `t.toWord F d` extracts cleanly to `vec`, every clear-tree discrepancy
vanishes, and every `(y, z)` branch has the same `(vAt, γAt)` as `(0, 0)`, `rangeExtractIPAWord`
returns `.opening (natOfBits tC.asOpening.aL) (tC.γAt ⟨0, _⟩ 0).val`. -/
theorem rangeExtractIPAWord_eq_opening_of_clear (d : F.Desc) {k : ℕ}
    (t : Tree (ZMod (F.order d)) (F.Carrier d) k
      (IPALeaf (ZMod (F.order d)) (F.Carrier d) k))
    (vec : Fin (2 ^ k) → Fin 3 → Fin 3 → IPAWitness (ZMod (F.order d)) (2 ^ k))
    (hleaf : ∀ (j : Fin (2 ^ k)) (m s : Fin 3),
      F.rangeExtractLeafWord d (2 ^ k) (t.y j).val.val
        ⟨(t.leaf j m s).τx.val, (t.leaf j m s).μ.val, (t.leaf j m s).tHat.val,
          ((t.leaf j m s).vec.w 0).val.val, ((t.leaf j m s).vec.w 1).val.val,
          ((t.leaf j m s).vec.tree 0).toWord F d, ((t.leaf j m s).vec.tree 1).toWord F d⟩ =
        .inl (vec j m s).toWord)
    (hdisc : ∀ j m s,
      ({ t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } } :
        Tree (ZMod (F.order d)) (F.Carrier d) k _).discAt j m s = ⟨0, 0, 0⟩)
    (hconst : ∀ j m, let tC : Tree (ZMod (F.order d)) (F.Carrier d) k _ :=
        { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
      (tC.vAt j m, tC.γAt j m) = (tC.vAt ⟨0, Nat.two_pow_pos k⟩ 0,
        tC.γAt ⟨0, Nat.two_pow_pos k⟩ 0)) :
    let tC : Tree (ZMod (F.order d)) (F.Carrier d) k _ :=
      { t with leaf := fun j m s => { t.leaf j m s with vec := vec j m s } }
    F.rangeExtractIPAWord d (t.toWord F d) =
      .opening (natOfBits tC.asOpening.aL) (tC.γAt ⟨0, Nat.two_pow_pos k⟩ 0).val := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [F.rangeExtractIPAWord_eq_clearWord_of_all_inl d t vec
      (fun j m s => (F.leafAtTriple_toWord d t j m s).trans (hleaf j m s)),
    F.rangeExtractClearWord_toWord d t vec]
  simp only [findBadDisc_eq_none.mpr hdisc, findBadOpen_eq_none.mpr hconst,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, asOpeningToWord, natOfBitsWord_toWord,
    clearTree]

/-! ### Inline non-vacuity witnesses -/

/-- Non-vacuity of `rangeExtractIPAWord` and its soundness specifications on an honest `k = 0`
accepting transcript tree for `v = 1 < 2 ^ 2 ^ 0`, together with `ComputableInPolyTime`. -/
private example (F : PrimeOrderGroupFamily) (d : F.Desc)
    (gens : Fin (2 * 2 ^ 0 + 2) → F.Carrier d) (γ : ZMod (F.order d))
    (y : Fin 1 → (ZMod (F.order d))ˣ) (z : Fin 3 → (ZMod (F.order d))ˣ)
    (hz : Function.Injective z) (x : Fin 3 → (ZMod (F.order d))ˣ)
    (hx : Function.Injective x) (w : Fin 2 → (ZMod (F.order d))ˣ) (hw : w 0 ≠ w 1) :
    let pp := F.rangeParamsOfVec d 0 gens
    let V := (1 : ZMod (F.order d)) • pp.g + γ • pp.h
    let c : Coins (ZMod (F.order d)) 0 := ⟨0, 0, 0, 0, 0, 0⟩
    let pf (m s : Fin 3) := prove pp 1 γ c ⟨y 0, (z m : ZMod (F.order d)), x s, w 0, Fin.elim0⟩
    let t : Tree (ZMod (F.order d)) (F.Carrier d) 0
        (IPALeaf (ZMod (F.order d)) (F.Carrier d) 0) :=
      { A := (pf 0 0).A
        S := (pf 0 0).S
        y := y
        y_injective := fun i j _ => Fin.ext (by omega)
        z := fun _ => z
        z_injective := fun _ => hz
        T₁ := fun _ m => (pf m 0).T₁
        T₂ := fun _ m => (pf m 0).T₂
        x := fun _ _ s => (x s : ZMod (F.order d))
        x_injective := fun _ _ _ _ h => hx (Units.ext h)
        leaf := fun _ m s =>
          { τx := (pf m s).τx
            μ := (pf m s).μ
            tHat := (pf m s).tHat
            vec := ⟨w, hw, fun _ => .leaf (pf m s).ipa.finalA (pf m s).ipa.finalB⟩ } }
    t.Accepts pp V pp.IPALeafAccepts ∧
    (match F.rangeExtractIPAWord d (t.toWord F d) with
      | .opening v γ' => v < 2 ^ 2 ^ 0 ∧ γ' < F.order d ∧
          V = (v : ZMod (F.order d)) • pp.g + (γ' : ZMod (F.order d)) • pp.h
      | .relation rel => F.IsVectorRelation d gens rel) ∧
    ComputableInPolyTime (fun p : F.Desc × RangeIPATreeWord => F.rangeExtractIPAWord p.1 p.2)
      (encProd F.encDesc encRangeIPATreeWord) encRangeExtractResultWord := by
  let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  intro pp V c pf t
  have hAcc : t.Accepts pp V pp.IPALeafAccepts := fun j m s => by
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    have hv := verifies_prove pp (v := 1) (by decide) γ c
      ⟨y 0, (z m : ZMod (F.order d)), x s, w 0, Fin.elim0⟩
    refine ⟨?_, fun b => ?_⟩
    · simpa [V, t, pf, prove] using hv.1
    · have hvb := (verifies_prove pp (v := 1) (by decide) γ c
        ⟨y 0, (z m : ZMod (F.order d)), x s, w b, Fin.elim0⟩).2
      simpa [t, pf, prove, IPATree.Accepts, IPAVerifies, ipaProve, ipaFinalGens, ipaFinalTarget]
        using hvb
  refine ⟨hAcc, ?_, F.computableInPolyTime_rangeExtractIPAWord (by realize_ppt) (by realize_ppt)⟩
  cases hext : F.rangeExtractIPAWord d (t.toWord F d) with
  | opening v γ' => exact F.rangeExtractIPAWord_opening_spec d gens V t hAcc hext
  | relation rel => exact F.rangeExtractIPAWord_relation_spec d gens V t hAcc hext

end Cslib.Crypto.PrimeOrderGroupFamily
