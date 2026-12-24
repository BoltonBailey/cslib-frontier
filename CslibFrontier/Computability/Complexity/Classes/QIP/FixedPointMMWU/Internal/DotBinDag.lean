/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.GaussianInt
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.GaussianDyadic
public import Mathlib.Basic.Finite.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Recursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.GaussianInt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Internal Polynomial-Space Evaluator for Gaussian-Integer Dot/Binary DAGs

Internal Turing-machine-level helper module imported by
`CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Internal.SpaceDag` and privately
by `CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Space`. It provides
power-of-two magnitude bounds (`gBound`) for `GaussianInt` and a generic deterministic
polynomial-space evaluator (`DotBinDag.computableInPolySpace`) over
`Turing.MultiTapeTM.encGaussianInt`, built on
`Turing.MultiTapeTM.ComputableInSpaceWithOutput.recWith`.

## Main definitions

* `Cslib.Quantum.FixedPointMMWU.Internal.gBound`: componentwise `natAbs` bound on `GaussianInt`.
* `Cslib.Quantum.FixedPointMMWU.Internal.NodeMode`,
  `Cslib.Quantum.FixedPointMMWU.Internal.encNodeMode`,
  `Cslib.Quantum.FixedPointMMWU.Internal.DotBinDag`: leaf / binary / dot-product DAG schema over
  `GaussianInt`.

## Main results

* `Cslib.Quantum.FixedPointMMWU.Internal.DotBinDag.computableInPolySpace`: evaluates the root of a
  sound, polynomial-space-computable `DotBinDag` of polynomial depth, job width, value width, and
  logarithmic loop length in deterministic polynomial space.
-/

public section

namespace Cslib.Quantum.FixedPointMMWU.Internal

open Finset Turing.MultiTapeTM
open Cslib.Matrix.GaussianDyadic

/-! ### Gaussian-Integer Magnitude Bounds -/

section Helpers

/-- Componentwise absolute-value bound on a Gaussian integer. -/
@[expose] def gBound (z : GaussianInt) (B : ℕ) : Prop :=
  z.re.natAbs ≤ B ∧ z.im.natAbs ≤ B

/-- Monotonicity of `gBound` in the upper bound. -/
theorem gBound_mono {z : GaussianInt} {B₁ B₂ : ℕ} (h : gBound z B₁) (hle : B₁ ≤ B₂) :
    gBound z B₂ :=
  ⟨h.1.trans hle, h.2.trans hle⟩

/-- Monotonicity of `gBound` in a power-of-two exponent. -/
theorem gBound_pow_mono {z : GaussianInt} {a b : ℕ} (h : gBound z (2 ^ a)) (hle : a ≤ b) :
    gBound z (2 ^ b) :=
  gBound_mono h (Nat.pow_le_pow_right two_pos hle)

/-- `0` satisfies `gBound 0 B` for every `B`. -/
theorem gBound_zero (B : ℕ) : gBound 0 B := by simp [gBound]

/-- `1` satisfies `gBound 1 1`. -/
theorem gBound_one : gBound 1 1 := by simp [gBound]

/-- Negation preserves `gBound`. -/
theorem gBound_neg {z : GaussianInt} {B : ℕ} (h : gBound z B) : gBound (-z) B := by
  simpa [gBound] using h

/-- Conjugation preserves `gBound`. -/
theorem gBound_star {z : GaussianInt} {B : ℕ} (h : gBound z B) : gBound (star z) B := by
  simpa [gBound] using h

private theorem gBound_add {x y : GaussianInt} {A B : ℕ} (hx : gBound x A) (hy : gBound y B) :
    gBound (x + y) (A + B) :=
  ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add hx.1 hy.1),
   (Int.natAbs_add_le _ _).trans (Nat.add_le_add hx.2 hy.2)⟩

/-- Power-of-two `gBound` for subtraction. -/
theorem gBound_sub_pow {x y : GaussianInt} {a b c : ℕ}
    (hx : gBound x (2 ^ a)) (hy : gBound y (2 ^ b)) (ha : a ≤ c) (hb : b ≤ c) :
    gBound (x - y) (2 ^ (c + 1)) := by
  have hx' := gBound_pow_mono hx ha
  have hy' := gBound_pow_mono hy hb
  have hsub : gBound (x - y) (2 ^ c + 2 ^ c) :=
    ⟨(Int.natAbs_sub_le _ _).trans (Nat.add_le_add hx'.1 hy'.1),
     (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hx'.2 hy'.2)⟩
  refine gBound_mono hsub ?_
  rw [pow_succ]; omega

private theorem gBound_mul {x y : GaussianInt} {A B : ℕ} (hx : gBound x A) (hy : gBound y B) :
    gBound (x * y) (2 * (A * B)) := by
  have h1 : x.re.natAbs * y.re.natAbs ≤ A * B := Nat.mul_le_mul hx.1 hy.1
  have h2 : x.im.natAbs * y.im.natAbs ≤ A * B := Nat.mul_le_mul hx.2 hy.2
  have h3 : x.re.natAbs * y.im.natAbs ≤ A * B := Nat.mul_le_mul hx.1 hy.2
  have h4 : x.im.natAbs * y.re.natAbs ≤ A * B := Nat.mul_le_mul hx.2 hy.1
  refine ⟨?_, ?_⟩
  · have hre : (x * y).re = x.re * y.re - x.im * y.im := by
      simp only [Zsqrtd.re_mul]; ring
    rw [hre]
    have h := Int.natAbs_sub_le (x.re * y.re) (x.im * y.im)
    rw [Int.natAbs_mul, Int.natAbs_mul] at h
    omega
  · rw [Zsqrtd.im_mul]
    have h := Int.natAbs_add_le (x.re * y.im) (x.im * y.re)
    rw [Int.natAbs_mul, Int.natAbs_mul] at h
    omega

/-- Power-of-two `gBound` for multiplication. -/
theorem gBound_mul_pow {x y : GaussianInt} {a b : ℕ}
    (hx : gBound x (2 ^ a)) (hy : gBound y (2 ^ b)) : gBound (x * y) (2 ^ (a + b + 1)) := by
  refine gBound_mono (gBound_mul hx hy) ?_
  rw [pow_succ', pow_add]

/-- Truncated division `gTdiv` never increases `gBound`. -/
theorem gBound_tdiv {z : GaussianInt} {B : ℕ} (h : gBound z B) (d : ℤ) :
    gBound (gTdiv z d) B :=
  ⟨(Int.natAbs_tdiv_le_natAbs z.re d).trans h.1, (Int.natAbs_tdiv_le_natAbs z.im d).trans h.2⟩

/-- `gBound` for a finite sum. -/
theorem gBound_sum {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) {B : ℕ}
    (hf : ∀ i ∈ s, gBound (f i) B) : gBound (∑ i ∈ s, f i) (s.card * B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gBound]
  | insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.add_mul, one_mul, Nat.add_comm _ B]
    exact gBound_add (hf i (mem_insert_self i s))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- Power-of-two `gBound` for a finite sum. -/
theorem gBound_sum_pow {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) {c b : ℕ}
    (hc : s.card ≤ 2 ^ c) (hf : ∀ i ∈ s, gBound (f i) (2 ^ b)) :
    gBound (∑ i ∈ s, f i) (2 ^ (c + b)) := by
  refine gBound_mono (gBound_sum s f hf) ?_
  rw [pow_add]
  exact Nat.mul_le_mul_right _ hc

private theorem length_encG_le {z : GaussianInt} {b : ℕ} (h : gBound z (2 ^ b)) :
    (encGaussianInt z).length ≤ 3 * b + 7 := by
  have hr : z.re.natAbs.size ≤ b + 1 := by
    simpa only [length_encNat_eq_size] using length_encNat_le_of_le_two_pow h.1
  have hi : z.im.natAbs.size ≤ b + 1 := by
    simpa only [length_encNat_eq_size] using length_encNat_le_of_le_two_pow h.2
  rw [length_encGaussianInt]
  omega

end Helpers

/-! ### Generic Polynomial-Space Evaluator for Leaf / Binary / Dot-Product DAGs -/

section DotBinDag

/-- Evaluation mode of a `DotBinDag` node. -/
inductive NodeMode where
  /-- Directly returns a value without recursive queries. -/
  | leaf
  /-- Issues two sequential recursive queries and combines their answers. -/
  | bin
  /-- Sums pairwise products of left/right recursive queries, then divides by `dotDiv`. -/
  | dot
  deriving DecidableEq

private def NodeMode.toNat : NodeMode → ℕ
  | .leaf => 0
  | .bin => 1
  | .dot => 2

private theorem NodeMode.toNat_injective : Function.Injective NodeMode.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all [NodeMode.toNat]

/-- `NodeMode` has finitely many constructors. -/
instance : Finite NodeMode :=
  Finite.of_injective (fun m : NodeMode => (⟨m.toNat, by cases m <;> decide⟩ : Fin 3)) fun _ _ h =>
    NodeMode.toNat_injective (congrArg Fin.val h)

/-- Binary encoding of `NodeMode` via `0, 1, 2`. -/
def encNodeMode : NodeMode ↪ List Bool where
  toFun m := encNat m.toNat
  inj' _ _ h := NodeMode.toNat_injective (encNat.injective h)

private structure DagFrame (J : Type) where
  job : J
  idx : ℕ
  acc : GaussianInt
  tmp : GaussianInt

private enc_structure encDagFrame (J : Type) (encJ : J ↪ List Bool) : DagFrame J where
  job : encJ, idx : encNat, acc : encGaussianInt, tmp : encGaussianInt

attribute [local irreducible] encGaussianInt encNat encIntBin

/-- A DAG of `GaussianInt`-valued jobs built from leaves, two-query adaptive combinators, and
truncated-division inner products. -/
structure DotBinDag (α J : Type) where
  /-- Mode of node `j` on instance `a`. -/
  mode : α → J → NodeMode
  /-- Value returned when `mode a j = .leaf`. -/
  leafVal : α → J → GaussianInt
  /-- First child query when `mode a j = .bin`. -/
  binQ1 : α → J → J
  /-- Second child query when `mode a j = .bin`, given the first answer. -/
  binQ2 : α → J → GaussianInt → J
  /-- Output combiner when `mode a j = .bin`. -/
  binFinish : α → J → GaussianInt → GaussianInt → GaussianInt
  /-- Number of summands when `mode a j = .dot`. -/
  dotLen : α → J → ℕ
  /-- Left factor query for summand `k` when `mode a j = .dot`. -/
  dotQL : α → J → ℕ → J
  /-- Right factor query for summand `k` when `mode a j = .dot`. -/
  dotQR : α → J → ℕ → J
  /-- Truncated-division denominator when `mode a j = .dot`. -/
  dotDiv : α → J → ℤ

/-- Polynomial-space computability of all local transition maps of a `DotBinDag`. -/
structure DotBinDag.Computable {α J : Type} (D : DotBinDag α J)
    (encA : α ↪ List Bool) (encJ : J ↪ List Bool) : Prop where
  /-- `D.mode` is computable in polynomial space. -/
  mode : ComputableInPolySpace (fun p : α × J => D.mode p.1 p.2) (encProd encA encJ) encNodeMode
  /-- `D.leafVal` is computable in polynomial space. -/
  leafVal : ComputableInPolySpace (fun p : α × J => D.leafVal p.1 p.2)
    (encProd encA encJ) encGaussianInt
  /-- `D.binQ1` is computable in polynomial space. -/
  binQ1 : ComputableInPolySpace (fun p : α × J => D.binQ1 p.1 p.2) (encProd encA encJ) encJ
  /-- `D.binQ2` is computable in polynomial space. -/
  binQ2 : ComputableInPolySpace (fun ((a, j), z) => D.binQ2 a j z)
    (encProd (encProd encA encJ) encGaussianInt) encJ
  /-- `D.binFinish` is computable in polynomial space. -/
  binFinish : ComputableInPolySpace (fun ((a, j), (z₁, z₂)) => D.binFinish a j z₁ z₂)
    (encProd (encProd encA encJ) (encProd encGaussianInt encGaussianInt)) encGaussianInt
  /-- `D.dotLen` is computable in polynomial space. -/
  dotLen : ComputableInPolySpace (fun p : α × J => D.dotLen p.1 p.2) (encProd encA encJ) encNat
  /-- `D.dotQL` is computable in polynomial space. -/
  dotQL : ComputableInPolySpace (fun ((a, j), k) => D.dotQL a j k)
    (encProd (encProd encA encJ) encNat) encJ
  /-- `D.dotQR` is computable in polynomial space. -/
  dotQR : ComputableInPolySpace (fun ((a, j), k) => D.dotQR a j k)
    (encProd (encProd encA encJ) encNat) encJ
  /-- `D.dotDiv` is computable in polynomial space. -/
  dotDiv : ComputableInPolySpace (fun p : α × J => D.dotDiv p.1 p.2) (encProd encA encJ) encIntBin

/-- Soundness and resource-bound invariants for a `DotBinDag` against a specification `spec`. -/
structure DotBinDag.Sound {α J : Type} (D : DotBinDag α J) (encJ : J ↪ List Bool)
    (spec : α → J → GaussianInt) (Valid : α → J → Prop) (level : α → J → ℕ)
    (maxDepth jobBits valBits lenBits : α → ℕ) : Prop where
  /-- Every valid job has level at most `maxDepth a`. -/
  level_le : ∀ a j, Valid a j → level a j ≤ maxDepth a
  /-- Every valid job encodes in at most `jobBits a` bits. -/
  job_len : ∀ a j, Valid a j → (encJ j).length ≤ jobBits a
  /-- Every valid job's value has components bounded by `2 ^ valBits a`. -/
  val_bound : ∀ a j, Valid a j → gBound (spec a j) (2 ^ valBits a)
  /-- Leaf nodes return `spec`. -/
  leaf_ok : ∀ a j, Valid a j → D.mode a j = .leaf → D.leafVal a j = spec a j
  /-- Binary nodes query valid strictly lower-level children and combine to `spec`. -/
  bin_ok : ∀ a j, Valid a j → D.mode a j = .bin →
    let q₁ := D.binQ1 a j
    let q₂ := D.binQ2 a j (spec a q₁)
    Valid a q₁ ∧ level a q₁ < level a j ∧
      Valid a q₂ ∧ level a q₂ < level a j ∧
      D.binFinish a j (spec a q₁) (spec a q₂) = spec a j
  /-- Dot-product nodes have length at most `2 ^ lenBits a`, query valid strictly lower-level
  children, and sum-and-divide to `spec`. -/
  dot_ok : ∀ a j, Valid a j → D.mode a j = .dot →
    D.dotLen a j ≤ 2 ^ lenBits a ∧
      (∀ k < D.dotLen a j,
        Valid a (D.dotQL a j k) ∧ level a (D.dotQL a j k) < level a j ∧
        Valid a (D.dotQR a j k) ∧ level a (D.dotQR a j k) < level a j) ∧
      gTdiv (∑ k ∈ range (D.dotLen a j), spec a (D.dotQL a j k) * spec a (D.dotQR a j k))
        (D.dotDiv a j) = spec a j

private def DotBinDag.fresh {J : Type} (j : J) : DagFrame J := ⟨j, 0, 0, 0⟩

private def DotBinDag.body {α J : Type} (D : DotBinDag α J) :
    (DagFrame J × Option GaussianInt) × α → (DagFrame J × DagFrame J) ⊕ GaussianInt
  | ((f, reply), a) =>
    let j := f.job
    let ans := reply.getD 0
    match D.mode a j with
    | .leaf => .inr (D.leafVal a j)
    | .bin =>
      if f.idx = 0 then .inl (⟨j, 1, 0, 0⟩, DotBinDag.fresh (D.binQ1 a j))
      else if f.idx = 1 then .inl (⟨j, 2, 0, ans⟩, DotBinDag.fresh (D.binQ2 a j ans))
      else .inr (D.binFinish a j f.tmp ans)
    | .dot =>
      if f.idx % 2 = 1 then
        .inl (⟨j, f.idx + 1, f.acc, ans⟩, DotBinDag.fresh (D.dotQR a j (f.idx / 2)))
      else
        let acc' := f.acc + f.tmp * ans
        if f.idx / 2 < D.dotLen a j then
          .inl (⟨j, f.idx + 1, acc', 0⟩, DotBinDag.fresh (D.dotQL a j (f.idx / 2)))
        else
          .inr (gTdiv acc' (D.dotDiv a j))

open ComputableInPolyTime in
private theorem DotBinDag.body_polySpace {α J : Type} {D : DotBinDag α J}
    {encA : α ↪ List Bool} {encJ : J ↪ List Bool} (hC : D.Computable encA encJ) :
    ComputableInPolySpace D.body
      (encProd (encProd (encDagFrame J encJ) (encSilentOption encGaussianInt)) encA)
      (encSum (encProd (encDagFrame J encJ) (encDagFrame J encJ)) encGaussianInt) := by
  let encF := encDagFrame J encJ
  let In := (DagFrame J × Option GaussianInt) × α
  let encIn : In ↪ List Bool := encProd (encProd encF (encSilentOption encGaussianInt)) encA
  let pt {γ : Type} {e₂ : γ ↪ List Bool} {f : In → γ} (h : ComputableInPolyTime f encIn e₂) :=
    ComputableInPolySpace.of_polyTime h
  have hf : ComputableInPolyTime (fun x : In => x.1.1) encIn encF := by polytime
  have haj := pt (f := fun x : In => (x.2, x.1.1.job)) (e₂ := encProd encA encJ) (by polytime)
  have hj := encDagFrame_job_polyTime J encJ hf
  have hidx := encDagFrame_idx_polyTime J encJ hf
  have hacc := encDagFrame_acc_polyTime J encJ hf
  have htmp := encDagFrame_tmp_polyTime J encJ hf
  have hans := optionGetDWithInput
    (show ComputableInPolyTime (fun x : In => x.1.2) encIn (encSilentOption encGaussianInt) by
      polytime) (.const 0)
  have h0g : ComputableInPolyTime (fun _ : In => (0 : GaussianInt)) encIn encGaussianInt := .const 0
  have hinl {s : In → DagFrame J} {q : In → J} (hs : ComputableInPolyTime s encIn encF)
      (hq : ComputableInPolySpace q encIn encJ) :=
    (ComputableInPolySpace.of_polyTime (sumInl (encProd encF encF) encGaussianInt)).comp
      ((pt hs).prod ((ComputableInPolySpace.of_polyTime
        (encDagFrame_mk_polyTime J encJ .id' (.const 0) (.const 0) (.const 0))).comp hq))
  have hinr {v : In → GaussianInt} (hv : ComputableInPolySpace v encIn encGaussianInt) :=
    (ComputableInPolySpace.of_polyTime (sumInr (encProd encF encF) encGaussianInt)).comp hv
  have hbin := (pt (hidx.decide_eq' (.const 0))).ite
    (hinl (encDagFrame_mk_polyTime J encJ hj (.const 1) h0g h0g) (hC.binQ1.comp haj))
    ((pt (hidx.decide_eq' (.const 1))).ite
      (hinl (encDagFrame_mk_polyTime J encJ hj (.const 2) h0g hans)
        (hC.binQ2.comp (haj.prod (pt hans))))
      (hinr (hC.binFinish.comp (haj.prod (pt (htmp.prod hans))))))
  have hhalf := binary_div.comp (hidx.prod (.const 2))
  have hsucc := binary_add.comp (hidx.prod (.const 1))
  have hacc' := hacc.gaussianInt_add' (htmp.gaussianInt_mul' hans)
  have hdot := (pt ((binary_mod.comp (hidx.prod (.const 2))).decide_eq' (.const 1))).ite
    (hinl (encDagFrame_mk_polyTime J encJ hj hsucc hacc hans)
      (hC.dotQR.comp (haj.prod (pt hhalf))))
    (((ComputableInPolySpace.of_polyTime binary_lt).comp
        ((pt hhalf).prod (hC.dotLen.comp haj))).ite
      (hinl (encDagFrame_mk_polyTime J encJ hj hsucc hacc' h0g)
        (hC.dotQL.comp (haj.prod (pt hhalf))))
      (hinr ((ComputableInPolySpace.of_polyTime gaussianInt_tdiv).comp
        ((pt hacc').prod (hC.dotDiv.comp haj)))))
  refine (ComputableInPolySpace.finite_cases (tag := fun x : In => D.mode x.2 x.1.1.job)
    (hC.mode.comp haj) (branch := fun | .leaf => _ | .bin => _ | .dot => _)
    fun | .leaf => hinr (hC.leafVal.comp haj) | .bin => hbin | .dot => hdot).congr ?_
  rintro ⟨⟨f, r⟩, a⟩
  cases hm : D.mode a f.job <;> simp [DotBinDag.body, DotBinDag.fresh, hm, gTdiv]

private def DotBinDag.dotSum {α J : Type} (D : DotBinDag α J) (spec : α → J → GaussianInt)
    (a : α) (j : J) (n : ℕ) : GaussianInt :=
  ∑ r ∈ range n, spec a (D.dotQL a j r) * spec a (D.dotQR a j r)

private def DotBinDag.Reach {α J : Type} (D : DotBinDag α J) (spec : α → J → GaussianInt)
    (Valid : α → J → Prop) (a : α) : DagFrame J × Option GaussianInt → Prop
  | (f, reply) =>
    Valid a f.job ∧
      match D.mode a f.job with
      | .leaf => f.idx = 0 ∧ f.acc = 0 ∧ f.tmp = 0 ∧ reply = none
      | .bin =>
        (f.idx = 0 ∧ f.acc = 0 ∧ f.tmp = 0 ∧ reply = none) ∨
        (f.idx = 1 ∧ f.acc = 0 ∧ f.tmp = 0 ∧ reply = some (spec a (D.binQ1 a f.job))) ∨
        (f.idx = 2 ∧ f.acc = 0 ∧ f.tmp = spec a (D.binQ1 a f.job) ∧
          reply = some (spec a (D.binQ2 a f.job (spec a (D.binQ1 a f.job)))))
      | .dot =>
        f.idx ≤ 2 * D.dotLen a f.job ∧
          ((f.idx = 0 ∧ f.acc = 0 ∧ f.tmp = 0 ∧ reply = none) ∨
           (f.idx % 2 = 1 ∧ f.acc = D.dotSum spec a f.job (f.idx / 2) ∧ f.tmp = 0 ∧
             reply = some (spec a (D.dotQL a f.job (f.idx / 2)))) ∨
           (f.idx % 2 = 0 ∧ 0 < f.idx ∧
             f.acc = D.dotSum spec a f.job (f.idx / 2 - 1) ∧
             f.tmp = spec a (D.dotQL a f.job (f.idx / 2 - 1)) ∧
             reply = some (spec a (D.dotQR a f.job (f.idx / 2 - 1)))))

private theorem DotBinDag.reach_fresh {α J : Type} (D : DotBinDag α J)
    (spec : α → J → GaussianInt) (Valid : α → J → Prop) {a : α} {j : J} (hj : Valid a j) :
    D.Reach spec Valid a (DotBinDag.fresh j, none) := by
  refine ⟨hj, ?_⟩
  dsimp only [DotBinDag.fresh]
  cases D.mode a j <;> simp

private def dagFrameCap (jB vB lB : ℕ) : ℕ :=
  2 * jB + 8 * lB + 15 * vB + 40

private theorem DotBinDag.reach_bounds {α J : Type} {D : DotBinDag α J} {encJ : J ↪ List Bool}
    {spec : α → J → GaussianInt} {Valid : α → J → Prop} {level : α → J → ℕ}
    {mD jB vB lB : α → ℕ} (hS : D.Sound encJ spec Valid level mD jB vB lB)
    {a : α} {f : DagFrame J} {reply : Option GaussianInt}
    (hR : D.Reach spec Valid a (f, reply)) :
    (encDagFrame J encJ f).length ≤ dagFrameCap (jB a) (vB a) (lB a) ∧
      (encSilentOption encGaussianInt reply).length ≤ 3 * vB a + 8 ∧
      f.idx ≤ 2 * 2 ^ lB a + 2 := by
  obtain ⟨hv, hst⟩ := hR
  have hsum_bd (hm : D.mode a f.job = .dot) {n : ℕ} (hn : n ≤ D.dotLen a f.job) :
      gBound (D.dotSum spec a f.job n) (2 ^ (lB a + (vB a + vB a + 1))) := by
    obtain ⟨hlen, hch, _⟩ := hS.dot_ok a f.job hv hm
    refine gBound_sum_pow (range n) _ (by rw [card_range]; exact hn.trans hlen) fun r hr => ?_
    obtain ⟨hL, _, hR', _⟩ := hch r ((mem_range.mp hr).trans_le hn)
    exact gBound_mul_pow (hS.val_bound a _ hL) (hS.val_bound a _ hR')
  have hcomp : f.idx ≤ 2 * 2 ^ lB a + 2 ∧
      gBound f.acc (2 ^ (lB a + (vB a + vB a + 1))) ∧
      gBound f.tmp (2 ^ vB a) ∧ (∀ z ∈ reply, gBound z (2 ^ vB a)) := by
    cases hm : D.mode a f.job <;> rw [hm] at hst
    · obtain ⟨h1, h2, h3, h4⟩ := hst
      simp [h1, h2, h3, h4, gBound_zero]
    · obtain ⟨hq1, _, hq2, _, _⟩ := hS.bin_ok a f.job hv hm
      rcases hst with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · simp [h1, h2, h3, h4, gBound_zero]
      · simp [h1, h2, h3, h4, gBound_zero, hS.val_bound a _ hq1]
      · simp [h1, h2, h3, h4, gBound_zero, hS.val_bound a _ hq1, hS.val_bound a _ hq2]
    · obtain ⟨hlen, hch, _⟩ := hS.dot_ok a f.job hv hm
      obtain ⟨hidx, hcases⟩ := hst
      refine ⟨by omega, ?_⟩
      rcases hcases with ⟨_, h2, h3, h4⟩ | ⟨hmod, h2, h3, h4⟩ | ⟨hmod, hpos, h2, h3, h4⟩
      · simp [h2, h3, h4, gBound_zero]
      · have hk : f.idx / 2 < D.dotLen a f.job := by omega
        obtain ⟨hL, _, _, _⟩ := hch (f.idx / 2) hk
        simp [h2, h3, h4, gBound_zero, hsum_bd hm hk.le, hS.val_bound a _ hL]
      · have hk : f.idx / 2 - 1 < D.dotLen a f.job := by omega
        obtain ⟨hL, _, hR', _⟩ := hch (f.idx / 2 - 1) hk
        simp [h2, h3, h4, hsum_bd hm hk.le, hS.val_bound a _ hL, hS.val_bound a _ hR']
  obtain ⟨hidx, hacc, htmp, hrep⟩ := hcomp
  have hjlen := hS.job_len a f.job hv
  have hilen : (encNat f.idx).length ≤ lB a + 3 := by
    refine length_encNat_le_of_le_two_pow (hidx.trans ?_)
    have : 1 ≤ 2 ^ lB a := Nat.one_le_two_pow
    rw [pow_add]; omega
  have halen := length_encG_le hacc
  have htlen := length_encG_le htmp
  have hrlen : (encSilentOption encGaussianInt reply).length ≤ 3 * vB a + 8 := by
    cases reply with
    | none => simp [encSilentOption_none]
    | some z =>
      have := length_encG_le (hrep z (by simp))
      simp only [encSilentOption_some, List.length_cons]; omega
  refine ⟨?_, hrlen, hidx⟩
  enc_len [encDagFrame_apply, encDagFrameFields, dagFrameCap]

private theorem DotBinDag.step_dot {α J : Type} {D : DotBinDag α J} {encJ : J ↪ List Bool}
    {spec : α → J → GaussianInt} {Valid : α → J → Prop} {level : α → J → ℕ}
    {mD jB vB lB : α → ℕ} (hS : D.Sound encJ spec Valid level mD jB vB lB)
    {a : α} {f : DagFrame J} {reply : Option GaussianInt}
    (hR : D.Reach spec Valid a (f, reply)) (hm : D.mode a f.job = .dot) :
    match D.body ((f, reply), a) with
    | .inl (saved, child) =>
      D.Reach spec Valid a (child, none) ∧
      D.Reach spec Valid a (saved, some (spec a child.job)) ∧
      saved.job = f.job ∧ saved.idx = f.idx + 1 ∧ level a child.job < level a f.job
    | .inr v => v = spec a f.job := by
  obtain ⟨hv, hst⟩ := hR
  rw [hm] at hst
  obtain ⟨hidx, hcases⟩ := hst
  obtain ⟨_, hch, hfin⟩ := hS.dot_ok a f.job hv hm
  dsimp only [DotBinDag.body]
  rw [hm]
  dsimp only
  rcases hcases with ⟨h0, ha, ht, hr⟩ | ⟨hmod, ha, ht, hr⟩ | ⟨hmod, hpos, ha, ht, hr⟩
  · simp only [h0, ha, ht, hr, Option.getD_none, Nat.zero_mod, Nat.zero_ne_one, ↓reduceIte,
      mul_zero, add_zero, Nat.zero_div]
    split_ifs with hlt
    · obtain ⟨hL, hlL, _, _⟩ := hch 0 hlt
      refine ⟨D.reach_fresh spec Valid hL, ⟨hv, ?_⟩, rfl, rfl, hlL⟩
      dsimp only; rw [hm]
      exact ⟨by omega, .inr (.inl (by simp [DotBinDag.dotSum, DotBinDag.fresh]))⟩
    · have hN0 : D.dotLen a f.job = 0 := by omega
      simpa [hN0] using hfin
  · obtain ⟨_, _, hR', hlR⟩ := hch (f.idx / 2) (by omega)
    simp only [hmod, ↓reduceIte, hr, Option.getD_some, true_and]
    refine ⟨D.reach_fresh spec Valid hR', ⟨hv, ?_⟩, hlR⟩
    dsimp only; rw [hm]
    refine ⟨by omega, .inr (.inr ⟨by omega, by omega, ?_, ?_, ?_⟩)⟩ <;>
      simp only [DotBinDag.fresh, show (f.idx + 1) / 2 - 1 = f.idx / 2 by omega, ha]
  · have hacc_eq : f.acc + f.tmp * reply.getD 0 = D.dotSum spec a f.job (f.idx / 2) := by
      rw [ha, ht, hr, Option.getD_some, DotBinDag.dotSum, DotBinDag.dotSum]
      conv_rhs => rw [show f.idx / 2 = (f.idx / 2 - 1) + 1 by omega, sum_range_succ]
    simp only [hmod, Nat.zero_ne_one, ↓reduceIte, hacc_eq]
    split_ifs with hlt
    · obtain ⟨hL, hlL, _, _⟩ := hch (f.idx / 2) hlt
      refine ⟨D.reach_fresh spec Valid hL, ⟨hv, ?_⟩, rfl, rfl, hlL⟩
      dsimp only; rw [hm]
      refine ⟨by omega, .inr (.inl ⟨by omega, ?_, rfl, ?_⟩)⟩ <;>
        simp only [DotBinDag.fresh, show (f.idx + 1) / 2 = f.idx / 2 by omega]
    · rw [show f.idx / 2 = D.dotLen a f.job by omega]
      exact hfin

private theorem DotBinDag.step_ok {α J : Type} {D : DotBinDag α J} {encJ : J ↪ List Bool}
    {spec : α → J → GaussianInt} {Valid : α → J → Prop} {level : α → J → ℕ}
    {mD jB vB lB : α → ℕ} (hS : D.Sound encJ spec Valid level mD jB vB lB)
    {a : α} {f : DagFrame J} {reply : Option GaussianInt}
    (hR : D.Reach spec Valid a (f, reply)) :
    match D.body ((f, reply), a) with
    | .inl (saved, child) =>
      D.Reach spec Valid a (child, none) ∧
      D.Reach spec Valid a (saved, some (spec a child.job)) ∧
      saved.job = f.job ∧ saved.idx = f.idx + 1 ∧ level a child.job < level a f.job
    | .inr v => v = spec a f.job := by
  cases hm : D.mode a f.job with
  | leaf =>
    simp only [DotBinDag.body, hm]
    exact hS.leaf_ok a f.job hR.1 hm
  | bin =>
    obtain ⟨hv, hst⟩ := hR
    rw [hm] at hst
    obtain ⟨hq1, hl1, hq2, hl2, hfin⟩ := hS.bin_ok a f.job hv hm
    dsimp only [DotBinDag.body]
    rw [hm]
    rcases hst with ⟨h0, _, _, _⟩ | ⟨h1, _, _, hr⟩ | ⟨h2, _, ht, hr⟩
    · simp only [h0, ↓reduceIte, true_and]
      refine ⟨D.reach_fresh spec Valid hq1, ⟨hv, ?_⟩, hl1⟩
      dsimp only; rw [hm]; exact .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)
    · simp only [h1, one_ne_zero, ↓reduceIte, hr, Option.getD_some, true_and]
      refine ⟨D.reach_fresh spec Valid hq2, ⟨hv, ?_⟩, hl2⟩
      dsimp only; rw [hm]; exact .inr (.inr ⟨rfl, rfl, rfl, rfl⟩)
    · simp only [h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, ht, hr,
        Option.getD_some]
      exact hfin
  | dot => exact D.step_dot hS hR hm

private theorem DotBinDag.rec_inSpace {α J : Type} {D : DotBinDag α J}
    {encA : α ↪ List Bool} {encJ : J ↪ List Bool}
    {spec : α → J → GaussianInt} {Valid : α → J → Prop} {level : α → J → ℕ}
    {mD jB vB lB : α → ℕ} {root : J} {Tb : (DagFrame J × Option GaussianInt) × α → ℕ}
    {cb db : ℕ} (hS : D.Sound encJ spec Valid level mD jB vB lB)
    (hbody : ComputableInSpaceWithOutput D.body
      (encProd (encProd (encDagFrame J encJ) (encSilentOption encGaussianInt)) encA)
      (encSum (encProd (encDagFrame J encJ) (encDagFrame J encJ)) encGaussianInt) Tb)
    (hTb_le : ∀ x, Tb x ≤ cb *
      ((encProd (encProd (encDagFrame J encJ) (encSilentOption encGaussianInt)) encA x).length +
        1) ^ db)
    (hroot : ∀ a, Valid a root) :
    let F a := dagFrameCap (jB a) (vB a) (lB a)
    let M a := cb * (4 * F a + 6 * vB a + (encA a).length + 20 + 1) ^ db
    ComputableInSpaceWithOutput (fun a => spec a root) encA encGaussianInt
      (fun a => 0 + (mD a * (F a + 1) + M a) + Nat.log2 (encA a).length) := by
  intro F M
  let stride (a : α) := 2 * 2 ^ lB a + 3
  let rank (a : α) (c : DagFrame J × Option GaussianInt) :=
    level a c.1.job * stride a + (2 * 2 ^ lB a + 2 - c.1.idx)
  let need (a : α) (c : DagFrame J × Option GaussianInt) :=
    level a c.1.job * (F a + 1) + M a
  refine ComputableInSpaceWithOutput.recWith (B := fun a => mD a * (F a + 1) + M a)
    (fun a c => spec a c.1.job) rank need (D.Reach spec Valid)
    (.constZero (DotBinDag.fresh root)) hbody
    (fun a => D.reach_fresh spec Valid (hroot a)) ?_ ?_ ?_ ?_ ?_
  · rintro a ⟨f, r⟩ saved child hR hb
    have hs := D.step_ok hS hR
    rw [hb] at hs
    obtain ⟨hRc, hRs, hsj, hsi, hlt⟩ := hs
    obtain ⟨_, _, hidx_s⟩ := D.reach_bounds hS hRs
    refine ⟨hRc, hRs, ?_, ?_, by simp [hsj]⟩
    · have hmul := Nat.mul_le_mul_right (stride a) hlt
      dsimp only [rank, stride] at hmul ⊢
      rw [Nat.succ_mul] at hmul
      omega
    · dsimp only [rank]
      rw [hsj, hsi]
      omega
  · rintro a ⟨f, r⟩ saved child hR hb
    have hs := D.step_ok hS hR
    rw [hb] at hs
    obtain ⟨_, hRs, hsj, _, hlt⟩ := hs
    obtain ⟨hslen, _, _⟩ := D.reach_bounds hS hRs
    refine ⟨?_, ?_⟩
    · have hmul := Nat.mul_le_mul_right (F a + 1) hlt
      dsimp only [need, F] at hmul ⊢
      rw [Nat.succ_mul] at hmul
      omega
    · dsimp only [need]
      rw [hsj]
  · rintro a ⟨f, r⟩ v hR hb
    have hs := D.step_ok hS hR
    rw [hb] at hs
    exact hs.symm
  · rintro a ⟨f, r⟩ hR
    obtain ⟨hfl, hrl, _⟩ := D.reach_bounds hS hR
    have hin : (encProd (encProd (encDagFrame J encJ) (encSilentOption encGaussianInt)) encA
        ((f, r), a)).length ≤ 4 * F a + 6 * vB a + (encA a).length + 20 := by
      enc_len [F]
    exact (hTb_le _).trans ((Nat.mul_le_mul_left cb
      (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) db)).trans (Nat.le_add_left _ _))
  · exact fun a => Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (hS.level_le a root (hroot a))) (M a)

/-- Evaluate the root of a sound, polynomial-space-computable `DotBinDag` in deterministic
polynomial space when depth, job bit-length, value bit-length, and log loop length are polynomially
bounded. -/
theorem DotBinDag.computableInPolySpace {α J : Type} {D : DotBinDag α J}
    {encA : α ↪ List Bool} {encJ : J ↪ List Bool}
    {spec : α → J → GaussianInt} {Valid : α → J → Prop} {level : α → J → ℕ}
    {mD jB vB lB : α → ℕ} {root : J}
    (hC : D.Computable encA encJ) (hS : D.Sound encJ spec Valid level mD jB vB lB)
    (hmD : PolyBounded (fun a => (encA a).length) mD)
    (hjB : PolyBounded (fun a => (encA a).length) jB)
    (hvB : PolyBounded (fun a => (encA a).length) vB)
    (hlB : PolyBounded (fun a => (encA a).length) lB)
    (hroot : ∀ a, Valid a root) :
    ComputableInPolySpace (fun a => spec a root) encA encGaussianInt := by
  obtain ⟨Tb, hTb, hbody⟩ := (D.body_polySpace hC).exists_inSpace
  obtain ⟨cb, db, hTb_le⟩ := hTb.exists_le
  have hlog : PolyBounded (fun a => (encA a).length) (fun a => Nat.log2 (encA a).length) :=
    PolyBounded.self.mono fun _ => Nat.log2_le_self _
  have hF : PolyBounded (fun a => (encA a).length)
      (fun a => dagFrameCap (jB a) (vB a) (lB a)) := by
    dsimp only [dagFrameCap]
    growth_poly
  have hM : PolyBounded (fun a => (encA a).length)
      (fun a => cb * (4 * dagFrameCap (jB a) (vB a) (lB a) + 6 * vB a +
        (encA a).length + 20 + 1) ^ db) := by
    growth_poly
  exact .of_inSpace (by growth_poly) (D.rec_inSpace hS hbody hTb_le hroot)

end DotBinDag

end Cslib.Quantum.FixedPointMMWU.Internal
