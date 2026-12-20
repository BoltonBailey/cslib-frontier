/-
Copyright (c) 2026 Nissan Hajaj, Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
public import CslibFrontier.Computability.Circuit.Boolean.KhrapchenkoDepth
public import CslibFrontier.Computability.Circuit.Formula.Composition
public import CslibFrontier.Computability.Circuit.KarchmerWigdersonComposition
public import CslibFrontier.Computability.Complexity.Classes.P.Slices
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.CompleteRows

/-!
# Iterated block composition, multiplicative Khrapchenko bounds, and the KRW separation bridge

This module develops iterated block composition of Boolean functions, formulas, and
Karchmer–Wigderson protocols, proves unconditional multiplicative Khrapchenko lower bounds under
block composition, derives Shannon's counting lower bound for De Morgan formula depth, constructs
an explicit polynomial-time iterated truth-table evaluator `krwLang ∈ P encBits` on canonical
multi-tape Turing machines, and formalizes the Karchmer–Raz–Wigderson conditional separation
`WeakKRWConjecture → ∃ L ∈ P encBits, L ∉ NC 1` [KarchmerRazWigderson1995].

The **KRW conjecture** (`KRWConjecture`) and its multiplicative-slack variant (`WeakKRWConjecture`)
are stated strictly for **surjective** (non-constant) Boolean functions `f` and `g`, since
composing a constant outer function with a hard inner function collapses the composed depth to `0`.
Both conjectures remain open and are stated only as hypotheses; only the unconditional composition
bounds, Shannon depth bound, polynomial-time uniformity, and conditional separation implication are
proved here.

## Main definitions

* `Cslib.BooleanFunction.iterBlockCompose`: `k`-fold iterated block composition `f^{⋄ k}` on
  `m ^ k` bits.
* `Cslib.Circuits.Formula.iterBlockCompose`: matching syntactic `k`-fold iterated block composition
  of formulas over any signature.
* `Cslib.Circuits.Boolean.tableFn`, `Cslib.Circuits.Boolean.tableOfFn`: explicit truth-table
  evaluation and encoding via most-significant-first binary indexing (`BitString.binaryValue`).
* `Cslib.Circuits.Boolean.krwBlockSize`, `Cslib.Circuits.Boolean.krwDepthParam`: explicit input
  schedule `m(n) = ⌊log₂(n / 2)⌋` and `k(n) = ⌊m(n) / (⌈log₂ m(n)⌉ + 1)⌋` satisfying
  `2 ^ m(n) + m(n) ^ k(n) ≤ n` for all `n ≥ 2`.
* `Cslib.Circuits.Boolean.krwSlice`, `Cslib.Circuits.Boolean.krwLang`: the explicit Boolean family
  and language evaluating `k(n)`-fold iterated composition of an `m(n)`-bit truth table.
* `Cslib.Circuits.Boolean.KRWConjecture`, `Cslib.Circuits.Boolean.WeakKRWConjecture`: additive and
  multiplicative-slack formulations of the Karchmer–Raz–Wigderson formula-depth composition
  conjecture for non-constant (`Function.Surjective`) Boolean functions.

## Main results

* `Cslib.BooleanFunction.monotone_iterBlockCompose`,
  `Cslib.BooleanFunction.surjective_blockCompose`,
  `Cslib.BooleanFunction.surjective_iterBlockCompose`: monotonicity and non-constancy preservation.
* `Cslib.Circuits.Boolean.formulaDepth_iterBlockCompose_le`,
  `Cslib.Circuits.Boolean.formulaSize_iterBlockCompose_le`,
  `Cslib.Circuits.Boolean.exists_kwProtocol_iterBlockCompose`: unconditional iterated depth,
  leaf-size, and KW-protocol upper bounds.
* `Cslib.Circuits.Formula.sq_card_hammingEdges_blockCompose`,
  `Cslib.Circuits.Boolean.sq_card_hammingEdges_blockCompose`: unconditional exact multiplicative
  Khrapchenko composition for balanced inner separating sets (`#A₂ = #B₂`).
* `Cslib.Circuits.Formula.mul_le_leafSize_blockCompose`,
  `Cslib.Circuits.Formula.mul_le_leafSize_blockCompose_of_monotone`: unconditional degree-based
  multiplicative Khrapchenko composition (general and monotone).
* `Cslib.Circuits.Boolean.pow_mul_le_formulaSize_iterBlockCompose_threshold`,
  `Cslib.Circuits.Boolean.pow_sq_le_formulaSize_iterBlockCompose_majority`,
  `Cslib.Circuits.Boolean.formulaDepth_iterBlockCompose_parity_two_pow`: unconditional iterated
  threshold, odd-majority (e.g. `4 ^ k` leaves and `2 * k` depth for `majority 3` on `3 ^ k`
  bits), and exact two-power parity bounds.
* `Cslib.Circuits.Boolean.exists_hard_function_formulaDepth`: unconditional Shannon counting bound
  `m ≤ formulaDepth f + ⌈log₂ (3 * m)⌉` for all sufficiently large `m`.
* `Cslib.Circuits.Boolean.formulaDepth_iterBlockCompose_le_krwSlice`: unconditional restriction
  reduction `formulaDepth (iterBlockCompose f (krwDepthParam n)) ≤ formulaDepth (krwSlice n)`.
* `Cslib.Circuits.Boolean.krwLang_mem_P`: machine-checked multi-tape Turing machine polynomial-time
  membership `(krwLang : Set (List Bool)) ∈ P encBits`.
* `Cslib.Circuits.Boolean.krwLang_notMem_NC_one_of_weakKRW`,
  `Cslib.Circuits.Boolean.exists_mem_P_notMem_NC_one_of_weakKRW`,
  `Cslib.Circuits.Boolean.exists_mem_P_notMem_NC_one_of_KRW`: conditional separation `P ⊄ NC¹`
  (non-uniform `NC 1`) from `WeakKRWConjecture` and `KRWConjecture` [KarchmerRazWigderson1995].

## References

* [M. Karchmer, R. Raz, and A. Wigderson, *Super-Logarithmic Depth Lower Bounds Via the Direct Sum
  in Communication Complexity*][KarchmerRazWigderson1995]
* [V. M. Khrapchenko, *Method of determining lower bounds for the complexity of
  Π-schemes*][Khrapchenko1971b]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib

open Finset Function BitString
open scoped Cslib.Circuits

/-! ### Section 1: Iterated block composition -/

namespace BooleanFunction

/-- The `k`-fold iterated block composition `f^{⋄ k}` of `f : BooleanFunction m` on `m ^ k` bits.
At `k = 0` (`m ^ 0 = 1`), it is the single-bit projection `fun x => x 0`. At `k + 1`
(`m ^ (k + 1) = m ^ k * m` definitionally), it is `(iterBlockCompose f k) ⋄ f`. -/
@[expose] def iterBlockCompose {m : ℕ} (f : BooleanFunction m) :
    (k : ℕ) → BooleanFunction (m ^ k)
  | 0 => fun x => x ⟨0, Nat.zero_lt_one⟩
  | k + 1 => blockCompose (iterBlockCompose f k) f

/-- Base equation for `iterBlockCompose` at `k = 0`. -/
@[simp] theorem iterBlockCompose_zero {m : ℕ} (f : BooleanFunction m) (x : BitString (m ^ 0)) :
    iterBlockCompose f 0 x = x ⟨0, Nat.zero_lt_one⟩ :=
  rfl

/-- Step equation for `iterBlockCompose` at `k + 1`. -/
@[simp] theorem iterBlockCompose_succ {m : ℕ} (f : BooleanFunction m) (k : ℕ) :
    iterBlockCompose f (k + 1) = blockCompose (iterBlockCompose f k) f :=
  rfl

/-- Iterated block composition preserves monotonicity. -/
theorem monotone_iterBlockCompose {m : ℕ} {f : BooleanFunction m} (hf : Monotone f) :
    ∀ k : ℕ, Monotone (iterBlockCompose f k)
  | 0 => fun _ _ hxy => hxy ⟨0, Nat.zero_lt_one⟩
  | k + 1 => monotone_blockCompose (monotone_iterBlockCompose hf k) hf

/-- Block composition of two surjective (non-constant) Boolean functions is surjective. -/
theorem surjective_blockCompose {m k : ℕ} {f : BooleanFunction m} {g : BooleanFunction k}
    (hf : Surjective f) (hg : Surjective g) : Surjective (f ⋄ g) := fun b => by
  obtain ⟨u, hu⟩ := hg true
  obtain ⟨v, hv⟩ := hg false
  obtain ⟨a, rfl⟩ := hf b
  refine ⟨blocksEquiv.symm fun i => if a i then u else v, ?_⟩
  rw [blockCompose_apply, block_blocksEquiv_symm]
  congr 1 with i
  cases a i <;> simp [hu, hv]

/-- Iterated block composition of a surjective (non-constant) Boolean function is surjective for
every `k : ℕ`. -/
theorem surjective_iterBlockCompose {m : ℕ} {f : BooleanFunction m} (hf : Surjective f) :
    ∀ k : ℕ, Surjective (iterBlockCompose f k)
  | 0 => fun b => ⟨fun _ => b, rfl⟩
  | k + 1 => surjective_blockCompose (surjective_iterBlockCompose hf k) hf

/-- Block composition of `parity m` and `parity k` is `parity (m * k)`. -/
theorem blockCompose_parity (m k : ℕ) : parity m ⋄ parity k = parity (m * k) := funext fun x => by
  change parityOn univ (fun i : Fin m => parityOn univ (block x i)) = parityOn univ x
  simp only [parityOn_eq_sum, block_apply, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv _ x fun _ => rfl

/-- Iterated block composition of `parity m` is `parity (m ^ k)`. -/
theorem iterBlockCompose_parity_eq (m : ℕ) :
    ∀ k : ℕ, iterBlockCompose (parity m) k = parity (m ^ k)
  | 0 => funext fun x => by
      let x' : BitString 1 := x
      change x' ⟨0, Nat.zero_lt_one⟩ = parityOn univ x'
      rw [parityOn_eq_sum]
      exact (Fin.sum_univ_one x').symm
  | k + 1 => by
      change iterBlockCompose (parity m) k ⋄ parity m = parity (m ^ k * m)
      rw [iterBlockCompose_parity_eq m k, blockCompose_parity]

/-- Every surjective Boolean function admits a sensitive coordinate: an input `a` and index
`j₀` where setting bit `j₀` to `true` vs `false` produces distinct outputs. -/
theorem exists_sensitive_coord_of_surjective {m : ℕ} {f : BooleanFunction m}
    (hf : Surjective f) :
    ∃ (a : BitString m) (j₀ : Fin m), f (update a j₀ true) ≠ f (update a j₀ false) := by
  suffices ∀ k (x y : BitString m), hammingDist x y = k → f x ≠ f y →
      ∃ a j₀, f (update a j₀ true) ≠ f (update a j₀ false) by
    obtain ⟨x, hx⟩ := hf true
    obtain ⟨y, hy⟩ := hf false
    exact this _ x y rfl (by simp [hx, hy])
  intro k
  induction k with
  | zero =>
      intro x y h hne
      exact (hne (congrArg f (hammingDist_eq_zero.1 h))).elim
  | succ k ih =>
      intro x y h hne
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.1 fun hxy => hne (congrArg f hxy)
      by_cases hfx : f x = f (update x i (y i))
      · refine ih (update x i (y i)) y ?_ (hfx ▸ hne)
        have hup := hammingDist_update_update x y i (y i) (y i)
        rw [update_eq_self] at hup
        simp only [hi, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero] at hup
        omega
      · refine ⟨x, i, ?_⟩
        have hfx' : f (update x i (x i)) ≠ f (update x i (y i)) := by rwa [update_eq_self]
        cases hxi : x i <;> cases hyi : y i <;> simp only [hxi, hyi] at hfx' hi <;>
          first | exact (hi rfl).elim | exact hfx' | exact hfx'.symm

end BooleanFunction

namespace Circuits

open BooleanFunction

namespace Formula

universe v

variable {σ : Signature.{v}} {m : ℕ}

/-- Syntactic `k`-fold iterated block composition of a formula `F : Formula σ m`. -/
def iterBlockCompose (F : Formula σ m) : (k : ℕ) → Formula σ (m ^ k)
  | 0 => input ⟨0, Nat.zero_lt_one⟩
  | k + 1 => (iterBlockCompose F k).blockCompose F

/-- Base equation for `Formula.iterBlockCompose`. -/
@[simp] theorem iterBlockCompose_zero (F : Formula σ m) :
    F.iterBlockCompose 0 = input ⟨0, Nat.zero_lt_one⟩ := by
  conv_lhs => unfold iterBlockCompose
  rfl

/-- Step equation for `Formula.iterBlockCompose`. -/
@[simp] theorem iterBlockCompose_succ (F : Formula σ m) (k : ℕ) :
    F.iterBlockCompose (k + 1) = (F.iterBlockCompose k).blockCompose F := by
  conv_lhs => unfold iterBlockCompose

/-- Iterated block composition of a formula computing `f` computes
`BooleanFunction.iterBlockCompose f k`. -/
theorem Computes.iterBlockCompose {I : Interpretation σ Bool} {F : Formula σ m}
    {f : BooleanFunction m} (hF : F.Computes I f) :
    ∀ k : ℕ, (F.iterBlockCompose k).Computes I (BooleanFunction.iterBlockCompose f k)
  | 0 => fun _ => rfl
  | k + 1 => (hF.iterBlockCompose k).blockCompose hF

/-- The leaf size of `F.iterBlockCompose k` is `F.leafSize ^ k`. -/
@[simp] theorem leafSize_iterBlockCompose (F : Formula σ m) :
    ∀ k : ℕ, (F.iterBlockCompose k).leafSize = F.leafSize ^ k
  | 0 => by simp [iterBlockCompose_zero]
  | k + 1 => by
      change ((F.iterBlockCompose k).blockCompose F).leafSize = F.leafSize ^ (k + 1)
      rw [leafSize_blockCompose, leafSize_iterBlockCompose, pow_succ]

/-- The weighted depth of `F.iterBlockCompose k` is at most `k * F.depthWith cost`. -/
theorem depthWith_iterBlockCompose_le (cost : σ.Op → ℕ) (F : Formula σ m) :
    ∀ k : ℕ, (F.iterBlockCompose k).depthWith cost ≤ k * F.depthWith cost
  | 0 => by simp [iterBlockCompose_zero]
  | k + 1 => by
      rw [iterBlockCompose_succ, Nat.succ_mul]
      exact (depthWith_blockCompose_le cost _ F).trans
        (Nat.add_le_add_right (depthWith_iterBlockCompose_le cost F k) _)

end Formula

namespace Boolean

/-- Unconditional De Morgan formula-depth upper bound for `k`-fold iterated block composition. -/
theorem formulaDepth_iterBlockCompose_le {m : ℕ} (f : BooleanFunction m) (k : ℕ) :
    formulaDepth (iterBlockCompose f k) ≤ k * formulaDepth f := by
  obtain ⟨F, hF, hdF⟩ := exists_computes_depthWith_eq_formulaDepth f
  exact (formulaDepth_le (hF.iterBlockCompose k)).trans
    ((Formula.depthWith_iterBlockCompose_le binaryCost F k).trans_eq (by rw [hdF]))

/-- Unconditional De Morgan formula leaf-size upper bound for `k`-fold iterated block
composition. -/
theorem formulaSize_iterBlockCompose_le {m : ℕ} (f : BooleanFunction m) (k : ℕ) :
    formulaSize (iterBlockCompose f k) ≤ formulaSize f ^ k := by
  obtain ⟨F, hF, hsF⟩ := exists_computes_leafSize_eq f
  exact (formulaSize_le (hF.iterBlockCompose k)).trans_eq
    (by rw [Formula.leafSize_iterBlockCompose, hsF])

/-- Unconditional Karchmer–Wigderson protocol composition for `k`-fold iterated block
composition. -/
theorem exists_kwProtocol_iterBlockCompose {m : ℕ} {f : BooleanFunction m}
    {p : Communication.KWProtocol (Fin m)}
    (hp : p.Solves Communication.DiffersAt {x | f x = true} {y | f y = false}) :
    ∀ k : ℕ, ∃ r : Communication.KWProtocol (Fin (m ^ k)),
      r.Solves Communication.DiffersAt
        {x | iterBlockCompose f k x = true} {y | iterBlockCompose f k y = false} ∧
      r.depth ≤ k * p.depth
  | 0 => ⟨.output ⟨0, Nat.zero_lt_one⟩,
      fun _ hx _ hy => by
        simp only [Communication.Protocol.run_output, Communication.differsAt_iff]
        exact ne_of_eq_of_ne hx (ne_of_ne_of_eq (by decide) hy.symm),
      by simp⟩
  | k + 1 => by
      obtain ⟨r, hr, hdr⟩ := exists_kwProtocol_iterBlockCompose hp k
      obtain ⟨r', hr', hdr'⟩ := exists_kwProtocol_comp hr hp
      refine ⟨r', hr', hdr'.trans ?_⟩
      rw [Nat.succ_mul]
      omega

/-- Exact De Morgan formula depth of iterated two-power parity:
`formulaDepth (iterBlockCompose (parity (2 ^ r)) k) = 2 * r * k`. -/
theorem formulaDepth_iterBlockCompose_parity_two_pow (r k : ℕ) :
    formulaDepth (iterBlockCompose (parity (2 ^ r)) k) = 2 * r * k := by
  rw [iterBlockCompose_parity_eq, ← pow_mul, formulaDepth_parity_two_pow]
  ring

end Boolean

/-! ### Section 2: Unconditional multiplicative Khrapchenko block-composition bounds -/

section KhrapchenkoComposition

variable {m k : ℕ}

/-- Lifted separating set in `BitString (m * k)`: inputs whose blocks lie in `A₂ ∪ B₂` and whose
block-membership indicator in `A₂` belongs to `S₁`. -/
private def liftSepSet (S₁ : Finset (BitString m)) (A₂ B₂ : Finset (BitString k)) :
    Finset (BitString (m * k)) :=
  univ.filter fun x =>
    (∀ i : Fin m, block x i ∈ A₂ ∨ block x i ∈ B₂) ∧
    (fun i : Fin m => decide (block x i ∈ A₂)) ∈ S₁

private theorem mem_liftSepSet {S₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    {x : BitString (m * k)} :
    x ∈ liftSepSet S₁ A₂ B₂ ↔
      (∀ i : Fin m, block x i ∈ A₂ ∨ block x i ∈ B₂) ∧
      (fun i : Fin m => decide (block x i ∈ A₂)) ∈ S₁ := by
  simp only [liftSepSet, mem_filter, mem_univ, true_and]

private theorem disjoint_of_eval {n : ℕ} {g : BooleanFunction n} {A B : Finset (BitString n)}
    (hA : ∀ u ∈ A, g u = true) (hB : ∀ v ∈ B, g v = false) : Disjoint A B :=
  Finset.disjoint_left.2 fun u huA huB => Bool.noConfusion ((hA u huA).symm.trans (hB u huB))

private theorem decide_mem_of_mem_ite {A₂ B₂ : Finset (BitString k)} (hdisj : Disjoint A₂ B₂)
    {b : Bool} {u : BitString k} (hu : u ∈ if b then A₂ else B₂) : decide (u ∈ A₂) = b := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu
  · exact decide_eq_false (Finset.disjoint_right.1 hdisj hu)
  · exact decide_eq_true hu

private theorem eval_blockCompose_of_mem_liftSepSet {f : BooleanFunction m} {g : BooleanFunction k}
    {S₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)} {c : Bool}
    (hS₁ : ∀ a ∈ S₁, f a = c) (hA₂ : ∀ u ∈ A₂, g u = true) (hB₂ : ∀ v ∈ B₂, g v = false)
    {x : BitString (m * k)} (hx : x ∈ liftSepSet S₁ A₂ B₂) :
    (f ⋄ g) x = c := by
  obtain ⟨hmem, hind⟩ := mem_liftSepSet.1 hx
  rw [blockCompose_apply, ← hS₁ _ hind]
  congr 1 with i
  by_cases hi : block x i ∈ A₂
  · simp [hi, hA₂ _ hi]
  · simp [hi, hB₂ _ ((hmem i).resolve_left hi)]

private theorem hammingDist_eq_sum_block (x y : BitString (m * k)) :
    hammingDist x y = ∑ i : Fin m, hammingDist (block x i) (block y i) := by
  simp only [hammingDist, card_filter]
  simp only [block_apply]
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin m × Fin k => if x (finProdFinEquiv p) ≠ y (finProdFinEquiv p) then 1 else 0)
    (fun q => if x q ≠ y q then 1 else 0) fun _ => rfl).symm

private theorem hammingDist_update_block (x : BitString (m * k)) (i : Fin m) (w : BitString k) :
    hammingDist x (blocksEquiv.symm (update (block x) i w)) = hammingDist (block x i) w := by
  rw [hammingDist_eq_sum_block, Finset.sum_eq_single i]
  · simp [block_blocksEquiv_symm]
  · intro j _ hj
    simp [block_blocksEquiv_symm, hj]
  · simp

/-- Fiber of `liftSepSet` over a single outer bit string `a : BitString m`. -/
private def liftFiber (A₂ B₂ : Finset (BitString k)) (a : BitString m) :
    Finset (BitString (m * k)) :=
  (Fintype.piFinset fun i : Fin m => if a i then A₂ else B₂).image blocksEquiv.symm

private theorem ind_blocksEquiv_symm {A₂ B₂ : Finset (BitString k)} (hdisj : Disjoint A₂ B₂)
    {a : BitString m} {z : Fin m → BitString k}
    (hz : z ∈ Fintype.piFinset fun i : Fin m => if a i then A₂ else B₂) :
    (fun i => decide (block (blocksEquiv.symm z) i ∈ A₂)) = a := funext fun i => by
  rw [block_blocksEquiv_symm]
  exact decide_mem_of_mem_ite hdisj (Fintype.mem_piFinset.1 hz i)

private theorem liftSepSet_eq_biUnion {S₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    (hdisj : Disjoint A₂ B₂) :
    liftSepSet S₁ A₂ B₂ = S₁.biUnion (liftFiber A₂ B₂) := by
  ext x
  simp only [mem_liftSepSet, mem_biUnion, liftFiber, mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hmem, hind⟩
    refine ⟨_, hind, block x, fun i => ?_, blocksEquiv_symm_block x⟩
    by_cases hi : block x i ∈ A₂ <;> simp [hi, (hmem i).resolve_left]
  · rintro ⟨a, ha, z, hz, rfl⟩
    refine ⟨fun i => ?_, ind_blocksEquiv_symm hdisj (Fintype.mem_piFinset.2 hz) ▸ ha⟩
    rw [block_blocksEquiv_symm]
    have hzi := hz i
    cases ha' : a i <;> simp_all

private theorem liftFiber_pairwiseDisjoint {S₁ : Finset (BitString m)}
    {A₂ B₂ : Finset (BitString k)} (hdisj : Disjoint A₂ B₂) :
    (S₁ : Set (BitString m)).PairwiseDisjoint (liftFiber A₂ B₂) := fun a _ a' _ hne =>
  Finset.disjoint_left.2 fun _ hxa hxa' => hne <| by
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hxa
    obtain ⟨z', hz', heq⟩ := mem_image.1 hxa'
    rw [← ind_blocksEquiv_symm hdisj hz, ← heq, ind_blocksEquiv_symm hdisj hz']

private theorem liftSepSet_nonempty {S₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    (hdisj : Disjoint A₂ B₂) (hS₁ : S₁.Nonempty) (hA₂ : A₂.Nonempty) (hB₂ : B₂.Nonempty) :
    (liftSepSet S₁ A₂ B₂).Nonempty := by
  rw [liftSepSet_eq_biUnion hdisj]
  obtain ⟨a, ha⟩ := hS₁
  obtain ⟨u, hu⟩ := hA₂
  obtain ⟨v, hv⟩ := hB₂
  exact ⟨_, mem_biUnion.2 ⟨a, ha, mem_image.2 ⟨fun i => if a i then u else v,
    Fintype.mem_piFinset.2 fun i => by cases a i <;> simp [hu, hv], rfl⟩⟩⟩

private theorem card_liftSepSet_of_card_eq {S₁ : Finset (BitString m)}
    {A₂ B₂ : Finset (BitString k)} (hdisj : Disjoint A₂ B₂) (hcard : #A₂ = #B₂) :
    #(liftSepSet S₁ A₂ B₂) = #S₁ * #A₂ ^ m := by
  rw [liftSepSet_eq_biUnion hdisj, card_biUnion (liftFiber_pairwiseDisjoint hdisj)]
  have hfib (a : BitString m) : #(liftFiber A₂ B₂ a) = #A₂ ^ m := by
    rw [liftFiber, card_image_of_injective _ blocksEquiv.symm.injective, Fintype.card_piFinset]
    calc ∏ i : Fin m, #(if a i then A₂ else B₂)
        = ∏ _i : Fin m, #A₂ := Finset.prod_congr rfl fun i _ => by cases a i <;> simp [hcard]
      _ = #A₂ ^ m := by simp
  simp [hfib]

private theorem card_filter_update_not_eq (T₁ : Finset (BitString m)) (a : BitString m) :
    #{i : Fin m | update a i (!a i) ∈ T₁} = #{b ∈ T₁ | hammingDist a b = 1} := by
  refine Finset.card_bij (fun i _ => update a i (!a i))
    (fun i hi => mem_filter.2 ⟨(mem_filter.1 hi).2,
      hammingDist_update_of_ne (by cases a i <;> decide)⟩)
    (fun i _ j _ hij => ?_) (fun b hb => ?_)
  · by_contra hne
    have := congrFun hij i
    rw [update_self, update_of_ne hne] at this
    cases h : a i <;> simp [h] at this
  · obtain ⟨hbT, hbham⟩ := mem_filter.1 hb
    obtain ⟨i, hi, _⟩ := hammingDist_eq_one_iff.1 hbham
    have heq := update_not_eq_of_hammingDist_le_one hbham.le hi
    exact ⟨i, mem_filter.2 ⟨mem_univ i, heq.symm ▸ hbT⟩, heq⟩

private theorem sum_inner_nbrs_le_card_liftSepSet_nbrs {S₁ T₁ : Finset (BitString m)}
    {A₂ B₂ : Finset (BitString k)} (hdisj : Disjoint A₂ B₂)
    {x : BitString (m * k)} (hx : x ∈ liftSepSet S₁ A₂ B₂)
    {a : BitString m} (ha : ∀ i, decide (block x i ∈ A₂) = a i) :
    ∑ i ∈ univ.filter (fun i : Fin m => update a i (!a i) ∈ T₁),
        #{w ∈ if !a i then A₂ else B₂ | hammingDist (block x i) w = 1} ≤
      #{y ∈ liftSepSet T₁ A₂ B₂ | hammingDist x y = 1} := by
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn
    (fun p => blocksEquiv.symm (update (block x) p.1 p.2)) ?_ ?_
  · rintro ⟨i, w⟩ hp
    simp only [mem_coe, mem_sigma, mem_filter, mem_univ, true_and] at hp ⊢
    obtain ⟨hiT, hwS, hwham⟩ := hp
    have hind : (fun j => decide (block (blocksEquiv.symm (update (block x) i w)) j ∈ A₂)) =
        update a i (!a i) := funext fun j => by
      rw [block_blocksEquiv_symm]
      rcases eq_or_ne j i with rfl | hj
      · rw [update_self, update_self]
        exact decide_mem_of_mem_ite hdisj hwS
      · rw [update_of_ne hj, update_of_ne hj, ha j]
    refine ⟨mem_liftSepSet.2 ⟨fun j => ?_, hind ▸ hiT⟩,
      (hammingDist_update_block x i w).trans hwham⟩
    rw [block_blocksEquiv_symm]
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
      cases h : a j <;> simp only [h, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte] at hwS
      · exact Or.inl hwS
      · exact Or.inr hwS
    · rw [update_of_ne hj]
      exact (mem_liftSepSet.1 hx).1 j
  · rintro ⟨i, w⟩ hp ⟨i', w'⟩ _ heq
    have hupd : update (block x) i w = update (block x) i' w' := blocksEquiv.symm.injective heq
    have hi : i = i' := by
      by_contra hne
      simp only [mem_coe, mem_sigma, mem_filter, mem_univ, true_and] at hp
      have h1 : w = block x i := by
        simpa only [update_self, update_of_ne hne] using congrFun hupd i
      have h2 := decide_mem_of_mem_ite hdisj hp.2.1
      rw [h1, ha i] at h2
      cases h : a i <;> simp only [h, Bool.not_false, Bool.not_true, reduceCtorEq] at h2
    subst hi
    exact Sigma.ext rfl (heq_of_eq (by simpa only [update_self] using congrFun hupd i))

private theorem sum_piFinset_eval {s : Fin m → Finset (BitString k)} {c : ℕ}
    (hs : ∀ j, #(s j) = c) (i : Fin m) (g : BitString k → ℕ) :
    ∑ z ∈ Fintype.piFinset s, g (z i) = (∑ u ∈ s i, g u) * c ^ (m - 1) := by
  have h := Finset.prod_univ_sum s fun j u => if j = i then g u else 1
  simp only [Finset.prod_ite_eq', mem_univ, ↓reduceIte] at h
  rw [← h, ← Finset.mul_prod_erase univ _ (mem_univ i), Finset.prod_congr (g := fun _ => c) rfl
    fun j hj => by simp only [ne_of_mem_erase hj, ↓reduceIte, Finset.sum_const, smul_eq_mul,
      mul_one, hs j]]
  simp only [↓reduceIte, Finset.prod_const, card_erase_of_mem (mem_univ i), Finset.card_univ,
    Fintype.card_fin]

/-- **Exact multiplicative Khrapchenko composition (balanced inner sets).** If `(A₁, B₁)` separates
`f` and `(A₂, B₂)` separates `g` with `#A₂ = #B₂`, then any De Morgan formula computing `f ⋄ g`
satisfies `|E(A₁, B₁)|² · |E(A₂, B₂)|² ≤ L(F) · (|A₁| · |B₁|) · (|A₂| · |B₂|)`
[Khrapchenko1971b], [Jukna2012]. -/
theorem Formula.sq_card_hammingEdges_blockCompose {f : BooleanFunction m} {g : BooleanFunction k}
    {A₁ B₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    (F : Formula Boolean.signature (m * k))
    (hF : F.Computes Boolean.interpretation (f ⋄ g))
    (hA₁ : ∀ a ∈ A₁, f a = true) (hB₁ : ∀ b ∈ B₁, f b = false)
    (hA₂ : ∀ u ∈ A₂, g u = true) (hB₂ : ∀ v ∈ B₂, g v = false)
    (hcard : #A₂ = #B₂) :
    #(hammingEdges A₁ B₁) ^ 2 * #(hammingEdges A₂ B₂) ^ 2 ≤
      F.leafSize * (#A₁ * #B₁) * (#A₂ * #B₂) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hempty : hammingEdges A₁ B₁ = ∅ := Finset.eq_empty_of_forall_notMem fun ⟨_, _⟩ he =>
      (hammingDist_eq_one_iff.1 (mem_hammingEdges.1 he).2.2).elim fun i _ => Fin.elim0 i
    simp [hempty]
  rcases Nat.eq_zero_or_pos #A₂ with hA₂0 | hA₂pos
  · simp [card_eq_zero.1 hA₂0, hammingEdges]
  have hdisj := disjoint_of_eval hA₂ hB₂
  have hedges : #(hammingEdges A₁ B₁) * #(hammingEdges A₂ B₂) * #A₂ ^ (m - 1) ≤
      #(hammingEdges (liftSepSet A₁ A₂ B₂) (liftSepSet B₁ A₂ B₂)) := by
    rw [card_hammingEdges_eq_sum_card_filter A₁ B₁,
      card_hammingEdges_eq_sum_card_filter (liftSepSet A₁ A₂ B₂), liftSepSet_eq_biUnion hdisj,
      sum_biUnion (liftFiber_pairwiseDisjoint hdisj), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [liftFiber, Finset.sum_image (fun _ _ _ _ h => blocksEquiv.symm.injective h)]
    calc _ = ∑ i ∈ univ.filter (fun i : Fin m => update a i (!a i) ∈ B₁),
          #(hammingEdges A₂ B₂) * #A₂ ^ (m - 1) := by
            rw [Finset.sum_const, smul_eq_mul, card_filter_update_not_eq, mul_assoc]
      _ = ∑ i ∈ univ.filter (fun i : Fin m => update a i (!a i) ∈ B₁),
          ∑ z ∈ Fintype.piFinset (fun j : Fin m => if a j then A₂ else B₂),
            #{w ∈ if !a i then A₂ else B₂ | hammingDist (z i) w = 1} :=
            Finset.sum_congr rfl fun i _ => by
              rw [sum_piFinset_eval (c := #A₂)
                (fun j => by cases a j <;> simp only [Bool.false_eq_true, ↓reduceIte, hcard]) i
                (fun u => #{w ∈ if !a i then A₂ else B₂ | hammingDist u w = 1})]
              cases a i <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true,
                ↓reduceIte, ← card_hammingEdges_eq_sum_card_filter]
              rw [card_hammingEdges_comm]
      _ = _ := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun z hz => by
            have hx : blocksEquiv.symm z ∈ liftSepSet A₁ A₂ B₂ :=
              (liftSepSet_eq_biUnion hdisj).symm ▸ mem_biUnion.2 ⟨a, ha, mem_image.2 ⟨z, hz, rfl⟩⟩
            simpa only [block_blocksEquiv_symm] using
              sum_inner_nbrs_le_card_liftSepSet_nbrs (T₁ := B₁) hdisj hx
                (congrFun (ind_blocksEquiv_symm hdisj hz))
  have hbase := F.sq_card_hammingEdges_le
    (A := liftSepSet A₁ A₂ B₂) (B := liftSepSet B₁ A₂ B₂)
    (fun x hx => (hF x).trans (eval_blockCompose_of_mem_liftSepSet hA₁ hA₂ hB₂ hx))
    (fun y hy => (hF y).trans (eval_blockCompose_of_mem_liftSepSet hB₁ hA₂ hB₂ hy))
  rw [card_liftSepSet_of_card_eq (S₁ := A₁) hdisj hcard,
    card_liftSepSet_of_card_eq (S₁ := B₁) hdisj hcard] at hbase
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (pow_pos hA₂pos (m - 1)) 2)
  have h1 := (Nat.pow_le_pow_left hedges 2).trans hbase
  have h2 : #A₂ ^ m = #A₂ ^ (m - 1) * #A₂ := by rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [h2] at h1
  rw [← hcard]
  exact (by ring : _ = _).trans_le (h1.trans_eq (by ring))

/-- Exact multiplicative Khrapchenko composition stated directly on `Boolean.formulaSize`. -/
theorem Boolean.sq_card_hammingEdges_blockCompose {f : BooleanFunction m} {g : BooleanFunction k}
    {A₁ B₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    (hA₁ : ∀ a ∈ A₁, f a = true) (hB₁ : ∀ b ∈ B₁, f b = false)
    (hA₂ : ∀ u ∈ A₂, g u = true) (hB₂ : ∀ v ∈ B₂, g v = false)
    (hcard : #A₂ = #B₂) :
    #(hammingEdges A₁ B₁) ^ 2 * #(hammingEdges A₂ B₂) ^ 2 ≤
      Boolean.formulaSize (f ⋄ g) * (#A₁ * #B₁) * (#A₂ * #B₂) := by
  obtain ⟨F, hF, hsF⟩ := Boolean.exists_computes_leafSize_eq (f ⋄ g)
  exact hsF ▸ F.sq_card_hammingEdges_blockCompose hF hA₁ hB₁ hA₂ hB₂ hcard

/-- Degree lower bound inside `liftSepSet`: lifting neighbor counts across one block-composition
step. -/
private theorem liftSepSet_neighbor_count {S₁ T₁ : Finset (BitString m)}
    {A₂ B₂ : Finset (BitString k)} {s t : ℕ}
    (hdisj : Disjoint A₂ B₂)
    (hdeg₁ : ∀ a ∈ S₁, s ≤ #{b ∈ T₁ | hammingDist a b = 1})
    (hdegA : ∀ a ∈ S₁, ∀ i : Fin m, a i = true → update a i false ∈ T₁ →
      ∀ u ∈ A₂, t ≤ #{v ∈ B₂ | hammingDist u v = 1})
    (hdegB : ∀ a ∈ S₁, ∀ i : Fin m, a i = false → update a i true ∈ T₁ →
      ∀ v ∈ B₂, t ≤ #{u ∈ A₂ | hammingDist v u = 1})
    {x : BitString (m * k)} (hx : x ∈ liftSepSet S₁ A₂ B₂) :
    s * t ≤ #{y ∈ liftSepSet T₁ A₂ B₂ | hammingDist x y = 1} := by
  obtain ⟨hxmem, hxind⟩ := mem_liftSepSet.1 hx
  set a : BitString m := fun i => decide (block x i ∈ A₂)
  refine le_trans ?_ (sum_inner_nbrs_le_card_liftSepSet_nbrs hdisj hx (a := a) fun _ => rfl)
  refine le_trans (Nat.mul_le_mul_right t (hdeg₁ a hxind)) ?_
  rw [← card_filter_update_not_eq T₁ a, ← smul_eq_mul]
  refine Finset.card_nsmul_le_sum _ _ t fun i hi => ?_
  have hiT : update a i (!a i) ∈ T₁ := (mem_filter.1 hi).2
  cases ha : a i
  · simp only [ha, Bool.not_false, ↓reduceIte] at hiT ⊢
    exact hdegB a hxind i ha hiT _ ((hxmem i).resolve_left (of_decide_eq_false ha))
  · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hiT ⊢
    exact hdegA a hxind i ha hiT _ (of_decide_eq_true ha)

/-- **Degree-based multiplicative Khrapchenko composition.** Without requiring `#A₂ = #B₂`, if
every `a ∈ A₁` (resp. `b ∈ B₁`) has at least `s₁` (resp. `s₀`) Hamming-1 neighbors in `B₁` (resp.
`A₁`), and every `u ∈ A₂` (resp. `v ∈ B₂`) has at least `t₁` (resp. `t₀`) Hamming-1 neighbors in
`B₂` (resp. `A₂`), then any De Morgan formula computing `f ⋄ g` has leaf size at least
`s₀ * s₁ * (min t₀ t₁) ^ 2`. -/
theorem Formula.mul_le_leafSize_blockCompose {f : BooleanFunction m} {g : BooleanFunction k}
    {A₁ B₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)} {s₀ s₁ t₀ t₁ : ℕ}
    (F : Formula Boolean.signature (m * k))
    (hF : F.Computes Boolean.interpretation (f ⋄ g))
    (hA₁ : ∀ a ∈ A₁, f a = true) (hB₁ : ∀ b ∈ B₁, f b = false)
    (hA₂ : ∀ u ∈ A₂, g u = true) (hB₂ : ∀ v ∈ B₂, g v = false)
    (hA₁ne : A₁.Nonempty) (hA₂ne : A₂.Nonempty) (hB₂ne : B₂.Nonempty)
    (hs₁ : ∀ a ∈ A₁, s₁ ≤ #{b ∈ B₁ | hammingDist a b = 1})
    (hs₀ : ∀ b ∈ B₁, s₀ ≤ #{a ∈ A₁ | hammingDist b a = 1})
    (ht₁ : ∀ u ∈ A₂, t₁ ≤ #{v ∈ B₂ | hammingDist u v = 1})
    (ht₀ : ∀ v ∈ B₂, t₀ ≤ #{u ∈ A₂ | hammingDist v u = 1}) :
    s₀ * s₁ * (min t₀ t₁) ^ 2 ≤ F.leafSize := by
  have hdisj := disjoint_of_eval hA₂ hB₂
  have h := F.mul_le_leafSize
    (A := liftSepSet A₁ A₂ B₂) (B := liftSepSet B₁ A₂ B₂)
    (s₀ := s₀ * min t₀ t₁) (s₁ := s₁ * min t₀ t₁)
    (fun x hx => (hF x).trans (eval_blockCompose_of_mem_liftSepSet hA₁ hA₂ hB₂ hx))
    (fun y hy => (hF y).trans (eval_blockCompose_of_mem_liftSepSet hB₁ hA₂ hB₂ hy))
    (liftSepSet_nonempty hdisj hA₁ne hA₂ne hB₂ne)
    (fun _ => liftSepSet_neighbor_count hdisj hs₁
      (fun _ _ _ _ _ u hu => (min_le_right t₀ t₁).trans (ht₁ u hu))
      (fun _ _ _ _ _ v hv => (min_le_left t₀ t₁).trans (ht₀ v hv)))
    (fun _ => liftSepSet_neighbor_count hdisj hs₀
      (fun _ _ _ _ _ u hu => (min_le_right t₀ t₁).trans (ht₁ u hu))
      (fun _ _ _ _ _ v hv => (min_le_left t₀ t₁).trans (ht₀ v hv)))
  exact (by ring : s₀ * s₁ * (min t₀ t₁) ^ 2 = (s₀ * min t₀ t₁) * (s₁ * min t₀ t₁)).trans_le h

private theorem liftSepSet_neighbor_count_of_monotone {f : BooleanFunction m}
    {A₁ B₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)} {s₀ s₁ t₀ t₁ : ℕ}
    (hf : Monotone f) (hdisj : Disjoint A₂ B₂)
    (hA₁ : ∀ a ∈ A₁, f a = true) (hB₁ : ∀ b ∈ B₁, f b = false)
    (hs₁ : ∀ a ∈ A₁, s₁ ≤ #{b ∈ B₁ | hammingDist a b = 1})
    (hs₀ : ∀ b ∈ B₁, s₀ ≤ #{a ∈ A₁ | hammingDist b a = 1})
    (ht₁ : ∀ u ∈ A₂, t₁ ≤ #{v ∈ B₂ | hammingDist u v = 1})
    (ht₀ : ∀ v ∈ B₂, t₀ ≤ #{u ∈ A₂ | hammingDist v u = 1}) :
    (∀ x ∈ liftSepSet A₁ A₂ B₂, s₁ * t₁ ≤ #{y ∈ liftSepSet B₁ A₂ B₂ | hammingDist x y = 1}) ∧
    (∀ y ∈ liftSepSet B₁ A₂ B₂, s₀ * t₀ ≤ #{x ∈ liftSepSet A₁ A₂ B₂ | hammingDist y x = 1}) :=
  ⟨fun _ => liftSepSet_neighbor_count hdisj hs₁ (fun _ _ _ _ _ => ht₁)
      (fun a ha i _ hb _ _ => by
        have hle : a ≤ update a i true := fun j => by by_cases hj : j = i <;> simp [hj]
        have := hf hle
        rw [hA₁ a ha, hB₁ _ hb] at this
        exact absurd this (by decide)),
    fun _ => liftSepSet_neighbor_count hdisj hs₀
      (fun b hb i _ ha _ _ => by
        have hle : update b i false ≤ b := fun j => by by_cases hj : j = i <;> simp [hj]
        have := hf hle
        rw [hA₁ _ ha, hB₁ b hb] at this
        exact absurd this (by decide))
      (fun _ _ _ _ _ => ht₀)⟩

/-- **Monotone degree-based multiplicative Khrapchenko composition.** When the outer function `f`
is monotone, every Hamming-1 edge from `A₁` to `B₁` flips a `true` coordinate to `false`, giving
the full asymmetric product `s₀ * s₁ * (t₀ * t₁) ≤ F.leafSize` without taking `min t₀ t₁`. -/
theorem Formula.mul_le_leafSize_blockCompose_of_monotone {f : BooleanFunction m}
    {g : BooleanFunction k} {A₁ B₁ : Finset (BitString m)} {A₂ B₂ : Finset (BitString k)}
    {s₀ s₁ t₀ t₁ : ℕ}
    (F : Formula Boolean.signature (m * k))
    (hF : F.Computes Boolean.interpretation (f ⋄ g)) (hf : Monotone f)
    (hA₁ : ∀ a ∈ A₁, f a = true) (hB₁ : ∀ b ∈ B₁, f b = false)
    (hA₂ : ∀ u ∈ A₂, g u = true) (hB₂ : ∀ v ∈ B₂, g v = false)
    (hA₁ne : A₁.Nonempty) (hA₂ne : A₂.Nonempty) (hB₂ne : B₂.Nonempty)
    (hs₁ : ∀ a ∈ A₁, s₁ ≤ #{b ∈ B₁ | hammingDist a b = 1})
    (hs₀ : ∀ b ∈ B₁, s₀ ≤ #{a ∈ A₁ | hammingDist b a = 1})
    (ht₁ : ∀ u ∈ A₂, t₁ ≤ #{v ∈ B₂ | hammingDist u v = 1})
    (ht₀ : ∀ v ∈ B₂, t₀ ≤ #{u ∈ A₂ | hammingDist v u = 1}) :
    s₀ * s₁ * (t₀ * t₁) ≤ F.leafSize := by
  have hdisj := disjoint_of_eval hA₂ hB₂
  obtain ⟨hdeg₁, hdeg₀⟩ :=
    liftSepSet_neighbor_count_of_monotone hf hdisj hA₁ hB₁ hs₁ hs₀ ht₁ ht₀
  have h := F.mul_le_leafSize
    (A := liftSepSet A₁ A₂ B₂) (B := liftSepSet B₁ A₂ B₂)
    (s₀ := s₀ * t₀) (s₁ := s₁ * t₁)
    (fun x hx => (hF x).trans (eval_blockCompose_of_mem_liftSepSet hA₁ hA₂ hB₂ hx))
    (fun y hy => (hF y).trans (eval_blockCompose_of_mem_liftSepSet hB₁ hA₂ hB₂ hy))
    (liftSepSet_nonempty hdisj hA₁ne hA₂ne hB₂ne) hdeg₁ hdeg₀
  exact (by ring : s₀ * s₁ * (t₀ * t₁) = (s₀ * t₀) * (s₁ * t₁)).trans_le h

/-- Inductive witness family for iterated monotone degree-based Khrapchenko bounds. -/
private theorem exists_sepSets_iterBlockCompose_of_monotone {f : BooleanFunction m}
    (hf : Monotone f) {A₂ B₂ : Finset (BitString m)} {t₀ t₁ : ℕ}
    (hA₂ : ∀ u ∈ A₂, f u = true) (hB₂ : ∀ v ∈ B₂, f v = false)
    (hA₂ne : A₂.Nonempty) (hB₂ne : B₂.Nonempty)
    (ht₁ : ∀ u ∈ A₂, t₁ ≤ #{v ∈ B₂ | hammingDist u v = 1})
    (ht₀ : ∀ v ∈ B₂, t₀ ≤ #{u ∈ A₂ | hammingDist v u = 1}) :
    ∀ k : ℕ, ∃ A B : Finset (BitString (m ^ k)),
      (∀ a ∈ A, iterBlockCompose f k a = true) ∧
      (∀ b ∈ B, iterBlockCompose f k b = false) ∧
      A.Nonempty ∧ B.Nonempty ∧
      (∀ a ∈ A, t₁ ^ k ≤ #{b ∈ B | hammingDist a b = 1}) ∧
      (∀ b ∈ B, t₀ ^ k ≤ #{a ∈ A | hammingDist b a = 1})
  | 0 => by
      have h0 (b : Bool) : ∀ a ∈ ({fun _ : Fin (m ^ 0) => b} : Finset (BitString (m ^ 0))),
          1 ≤ #{y ∈ ({fun _ : Fin (m ^ 0) => !b} : Finset (BitString (m ^ 0))) |
            hammingDist a y = 1} := fun _ h => Finset.one_le_card.2 ⟨_, mem_filter.2
        ⟨mem_singleton_self _, by
          rw [mem_singleton.1 h, hammingDist, filter_true_of_mem fun _ _ => by cases b <;> decide,
            Finset.card_univ, Fintype.card_fin, pow_zero]⟩⟩
      exact ⟨{fun _ => true}, {fun _ => false},
        fun _ h => (mem_singleton.1 h).symm ▸ rfl, fun _ h => (mem_singleton.1 h).symm ▸ rfl,
        singleton_nonempty _, singleton_nonempty _, h0 true, h0 false⟩
  | k + 1 => by
      obtain ⟨A₁, B₁, hA₁, hB₁, hA₁ne, hB₁ne, hs₁, hs₀⟩ :=
        exists_sepSets_iterBlockCompose_of_monotone hf hA₂ hB₂ hA₂ne hB₂ne ht₁ ht₀ k
      have hdisj := disjoint_of_eval hA₂ hB₂
      obtain ⟨hdeg₁, hdeg₀⟩ := liftSepSet_neighbor_count_of_monotone
        (monotone_iterBlockCompose hf k) hdisj hA₁ hB₁ hs₁ hs₀ ht₁ ht₀
      exact ⟨liftSepSet A₁ A₂ B₂, liftSepSet B₁ A₂ B₂,
        fun _ => eval_blockCompose_of_mem_liftSepSet hA₁ hA₂ hB₂,
        fun _ => eval_blockCompose_of_mem_liftSepSet hB₁ hA₂ hB₂,
        liftSepSet_nonempty hdisj hA₁ne hA₂ne hB₂ne,
        liftSepSet_nonempty hdisj hB₁ne hA₂ne hB₂ne,
        fun x hx => (pow_succ t₁ k).symm ▸ hdeg₁ x hx,
        fun y hy => (pow_succ t₀ k).symm ▸ hdeg₀ y hy⟩

namespace Boolean

/-- **Unconditional iterated threshold formula-size lower bound.** For any `1 ≤ t ≤ m` and `k : ℕ`,
every De Morgan formula computing `iterBlockCompose (threshold m t) k` has leaf size at least
`(t * (m + 1 - t)) ^ k`. -/
theorem pow_mul_le_formulaSize_iterBlockCompose_threshold {m t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m)
    (k : ℕ) :
    (t * (m + 1 - t)) ^ k ≤ formulaSize (iterBlockCompose (threshold m t) k) := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht1
  obtain ⟨A, B, hA, hB, hAne, _, hs₁, hs₀⟩ :=
    exists_sepSets_iterBlockCompose_of_monotone (monotone_threshold (t' + 1))
      (A₂ := weightLayer m (t' + 1)) (B₂ := weightLayer m t') (t₀ := m - t') (t₁ := t' + 1)
      (fun _ hu => by simp [threshold_apply, mem_weightLayer.1 hu])
      (fun _ hv => by
        simp only [threshold_apply, mem_weightLayer.1 hv, decide_eq_false_iff_not]
        omega)
      (weightLayer_nonempty htm) (weightLayer_nonempty (by omega))
      (fun _ => le_card_neighbors_weight_pred) (fun _ => le_card_neighbors_weight_succ) k
  obtain ⟨F, hF, hleaf⟩ := exists_computes_leafSize_eq (iterBlockCompose (threshold m (t' + 1)) k)
  rw [← hleaf, Nat.succ_sub_succ, mul_pow, mul_comm]
  exact F.mul_le_leafSize (fun a ha => (hF a).trans (hA a ha))
    (fun b hb => (hF b).trans (hB b hb)) hAne hs₁ hs₀

/-- **Unconditional iterated threshold formula-depth lower bound.** -/
theorem clog_pow_mul_le_formulaDepth_iterBlockCompose_threshold {m t : ℕ} (ht1 : 1 ≤ t)
    (htm : t ≤ m) (k : ℕ) :
    Nat.clog 2 ((t * (m + 1 - t)) ^ k) ≤ formulaDepth (iterBlockCompose (threshold m t) k) :=
  clog_le_formulaDepth_of_le_leafSize fun _ hF =>
    (pow_mul_le_formulaSize_iterBlockCompose_threshold ht1 htm k).trans (formulaSize_le hF)

/-- **Unconditional iterated odd-majority formula-size lower bound.** In particular, for `r = 1`
(`majority 3` on `3 ^ k` bits), `4 ^ k ≤ formulaSize (iterBlockCompose (majority 3) k)`. -/
theorem pow_sq_le_formulaSize_iterBlockCompose_majority (r k : ℕ) :
    ((r + 1) ^ 2) ^ k ≤ formulaSize (iterBlockCompose (majority (2 * r + 1)) k) := by
  have hmaj : majority (2 * r + 1) = threshold (2 * r + 1) (r + 1) :=
    congrArg (threshold (2 * r + 1)) (by omega)
  have heq : (r + 1) * (2 * r + 1 + 1 - (r + 1)) = (r + 1) ^ 2 := by
    rw [show 2 * r + 1 + 1 - (r + 1) = r + 1 by omega, sq]
  rw [hmaj, ← heq]
  exact pow_mul_le_formulaSize_iterBlockCompose_threshold (by omega) (by omega) k

/-- **Unconditional iterated odd-majority formula-depth lower bound.** In particular, for `r = 1`,
`2 * k ≤ formulaDepth (iterBlockCompose (majority 3) k)`. -/
theorem clog_pow_sq_le_formulaDepth_iterBlockCompose_majority (r k : ℕ) :
    Nat.clog 2 (((r + 1) ^ 2) ^ k) ≤ formulaDepth (iterBlockCompose (majority (2 * r + 1)) k) :=
  clog_le_formulaDepth_of_le_leafSize fun _ hF =>
    (pow_sq_le_formulaSize_iterBlockCompose_majority r k).trans (formulaSize_le hF)

end Boolean

end KhrapchenkoComposition

/-! ### Section 3: Unconditional Shannon counting bound for formula depth -/

namespace Boolean

/-- Every Boolean function exceeding the Shannon leaf-size threshold `2 ^ m < 3 * m * L(f)` has
De Morgan formula depth `m ≤ formulaDepth f + ⌈log₂ (3 * m)⌉`. -/
theorem le_formulaDepth_add_clog_of_two_pow_lt {m : ℕ} {f : BooleanFunction m}
    (hf : 2 ^ m < 3 * m * formulaSize f) :
    m ≤ formulaDepth f + Nat.clog 2 (3 * m) := by
  have hlt : 2 ^ m < 2 ^ (Nat.clog 2 (3 * m) + formulaDepth f) := by
    rw [pow_add]
    exact hf.trans_le (Nat.mul_le_mul (Nat.le_pow_clog one_lt_two (3 * m))
      (formulaSize_le_two_pow_formulaDepth f))
  have := (Nat.pow_lt_pow_iff_right one_lt_two).1 hlt
  omega

/-- **Shannon's counting bound for De Morgan formula depth.** For all sufficiently large `m`, some
Boolean function `f : BooleanFunction m` has `m ≤ formulaDepth f + ⌈log₂ (3 * m)⌉`. -/
theorem exists_hard_function_formulaDepth :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∃ f : BooleanFunction m, m ≤ formulaDepth f + Nat.clog 2 (3 * m) := by
  obtain ⟨B, hB⟩ := exists_hard_function_formulaSize
  exact ⟨B, fun m hm => let ⟨f, hf⟩ := hB m hm; ⟨f, le_formulaDepth_add_clog_of_two_pow_lt hf⟩⟩

/-- Any Boolean function with positive De Morgan formula depth is surjective (non-constant). -/
theorem surjective_of_pos_formulaDepth {m : ℕ} {f : BooleanFunction m} (hd : 0 < formulaDepth f) :
    Surjective f := fun b => by
  by_contra hnone
  push Not at hnone
  have hconst : (Formula.const (!b) : Formula signature m).Computes interpretation f := fun x => by
    have := hnone x
    cases b <;> cases hfx : f x <;> simp_all
  have hle : formulaDepth f ≤ 0 := (formulaDepth_le hconst).trans (by simp [Formula.const])
  omega

end Boolean

/-! ### Section 4: Explicit polynomial-time iterated truth-table evaluator (`krwLang ∈ P`) -/

namespace Boolean

open Cslib.Complexity Turing.MultiTapeTM

/-- Interpret a `2 ^ m`-bit truth table `T` as a Boolean function on `m` bits via
most-significant-first binary indexing (`BitString.binaryValue`). -/
@[expose] def tableFn (m : ℕ) (T : BitString (2 ^ m)) : BooleanFunction m :=
  fun u => T ⟨binaryValue (List.ofFn u), by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn u)⟩

/-- Encode a Boolean function `f : BooleanFunction m` as its `2 ^ m`-bit truth table. -/
@[expose] def tableOfFn {m : ℕ} (f : BooleanFunction m) : BitString (2 ^ m) :=
  fun idx => f (ofList m (binaryWord m idx.val))

/-- Evaluating the encoded truth table `tableOfFn f` recovers `f` on every input. -/
@[simp] theorem tableFn_tableOfFn {m : ℕ} (f : BooleanFunction m) (u : BitString m) :
    tableFn m (tableOfFn f) u = f u := by
  have hlt : binaryValue (List.ofFn u) < 2 ^ m := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn u)
  have hword : binaryWord m (binaryValue (List.ofFn u)) = List.ofFn u :=
    binaryValue_injective_of_length_eq (by rw [length_binaryWord hlt, List.length_ofFn])
      (binaryValue_binaryWord m _)
  simp only [tableFn, tableOfFn, hword, ofList_ofFn]

/-- Block arity `m(n) = ⌊log₂(n / 2)⌋` of the explicit KRW iterated-composition language at input
length `n`. -/
@[expose] def krwBlockSize (n : ℕ) : ℕ :=
  Nat.log 2 (n / 2)

/-- Iteration depth `k(n) = ⌊m(n) / (⌈log₂ m(n)⌉ + 1)⌋` of the explicit KRW iterated-composition
language at input length `n`. -/
@[expose] def krwDepthParam (n : ℕ) : ℕ :=
  krwBlockSize n / (Nat.clog 2 (krwBlockSize n) + 1)

/-- For every `n ≥ 2`, the truth table (`2 ^ m` bits) and input vector (`m ^ k` bits) fit inside
an `n`-bit input string. -/
theorem krwInputBound_le {n : ℕ} (hn : 2 ≤ n) :
    2 ^ krwBlockSize n + krwBlockSize n ^ krwDepthParam n ≤ n := by
  set m := krwBlockSize n
  set k := krwDepthParam n
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have hk0 : k = 0 := by simp [k, krwDepthParam, show krwBlockSize n = 0 from hm0]
    rw [hm0, hk0]
    omega
  · have hhalf : 2 ^ m ≤ n / 2 := Nat.pow_log_le_self 2 (by omega)
    have hmul : Nat.clog 2 m * k ≤ m :=
      (Nat.mul_le_mul_right k (Nat.le_succ _)).trans (Nat.mul_div_le m _)
    have hpow : m ^ k ≤ 2 ^ m :=
      calc m ^ k ≤ (2 ^ Nat.clog 2 m) ^ k := Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two m) k
        _ = 2 ^ (Nat.clog 2 m * k) := (pow_mul 2 _ _).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hmul
    omega

/-- Slice `n` of the explicit KRW iterated truth-table composition language: for `n ≥ 2`, reads a
`2 ^ m(n)`-bit truth table `T` followed by `m(n) ^ k(n)` input bits `x` (ignoring any remaining
padding bits) and evaluates `iterBlockCompose (tableFn m(n) T) k(n) x`; returns `false` for
`n < 2`. -/
@[expose] def krwSlice (n : ℕ) : BooleanFunction n :=
  if hn : 2 ≤ n then
    let m := krwBlockSize n
    let k := krwDepthParam n
    have hb : 2 ^ m + m ^ k ≤ n := krwInputBound_le hn
    fun w =>
      let T : BitString (2 ^ m) := fun i => w ⟨i.val, by omega⟩
      let x : BitString (m ^ k) := fun i => w ⟨2 ^ m + i.val, by omega⟩
      iterBlockCompose (tableFn m T) k x
  else
    fun _ => false

/-- The explicit KRW iterated truth-table composition language `Language.ofSlices krwSlice`. -/
@[expose] def krwLang : Language Bool :=
  Language.ofSlices krwSlice

/-- **Unconditional restriction lower bound.** Fixing the truth-table prefix of `krwSlice n` to
`tableOfFn f` and padding bits to `false` embeds `iterBlockCompose f (krwDepthParam n)` without
increasing De Morgan formula depth. -/
theorem formulaDepth_iterBlockCompose_le_krwSlice {n : ℕ} (hn : 2 ≤ n)
    (f : BooleanFunction (krwBlockSize n)) :
    formulaDepth (iterBlockCompose f (krwDepthParam n)) ≤ formulaDepth (krwSlice n) := by
  let m := krwBlockSize n
  let k := krwDepthParam n
  have hb : 2 ^ m + m ^ k ≤ n := krwInputBound_le hn
  obtain ⟨F, hF, hdF⟩ := exists_computes_depthWith_eq_formulaDepth (krwSlice n)
  let s : Fin n → Formula signature (m ^ k) := fun i =>
    if h1 : i.val < 2 ^ m then Formula.const (tableOfFn f ⟨i.val, h1⟩)
    else if h2 : i.val < 2 ^ m + m ^ k then Formula.input ⟨i.val - 2 ^ m, by omega⟩
    else Formula.const false
  have hcomp : (F.bind s).Computes interpretation (iterBlockCompose f k) := fun x => by
    rw [Formula.eval_bind, hF]
    simp only [krwSlice, hn, ↓reduceDIte]
    have hT : (fun i : Fin (2 ^ m) => (s ⟨i.val, by omega⟩).eval interpretation x) =
        tableOfFn f := funext fun i => by
      simp only [s, i.isLt, ↓reduceDIte, Formula.eval_const]
      rfl
    have hx : (fun i : Fin (m ^ k) => (s ⟨2 ^ m + i.val, by omega⟩).eval interpretation x) = x :=
      funext fun i => by
        simp only [s, show ¬ (2 ^ m + i.val < 2 ^ m) by omega,
          show 2 ^ m + i.val < 2 ^ m + m ^ k by omega, ↓reduceDIte, Formula.eval_input,
          Nat.add_sub_cancel_left]
    rw [hT, hx]
    congr 1
    exact funext (tableFn_tableOfFn f)
  have hs0 : ∀ i : Fin n, (s i).depthWith binaryCost ≤ 0 := fun i => by
    dsimp only [s]
    split_ifs <;> simp only [Formula.const, Formula.depthWith_gate, binaryCost_const,
      Finset.univ_eq_empty, Finset.sup_empty, Nat.bot_eq_zero, add_zero, Formula.depthWith_input,
      le_rfl]
  exact (formulaDepth_le hcomp).trans ((Formula.depthWith_bind_le hs0 F).trans_eq hdF)

/-- One bottom-up block-evaluation layer on raw bit lists. -/
private def krwListStep (m : ℕ) (table cur : List Bool) : List Bool :=
  (listRows (cur.length / m) m cur).map fun row =>
    (table[boundedBinaryValue table.length row]?).getD false

private theorem length_krwListStep_le (m : ℕ) (table cur : List Bool) :
    (krwListStep m table cur).length ≤ cur.length := by
  simp only [krwListStep, List.length_map, length_listRows]
  exact Nat.div_le_self _ _

private theorem length_iterate_krwListStep_le (m : ℕ) (table cur : List Bool) :
    ∀ i : ℕ, ((krwListStep m table)^[i] cur).length ≤ cur.length
  | 0 => le_rfl
  | i + 1 => by
      rw [Function.iterate_succ_apply']
      exact (length_krwListStep_le m table _).trans (length_iterate_krwListStep_le m table cur i)

private theorem krwListStep_ofFn {m j : ℕ} (hm : 0 < m) (T : BitString (2 ^ m))
    (x : BitString (m ^ (j + 1))) :
    krwListStep m (List.ofFn T) (List.ofFn x) =
      List.ofFn fun i : Fin (m ^ j) => tableFn m T (block x i) := by
  let x' : BitString (m ^ j * m) := x
  change krwListStep m (List.ofFn T) (List.ofFn x') =
    List.ofFn fun i : Fin (m ^ j) => tableFn m T (block x' i)
  have hdiv : (List.ofFn x').length / m = m ^ j := by
    rw [List.length_ofFn, Nat.mul_div_cancel _ hm]
  rw [krwListStep, hdiv, listRows_ofFn (k := m ^ j) (m := m) x', List.map_ofFn]
  congr 1 with i
  have hlt : binaryValue (List.ofFn (block x' i)) < 2 ^ m := by
    simpa only [List.length_ofFn] using binaryValue_lt_two_pow (List.ofFn (block x' i))
  simp [tableFn, boundedBinaryValue_eq, Nat.min_eq_right hlt.le, hlt]

private theorem iterate_krwListStep_ofFn {m : ℕ} (T : BitString (2 ^ m)) :
    ∀ (k : ℕ), (0 < k → 0 < m) → ∀ (x : BitString (m ^ k)),
      (krwListStep m (List.ofFn T))^[k] (List.ofFn x) =
        [iterBlockCompose (tableFn m T) k x]
  | 0, _, x => by
      simp [List.ofFn_succ]
  | k + 1, hm, x => by
      have hmpos : 0 < m := hm (Nat.succ_pos k)
      rw [Function.iterate_succ_apply, krwListStep_ofFn hmpos T x]
      exact iterate_krwListStep_ofFn T k (fun _ => hmpos) _

private theorem krwSlice_ofList (w : List Bool) :
    krwSlice w.length (ofList w.length w) =
      let m := krwBlockSize w.length
      let k := krwDepthParam w.length
      let tbl := w.take (2 ^ m)
      let inp := (w.drop (2 ^ m)).take (m ^ k)
      if 2 ≤ w.length then
        (((krwListStep m tbl)^[k] inp)[0]?).getD false
      else false := by
  dsimp only
  split_ifs with hn
  · simp only [krwSlice, hn, ↓reduceDIte]
    set m := krwBlockSize w.length
    set k := krwDepthParam w.length
    have hb : 2 ^ m + m ^ k ≤ w.length := krwInputBound_le hn
    have hslice (off len : ℕ) (h : off + len ≤ w.length) :
        (w.drop off).take len =
          List.ofFn fun i : Fin len => ofList w.length w ⟨off + i.val, by omega⟩ :=
      List.ext_getElem (by simp only [List.length_take, List.length_drop, List.length_ofFn]; omega)
        fun i hi _ => by
          simp only [List.length_take, List.length_drop] at hi
          simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, ofList,
            List.getD_eq_getElem _ _ (by omega : off + i < w.length)]
    have hT : w.take (2 ^ m) =
        List.ofFn fun i : Fin (2 ^ m) => ofList w.length w ⟨i.val, by omega⟩ := by
      simpa only [List.drop_zero, Nat.zero_add] using hslice 0 (2 ^ m) (by omega)
    have hkm : 0 < k → 0 < m := fun hk => Nat.pos_of_ne_zero fun hm0 => by
      have hk0 : k = 0 := by simp only [k, krwDepthParam, show krwBlockSize w.length = 0 from hm0,
        Nat.zero_div]
      omega
    rw [hT, hslice (2 ^ m) (m ^ k) hb, iterate_krwListStep_ofFn _ k hkm]
    rfl
  · simp only [krwSlice, hn, ↓reduceDIte]

private theorem krwInputBound_le_add_two (n : ℕ) :
    2 ^ krwBlockSize n + krwBlockSize n ^ krwDepthParam n ≤ n + 2 := by
  rcases lt_or_ge n 2 with hlt | hge
  · have hm0 : krwBlockSize n = 0 := by
      simp only [krwBlockSize, show n / 2 = 0 by omega, Nat.log_zero_right]
    have hk0 : krwDepthParam n = 0 := by simp [krwDepthParam, hm0]
    rw [hm0, hk0]
    omega
  · have := krwInputBound_le hge
    omega

@[local fun_prop]
private theorem computableInPolyTime_krwBlockSize :
    ComputableInPolyTime (fun w : List Bool => krwBlockSize w.length) encBits encUnary := by
  polytime [krwBlockSize]

@[local fun_prop]
private theorem computableInPolyTime_krwDepthParam :
    ComputableInPolyTime (fun w : List Bool => krwDepthParam w.length) encBits encUnary := by
  polytime [krwDepthParam, krwBlockSize]

@[local fun_prop]
private theorem computableInPolyTime_krwTwoPow :
    ComputableInPolyTime (fun w : List Bool => 2 ^ krwBlockSize w.length) encBits encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded (bound := fun w => w.length + 2)
    (by polytime) (by polytime) fun w =>
      (Nat.le_add_right _ _).trans (krwInputBound_le_add_two w.length)

@[local fun_prop]
private theorem computableInPolyTime_krwMPow :
    ComputableInPolyTime
      (fun w : List Bool => krwBlockSize w.length ^ krwDepthParam w.length) encBits encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded (bound := fun w => w.length + 2)
    (by polytime) (by polytime) fun w =>
      (Nat.le_add_left _ _).trans (krwInputBound_le_add_two w.length)

private theorem computableInPolyTime_krwListStep :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => krwListStep p.fst.fst p.fst.snd p.snd)
      (encProd (encProd encUnary encBits) encBits) encBits :=
  ComputableInPolyTime.mapToBitsWithInput
    (ComputableInPolyTime.bitsCompleteRowsWithInput (by polytime) (by polytime)) (by polytime)

private theorem computableInPolyTime_krwIter :
    ComputableInPolyTime
      (fun w : List Bool =>
        (krwListStep (krwBlockSize w.length)
          (w.take (2 ^ krwBlockSize w.length)))^[krwDepthParam w.length]
          ((w.drop (2 ^ krwBlockSize w.length)).take
            (krwBlockSize w.length ^ krwDepthParam w.length)))
      encBits encBits :=
  ComputableInPolyTime.iterateWith
    (par := fun w : List Bool => (krwBlockSize w.length, w.take (2 ^ krwBlockSize w.length)))
    (init := fun w => (w.drop (2 ^ krwBlockSize w.length)).take
      (krwBlockSize w.length ^ krwDepthParam w.length))
    (step := fun p cur => krwListStep p.fst p.snd cur)
    (by polytime) computableInPolyTime_krwDepthParam (by polytime) computableInPolyTime_krwListStep
    (bound := fun w => w.length)
    (by simpa only [encBits_apply] using ComputableInPolyTime.length_bits.polyBounded)
    fun w i _ => by
      refine (length_iterate_krwListStep_le _ _ _ i).trans ?_
      rw [List.length_take, List.length_drop]
      exact (Nat.min_le_right _ _).trans (Nat.sub_le _ _)

/-- **Machine-checked polynomial-time uniformity (`krwLang ∈ P`).** The explicit iterated
truth-table composition language `krwLang` is decided in polynomial time on canonical multi-tape
Turing machines (`Cslib.Complexity.P encBits`). -/
theorem krwLang_mem_P : (krwLang : Set (List Bool)) ∈ P encBits := by
  refine ofSlices_mem_P ?_
  have _ := computableInPolyTime_krwIter
  simp_rw [krwSlice_ofList]
  polytime

end Boolean

/-! ### Section 5: The KRW conjecture and conditional separation `P ⊄ NC¹` -/

namespace Boolean

open Cslib.Complexity Turing.MultiTapeTM

/-- **The Karchmer–Raz–Wigderson (KRW) formula-depth composition conjecture**
[KarchmerRazWigderson1995]: there is an absolute additive constant `c` such that for all
non-constant (`Function.Surjective`) Boolean functions `f` and `g`,
`formulaDepth f + formulaDepth g ≤ formulaDepth (f ⋄ g) + c`.

Surjectivity is required so that constant outer functions (for which `f ⋄ g` is constant and has
depth `0`) are excluded. This conjecture is open and is stated as a hypothesis, not an axiom. -/
@[expose] def KRWConjecture : Prop :=
  ∃ c : ℕ, ∀ {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k),
    Surjective f → Surjective g →
    formulaDepth f + formulaDepth g ≤ formulaDepth (f ⋄ g) + c

/-- **Weak (multiplicative-slack) KRW composition conjecture** [KarchmerRazWigderson1995]:
there exist `ε > 0` and `c : ℝ` such that for all non-constant (`Function.Surjective`) Boolean
functions `f` and `g`,
`formulaDepth f + ε * formulaDepth g ≤ formulaDepth (f ⋄ g) + c`.

This conjecture is open and is stated as a hypothesis, not an axiom. -/
@[expose] def WeakKRWConjecture : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, ∀ {m k : ℕ} (f : BooleanFunction m) (g : BooleanFunction k),
    Surjective f → Surjective g →
    (formulaDepth f : ℝ) + ε * (formulaDepth g : ℝ) ≤ (formulaDepth (f ⋄ g) : ℝ) + c

/-- The additive KRW conjecture implies the weak (multiplicative-slack) KRW conjecture (`ε = 1`). -/
theorem KRWConjecture.toWeak (h : KRWConjecture) : WeakKRWConjecture := by
  obtain ⟨c, hc⟩ := h
  refine ⟨1, one_pos, (c : ℝ), fun f g hf hg => ?_⟩
  have hcast : ((formulaDepth f + formulaDepth g : ℕ) : ℝ) ≤
      ((formulaDepth (f ⋄ g) + c : ℕ) : ℝ) := Nat.cast_le.2 (hc f g hf hg)
  simp only [Nat.cast_add] at hcast
  linarith only [hcast]

private theorem iterBlockCompose_depth_ge_of_weakStep {m : ℕ} {f : BooleanFunction m}
    (hf : Surjective f) {ε c : ℝ}
    (hstep : ∀ {m' k' : ℕ} (f' : BooleanFunction m') (g' : BooleanFunction k'),
      Surjective f' → Surjective g' →
      (formulaDepth f' : ℝ) + ε * (formulaDepth g' : ℝ) ≤ (formulaDepth (f' ⋄ g') : ℝ) + c) :
    ∀ j : ℕ, (j : ℝ) * (ε * (formulaDepth f : ℝ) - c) ≤
      (formulaDepth (iterBlockCompose f (j + 1)) : ℝ)
  | 0 => by simp
  | j + 1 => by
      have ih := iterBlockCompose_depth_ge_of_weakStep hf hstep j
      have h1 := hstep (iterBlockCompose f (j + 1)) f
        (surjective_iterBlockCompose hf (j + 1)) hf
      have hdeq : formulaDepth (iterBlockCompose f (j + 2)) =
          formulaDepth (iterBlockCompose f (j + 1) ⋄ f) := rfl
      rw [hdeq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith only [ih, h1]

private theorem sq_le_two_pow_of_four_le : ∀ {t : ℕ}, 4 ≤ t → t ^ 2 ≤ 2 ^ t
  | 4, _ => by decide
  | t + 5, _ => by
      have ih := sq_le_two_pow_of_four_le (t := t + 4) (by omega)
      have hsq : (t + 5) ^ 2 + (t ^ 2 + 6 * t + 7) = 2 * (t + 4) ^ 2 := by ring
      rw [pow_succ' 2 (t + 4)]
      omega

/-- Exact parameter evaluation of `krwBlockSize`, `krwDepthParam`, and `Nat.log 2` at the
doubly-exponential length `n = 2 ^ (2 ^ t + 1)` for `t ≥ 5`. -/
theorem krw_params_two_pow {t : ℕ} (ht5 : 5 ≤ t) :
    2 ≤ 2 ^ (2 ^ t + 1) ∧ krwBlockSize (2 ^ (2 ^ t + 1)) = 2 ^ t ∧
      t - 1 ≤ krwDepthParam (2 ^ (2 ^ t + 1)) ∧ Nat.log 2 (2 ^ (2 ^ t + 1)) = 2 ^ t + 1 := by
  have hm_eq : krwBlockSize (2 ^ (2 ^ t + 1)) = 2 ^ t := by
    rw [krwBlockSize, pow_succ, Nat.mul_div_cancel _ two_pos, Nat.log_pow one_lt_two]
  refine ⟨Nat.le_self_pow (Nat.succ_ne_zero _) 2, hm_eq, ?_, Nat.log_pow one_lt_two _⟩
  rw [krwDepthParam, hm_eq, Nat.clog_pow 2 t one_lt_two, Nat.le_div_iff_mul_le (by omega)]
  have hsq := sq_le_two_pow_of_four_le (by omega : 4 ≤ t)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ t)
  have hgap : s * (s + 1 + 1) + 1 = (s + 1) ^ 2 := by ring
  rw [Nat.add_sub_cancel]
  omega

/-- From Shannon's formula-depth counting bound, for `t ≥ 5` and `2 ^ t ≥ M₀`, there is a
surjective Boolean function on `2 ^ t` bits with De Morgan formula depth at least `2 ^ t / 2`. -/
theorem exists_hard_surjective_two_pow {M₀ t : ℕ}
    (hM₀ : ∀ m ≥ M₀, ∃ f : BooleanFunction m, m ≤ formulaDepth f + Nat.clog 2 (3 * m))
    (ht5 : 5 ≤ t) (htM₀ : M₀ ≤ 2 ^ t) :
    ∃ f : BooleanFunction (2 ^ t), Surjective f ∧ (2 ^ t : ℝ) / 2 ≤ (formulaDepth f : ℝ) := by
  obtain ⟨f, hf⟩ := hM₀ (2 ^ t) htM₀
  have hclog3 : Nat.clog 2 (3 * 2 ^ t) ≤ t + 2 := Nat.clog_le_of_le_pow <| by
    rw [pow_add]
    linarith only [Nat.one_le_two_pow (n := t)]
  have hsq := sq_le_two_pow_of_four_le (by omega : 4 ≤ t)
  have h2t : 2 * (t + 2) ≤ t ^ 2 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' ht5
    have : 2 * (d + 5 + 2) + (d ^ 2 + 8 * d + 11) = (d + 5) ^ 2 := by ring
    omega
  have hfdR : ((2 ^ t : ℕ) : ℝ) ≤ ((2 * formulaDepth f : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hfdR
  have hpos : 0 < formulaDepth f := by
    have := Nat.one_le_two_pow (n := t)
    omega
  exact ⟨f, surjective_of_pos_formulaDepth hpos, by linarith only [hfdR]⟩

/-- Conditional super-logarithmic De Morgan formula depth of `krwSlice` assuming
`WeakKRWConjecture` [KarchmerRazWigderson1995]. -/
theorem exists_mul_log_lt_formulaDepth_krwSlice_of_weakKRW (hkrw : WeakKRWConjecture) (C : ℕ) :
    ∃ n : ℕ, C * (Nat.log 2 n + 1) < formulaDepth (krwSlice n) := by
  obtain ⟨ε, hε, c, hstep⟩ := hkrw
  obtain ⟨M₀, hM₀⟩ := exists_hard_function_formulaDepth
  obtain ⟨T, hT⟩ := exists_nat_gt (max (4 * max c 0) (8 * (C : ℝ)) / ε)
  set t := max (max 5 M₀) (T + 2)
  have ht5 : 5 ≤ t := by omega
  have htM₀ : M₀ ≤ 2 ^ t := le_trans (by omega) t.lt_two_pow_self.le
  let n := 2 ^ (2 ^ t + 1)
  obtain ⟨hn2, hm_eq, hk_ge, hlogn⟩ := krw_params_two_pow ht5
  have hk_ge' : t - 1 ≤ krwDepthParam n := hk_ge
  obtain ⟨f₀, hfsurj₀, hfd₀⟩ := exists_hard_surjective_two_pow hM₀ ht5 htM₀
  obtain ⟨f, hfsurj, hfd⟩ :
      ∃ f : BooleanFunction (krwBlockSize n),
        Surjective f ∧ (2 ^ t : ℝ) / 2 ≤ (formulaDepth f : ℝ) :=
    hm_eq.symm ▸ ⟨f₀, hfsurj₀, hfd₀⟩
  have hiter := iterBlockCompose_depth_ge_of_weakStep hfsurj hstep (krwDepthParam n - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ krwDepthParam n)] at hiter
  have hrest : (formulaDepth (iterBlockCompose f (krwDepthParam n)) : ℝ) ≤
      (formulaDepth (krwSlice n) : ℝ) :=
    Nat.cast_le.2 (formulaDepth_iterBlockCompose_le_krwSlice hn2 f)
  have hTε : max (4 * max c 0) (8 * (C : ℝ)) < (T : ℝ) * ε := (div_lt_iff₀ hε).1 hT
  have hT_pow : (T : ℝ) ≤ 2 ^ t := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).2 (le_trans (by omega) t.lt_two_pow_self.le)
  have hT_k : (T : ℝ) ≤ ((krwDepthParam n - 1 : ℕ) : ℝ) :=
    Nat.cast_le.2 (by omega : T ≤ krwDepthParam n - 1)
  have h2t : (2 : ℝ) ≤ 2 ^ t := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).2 (Nat.le_self_pow (by omega) 2 : 2 ≤ 2 ^ t)
  have hmargin : (ε / 4) * (2 ^ t : ℝ) ≤ ε * (formulaDepth f : ℝ) - c := by
    linarith only [hTε, mul_le_mul_of_nonneg_left hfd hε.le,
      mul_le_mul_of_nonneg_left hT_pow hε.le, le_max_left (4 * max c 0) (8 * (C : ℝ)),
      le_max_left c 0]
  have hcoeff : 2 * (C : ℝ) < ((krwDepthParam n - 1 : ℕ) : ℝ) * (ε / 4) := by
    linarith only [hTε, mul_le_mul_of_nonneg_left hT_k hε.le,
      le_max_right (4 * max c 0) (8 * (C : ℝ))]
  have hmul_lt := mul_lt_mul_of_pos_right hcoeff (pow_pos (two_pos : (0 : ℝ) < 2) t)
  have hlt : (C : ℝ) * ((2 ^ t : ℝ) + 1 + 1) < (formulaDepth (krwSlice n) : ℝ) := by
    linarith only [hmul_lt, hiter, hrest, mul_le_mul_of_nonneg_left h2t (Nat.cast_nonneg C),
      mul_le_mul_of_nonneg_left hmargin (Nat.cast_nonneg (krwDepthParam n - 1))]
  refine ⟨n, ?_⟩
  rw [hlogn]
  refine (Nat.cast_lt (α := ℝ)).1 ?_
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hlt

/-- **Conditional non-membership `krwLang ∉ NC¹`** (non-uniform `NC 1`) assuming
`WeakKRWConjecture` [KarchmerRazWigderson1995]. -/
theorem krwLang_notMem_NC_one_of_weakKRW (hkrw : WeakKRWConjecture) : krwLang ∉ NC 1 := by
  intro hmem
  obtain ⟨C, hC⟩ := mem_NC_one_iff_formulaDepth_le.1 hmem
  obtain ⟨n, hn⟩ := exists_mul_log_lt_formulaDepth_krwSlice_of_weakKRW hkrw C
  exact Nat.not_le_of_lt hn (by simpa only [krwLang, Language.slice_ofSlices] using hC n)

/-- **Conditional separation `P ⊄ NC¹` from `WeakKRWConjecture`** [KarchmerRazWigderson1995]:
assuming the weak KRW formula-depth composition conjecture for surjective Boolean functions,
`krwLang` lies in `P encBits` (multi-tape TM polynomial time) and outside non-uniform `NC 1`. -/
theorem exists_mem_P_notMem_NC_one_of_weakKRW (hkrw : WeakKRWConjecture) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧ L ∉ NC 1 :=
  ⟨krwLang, krwLang_mem_P, krwLang_notMem_NC_one_of_weakKRW hkrw⟩

/-- **Conditional separation `P ⊄ NC¹` from `KRWConjecture`** [KarchmerRazWigderson1995]. -/
theorem exists_mem_P_notMem_NC_one_of_KRW (hkrw : KRWConjecture) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧ L ∉ NC 1 :=
  exists_mem_P_notMem_NC_one_of_weakKRW hkrw.toWeak

end Boolean

end Circuits

end Cslib
