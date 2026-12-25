/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.LinearAlgebra.Interpolation
import Mathlib.Algebra.CharP.Two

/-!
# Exponential correlation bounds for polynomials over characteristic-`2` fields

For odd `ℓ`, the exclusive or of the majorities of `k` disjoint blocks of `ℓ` bits
(`BitString.xorMajority`) has correlation at most `(2 d / √ℓ) ^ k` with every Boolean function of
degree at most `d` over any field `F` of characteristic `2` (in particular `𝔽₂ = ZMod 2`)
(`BitString.abs_expect_signVal_xorMajority_mul_signVal_le`)
[Chattopadhyay et al., arXiv:2609.28839v1, Theorem 1.1][CHLLTV2026].

Write `ℓ = 2 m + 1`; the proof counts dimensions
[Chattopadhyay et al., arXiv:2609.28839v1, Section 2][CHLLTV2026].
Every function on a block is `q + Maj · r` with `q` and `r` of degree at most `m`
(`BitString.exists_eq_add_majority_mul`), so the products over the blocks of a monomial of at most
`m` bits of the block, possibly times the majority of the block, span all functions on the `k`
blocks. Weigh a block by the size of its monomial, or by `m + 1` when it carries its majority, and a
product by the sum of the weights of its blocks: multiplying by a function of degree `d` raises the
weight by at most `d` [Chattopadhyay et al., arXiv:2609.28839v1, Lemma 2.2][CHLLTV2026]. Where a
function `P` of degree `d` agrees with the exclusive or of the majorities, the majority of a block
is `P` plus the other majorities (using characteristic `2`). So if the first block whose monomial
has at most `m - d` bits carries its majority, the product agrees there with a combination of
products of smaller weight and of products in which that block does not carry its majority. By
induction on the weight, the latter products span all functions on the inputs where `P` agrees with
the exclusive or of the majorities
[Chattopadhyay et al., arXiv:2609.28839v1, Lemma 2.3][CHLLTV2026], and there are about half as many
of them as there are inputs. Hence `P` agrees with the exclusive or of the majorities on at most
`(2 ^ (k ℓ) + (2 N) ^ k) / 2` inputs, where `N` counts the sets `A` of bits of a block with
`m - d < |A| ≤ m` (`BitString.two_mul_card_agree_xorMajority_le`). This bounds the correlation by
`(2 N / 2 ^ ℓ) ^ k` (`BitString.abs_expect_signVal_xorMajority_mul_signVal_le_card`), and
`N ≤ d C(ℓ, m) ≤ d 2 ^ ℓ / √ℓ`.

## Main definitions

* `Cslib.BitString.xorMajority`: the exclusive or of the majorities of `k` blocks of `ℓ` bits.

## Main results

* `Cslib.BitString.exists_mem_lowDegree_forall_weight_le_eq`: every function agrees on the strings
  of weight at most `D` with a function of degree at most `D`.
* `Cslib.BitString.exists_eq_add_majority_mul`: every function on `2 m + 1` bits is `q + Maj · r`
  with `q` and `r` of degree at most `m`.
* `Cslib.BitString.two_mul_card_agree_xorMajority_le`: a function of degree `d` over any field of
  characteristic `2` agrees with the exclusive or of the majorities on few inputs.
* `Cslib.BitString.abs_expect_signVal_xorMajority_mul_signVal_le_card`: the correlation bound in
  terms of the number of sets of bits just below half of a block.
* `Cslib.BitString.abs_expect_signVal_xorMajority_mul_signVal_le`: the correlation is at most
  `(2 d / √ℓ) ^ k` over any field of characteristic `2`.

## References

* [E. Chattopadhyay, P. Hatami, C. H. Lee, S. Lovett, A. Tal, E. Viola, *Exponential Correlation
  Bounds for Polynomials*][CHLLTV2026], `arXiv:2609.28839v1` (initial `𝔽₂` weight-function proof;
  `v2` presents the all-field versatile-function proof).
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-- The exclusive or of the majorities of the `k` blocks `block x i` of `ℓ` consecutive bits of a
string `x` of `k * ℓ` bits. -/
@[expose] def xorMajority (k ℓ : ℕ) : BooleanFunction (k * ℓ) :=
  fun x => parity k fun i => majority ℓ (block x i)

/-! ### Interpolation and the majority decomposition -/

section Interpolation

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Interpolation on a Hamming ball**: every function agrees on the strings of weight at most `D`
with a function of degree at most `D`. -/
theorem exists_mem_lowDegree_forall_weight_le_eq (D : ℕ) (f : BitString n → R) :
    ∃ q ∈ lowDegree R (Fin n) D, ∀ x, weight x ≤ D → q x = f x :=
  Submodule.span_induction (s := monomial R '' {S | #S ≤ Fintype.card (Fin n)})
    (p := fun f _ => ∃ q ∈ lowDegree R (Fin n) D, ∀ x, weight x ≤ D → q x = f x)
    (fun _ ⟨S, _, hS⟩ => hS ▸ if h : #S ≤ D then
      ⟨monomial R S, monomial_mem_lowDegree h, fun _ _ => rfl⟩
    else ⟨0, zero_mem _, fun x hx => by
      rw [Pi.zero_apply, monomial_apply, ite_eq_right fun h' =>
        h ((card_le_card fun i hi => by simpa using h' i hi).trans hx)]⟩)
    ⟨0, zero_mem _, fun _ _ => rfl⟩
    (fun _ _ _ _ ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩ =>
      ⟨p + q, add_mem hp hq, fun x hx => by simp [hpx x hx, hqx x hx]⟩)
    (fun c _ _ ⟨p, hp, hpx⟩ =>
      ⟨c • p, Submodule.smul_mem _ c hp, fun x hx => by simp [hpx x hx]⟩)
    (mem_lowDegree_self f)

/-- **The majority decomposition**: every function on `2 m + 1` bits is `q + Maj · r`, with the
majority read as `0` or `1` in `R` and `q` and `r` of degree at most `m`. The function `q`
interpolates on the strings of weight at most `m`, where the majority is false, and `r` on the
others, which are the negations of the former
[Chattopadhyay et al., arXiv:2609.28839v1, Section 2.1][CHLLTV2026]. -/
theorem exists_eq_add_majority_mul {m : ℕ} (f : BitString (2 * m + 1) → R) :
    ∃ q ∈ lowDegree R (Fin (2 * m + 1)) m, ∃ r ∈ lowDegree R (Fin (2 * m + 1)) m,
      ∀ x, f x = q x + bitVal R (majority (2 * m + 1) x) * r x := by
  obtain ⟨q, hq, hqf⟩ := exists_mem_lowDegree_forall_weight_le_eq m f
  obtain ⟨r, hr, hrf⟩ := exists_mem_lowDegree_forall_weight_le_eq m
    fun x => f (fun i => !x i) - q (fun i => !x i)
  refine ⟨q, hq, _, comp_not_mem_lowDegree hr, fun x => ?_⟩
  by_cases hx : weight x ≤ m
  · simp [Bool.eq_false_iff.2 ((majority_eq_true_iff (n := 2 * m + 1) (x := x)).not.2 (by omega)),
      hqf x hx]
  · have hnot := weight_not x
    simp only [Fintype.card_fin] at hnot
    simp only [(majority_eq_true_iff (n := 2 * m + 1) (x := x)).2 (by omega), bitVal_true, one_mul,
      hrf (fun i => !x i) (by omega), Bool.not_not]
    ring

end Interpolation

/-! ### Counting the tuples whose first good flag is unset -/

section Counting

variable {α : Type*} {k : ℕ}

/-- The flag of the first coordinate of `a` whose first component satisfies `g` is unset. -/
@[expose] def FirstFlagUnset (g : α → Prop) (a : Fin k → α × Bool) : Prop :=
  ∀ i, g (a i).1 → (∀ j < i, ¬g (a j).1) → (a i).2 = false

instance (g : α → Prop) [DecidablePred g] :
    DecidablePred (FirstFlagUnset (k := k) g) :=
  fun a => inferInstanceAs (Decidable (∀ i, g (a i).1 → (∀ j < i, ¬g (a j).1) → (a i).2 = false))

/-- Flip the flag of the first coordinate of `a` whose first component satisfies `g`. -/
private def flipFirst (g : α → Prop) [DecidablePred g] (a : Fin k → α × Bool) (i : Fin k) :
    α × Bool :=
  if g (a i).1 ∧ ∀ j < i, ¬g (a j).1 then ((a i).1, !(a i).2) else a i

variable {g : α → Prop} [DecidablePred g]

private theorem fst_flipFirst (a : Fin k → α × Bool) (i : Fin k) :
    (flipFirst g a i).1 = (a i).1 := by
  unfold flipFirst
  split_ifs <;> rfl

private theorem flipFirst_flipFirst (a : Fin k → α × Bool) : flipFirst g (flipFirst g a) = a :=
  funext fun i => by
    nth_rw 1 [flipFirst]
    simp only [fst_flipFirst]
    unfold flipFirst
    split_ifs <;> simp

/-- At most one coordinate is the first to satisfy `p`. -/
private theorem eq_of_forall_lt_not {p : Fin k → Prop} {i j : Fin k} (hi : p i)
    (hmi : ∀ t < i, ¬p t) (hj : p j) (hmj : ∀ t < j, ¬p t) : i = j := by
  obtain h | rfl | h := lt_trichotomy i j
  exacts [absurd hi (hmj i h), rfl, absurd hj (hmi j h)]

omit [DecidablePred g] in
theorem firstFlagUnset_iff {a : Fin k → α × Bool} {i : Fin k} (hi : g (a i).1)
    (hmi : ∀ j < i, ¬g (a j).1) : FirstFlagUnset g a ↔ (a i).2 = false :=
  ⟨fun h => h i hi hmi, fun h _ hj hmj => eq_of_forall_lt_not hi hmi hj hmj ▸ h⟩

/-- For each tuple `a`, `a` and `flipFirst g a` together satisfy `FirstFlagUnset g` once when some
coordinate satisfies `g`, and twice when none does. -/
private theorem ite_firstFlagUnset_add_flipFirst (a : Fin k → α × Bool) :
    ((if FirstFlagUnset g a then 1 else 0) +
      if FirstFlagUnset g (flipFirst g a) then 1 else 0) =
      1 + if ∀ i, ¬g (a i).1 then 1 else 0 := by
  by_cases h : ∃ i, g (a i).1
  · have hi := Fin.find_spec h
    have hmi : ∀ j < Fin.find _ h, ¬g (a j).1 := fun _ => Fin.find_min h
    have e₁ := firstFlagUnset_iff hi hmi
    have e₂ := firstFlagUnset_iff ((fst_flipFirst (g := g) a _).symm ▸ hi)
      fun j hj => (fst_flipFirst (g := g) a j).symm ▸ hmi j hj
    rw [flipFirst, ite_eq_left ⟨hi, hmi⟩] at e₂
    cases hb : (a (Fin.find _ h)).2 <;> simp_all
  · simp [FirstFlagUnset, fst_flipFirst, not_exists.1 h]

/-- Flipping the flag of the first coordinate whose first component satisfies `g` pairs the tuples
in which that flag is unset with the others, except for the tuples without such a coordinate. -/
theorem two_mul_card_filter_firstFlagUnset (S : Finset α) (k : ℕ) :
    2 * #{a ∈ Fintype.piFinset fun _ : Fin k => S ×ˢ (univ : Finset Bool) | FirstFlagUnset g a} =
      (2 * #S) ^ k + (2 * #{A ∈ S | ¬g A}) ^ k := by
  set P := Fintype.piFinset fun _ : Fin k => S ×ˢ (univ : Finset Bool)
  have hP (a : Fin k → α × Bool) : flipFirst g a ∈ P ↔ a ∈ P := by
    simp only [P, Fintype.mem_piFinset, mem_product, mem_univ, and_true, fst_flipFirst]
  have hflip : #{a ∈ P | FirstFlagUnset g (flipFirst g a)} = #{a ∈ P | FirstFlagUnset g a} :=
    card_nbij' (flipFirst g) (flipFirst g)
      (fun a ha => by simpa [hP] using ha)
      (fun a ha => by simpa [hP, flipFirst_flipFirst] using ha)
      (fun a _ => flipFirst_flipFirst a) (fun a _ => flipFirst_flipFirst a)
  have hsum := sum_congr (s₁ := P) rfl fun a _ => ite_firstFlagUnset_add_flipFirst (g := g) a
  simp only [sum_add_distrib, ← card_filter, hflip, sum_const, smul_eq_mul, mul_one] at hsum
  have hnone : {a ∈ P | ∀ i, ¬g (a i).1} =
      Fintype.piFinset fun _ : Fin k => {A ∈ S | ¬g A} ×ˢ (univ : Finset Bool) := by
    ext a
    simp only [P, mem_filter, Fintype.mem_piFinset, mem_product, mem_univ, and_true, ← forall_and]
  rw [two_mul, hsum, hnone]
  simp [P, Fintype.card_piFinset, mul_comm]

end Counting

/-! ### Products of monomials and majorities of blocks -/

section Blocks

variable {F : Type*} [Field F] {k m : ℕ}

/-- The submodule of `R`-valued functions on `BitString n` that agree on `E` with some element
of `V`. -/
@[expose] def agreeSubmodule {R : Type*} [Semiring R] {n : ℕ} (E : Finset (BitString n))
    (V : Submodule R (BitString n → R)) :
    Submodule R (BitString n → R) where
  carrier := {f | ∃ g ∈ V, ∀ x ∈ E, g x = f x}
  add_mem' := fun ⟨g, hg, hgx⟩ ⟨g', hg', hgx'⟩ =>
    ⟨g + g', add_mem hg hg', fun x hx => by simp [hgx x hx, hgx' x hx]⟩
  zero_mem' := ⟨0, zero_mem _, fun _ _ => rfl⟩
  smul_mem' := fun c _ ⟨g, hg, hgx⟩ =>
    ⟨c • g, Submodule.smul_mem _ c hg, fun x hx => by simp [hgx x hx]⟩

/-- The majority of `2 m + 1` bits, in `F`. -/
private def majVal (y : BitString (2 * m + 1)) : F :=
  bitVal F (majority (2 * m + 1) y)

/-- The monomial of `c.1` on a block, times the majority of the block if `c.2`. -/
private def atom (c : Finset (Fin (2 * m + 1)) × Bool) : BitString (2 * m + 1) → F :=
  (if c.2 then majVal else 1) * monomial F c.1

/-- The weight of `atom c`: the size of its monomial, or `m + 1` if it carries the majority. -/
private def atomWeight (m : ℕ) (c : Finset (Fin (2 * m + 1)) × Bool) : ℕ :=
  if c.2 then m + 1 else #c.1

/-- The span of the atoms of weight at most `w` whose monomials have at most `m` bits. -/
private def atomSpan (F : Type*) [Field F] (m w : ℕ) : Submodule F (BitString (2 * m + 1) → F) :=
  Submodule.span F (atom '' {c | #c.1 ≤ m ∧ atomWeight m c ≤ w})

/-- The product over the blocks of the atoms `a i`. -/
private def gen (a : Fin k → Finset (Fin (2 * m + 1)) × Bool) (x : BitString (k * (2 * m + 1))) :
    F :=
  ∏ i, atom (a i) (block x i)

/-- The weight of `gen a`: the sum of the weights of its atoms. -/
private def genWeight (m : ℕ) (a : Fin k → Finset (Fin (2 * m + 1)) × Bool) : ℕ :=
  ∑ i, atomWeight m (a i)

/-- The span of the products of weight at most `r` whose monomials have at most `m` bits. -/
private def genSpan (F : Type*) [Field F] (k m r : ℕ) :
    Submodule F (BitString (k * (2 * m + 1)) → F) :=
  Submodule.span F (gen '' {a | (∀ i, #(a i).1 ≤ m) ∧ genWeight m a ≤ r})

private theorem majVal_mul_atom (c : Finset (Fin (2 * m + 1)) × Bool) :
    (majVal : BitString (2 * m + 1) → F) * atom c = atom (c.1, true) := funext fun y => by
  cases h : c.2 <;> cases hm : majority (2 * m + 1) y <;> simp [atom, majVal, h, hm]

private theorem atom_false (A : Finset (Fin (2 * m + 1))) :
    (atom (A, false) : BitString (2 * m + 1) → F) = monomial F A := by
  simp [atom]

private theorem atomSpan_mono {w w' : ℕ} (h : w ≤ w') : atomSpan F m w ≤ atomSpan F m w' :=
  Submodule.span_mono (Set.image_mono fun _ hc => ⟨hc.1, hc.2.trans h⟩)

/-- The atoms span all functions on a block. -/
private theorem atomSpan_eq_top : atomSpan F m (m + 1) = ⊤ := eq_top_iff.2 fun f _ => by
  obtain ⟨q, hq, r, hr, hf⟩ := exists_eq_add_majority_mul (R := F) f
  have hspan (b : Bool) : lowDegree F (Fin (2 * m + 1)) m ≤
      (atomSpan F m (m + 1)).comap (LinearMap.mulLeft F (if b then majVal else 1)) :=
    Submodule.span_le.2 fun ⦃_⦄ ⟨A, hA, hAx⟩ => hAx ▸ Submodule.subset_span
      ⟨(A, b), ⟨hA, by cases b <;> simp [atomWeight, Nat.le_succ_of_le hA]⟩, rfl⟩
  exact funext hf ▸ add_mem (by simpa using hspan false hq) (hspan true hr)

/-- Multiplying an atom by a variable of its block raises its weight by at most one. -/
private theorem bitVal_mul_atom_mem {c : Finset (Fin (2 * m + 1)) × Bool} (hc : #c.1 ≤ m)
    (j : Fin (2 * m + 1)) :
    (fun y : BitString (2 * m + 1) => bitVal F (y j)) * atom c ∈
      atomSpan F m (atomWeight m c + 1) := by
  obtain ⟨A, b⟩ := c
  by_cases h : b = false ∧ #A < m
  · obtain ⟨rfl, hA⟩ := h
    refine Submodule.subset_span
      ⟨(insert j A, false), ⟨(card_insert_le j A).trans hA, card_insert_le j A⟩, ?_⟩
    rw [atom_false, atom_false, ← monomial_singleton, monomial_mul, insert_eq]
  · refine atomSpan_mono ?_ (atomSpan_eq_top (F := F) (m := m) ▸ Submodule.mem_top)
    cases b <;>
      simp only [atomWeight, Bool.false_eq_true, ↓reduceIte, true_and, not_lt] at h ⊢ <;> omega

private theorem gen_update (a : Fin k → Finset (Fin (2 * m + 1)) × Bool) (i : Fin k)
    (c : Finset (Fin (2 * m + 1)) × Bool) (x : BitString (k * (2 * m + 1))) :
    (gen (Function.update a i c) x : F) =
      atom c (block x i) * ∏ j ∈ univ.erase i, atom (a j) (block x j) :=
  prod_apply_update_of_mem (mem_univ i) (fun j y => atom y (block x j)) a c

private theorem genWeight_update (a : Fin k → Finset (Fin (2 * m + 1)) × Bool) (i : Fin k)
    (c : Finset (Fin (2 * m + 1)) × Bool) :
    genWeight m (Function.update a i c) =
      atomWeight m c + ∑ j ∈ univ.erase i, atomWeight m (a j) :=
  sum_apply_update_of_mem (mem_univ i) (fun _ => atomWeight m) a c

private theorem genWeight_eq (a : Fin k → Finset (Fin (2 * m + 1)) × Bool) (i : Fin k) :
    genWeight m a = atomWeight m (a i) + ∑ j ∈ univ.erase i, atomWeight m (a j) :=
  (add_sum_erase univ (fun j => atomWeight m (a j)) (mem_univ i)).symm

/-- Setting the flag of a block multiplies a product by the majority of the block. -/
private theorem gen_update_true (a : Fin k → Finset (Fin (2 * m + 1)) × Bool) (i : Fin k)
    (x : BitString (k * (2 * m + 1))) :
    (gen (Function.update a i ((a i).1, true)) x : F) = majVal (block x i) * gen a x := by
  rw [gen_update, ← majVal_mul_atom, Pi.mul_apply, mul_assoc, ← gen_update,
    Function.update_eq_self]

private theorem genSpan_mono {r s : ℕ} (h : r ≤ s) : genSpan F k m r ≤ genSpan F k m s :=
  Submodule.span_mono (Set.image_mono fun _ ha => ⟨ha.1, ha.2.trans h⟩)

/-- Putting a combination of atoms in place of the atom of one block of a product. -/
private theorem comp_block_mul_mem_genSpan {a : Fin k → Finset (Fin (2 * m + 1)) × Bool}
    (ha : ∀ i, #(a i).1 ≤ m) (i : Fin k) {w : ℕ} {f : BitString (2 * m + 1) → F}
    (hf : f ∈ atomSpan F m w) :
    (fun x => f (block x i) * ∏ j ∈ univ.erase i, atom (a j) (block x j)) ∈
      genSpan F k m (w + ∑ j ∈ univ.erase i, atomWeight m (a j)) := by
  let L := LinearMap.mulRight F (fun x => ∏ j ∈ univ.erase i, atom (a j) (block x j)) ∘ₗ
    LinearMap.funLeft F F fun x : BitString (k * (2 * m + 1)) => block x i
  refine (Submodule.span_le.2 ?_ : atomSpan F m w ≤ (genSpan F k m _).comap L) hf
  rintro _ ⟨c, ⟨hc, hcw⟩, rfl⟩
  exact Submodule.subset_span ⟨Function.update a i c,
    ⟨fun j => by by_cases hj : j = i <;> simp [hj, ha, hc],
      genWeight_update a i c ▸ Nat.add_le_add_right hcw _⟩,
    funext fun x => by simp [L, gen_update]⟩

/-- Multiplying by a variable raises the weight by at most one. -/
private theorem bitVal_mul_mem_genSpan (v : Fin (k * (2 * m + 1))) {r : ℕ}
    {f : BitString (k * (2 * m + 1)) → F} (hf : f ∈ genSpan F k m r) :
    (fun x => bitVal F (x v)) * f ∈ genSpan F k m (r + 1) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective v
  refine (Submodule.span_le.2 ?_ :
    genSpan F k m r ≤ (genSpan F k m (r + 1)).comap (LinearMap.mulLeft F _)) hf
  rintro _ ⟨a, ⟨ha, har⟩, rfl⟩
  have hmem := comp_block_mul_mem_genSpan ha i (bitVal_mul_atom_mem (F := F) (ha i) j)
  rw [add_right_comm, ← genWeight_eq] at hmem
  refine genSpan_mono (Nat.add_le_add_right har 1) ?_
  simpa only [LinearMap.mulLeft_apply, Pi.mul_def, gen, block,
    ← mul_prod_erase univ _ (mem_univ i), mul_assoc] using hmem

/-- Multiplying by a monomial raises the weight by at most its degree. -/
private theorem monomial_mul_mem_genSpan (S : Finset (Fin (k * (2 * m + 1)))) {r : ℕ}
    {f : BitString (k * (2 * m + 1)) → F} (hf : f ∈ genSpan F k m r) :
    monomial F S * f ∈ genSpan F k m (r + #S) := by
  induction S using Finset.induction_on with
  | empty => simpa using hf
  | insert v S hv ih =>
    rw [insert_eq, ← monomial_mul, monomial_singleton, mul_assoc, ← insert_eq,
      card_insert_of_notMem hv, ← add_assoc]
    exact bitVal_mul_mem_genSpan v ih

/-- **The multiplication lemma**: multiplying by a function of degree at most `d` raises the
weight by at most `d` [Chattopadhyay et al., arXiv:2609.28839v1, Lemma 2.2][CHLLTV2026]. -/
private theorem mul_mem_genSpan {d r : ℕ} {P f : BitString (k * (2 * m + 1)) → F}
    (hP : P ∈ lowDegree F (Fin (k * (2 * m + 1))) d) (hf : f ∈ genSpan F k m r) :
    P * f ∈ genSpan F k m (r + d) :=
  (Submodule.span_le.2 fun _ ⟨S, hS, hSe⟩ => hSe ▸
    genSpan_mono (Nat.add_le_add_left hS r) (monomial_mul_mem_genSpan S hf) :
      lowDegree F (Fin (k * (2 * m + 1))) d ≤
        (genSpan F k m (r + d)).comap (LinearMap.mulRight F f)) hP

/-- The products span all functions. -/
private theorem mem_genSpan (f : BitString (k * (2 * m + 1)) → F) :
    f ∈ genSpan F k m (k * (2 * m + 1)) := by
  have h1 : (1 : BitString (k * (2 * m + 1)) → F) ∈ genSpan F k m 0 :=
    Submodule.subset_span ⟨fun _ => (∅, false),
      ⟨fun _ => Nat.zero_le _, by simp [genWeight, atomWeight]⟩,
      funext fun _ => by simp [gen, atom_false]⟩
  simpa using mul_mem_genSpan (mem_lowDegree_self f) h1

/-- Parity in a characteristic-`2` field is the sum of the bits. -/
private theorem bitVal_parityOn [CharP F 2] {n : ℕ} (s : Finset (Fin n)) (y : BitString n) :
    bitVal F (parityOn s y) = ∑ i ∈ s, bitVal F (y i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [parityOn_insert hi, sum_insert hi, ← ih]
    cases y i <;> cases parityOn s y <;> simp [CharTwo.add_self_eq_zero]

/-- The exclusive or of the majorities, in a characteristic-`2` field. -/
private theorem bitVal_xorMajority [CharP F 2] (x : BitString (k * (2 * m + 1))) :
    bitVal F (xorMajority k (2 * m + 1) x) = ∑ i, majVal (block x i) :=
  bitVal_parityOn univ _

/-- Clearing the flag at the first block `i` where `#(a i).1 + d ≤ m` and setting the flag at any
other block `j ≠ i` yields a generator in the allowed span. -/
private theorem gen_update_update_mem_span_firstFlagUnset {d : ℕ}
    {a : Fin k → Finset (Fin (2 * m + 1)) × Bool} (ha : ∀ t, #(a t).1 ≤ m) {i j : Fin k}
    (hi : #(a i).1 + d ≤ m) (hmi : ∀ t < i, ¬#(a t).1 + d ≤ m) (hj : j ≠ i) :
    let a' := Function.update a i ((a i).1, false)
    gen (F := F) (Function.update a' j ((a' j).1, true)) ∈
      Submodule.span F (gen '' {b | (∀ t, #(b t).1 ≤ m) ∧
        FirstFlagUnset (fun A : Finset (Fin (2 * m + 1)) => #A + d ≤ m) b}) := by
  intro a'
  have hfst (t : Fin k) : (Function.update a' j ((a' j).1, true) t).1 = (a t).1 := by
    rcases eq_or_ne t j with rfl | htj <;> rcases eq_or_ne t i with rfl | hti <;> simp [a', *]
  refine Submodule.subset_span ⟨_, ⟨fun t => hfst t ▸ ha t, fun t ht hmt => ?_⟩, rfl⟩
  simp only [hfst] at ht hmt
  rw [← eq_of_forall_lt_not hi hmi ht hmt, Function.update_of_ne hj.symm]
  simp [a']

/-- When `P x = ∑ j, majVal (block x j)` and `(a i).2 = true`, replacing the majority of block `i`
using `P` decomposes `gen a` at `x` into `P * gen a'` plus the sum over `j ≠ i`. -/
private theorem mul_gen_update_false_add_sum_erase_eq [CharP F 2]
    {P : BitString (k * (2 * m + 1)) → F} {x : BitString (k * (2 * m + 1))}
    (hx : P x = ∑ j, majVal (block x j))
    {a : Fin k → Finset (Fin (2 * m + 1)) × Bool} {i : Fin k} (hb : (a i).2 = true) :
    let a' := Function.update a i ((a i).1, false)
    (P * gen (F := F) a' +
        ∑ j ∈ univ.erase i, gen (F := F) (Function.update a' j ((a' j).1, true))) x =
      gen (F := F) a x := by
  intro a'
  rw [← show Function.update a' i ((a' i).1, true) = a by simp [a', ← hb]]
  simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, gen_update_true]
  rw [← sum_mul, ← add_mul, hx, ← add_sum_erase univ (fun j => majVal (block x j))
    (mem_univ i), add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **The agreement lemma**: on inputs where `P` agrees with the exclusive or of the majorities,
every function agrees with a combination of products in which the first block whose monomial has
at most `m - d` bits does not carry its majority
[Chattopadhyay et al., arXiv:2609.28839v1, Lemma 2.3][CHLLTV2026]. -/
private theorem exists_mem_span_firstFlagUnset_eq [CharP F 2] {d : ℕ}
    {P : BitString (k * (2 * m + 1)) → F}
    (hP : P ∈ lowDegree F (Fin (k * (2 * m + 1))) d)
    {E : Finset (BitString (k * (2 * m + 1)))} (hE : ∀ x ∈ E, P x = ∑ i, majVal (block x i))
    (f : BitString (k * (2 * m + 1)) → F) :
    ∃ g ∈ Submodule.span F ((gen (F := F)) '' {a | (∀ i, #(a i).1 ≤ m) ∧
        FirstFlagUnset (fun A : Finset (Fin (2 * m + 1)) => #A + d ≤ m) a}),
      ∀ x ∈ E, g x = f x := by
  let U := agreeSubmodule E (Submodule.span F ((gen (F := F)) '' {a | (∀ i, #(a i).1 ≤ m) ∧
    FirstFlagUnset (fun A : Finset (Fin (2 * m + 1)) => #A + d ≤ m) a}))
  have hgen (w : ℕ) : genSpan F k m w ≤ U := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ⟨ha, hw⟩, rfl⟩
      by_cases hall : FirstFlagUnset (fun A : Finset (Fin (2 * m + 1)) => #A + d ≤ m) a
      · exact ⟨gen a, Submodule.subset_span ⟨a, ⟨ha, hall⟩, rfl⟩, fun _ _ => rfl⟩
      simp only [FirstFlagUnset, not_forall, Bool.not_eq_false] at hall
      obtain ⟨i, hi, hmi, hb⟩ := hall
      let a' := Function.update a i ((a i).1, false)
      have ha' (j : Fin k) : #(a' j).1 ≤ m := by
        rcases eq_or_ne j i with rfl | hj <;> simp [a', ha j, *]
      have hlt : genWeight m a' + d < w := by
        have := genWeight_eq a i
        rw [genWeight_update]
        simp only [atomWeight, hb, ↓reduceIte, Bool.false_eq_true] at this ⊢
        omega
      obtain ⟨g, hg, hgx⟩ := add_mem
        (ih _ hlt (mul_mem_genSpan hP (Submodule.subset_span ⟨a', ⟨ha', le_rfl⟩, rfl⟩)))
        (Submodule.sum_mem U fun j hj =>
          ⟨_, gen_update_update_mem_span_firstFlagUnset ha hi hmi (ne_of_mem_erase hj),
            fun _ _ => rfl⟩)
      exact ⟨g, hg, fun x hx =>
        (hgx x hx).trans (mul_gen_update_false_add_sum_erase_eq (hE x hx) hb)⟩
  exact hgen (k * (2 * m + 1)) (mem_genSpan f)

end Blocks

/-! ### Counting dimensions -/

/-- Twice the cardinality of `FirstFlagUnset p` on `k` blocks of small subsets
`S = {A : Finset (Fin (2 * m + 1)) | #A ≤ m}` is at most
`2 ^ (k * (2 * m + 1)) + (2 * #{A | #A ≤ m ∧ ¬p A}) ^ k`. -/
theorem two_mul_card_filter_firstFlagUnset_small_le (k m : ℕ)
    (p : Finset (Fin (2 * m + 1)) → Prop) [DecidablePred p] :
    2 * #{a ∈ Fintype.piFinset fun _ : Fin k =>
        ({A : Finset (Fin (2 * m + 1)) | #A ≤ m} : Finset _) ×ˢ (univ : Finset Bool) |
        FirstFlagUnset p a} ≤
      2 ^ (k * (2 * m + 1)) + (2 * #{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ ¬p A}) ^ k := by
  set S : Finset (Finset (Fin (2 * m + 1))) := {A | #A ≤ m}
  have hS : 2 * #S ≤ 2 ^ (2 * m + 1) := by
    simpa [S, show ∀ n : ℕ, 2 * n ≤ 2 * m + 1 ↔ n ≤ m by omega] using
      two_mul_card_small_le (2 * m + 1)
  calc
    _ = (2 * #S) ^ k + (2 * #{A ∈ S | ¬p A}) ^ k := two_mul_card_filter_firstFlagUnset S k
    _ ≤ (2 ^ (2 * m + 1)) ^ k + (2 * #{A ∈ S | ¬p A}) ^ k := by gcongr
    _ = _ := by
      rw [← pow_mul, Nat.mul_comm (2 * m + 1)]
      simp only [S, filter_filter]

/-- **A function of low degree agrees with the exclusive or of majorities on few inputs**: if `P`
has degree at most `d` over any field `F` of characteristic `2` on `k` blocks of `2 m + 1` bits,
twice the number of inputs on which `P` agrees with the exclusive or of the majorities of the
blocks is at most `2 ^ (k (2 m + 1)) + (2 N) ^ k`, where `N` is the number of sets `A` of bits of
a block with `m - d < |A| ≤ m`
[Chattopadhyay et al., arXiv:2609.28839v1, Section 2.3][CHLLTV2026]. -/
theorem two_mul_card_agree_xorMajority_le {F : Type*} [Field F] [DecidableEq F] [CharP F 2]
    {k m d : ℕ} {P : BitString (k * (2 * m + 1)) → F}
    (hP : P ∈ lowDegree F (Fin (k * (2 * m + 1))) d) :
    2 * #{x | P x = bitVal F (xorMajority k (2 * m + 1) x)} ≤
      2 ^ (k * (2 * m + 1)) +
        (2 * #{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + d}) ^ k := by
  set S : Finset (Finset (Fin (2 * m + 1))) := {A | #A ≤ m}
  set T := {a ∈ Fintype.piFinset fun _ : Fin k => S ×ˢ (univ : Finset Bool) |
    FirstFlagUnset (fun A : Finset (Fin (2 * m + 1)) => #A + d ≤ m) a}
  set E := ({x | P x = bitVal F (xorMajority k (2 * m + 1) x)} : Finset _)
  have hE : #E ≤ #T :=
      LinearAlgebra.card_le_of_forall_exists_mem_span_eq E T (gen (F := F)) fun f => by
    obtain ⟨g, hg, hgx⟩ := exists_mem_span_firstFlagUnset_eq hP (E := E)
      (fun x hx => (mem_filter.1 hx).2.trans (bitVal_xorMajority x)) f
    refine ⟨g, ?_, hgx⟩
    convert hg using 3
    ext a
    simp [T, S, Fintype.mem_piFinset]
  simpa only [not_le] using (Nat.mul_le_mul_left 2 hE).trans
    (two_mul_card_filter_firstFlagUnset_small_le k m fun A => #A + d ≤ m)

/-! ### Correlation -/

/-- If `p` and its negation each agree with `f` on at most `(2 ^ n + B) / 2` inputs, the
correlation of `f` and `p` is at most `B / 2 ^ n`. -/
theorem abs_expect_signVal_mul_le_of_two_mul_card_le {n : ℕ} {f p : BooleanFunction n}
    {B : ℝ} (h₁ : 2 * (#{x | p x = f x} : ℝ) ≤ 2 ^ n + B)
    (h₂ : 2 * (#{x | (!p x) = f x} : ℝ) ≤ 2 ^ n + B) :
    |𝔼 x, signVal (f x) * signVal (p x)| ≤ B / 2 ^ n := by
  have hnot (x : BitString n) : (!p x) = f x ↔ ¬p x = f x := by cases f x <;> cases p x <;> decide
  have hd : hammingDist f p = #{x | (!p x) = f x} := by simp only [hammingDist, hnot, ne_comm]
  have hsum : (#{x | p x = f x} : ℝ) + #{x | (!p x) = f x} = 2 ^ n := by
    simp only [hnot, ← Nat.cast_add, card_filter_add_card_filter_not, card_univ,
      BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  rw [expect_signVal_mul_signVal, Fintype.card_fin, hd,
    show 1 - 2 * (#{x | (!p x) = f x} : ℝ) / 2 ^ n =
      (2 ^ n - 2 * #{x | (!p x) = f x}) / 2 ^ n by field_simp,
    abs_div, abs_of_pos hpos, div_le_div_iff_of_pos_right hpos, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **The correlation bound by the middle band**: for a Boolean function `p` of degree at most `d`
over any field `F` of characteristic `2` on `k` blocks of `2 m + 1` bits, the correlation of the
exclusive or of the majorities of the blocks with `p`, read as signs, is at most
`(2 N / 2 ^ (2 m + 1)) ^ k` in absolute value, where `N` is the number of sets `A` of bits of a
block with `m - d < |A| ≤ m`
[Chattopadhyay et al., arXiv:2609.28839v1, Section 2.3][CHLLTV2026]. -/
theorem abs_expect_signVal_xorMajority_mul_signVal_le_card {F : Type*} [Field F] [CharP F 2]
    {k m d : ℕ} {p : BooleanFunction (k * (2 * m + 1))}
    (hp : (fun x => bitVal F (p x)) ∈ lowDegree F (Fin (k * (2 * m + 1))) d) :
    |𝔼 x, signVal (xorMajority k (2 * m + 1) x) * signVal (p x)| ≤
      (2 * #{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + d} /
        2 ^ (2 * m + 1)) ^ k := by
  classical
  have hinj (a b : Bool) : bitVal F a = bitVal F b ↔ a = b := by cases a <;> cases b <;> simp
  have h₁ := two_mul_card_agree_xorMajority_le hp
  have h₂ := two_mul_card_agree_xorMajority_le
    ((funext fun x => by simp [bitVal_not] :
      (fun x => bitVal F (!p x)) = 1 - fun x => bitVal F (p x)) ▸ one_sub_mem_lowDegree hp)
  simp only [hinj] at h₁ h₂
  rw [div_pow, ← pow_mul, Nat.mul_comm (2 * m + 1)]
  exact abs_expect_signVal_mul_le_of_two_mul_card_le (by exact_mod_cast h₁) (by exact_mod_cast h₂)

/-- The sets of bits just below half of a block are few: at most `d` middle binomial
coefficients. -/
theorem card_filter_card_le_le_choose (m d : ℕ) :
    #{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + d} ≤ d * (2 * m + 1).choose m := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  calc
    _ ≤ #((Icc (m + 1 - d) m).biUnion fun s => powersetCard s (univ : Finset (Fin (2 * m + 1)))) :=
      card_le_card fun A hA => by
        obtain ⟨hle, hgt⟩ := (mem_filter.1 hA).2
        exact mem_biUnion.2
          ⟨#A, mem_Icc.2 ⟨by omega, hle⟩, mem_powersetCard.2 ⟨subset_univ A, rfl⟩⟩
    _ ≤ #(Icc (m + 1 - d) m) * (2 * m + 1).choose m :=
      card_biUnion_le_card_mul _ _ _ fun s _ => by
        simpa [card_powersetCard, hdiv] using Nat.choose_le_middle s (2 * m + 1)
    _ ≤ d * (2 * m + 1).choose m := by
      simpa only [Nat.card_Icc] using
        Nat.mul_le_mul_right ((2 * m + 1).choose m) (show m + 1 - (m + 1 - d) ≤ d by omega)

/-- The middle binomial coefficient of an odd number `ℓ` is at most `2 ^ ℓ / √ℓ`. -/
theorem choose_mul_sqrt_le (m : ℕ) :
    ((2 * m + 1).choose m : ℝ) * √((2 * m + 1 : ℕ) : ℝ) ≤ 2 ^ (2 * m + 1) := by
  have h2 : (2 * m + 1).choose m ^ 2 * (2 * m + 1 + 1) ≤ 4 ^ (2 * m + 1) := by
    simpa only [show (2 * m + 1) / 2 = m by omega] using choose_half_sq_mul_le (2 * m + 1)
  have h' : ((2 * m + 1).choose m : ℝ) ^ 2 * (2 * m + 1 : ℕ) ≤ (2 ^ (2 * m + 1)) ^ 2 := by
    exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans
      (h2.trans_eq (pow_right_comm 2 (2 * m + 1) 2).symm)
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 ^ (2 * m + 1)),
    ← Real.sqrt_sq (Nat.cast_nonneg _), ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt h'

/-- **Exponential correlation bound for polynomials over characteristic-`2` fields**: for odd `ℓ`,
the correlation of the exclusive or of the majorities of `k` disjoint blocks of `ℓ` bits with a
Boolean function `p` of degree at most `d` over any field `F` of characteristic `2` (in particular
`ZMod 2`), read as signs, is at most `(2 d / √ℓ) ^ k` in absolute value
[Chattopadhyay et al., arXiv:2609.28839v1, Theorem 1.1][CHLLTV2026]. -/
theorem abs_expect_signVal_xorMajority_mul_signVal_le {F : Type*} [Field F] [CharP F 2]
    {k ℓ d : ℕ} (hℓ : Odd ℓ) {p : BooleanFunction (k * ℓ)}
    (hp : (fun x => bitVal F (p x)) ∈ lowDegree F (Fin (k * ℓ)) d) :
    |𝔼 x, signVal (xorMajority k ℓ x) * signVal (p x)| ≤ (2 * d / √ℓ) ^ k := by
  obtain ⟨m, rfl⟩ := hℓ
  refine (abs_expect_signVal_xorMajority_mul_signVal_le_card hp).trans
    (pow_le_pow_left₀ (by positivity) ?_ k)
  have hN : (#{A : Finset (Fin (2 * m + 1)) | #A ≤ m ∧ m < #A + d} : ℝ) ≤
      d * (2 * m + 1).choose m := by exact_mod_cast card_filter_card_le_le_choose m d
  have hC := choose_mul_sqrt_le m
  rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 (by positivity))]
  calc _ ≤ 2 * (d * (2 * m + 1).choose m) * √((2 * m + 1 : ℕ) : ℝ) := by gcongr
    _ = 2 * d * ((2 * m + 1).choose m * √((2 * m + 1 : ℕ) : ℝ)) := by ring
    _ ≤ 2 * d * 2 ^ (2 * m + 1) := by gcongr

end Cslib.BitString
