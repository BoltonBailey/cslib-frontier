/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Probability.PMF.Expect

/-!
# Combinatorial Nisan–Wigderson designs and reconstructions

An `(ℓ, n, a)`-design with `m` blocks is a family of `m` subsets of `Fin ℓ`, each with `n` elements,
any two of which share at most `a` elements
[NisanWigderson1994], [Arora and Barak, Chapter 20][AroraBarak09].

This Layer-0 module holds the pure combinatorial and finite-probability core shared between
randomness extractors (`CslibFrontier.Probability.Extractor.Trevisan`) and the Nisan–Wigderson
pseudorandom generator (`CslibFrontier.Crypto.Primitives.PRG.NisanWigderson`):

* `Cslib.Crypto.PRG.NisanWigderson.Design` and its block restriction, extension, overlap,
  dependency, and uniform-resampling operations.
* `Cslib.Crypto.PRG.NisanWigderson.Reconstruction`, its padding and deterministic guess, and its
  bit-length bound `Cslib.Crypto.PRG.NisanWigderson.reconstructionBits_le`.

## Main definitions

* `Cslib.Crypto.PRG.NisanWigderson.Design`: an `(ℓ, n, a)`-design with `m` blocks.
* `Cslib.Crypto.PRG.NisanWigderson.Design.restrict`,
  `Cslib.Crypto.PRG.NisanWigderson.Design.extend`: reading a block of a string, and overwriting it.
* `Cslib.Crypto.PRG.NisanWigderson.Design.overlap`: the positions of one block lying in another.
* `Cslib.Crypto.PRG.NisanWigderson.Reconstruction`: the data of a predictor, with the earlier
  output bits stored as tables.
* `Cslib.Crypto.PRG.NisanWigderson.Reconstruction.pad`,
  `Cslib.Crypto.PRG.NisanWigderson.Reconstruction.guess`: the padding string and guess of a
  reconstruction.
* `Cslib.Crypto.PRG.NisanWigderson.reconstructionBits`: the number of bits of a reconstruction.

## Main results

* `Cslib.Crypto.PRG.NisanWigderson.Design.card_overlap`,
  `Cslib.Crypto.PRG.NisanWigderson.Design.card_overlap_le`,
  `Cslib.Crypto.PRG.NisanWigderson.Design.dependsOn_restrict_extend`: with the bits outside block
  `i` fixed, block `j` depends on the bits in block `i` only through `D.overlap i j`, which has at
  most `a` positions for `j ≠ i`.
* `Cslib.Crypto.PRG.NisanWigderson.Design.uniformOfFintype_bind_eq`: overwriting block `i` of a
  uniform seed by independent uniform values leaves it uniform.
* `Cslib.Crypto.PRG.NisanWigderson.reconstructionBits_le`: a reconstruction has at most `m 2 ^ a`
  bits.
* `Cslib.Crypto.PRG.NisanWigderson.Design.exists_reconstruction_agreement_ge`: a deterministic test
  with advantage `ε` against a design yields a reconstruction agreeing with `f` on at least a
  `1 / 2 + ε / m` fraction of inputs.

## References

* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 20
* [S. Hirahara, *Non-black-box worst-case to average-case reductions within NP*][Hirahara2018]
-/

@[expose] public section

namespace Cslib.Crypto.PRG.NisanWigderson

open Cslib.Probability.PMF Finset
open scoped BigOperators

/-- An `(ℓ, n, a)`-design with `m` blocks [Arora and Barak, Chapter 20][AroraBarak09]: `m` subsets
of `Fin ℓ`, each with `n` elements, any two distinct ones sharing at most `a` elements. -/
structure Design (ℓ n a m : ℕ) where
  /-- The `i`-th block of the design. -/
  block : Fin m → Finset (Fin ℓ)
  /-- Every block has `n` elements. -/
  card_block (i : Fin m) : #(block i) = n
  /-- Two distinct blocks share at most `a` elements. -/
  card_inter_le {i j : Fin m} : i ≠ j → #(block i ∩ block j) ≤ a

variable {ℓ n a m : ℕ} {α : Type*}

section Design

/-- The bits of `z` in the `i`-th block of `D`, in increasing order of position. -/
def Design.restrict (D : Design ℓ n a m) (i : Fin m) (z : Fin ℓ → α) : Fin n → α :=
  z ∘ (D.block i).orderEmbOfFin (D.card_block i)

/-- The string that agrees with `w` outside the `i`-th block of `D` and carries the bits of `x`
on it, in increasing order of position. -/
def Design.extend (D : Design ℓ n a m) (i : Fin m) (x : Fin n → α) (w : Fin ℓ → α) :
    Fin ℓ → α := fun k =>
  if h : k ∈ D.block i then x (((D.block i).orderIsoOfFin (D.card_block i)).symm ⟨k, h⟩)
  else w k

/-- The positions in the `i`-th block of `D`, counted in increasing order, of the elements that
also lie in the `j`-th block. -/
def Design.overlap (D : Design ℓ n a m) (i j : Fin m) : Finset (Fin n) :=
  {k | (D.block i).orderEmbOfFin (D.card_block i) k ∈ D.block j}

variable (D : Design ℓ n a m)

private theorem orderEmbOfFin_orderIsoOfFin_symm {β : Type*} [LinearOrder β] (s : Finset β)
    {k : ℕ} (h : #s = k) (p : s) : s.orderEmbOfFin h ((s.orderIsoOfFin h).symm p) = p := by
  rw [← coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

@[simp]
theorem Design.restrict_apply (i : Fin m) (z : Fin ℓ → α) (k : Fin n) :
    D.restrict i z k = z ((D.block i).orderEmbOfFin (D.card_block i) k) :=
  rfl

@[simp]
theorem Design.extend_apply_orderEmbOfFin (i : Fin m) (x : Fin n → α) (w : Fin ℓ → α)
    (k : Fin n) : D.extend i x w ((D.block i).orderEmbOfFin (D.card_block i) k) = x k := by
  rw [Design.extend, dite_eq_left (orderEmbOfFin_mem _ _ k)]
  exact congrArg x ((OrderIso.symm_apply_eq _).2 (Subtype.ext (coe_orderIsoOfFin_apply _ _ k).symm))

theorem Design.extend_apply_of_notMem (i : Fin m) (x : Fin n → α) (w : Fin ℓ → α) {k : Fin ℓ}
    (hk : k ∉ D.block i) : D.extend i x w k = w k :=
  dite_eq_right hk

/-- Reading the `i`-th block of a string whose `i`-th block was overwritten by `x` gives `x`. -/
@[simp]
theorem Design.restrict_extend (i : Fin m) (x : Fin n → α) (w : Fin ℓ → α) :
    D.restrict i (D.extend i x w) = x :=
  funext fun _ => D.extend_apply_orderEmbOfFin ..

/-- Overwriting the `i`-th block of `z` by its own bits gives `z`. -/
@[simp]
theorem Design.extend_restrict (i : Fin m) (z : Fin ℓ → α) : D.extend i (D.restrict i z) z = z :=
  funext fun k => by
    by_cases hk : k ∈ D.block i <;> simp [Design.extend, hk, orderEmbOfFin_orderIsoOfFin_symm]

/-- Overwriting the `i`-th block twice keeps only the second overwrite. -/
@[simp]
theorem Design.extend_extend (i : Fin m) (x y : Fin n → α) (w : Fin ℓ → α) :
    D.extend i y (D.extend i x w) = D.extend i y w :=
  funext fun k => by by_cases hk : k ∈ D.block i <;> simp [Design.extend, hk]

/-- The positions of the `i`-th block lying in the `j`-th block are as many as the elements the
two blocks share. -/
theorem Design.card_overlap (i j : Fin m) : #(D.overlap i j) = #(D.block i ∩ D.block j) := by
  rw [← card_map ((D.block i).orderEmbOfFin (D.card_block i)).toEmbedding]
  refine congrArg Finset.card (Finset.ext fun p => ?_)
  simp only [Design.overlap, mem_map, mem_filter, mem_univ, true_and, mem_inter,
    RelEmbedding.coe_toEmbedding]
  exact ⟨fun ⟨k, hk, h⟩ => h ▸ ⟨orderEmbOfFin_mem _ _ k, hk⟩, fun ⟨hi, hj⟩ => by
    obtain ⟨k, rfl⟩ : p ∈ Set.range ((D.block i).orderEmbOfFin (D.card_block i)) := by
      simpa using hi
    exact ⟨k, hj, rfl⟩⟩

/-- For distinct blocks, at most `a` positions of the `i`-th block lie in the `j`-th block. -/
theorem Design.card_overlap_le {i j : Fin m} (hij : i ≠ j) : #(D.overlap i j) ≤ a :=
  (D.card_overlap i j).trans_le (D.card_inter_le hij)

/-- With the bits outside the `i`-th block fixed to those of `w`, the bits in the `j`-th block
depend on the bits `x` in the `i`-th block only through the positions in `D.overlap i j`. -/
theorem Design.dependsOn_restrict_extend (i j : Fin m) (w : Fin ℓ → α) :
    DependsOn (fun x : Fin n → α => D.restrict j (D.extend i x w)) (D.overlap i j) :=
  fun _ _ hxy => funext fun _ => by
    simp only [Design.restrict_apply, Design.extend]
    split_ifs with h
    · exact hxy _ (by simp [Design.overlap, orderEmbOfFin_orderIsoOfFin_symm, orderEmbOfFin_mem])
    · rfl

/-- The map `(w, x) ↦ (D.extend i x w, D.restrict i w)`, swapping the `i`-th block of `w` with
`x`, is an involution. -/
private theorem Design.involutive_extend_restrict (i : Fin m) :
    Function.Involutive fun p : (Fin ℓ → α) × (Fin n → α) =>
      (D.extend i p.2 p.1, D.restrict i p.1) :=
  fun ⟨_, _⟩ => by simp

end Design

section Uniform

variable [Fintype α] [Nonempty α]

/-- Overwriting the `i`-th block of a uniform seed by independent uniform values leaves it
uniform, inside an experiment: `(w, x) ↦ (D.extend i x w, D.restrict i w)` is a permutation. -/
theorem Design.uniformOfFintype_bind_eq {β : Type*} (D : Design ℓ n a m) (i : Fin m)
    (F : (Fin ℓ → α) → PMF β) :
    (uniformOfFintype (Fin ℓ → α)).bind F = (uniformOfFintype (Fin ℓ → α)).bind fun w =>
      (uniformOfFintype (Fin n → α)).bind fun x => F (D.extend i x w) :=
  (uniformOfFintype_bind_bind_fst_equiv
    (Function.Involutive.toPerm _ (D.involutive_extend_restrict (α := α) i)) F).symm

end Uniform

section Reconstruction

/-- A *reconstruction* for the design `D`: the data of the predictor that the reconstruction
builds from a deterministic test, with its random choices fixed and the earlier output bits stored
as tables. -/
structure Reconstruction (D : Design ℓ n a m) where
  /-- The position of the predicted bit. -/
  pos : Fin m
  /-- For each earlier position `j`, output bit `j` as a function of the input bits in
  `D.overlap pos j`. -/
  table : (j : Fin pos) → (D.overlap pos (Fin.castLE pos.isLt.le j) → Bool) → Bool
  /-- The candidate value of the predicted bit. -/
  bit : Bool
  /-- The padding bits after position `pos`. -/
  tail : {j : Fin m // pos < j} → Bool

namespace Reconstruction

variable {D : Design ℓ n a m}

/-- The padding of a reconstruction as a string of `m` bits, `false` up to position `pos`. -/
def pad (R : Reconstruction D) (j : Fin m) : Bool :=
  if h : R.pos < j then R.tail ⟨j, h⟩ else false

/-- The guess of a reconstruction at the input `x`: the test is run on the table values at `x` for
the positions before `pos`, the candidate bit at `pos`, and the padding after `pos`; the guess is
the candidate bit if the test accepts and its negation otherwise. -/
def guess (R : Reconstruction D) (test : (Fin m → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  if test fun j =>
      if h : (j : ℕ) < R.pos then R.table ⟨j, h⟩ fun k => x k
      else if j = R.pos then R.bit else R.pad j
    then R.bit else !R.bit

end Reconstruction

/-- The number of bits of a reconstruction at position `i`: `2 ^ #(D.overlap i j)` table entries
for each earlier position `j`, then `m - i - 1` padding bits and the candidate bit. -/
def reconstructionBits (D : Design ℓ n a m) (i : Fin m) : ℕ :=
  ∑ j : Fin i, 2 ^ #(D.overlap i (Fin.castLE i.isLt.le j)) + (m - (i : ℕ))

/-- A reconstruction has at most `m 2 ^ a` bits. -/
theorem reconstructionBits_le (D : Design ℓ n a m) (i : Fin m) :
    reconstructionBits D i ≤ m * 2 ^ a := by
  have htable : ∑ j : Fin i, (2 : ℕ) ^ #(D.overlap i (Fin.castLE i.isLt.le j)) ≤ i * 2 ^ a := by
    calc _ ≤ ∑ _j : Fin i, (2 : ℕ) ^ a := sum_le_sum fun j _ =>
          Nat.pow_le_pow_right two_pos (D.card_overlap_le (Fin.ne_of_gt j.isLt))
      _ = i * 2 ^ a := by simp
  have hpad : m - (i : ℕ) ≤ (m - i) * 2 ^ a := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)
  have hm : (i : ℕ) * 2 ^ a + (m - i) * 2 ^ a = m * 2 ^ a := by
    rw [← add_mul, Nat.add_sub_cancel' i.isLt.le]
  unfold reconstructionBits
  omega

/-- **Finite hybrid and hardwiring reconstruction**: if `0 < m` and a deterministic test accepts
outputs of the design `D` on `f` with probability at least `ε` more than uniform strings, then some
`Reconstruction D` guesses `f` on at least a `1 / 2 + ε / m` fraction of inputs. -/
theorem Design.exists_reconstruction_agreement_ge (D : Design ℓ n a m)
    (f : (Fin n → Bool) → Bool) (test : (Fin m → Bool) → Bool) (hm : 0 < m) {ε : ℝ}
    (hε : ε ≤
      ((((uniformOfFintype (Fin ℓ → Bool)).map fun y i => f (D.restrict i y)).map test)
          true).toReal -
        (((uniformOfFintype (Fin m → Bool)).map test) true).toReal) :
    ∃ R : Reconstruction D,
      1 / 2 + ε / (m : ℝ) ≤ (dens {x : Fin n → Bool | R.guess test x = f x} : ℝ) := by
  classical
  let ev (k : ℕ) (y : Fin ℓ → Bool) (u : Fin m → Bool) : Bool :=
    test fun j => if (j : ℕ) < k then f (D.restrict j y) else u j
  let hyb (k : ℕ) : ℝ := 𝔼 y, 𝔼 u, if ev k y u = true then 1 else 0
  have hhyb0 : hyb 0 = (((uniformOfFintype (Fin m → Bool)).map test) true).toReal := by
    simp only [hyb, ev, Nat.not_lt_zero, ↓reduceIte, Fintype.expect_const, Fintype.expect_boole,
      toReal_uniformOfFintype_map_apply_true]
  have hhybm : hyb m =
      ((((uniformOfFintype (Fin ℓ → Bool)).map fun y i => f (D.restrict i y)).map test)
        true).toReal := by
    simp only [hyb, ev, Fin.is_lt, ↓reduceIte]
    simp_rw [Fintype.expect_const]
    rw [Fintype.expect_boole, PMF.map_comp, toReal_uniformOfFintype_map_apply_true]
    rfl
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨i, -, hi_gap⟩ := exists_le_of_card_mul_le_sum (s := univ) ⟨⟨0, hm⟩, mem_univ _⟩
    (f := fun i : Fin m => hyb ((i : ℕ) + 1) - hyb i) (c := ε / (m : ℝ)) (by
      rw [Fin.sum_univ_eq_sum_range (fun k => hyb (k + 1) - hyb k) m, sum_range_sub hyb m,
        hhybm, hhyb0]
      simpa only [card_univ, Fintype.card_fin, mul_div_cancel₀ _ hm_pos.ne'] using hε)
  let row (w : Fin ℓ → Bool) (x : Fin n → Bool) (u : Fin m → Bool) (r : Bool) : Bool :=
    ev i (D.extend i x w) (Function.update u i r)
  let guessOf (w : Fin ℓ → Bool) (r : Bool) (u : Fin m → Bool) (x : Fin n → Bool) : Bool :=
    if row w x u r then r else !r
  have hbit (t : Bool → Bool) (b : Bool) :
      𝔼 r : Bool, (if (if t r then r else !r) = b then (1 : ℝ) else 0) =
        1 / 2 + (if t b = true then 1 else 0) - 𝔼 r : Bool, (if t r = true then 1 else 0) := by
    simp only [Fintype.expect_bool]
    cases h0 : t false <;> cases h1 : t true <;> cases b <;> simp [h0, h1]
  have hresamp (g : (Fin ℓ → Bool) → ℝ) : 𝔼 w, 𝔼 x, g (D.extend i x w) = 𝔼 y, g y := by
    rw [← Fintype.expect_prod_type
      (fun p : (Fin ℓ → Bool) × (Fin n → Bool) => g (D.extend i p.2 p.1))]
    exact (Fintype.expect_equiv (Function.Involutive.toPerm _ (D.involutive_extend_restrict i))
      _ (fun q => g q.1) fun _ => rfl).trans (Fintype.expect_comp_fst g)
  have hsucc (w x u) : row w x u (f x) = ev ((i : ℕ) + 1) (D.extend i x w) u :=
    congrArg test (funext fun j => by
      rcases lt_trichotomy (j : ℕ) (i : ℕ) with hlt | heq | hgt
      · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte]
      · obtain rfl := Fin.ext heq
        simp only [lt_irrefl, ↓reduceIte, Function.update_self, Nat.lt_succ_self, restrict_extend]
      · have hne : j ≠ i := fun h => hgt.ne' (congrArg Fin.val h)
        simp only [not_lt.mpr hgt.le, show ¬ (j : ℕ) < (i : ℕ) + 1 by omega, ↓reduceIte,
          Function.update_of_ne hne])
  have havg : 𝔼 w, 𝔼 r, 𝔼 u, (dens {x : Fin n → Bool | guessOf w r u x = f x} : ℝ) =
      1 / 2 + (hyb ((i : ℕ) + 1) - hyb i) := by
    simp_rw [← Fintype.expect_boole]
    have hcomm : (𝔼 w, 𝔼 r, 𝔼 u, 𝔼 x, if guessOf w r u x = f x then (1 : ℝ) else 0) =
        𝔼 w, 𝔼 x, 𝔼 u, 𝔼 r, if guessOf w r u x = f x then (1 : ℝ) else 0 :=
      expect_congr rfl fun w _ =>
        (expect_congr rfl fun _ _ => expect_comm ..).trans <|
          (expect_comm ..).trans (expect_congr rfl fun _ _ => expect_comm ..)
    have hupd (y : Fin ℓ → Bool) :
        (𝔼 u, 𝔼 r, if ev i y (Function.update u i r) = true then (1 : ℝ) else 0) =
          𝔼 u, if ev i y u = true then 1 else 0 :=
      Fintype.expect_expect_update (fun u => if ev i y u = true then 1 else 0) i
    rw [hcomm]
    simp_rw [guessOf, hbit, expect_sub_distrib, expect_add_distrib, Fintype.expect_const, hsucc,
      row, hupd]
    rw [hresamp (fun y => 𝔼 u, if ev ((i : ℕ) + 1) y u = true then 1 else 0),
      hresamp (fun y => 𝔼 u, if ev i y u = true then 1 else 0)]
    ring
  obtain ⟨w, -, hw⟩ := exists_le_of_le_expect univ_nonempty
    (show 1 / 2 + ε / (m : ℝ) ≤ _ by rw [havg]; linarith)
  obtain ⟨r, -, hr⟩ := exists_le_of_le_expect univ_nonempty hw
  obtain ⟨u, -, hu⟩ := exists_le_of_le_expect univ_nonempty hr
  let R : Reconstruction D :=
    { pos := i
      table := fun j y => f (D.restrict (Fin.castLE i.isLt.le j) (D.extend i
        (fun k => if h : k ∈ D.overlap i (Fin.castLE i.isLt.le j) then y ⟨k, h⟩ else false) w))
      bit := r
      tail := fun j => u j.val }
  refine ⟨R, hu.trans_eq (congrArg (fun s => (dens s : ℝ)) (filter_congr fun x _ => ?_))⟩
  suffices guessOf w r u x = R.guess test x by rw [this]
  refine congrArg (fun v => if test v then r else !r) (funext fun j => ?_)
  by_cases hj : (j : ℕ) < i
  · simp only [hj, ↓reduceIte, ↓reduceDIte, R]
    exact congrArg f (D.dependsOn_restrict_extend i (Fin.castLE i.isLt.le ⟨j, hj⟩) w
      fun k hk => by rw [dite_eq_left (mem_coe.mp hk)])
  · simp only [hj, ↓reduceIte, ↓reduceDIte, R, Function.update_apply]
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]
    · simp only [hji, ↓reduceIte, Reconstruction.pad,
        (lt_of_le_of_ne (not_lt.mp hj) (Ne.symm hji) : i < j), ↓reduceDIte]

end Reconstruction

end Cslib.Crypto.PRG.NisanWigderson
