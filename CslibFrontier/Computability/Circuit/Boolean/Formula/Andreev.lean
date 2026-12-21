/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Subbotovskaya
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.Fin.ProdGraph
import Cslib.Computability.Circuit.Boolean.Shannon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Andreev's formula lower bound

Andreev's function `Boolean.andreev b m` on `2 ^ b + b * m` bits treats its first `2 ^ b` bits as
the truth table of a `b`-bit Boolean function `h`, divides its remaining `b * m` bits into `b`
blocks of `m` bits, computes the parity of each block, and evaluates `h` on the resulting `b`-bit
string [Andreev1987], [Jukna, Section 6.5][Jukna2012],
[Arora and Barak, Section 14.3][AroraBarak09].

Fixing the first `2 ^ b` bits to the truth table of any function `h : BooleanFunction b` leaves the
`b * m` block variables free. If a further restriction `ρ` leaves at least one free variable in each
of the `b` blocks, substituting a literal `± x_j` for one surviving variable in block `j` and `0`
for all other free variables turns any formula for `(andreev b m)↾ρ` into a formula for `h` without
increasing its leaf size (`Boolean.formulaSize_le_of_andreevBlock_nonempty`).

Choosing a uniformly random extension leaving `k = b * r` variables free (with `2 * b ≤ 2 ^ r`, for
instance `r = ⌊log₂ b⌋ + 2`), the fraction of extensions that fix an entire `m`-bit block is at
most `C(b m - m, b r) / C(b m, b r) ≤ (1 - 1 / b) ^ (b r) ≤ 2 ^ (-r) ≤ 1 / (2 b)`. By a union
bound, at least half of all extensions leave every block nonempty, so Subbotovskaya's average
shrinkage (`Boolean.exists_mem_formulaSize_sub_sq_le`) yields a single restriction that both
preserves a free variable in every block and shrinks the formula size by `(r / m) ^ (3 / 2)`:
`(L(h) - 2 b r) ^ 2 * m ^ 3 ≤ 4 * L(andreev b m) ^ 2 * r ^ 3`
(`Boolean.formulaSize_sub_sq_mul_pow_three_le_andreev`).

Combining this universal reduction with Shannon's counting theorem on `b` bits
(`Boolean.exists_hard_function_formulaSize`) gives Andreev's `n ^ (5 / 2 - o(1))` lower bound for an
explicit function (`Boolean.pow_two_mul_pow_three_le_formulaSize_andreev_sq`,
`Boolean.two_pow_five_mul_le_formulaSize_andreev_sq`).

## Main definitions

* `Cslib.Circuits.Boolean.andreevTableIndex`: the `2 ^ b` truth-table input coordinates of
  Andreev's function.
* `Cslib.Circuits.Boolean.andreevBlockVar`, `Cslib.Circuits.Boolean.andreevBlock`: the `b` blocks
  of `m` parity variables in Andreev's function.
* `Cslib.Circuits.Boolean.andreev`: Andreev's function on `2 ^ b + b * m` bits.
* `Cslib.Circuits.Boolean.andreevFixTable`: the partial assignment fixing the `2 ^ b` truth-table
  coordinates of `andreev b m` to the truth table of `h : BooleanFunction b`.
* `Cslib.Circuits.Boolean.blockRestParity`, `Cslib.Circuits.Boolean.blockEmbed`: parity-inverting
  1-free-variable-per-block embedding into `BitString (b * m)`.

## Main results

* `Cslib.Circuits.Boolean.parity_blockEmbed`, `Cslib.Circuits.Boolean.andreev_append_blockEmbed`:
  block parity recovery and evaluation of `andreev b m` along `blockEmbed`.

* `Cslib.Circuits.Boolean.formulaSize_le_of_andreevBlock_nonempty`: if `ρ` extends
  `andreevFixTable b m h` and leaves at least one variable of each block free, then
  `L(h) ≤ L((andreev b m)↾ρ)`.
* `Cslib.Circuits.Boolean.formulaSize_sub_sq_mul_pow_three_le_andreev`: for every
  `h : BooleanFunction b`, `1 ≤ b`, `1 ≤ r ≤ m`, and `2 * b ≤ 2 ^ r`,
  `(L(h) - 2 b r) ^ 2 * m ^ 3 ≤ 4 * L(andreev b m) ^ 2 * r ^ 3`.
* `Cslib.Circuits.Boolean.exists_hard_function_formulaSize`: for all sufficiently large `b`, some
  `h : BooleanFunction b` satisfies `2 ^ b < 3 * b * L(h)`.
* `Cslib.Circuits.Boolean.pow_two_mul_pow_three_le_formulaSize_andreev_sq`,
  `Cslib.Circuits.Boolean.two_pow_five_mul_le_formulaSize_andreev_sq`: Andreev's explicit
  `n ^ (5 / 2 - o(1))` De Morgan formula size lower bound.

## References

* [A. E. Andreev, *On a Method for Obtaining More Than Quadratic Effective Lower Bounds for the
  Complexity of π-Schemes*][Andreev1987]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open BitString Finset Function Formula
open Cslib.ForMathlib.Fin (prodGraph mem_prodGraph_iff)

variable {n b m : ℕ}

/-! ### Andreev's function and truth-table restrictions -/

/-- The `idx`-th truth-table coordinate among the `2 ^ b + b * m` inputs of Andreev's function. -/
def andreevTableIndex (b m : ℕ) (idx : Fin (2 ^ b)) : Fin (2 ^ b + b * m) :=
  Fin.castAdd (b * m) idx

/-- The `t`-th variable of the `j`-th parity block among the `2 ^ b + b * m` inputs of Andreev's
function. -/
def andreevBlockVar (b m : ℕ) (j : Fin b) (t : Fin m) : Fin (2 ^ b + b * m) :=
  Fin.natAdd (2 ^ b) (finProdFinEquiv (j, t))

/-- The `m` input coordinates forming the `j`-th parity block of Andreev's function. -/
def andreevBlock (b m : ℕ) (j : Fin b) : Finset (Fin (2 ^ b + b * m)) :=
  univ.image (andreevBlockVar b m j)

/-- **Andreev's function** on `2 ^ b + b * m` bits: the first `2 ^ b` bits encode the truth table
of a `b`-bit function (indexed via `BitString.equivFin b`), and the remaining `b * m` bits form `b`
blocks of `m` bits whose parities are fed as the `b`-bit input to that truth table. -/
def andreev (b m : ℕ) : BooleanFunction (2 ^ b + b * m) :=
  fun w => w (andreevTableIndex b m
    (BitString.equivFin b fun j => parity m fun t => w (andreevBlockVar b m j t)))

/-- Within each block `j`, the block variable map `andreevBlockVar b m j` is injective. -/
theorem andreevBlockVar_injective (b m : ℕ) (j : Fin b) :
    Function.Injective (andreevBlockVar b m j) :=
  fun _ _ h => (Prod.ext_iff.1 (finProdFinEquiv.injective (Fin.natAdd_injective _ _ h))).2

/-- Each parity block `andreevBlock b m j` has cardinality `m`. -/
@[simp] theorem card_andreevBlock (b m : ℕ) (j : Fin b) :
    #(andreevBlock b m j) = m := by
  rw [andreevBlock, card_image_of_injective _ (andreevBlockVar_injective b m j), card_univ,
    Fintype.card_fin]

/-- The partial assignment fixing the first `2 ^ b` inputs of `andreev b m` to the truth table of
`h : BooleanFunction b` and leaving all `b * m` block inputs free. -/
def andreevFixTable (b m : ℕ) (h : BooleanFunction b) :
    PartialAssignment (Fin (2 ^ b + b * m)) :=
  Fin.addCases (fun idx => some (h ((BitString.equivFin b).symm idx))) (fun _ => none)

/-- `andreevFixTable b m h` fixes the `idx`-th truth-table coordinate to the value of `h` at
`idx`. -/
@[simp] theorem andreevFixTable_tableIndex (b m : ℕ) (h : BooleanFunction b)
    (idx : Fin (2 ^ b)) :
    andreevFixTable b m h (andreevTableIndex b m idx) =
      some (h ((BitString.equivFin b).symm idx)) := by
  simp [andreevFixTable, andreevTableIndex]

/-- `andreevFixTable b m h` leaves every coordinate past the first `2 ^ b` truth-table bits
free. -/
@[simp] theorem andreevFixTable_natAdd (b m : ℕ) (h : BooleanFunction b) (u : Fin (b * m)) :
    andreevFixTable b m h (Fin.natAdd (2 ^ b) u) = none := by
  simp [andreevFixTable]

/-- `andreevFixTable b m h` leaves every block variable `andreevBlockVar b m j t` free. -/
@[simp] theorem andreevFixTable_blockVar (b m : ℕ) (h : BooleanFunction b)
    (j : Fin b) (t : Fin m) :
    andreevFixTable b m h (andreevBlockVar b m j t) = none := by
  simp [andreevBlockVar]

private theorem free_andreevFixTable (b m : ℕ) (h : BooleanFunction b) :
    (andreevFixTable b m h).free = univ.image (Fin.natAdd (2 ^ b)) := by
  ext i
  simp only [PartialAssignment.mem_free, mem_image, mem_univ, true_and]
  refine ⟨Fin.addCases (fun _ hbad => ?_) (fun u _ => ⟨u, rfl⟩) i,
    fun ⟨u, hu⟩ => hu ▸ andreevFixTable_natAdd b m h u⟩
  simp [andreevFixTable] at hbad

/-- `andreevFixTable b m h` has `b * m` free variables. -/
@[simp] theorem card_free_andreevFixTable (b m : ℕ) (h : BooleanFunction b) :
    #(andreevFixTable b m h).free = b * m := by
  rw [free_andreevFixTable, card_image_of_injective _ (Fin.natAdd_injective (b * m) (2 ^ b)),
    card_univ, Fintype.card_fin]

/-- Every parity block `andreevBlock b m j` is contained in the free variables of
`andreevFixTable b m h`. -/
theorem andreevBlock_subset_free_andreevFixTable (b m : ℕ) (h : BooleanFunction b) (j : Fin b) :
    andreevBlock b m j ⊆ (andreevFixTable b m h).free := by
  intro i hi
  rcases mem_image.1 hi with ⟨t, -, rfl⟩
  simp [PartialAssignment.mem_free]

/-- Under any extension `ρ` of `andreevFixTable b m h`, Andreev's function evaluates `h` on the
block parities of `ρ.fill w`. -/
private theorem andreev_fill_of_extends {h : BooleanFunction b}
    {ρ : PartialAssignment (Fin (2 ^ b + b * m))} (hext : ρ.Extends (andreevFixTable b m h))
    (w : BitString (2 ^ b + b * m)) :
    andreev b m (ρ.fill w) =
      h (fun j => parity m fun t => ρ.fill w (andreevBlockVar b m j t)) := by
  unfold andreev
  set idx := BitString.equivFin b (fun j => parity m fun t => ρ.fill w (andreevBlockVar b m j t))
  have hfixed : ρ (andreevTableIndex b m idx) = some (h ((BitString.equivFin b).symm idx)) :=
    hext _ _ (andreevFixTable_tableIndex b m h idx)
  rw [PartialAssignment.fill_of_eq_some hfixed, Equiv.symm_apply_apply]

/-! ### Projection from non-eliminated parity blocks -/

/-- Updating a single false bit in an `m`-bit string changes its parity by exclusive-or with the
new value. -/
theorem parity_update_of_eq_false {y : BitString m} {t₀ : Fin m} (hy : y t₀ = false)
    (v : Bool) :
    parity m (update y t₀ v) = (v ^^ parity m y) := by
  rw [parity, parityOn_eq_xor_erase (mem_univ t₀) (update y t₀ v), update_self,
    parityOn_update_of_notMem (notMem_erase t₀ univ),
    parityOn_eq_xor_erase (mem_univ t₀) y, hy, Bool.false_xor]

/-- **Andreev's projection lemma**: if `ρ` extends `andreevFixTable b m h` and leaves at least one
variable in each of the `b` parity blocks free, then `h` is obtained from `(andreev b m)↾ρ` by
substituting a single literal for one free variable in each block and `false` for all other inputs.
Consequently, `L(h) ≤ L((andreev b m)↾ρ)`. -/
theorem formulaSize_le_of_andreevBlock_nonempty {h : BooleanFunction b}
    {ρ : PartialAssignment (Fin (2 ^ b + b * m))} (hext : ρ.Extends (andreevFixTable b m h))
    (hblocks : ∀ j : Fin b, (ρ.free ∩ andreevBlock b m j).Nonempty) :
    formulaSize h ≤ formulaSize (andreev b m ∘ ρ.fill) := by
  have hpivot (j : Fin b) : ∃ t : Fin m, andreevBlockVar b m j t ∈ ρ.free := by
    simpa [andreevBlock, Finset.Nonempty, and_comm] using hblocks j
  choose t_fn ht_fn using hpivot
  set y₀ : Fin b → BitString m :=
    fun j t => ρ.fill (fun _ => false) (andreevBlockVar b m j t)
  set r : Fin b → Bool := fun j => parity m (y₀ j)
  set σ : Fin (2 ^ b + b * m) → Formula signature b :=
    Fin.addCases (fun _ => const false) fun u =>
      let p := finProdFinEquiv.symm u
      if p.2 = t_fn p.1 then
        if r p.1 then (input p.1).not else input p.1
      else
        const false
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq (andreev b m ∘ ρ.fill)
  have hσ_leaf (i : Fin (2 ^ b + b * m)) : (σ i).leafSize ≤ 1 := by
    refine Fin.addCases (fun _ => by simp [σ]) (fun _ => ?_) i
    simp only [σ, Fin.addCases_right]
    split_ifs <;> simp
  have hbind_computes : (F.bind σ).Computes interpretation h := by
    intro z
    rw [eval_bind, hF, comp_apply, andreev_fill_of_extends hext]
    congr 1 with j : 1
    have hfree : ρ (andreevBlockVar b m j (t_fn j)) = none :=
      PartialAssignment.mem_free.1 (ht_fn j)
    have hblock_eq :
        (fun t => ρ.fill (fun i => (σ i).eval interpretation z) (andreevBlockVar b m j t)) =
          update (y₀ j) (t_fn j) (z j ^^ r j) := by
      funext t
      have hσ_val :
          (σ (andreevBlockVar b m j t)).eval interpretation z =
            if t = t_fn j then (z j ^^ r j) else false := by
        simp only [σ, andreevBlockVar, Fin.addCases_right, Equiv.symm_apply_apply]
        split_ifs with ht hr <;> cases hzj : z j <;> simp [*]
      rcases eq_or_ne t (t_fn j) with rfl | ht
      · rw [PartialAssignment.fill_of_eq_none hfree, hσ_val, ite_eq_left rfl, update_self]
      · rw [update_of_ne ht]
        cases hρ : ρ (andreevBlockVar b m j t) <;> simp [y₀, PartialAssignment.fill, hρ, hσ_val, ht]
    rw [hblock_eq, parity_update_of_eq_false (PartialAssignment.fill_of_eq_none hfree _),
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  exact (formulaSize_le hbind_computes).trans ((F.leafSize_bind_le hσ_leaf).trans (by omega))

/-! ### Parity-inverting 1-per-block embeddings -/

/-- Parity of the `m - 1` fixed bits of `z` in block `j` away from the free position `t j`. -/
def blockRestParity {b m : ℕ} (t : Fin b → Fin m) (z : BitString (b * m)) (j : Fin b) : Bool :=
  parityOn (univ.erase (t j)) fun r : Fin m => z (finProdFinEquiv (j, r))

/-- Parity-inverting block embedding of `x : BitString b` into `BitString (b * m)`: fixed bits
come from `z`, while the free bit `(j, t j)` is set to `x j ^^ blockRestParity t z j` so that
block `j` has parity `x j`. -/
def blockEmbed {b m : ℕ} (t : Fin b → Fin m) (z : BitString (b * m))
    (x : BitString b) : BitString (b * m) :=
  (prodGraph t).piecewise
    (fun u => x (finProdFinEquiv.symm u).1 ^^ blockRestParity t z (finProdFinEquiv.symm u).1) z

/-- Block `j` of `blockEmbed t z x` has exact parity `x j`. -/
theorem parity_blockEmbed {b m : ℕ} (t : Fin b → Fin m) (z : BitString (b * m))
    (x : BitString b) (j : Fin b) :
    parity m (fun r : Fin m => blockEmbed t z x (finProdFinEquiv (j, r))) = x j := by
  rw [parity, parityOn_eq_xor_erase (mem_univ (t j))]
  have hat : blockEmbed t z x (finProdFinEquiv (j, t j)) = (x j ^^ blockRestParity t z j) := by
    have hmem : finProdFinEquiv (j, t j) ∈ prodGraph t := by simp [mem_prodGraph_iff]
    simp [blockEmbed, Finset.piecewise, hmem]
  have hrest :
      parityOn (univ.erase (t j)) (fun r : Fin m => blockEmbed t z x (finProdFinEquiv (j, r))) =
        blockRestParity t z j := by
    unfold blockRestParity
    simp only [parityOn_eq_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hnot : finProdFinEquiv (j, r) ∉ prodGraph t := by
      rw [mem_prodGraph_iff]
      simpa using ne_of_mem_erase hr
    simp [blockEmbed, Finset.piecewise, hnot]
  rw [hat, hrest, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Evaluating `andreev b m` on the truth table of `h` appended with `blockEmbed t z x` recovers
`h x`. -/
theorem andreev_append_blockEmbed {b m : ℕ} (h : BooleanFunction b)
    (t : Fin b → Fin m) (z : BitString (b * m)) (x : BitString b) :
    andreev b m
        (Fin.append ((BitString.equivFin b).arrowCongr (Equiv.refl Bool) h) (blockEmbed t z x)) =
      h x := by
  unfold andreev
  have hpar : (fun j => parity m fun r =>
      (Fin.append ((BitString.equivFin b).arrowCongr (Equiv.refl Bool) h) (blockEmbed t z x))
        (andreevBlockVar b m j r)) = x := by
    funext j
    simpa [andreevBlockVar, Fin.append] using parity_blockEmbed t z x j
  rw [hpar]
  simp [andreevTableIndex, Fin.append]

/-! ### Andreev's reduction and explicit formula lower bound -/

/-- **Generic Andreev reduction from dense-subset formula shrinkage**: given a `b`-bit function `h`,
`1 ≤ b`, `1 ≤ r ≤ m`, `2 * b ≤ 2 ^ r`, and a shrinkage guarantee on every half-dense subset
`A ⊆ ρ₀.extensions (b * r)` of `ρ₀ = andreevFixTable b m h` producing a restriction `ρ ∈ A` with
`(a * L((andreev b m)↾ρ) - d) ^ p * |ρ₀.free| ^ q ≤ c * L((andreev b m)↾ρ₀) ^ p * (b * r) ^ q`,
the same inequality transfers to `(a * L(h) - d) ^ p * m ^ q ≤ c * L(andreev b m) ^ p * r ^ q`. -/
theorem formulaSize_sub_pow_mul_pow_le_andreev (h : BooleanFunction b) (hb : 1 ≤ b)
    {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (hbr : 2 * b ≤ 2 ^ r) (a c d p q : ℕ)
    (hshrink : ∀ {A : Finset (PartialAssignment (Fin (2 ^ b + b * m)))},
      1 ≤ b * r → b * r ≤ #(andreevFixTable b m h).free →
      A ⊆ (andreevFixTable b m h).extensions (b * r) →
      #((andreevFixTable b m h).extensions (b * r)) ≤ 2 * #A →
      ∃ ρ ∈ A,
        (a * formulaSize (andreev b m ∘ ρ.fill) - d) ^ p * (#(andreevFixTable b m h).free) ^ q ≤
          c * formulaSize (andreev b m ∘ (andreevFixTable b m h).fill) ^ p * (b * r) ^ q) :
    (a * formulaSize h - d) ^ p * m ^ q ≤ c * formulaSize (andreev b m) ^ p * r ^ q := by
  set ρ₀ := andreevFixTable b m h
  set k := b * r
  have hk1 : 1 ≤ k := Nat.mul_pos hb hr1
  have hfree₀ : #ρ₀.free = b * m := card_free_andreevFixTable b m h
  have hk : k ≤ #ρ₀.free := hfree₀.symm ▸ (Nat.mul_le_mul_left b hrm : k ≤ b * m)
  set A := {ρ ∈ ρ₀.extensions k | ∀ j : Fin b, (ρ.free ∩ andreevBlock b m j).Nonempty}
  have hAcard : #(ρ₀.extensions k) ≤ 2 * #A :=
    PartialAssignment.card_extensions_le_two_mul_card_filter_forall_nonempty ρ₀ hb hfree₀
      (andreevBlock_subset_free_andreevFixTable b m h) (card_andreevBlock b m) hbr
  obtain ⟨ρ, hρA, hρ_bound⟩ := hshrink hk1 hk (filter_subset _ _) hAcard
  obtain ⟨hρ_ext, hblocks⟩ := mem_filter.1 hρA
  have hproj : formulaSize h ≤ formulaSize (andreev b m ∘ ρ.fill) :=
    formulaSize_le_of_andreevBlock_nonempty (PartialAssignment.mem_extensions.1 hρ_ext).1 hblocks
  have hle₀ : formulaSize (andreev b m ∘ ρ₀.fill) ≤ formulaSize (andreev b m) :=
    formulaSize_comp_fill_le (andreev b m) ρ₀
  have hsub_le :
      (a * formulaSize h - d) ^ p ≤ (a * formulaSize (andreev b m ∘ ρ.fill) - d) ^ p :=
    Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.mul_le_mul_left a hproj) d) p
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hb q)
  calc (a * formulaSize h - d) ^ p * m ^ q * b ^ q
      = (a * formulaSize h - d) ^ p * (#ρ₀.free) ^ q := by
          rw [hfree₀, mul_assoc, ← mul_pow, mul_comm m b]
    _ ≤ (a * formulaSize (andreev b m ∘ ρ.fill) - d) ^ p * (#ρ₀.free) ^ q := by gcongr
    _ ≤ c * formulaSize (andreev b m ∘ ρ₀.fill) ^ p * k ^ q := hρ_bound
    _ ≤ c * formulaSize (andreev b m) ^ p * k ^ q := by gcongr
    _ = c * formulaSize (andreev b m) ^ p * r ^ q * b ^ q := by
          dsimp only [k]
          rw [mul_pow, mul_comm (b ^ q), ← mul_assoc]

/-- **Andreev's reduction theorem**: for every `b`-bit Boolean function `h`, `1 ≤ b`, `1 ≤ r ≤ m`,
and `2 * b ≤ 2 ^ r`, the formula size of `andreev b m` satisfies
`(L(h) - 2 * b * r) ^ 2 * m ^ 3 ≤ 4 * L(andreev b m) ^ 2 * r ^ 3`
[Andreev1987], [Jukna, Theorem 6.14][Jukna2012]. -/
theorem formulaSize_sub_sq_mul_pow_three_le_andreev (h : BooleanFunction b) (hb : 1 ≤ b)
    {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (hbr : 2 * b ≤ 2 ^ r) :
    (formulaSize h - 2 * b * r) ^ 2 * m ^ 3 ≤
      4 * formulaSize (andreev b m) ^ 2 * r ^ 3 := by
  simpa only [one_mul, mul_assoc] using
    formulaSize_sub_pow_mul_pow_le_andreev h hb hr1 hrm hbr 1 4 (2 * (b * r)) 2 3
      fun hk1 hk hAsub hAcard => by
        simpa only [one_mul] using
          exists_mem_formulaSize_sub_sq_le (andreev b m) (andreevFixTable b m h) hk1 hk hAsub hAcard

/-- Specialization of Andreev's reduction to `r = Nat.log 2 b + 2`, for which `2 * b ≤ 2 ^ r`
always holds. -/
theorem formulaSize_sub_sq_mul_pow_three_le_andreev_log (h : BooleanFunction b) (hb : 1 ≤ b)
    {m : ℕ} (hm : Nat.log 2 b + 2 ≤ m) :
    (formulaSize h - 2 * b * (Nat.log 2 b + 2)) ^ 2 * m ^ 3 ≤
      4 * formulaSize (andreev b m) ^ 2 * (Nat.log 2 b + 2) ^ 3 := by
  have hlt : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self one_lt_two b
  exact formulaSize_sub_sq_mul_pow_three_le_andreev h hb (by omega) hm (by grind)

/-- **Shannon's counting bound for formula leaf size**: for all sufficiently large `b`, some
Boolean function `h` on `b` bits satisfies `2 ^ b < 3 * b * L(h)`. -/
theorem exists_hard_function_formulaSize :
    ∃ B : ℕ, ∀ b ≥ B, ∃ h : BooleanFunction b, 2 ^ b < 3 * b * formulaSize h := by
  obtain ⟨N, hN⟩ := Shannon.exists_hard_function
  refine ⟨max N 1, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := (le_max_right N 1).trans hb
  obtain ⟨h, hh⟩ := hN b ((le_max_left N 1).trans hb)
  obtain ⟨F, hF, _, hsize⟩ := exists_computes_size_le h
  have hcirc := Formula.size_toCircuit F ▸ hh F.toCircuit hF.toCircuit
  have hmul_nat : 2 ^ b < F.size * b := by
    exact_mod_cast (div_lt_iff₀ (by positivity : (0 : ℝ) < b)).1 hcirc
  have hpow : b < 2 ^ b := b.lt_two_pow_self
  rcases hsize with ⟨c, rfl⟩ | hle
  · simp only [size_const] at hmul_nat; omega
  · exact ⟨h, by nlinarith⟩

/-- For `16 ≤ b`, `12 * b ^ 2 * (b + 2) ≤ 2 ^ b`. -/
private theorem twelve_mul_sq_mul_add_two_le_two_pow {b : ℕ} (hb : 16 ≤ b) :
    12 * b ^ 2 * (b + 2) ≤ 2 ^ b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = d + 16 := ⟨b - 16, by omega⟩
  clear hb
  induction d with
  | zero => decide
  | succ d ih =>
    calc 12 * (d + 1 + 16) ^ 2 * (d + 1 + 16 + 2)
        = 12 * (d + 16 + 1) ^ 2 * (d + 16 + 1 + 2) := by ring
      _ ≤ 2 * (12 * (d + 16) ^ 2 * (d + 16 + 2)) := by nlinarith
      _ ≤ 2 * 2 ^ (d + 16) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1 + 16) := by ring

/-- **Andreev's explicit formula lower bound**: for all sufficiently large `b` and all block sizes
`m ≥ ⌊log₂ b⌋ + 2`, the formula size of `andreev b m` satisfies
`2 ^ (2 * b) * m ^ 3 ≤ 144 * b ^ 2 * (⌊log₂ b⌋ + 2) ^ 3 * L(andreev b m) ^ 2`
[Andreev1987], [Jukna, Theorem 6.14][Jukna2012]. -/
theorem pow_two_mul_pow_three_le_formulaSize_andreev_sq :
    ∃ B : ℕ, ∀ b ≥ B, ∀ m ≥ Nat.log 2 b + 2,
      2 ^ (2 * b) * m ^ 3 ≤
        144 * b ^ 2 * (Nat.log 2 b + 2) ^ 3 * formulaSize (andreev b m) ^ 2 := by
  obtain ⟨B₀, hB₀⟩ := exists_hard_function_formulaSize
  refine ⟨max B₀ 16, fun b hb m hm => ?_⟩
  have hb16 : 16 ≤ b := (le_max_right B₀ 16).trans hb
  obtain ⟨h, hh⟩ := hB₀ b ((le_max_left B₀ 16).trans hb)
  set r := Nat.log 2 b + 2
  have handreev := formulaSize_sub_sq_mul_pow_three_le_andreev_log h (by omega) hm
  have hlog : Nat.log 2 b ≤ b := Nat.log_le_self 2 b
  have hexp : 12 * b ^ 2 * r ≤ 2 ^ b := by
    calc 12 * b ^ 2 * r
        ≤ 12 * b ^ 2 * (b + 2) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 ^ b := twelve_mul_sq_mul_add_two_le_two_pow hb16
  have hhalf : 2 ^ b ≤ 6 * b * (formulaSize h - 2 * b * r) := by
    rw [Nat.mul_sub_left_distrib]
    exact Nat.le_sub_of_add_le (by nlinarith only [hh, hexp])
  have hsq : (2 ^ b) ^ 2 ≤ (6 * b * (formulaSize h - 2 * b * r)) ^ 2 := by gcongr
  calc 2 ^ (2 * b) * m ^ 3
      = (2 ^ b) ^ 2 * m ^ 3 := by rw [← pow_mul, mul_comm 2 b]
    _ ≤ (6 * b * (formulaSize h - 2 * b * r)) ^ 2 * m ^ 3 := Nat.mul_le_mul_right _ hsq
    _ = 36 * b ^ 2 * ((formulaSize h - 2 * b * r) ^ 2 * m ^ 3) := by ring
    _ ≤ 36 * b ^ 2 * (4 * formulaSize (andreev b m) ^ 2 * r ^ 3) := by gcongr
    _ = 144 * b ^ 2 * r ^ 3 * formulaSize (andreev b m) ^ 2 := by ring

/-- **Andreev's `n ^ (5 / 2 - o(1))` lower bound** at block size `m = 2 ^ b` (input length
`n = (b + 1) * 2 ^ b`): for all sufficiently large `b`,
`2 ^ (5 * b) ≤ 144 * b ^ 2 * (⌊log₂ b⌋ + 2) ^ 3 * L(andreev b (2 ^ b)) ^ 2`. -/
theorem two_pow_five_mul_le_formulaSize_andreev_sq :
    ∃ B : ℕ, ∀ b ≥ B,
      2 ^ (5 * b) ≤
        144 * b ^ 2 * (Nat.log 2 b + 2) ^ 3 * formulaSize (andreev b (2 ^ b)) ^ 2 := by
  obtain ⟨B, hB⟩ := pow_two_mul_pow_three_le_formulaSize_andreev_sq
  refine ⟨max B 16, fun b hb => ?_⟩
  have hlog : Nat.log 2 b ≤ b := Nat.log_le_self 2 b
  have hexp := twelve_mul_sq_mul_add_two_le_two_pow ((le_max_right B 16).trans hb)
  have h5 : 2 * b + b * 3 = 5 * b := by ring
  simpa only [← pow_mul, ← pow_add, h5] using
    hB b ((le_max_left B 16).trans hb) (2 ^ b) (by nlinarith [(le_max_right B 16).trans hb])

end Cslib.Circuits.Boolean
