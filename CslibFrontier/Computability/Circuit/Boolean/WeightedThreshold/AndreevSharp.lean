/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.AndreevSharpScore
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwoInputs
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Andreev

/-!
# Depth-two threshold circuits for Andreev's function with `(5/16 + o(1)) n ^ 2` gates

For all `b, m`, `andreevSharpCircuit b m` is an explicit depth-two weighted threshold circuit
computing Andreev's function `andreev b m` on all `n = 2 ^ b + b m` inputs, in the model of
`depthTwoInputs`: a top gate reading the bottom gates and the inputs. With `N = 2 ^ b` and
`α = ⌊(m - 1) / 2⌋` it has exactly
`N (N - 1) / 2 + b N (m + α) / 2 + 2 (N - 1) + 2 α b + 3 b m + ⌈b m / 2⌉`
bottom gates and one top gate, improving the `(3/4) n ^ 2` circuit of `WeightedThreshold.Andreev`.
The mathematics is original. Statement numbers and labels ("preprint, Theorem 5", proof in
Appendix A) refer to C. Reitwiessner, *Depth-Two Threshold Circuits for Andreev's Function*
(unpublished draft, not publicly accessible; the correspondence with it is not verifiable by third
parties).

The top gate tests the sign of the score `P` of `AndreevSharpScore`. Its non-affine terms are
realized by six families of bottom gates (`AndreevSharpIndex`):
* the ridge `r_S(2 W_S + t_S)`, by the odd thresholds `[2 W_S + t_S ≥ 2 j + 1]` only, for every
  nonempty `S` (`sum_ridge_steps`);
* `(N / 2) w²` and `(N / 2) ∑ s_i²`, by unit staircases;
* `x_{e_i} s_i`, by the gates `[s_i + B x_{e_i} ≥ B + ℓ]` with `B = n + 2`;
* `x_0 [p = 0] = x_0 - x_0 σ + (4 / N) ∑_S x_0 ⌊t_S / 2⌋` (`four_mul_sum_half`), by the gates
  `[t_S + B x_0 ≥ B + 2 j]` and the odd-level gates `[σ + B x_0 ≥ B + 2 j + 1]`; the even levels
  of `x_0 σ` are the gates of `S = univ`, as in the preprint.

Every bottom gate has integer weights and thresholds and gives each address bit weight `0` or
`1`, constant on each block, so it is sign-coherent (`isSignCoherent_andreevSharpBottomOp`). The
top weights and threshold are integers. With `n = 2 ^ b + b m`, the bottom weights and thresholds
have absolute value at most `2 n`, the top weights on bottom gates at most `2 (n + 1) (n + 4)`,
and the top weights on inputs at most `(2 n ^ 3 + 54 n (n + 1)) / 27`; only the weights
`2 N (α ^ 2 - 1)` on the weight-one table addresses are of cubic order, and they are at most
`O(n ^ 3 / b ^ 2)`.

## Correspondence with the unpublished draft (not publicly verifiable)

* Theorem 5, gate count `eq:bestcount`: `card_andreevSharpIndex`, `size_andreevSharpCircuit`.
* Theorem 5, exact computation: `computes_andreevSharpCircuit`.
* Theorem 5, size at exact balance: `size_andreevSharpCircuit_of_balanced`, the exact identity
  `16 · size = 5 n² - 4 n log₂(n/2) + 48 n - 32 log₂(n/2) - 16`.
* Theorem 5, `m = ⌊N / b⌋`: `size_andreevSharpCircuit_floor_le`,
  `16 · size ≤ 5 (n + b)² + 52 (n + b) + 24` with `b ≤ log₂ n` (`le_log_two_andreev_length`).
* Theorem 5, integer weights and sign coherence (Section 5): `andreevSharpCircuit_int_weights`,
  `weight_andreevSharpBottomOp_blockVar`, `isSignCoherent_andreevSharpBottomOp`, and for the
  circuit's program gates `isSignCoherent_inputWeight_andreevSharpCircuit`.
* Theorem 5, weights polynomial in `n`, and the end of the proof in Appendix A (bottom
  coefficients and thresholds `O(n)`, top coefficients `O(n ^ 3)`), with `n = 2 ^ b + b m`:
  `abs_weight_andreevSharpBottomOp_le` and `abs_threshold_andreevSharpBottomOp_le` (`≤ 2 n`, also
  as `abs_inputWeight_andreevSharpCircuit_le`); `abs_andreevSharpTopWeight_le`
  (`≤ 2 (n + 1) (n + 4)` on bottom gates); `abs_andreevSharpTopInput_le`
  (`27 |v| ≤ 2 n ^ 3 + 54 n (n + 1)` on inputs) and its sharper form
  `sq_mul_abs_andreevSharpTopInput_le` (`27 b ^ 2 |v| ≤ 2 n ^ 3 + 54 b ^ 2 n (n + 1)`); and for
  every weight and threshold of every gate of the circuit `abs_weight_andreevSharpCircuit_le` and
  `abs_threshold_andreevSharpCircuit_le` (`27 |w| ≤ 2 n ^ 3 + 54 (n + 1) (n + 4)`). The constants
  are derived here; the preprint gives only the orders.

## References

* [A. E. Andreev, *On a method for obtaining more than quadratic effective lower bounds for the
  complexity of π-schemes*][Andreev1987]
* C. Reitwiessner, *Depth-Two Threshold Circuits for Andreev's Function* (unpublished draft, not
  publicly accessible), Theorem 5 and Appendix A.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open BitString Finset

variable {b m : ℕ}

/-! ### Linear forms on Andreev inputs that read blocks through their sums -/

/-- The block counts `s_j = |a_j|` of an Andreev input. -/
def andreevBlockCount (b m : ℕ) (w : BitString (2 ^ b + b * m)) (j : Fin b) : ℕ :=
  ∑ t : Fin m, (w (andreevBlockVar b m j t)).toNat

/-- The block parities of an Andreev input are the parities of its block counts. -/
theorem andreevParities_eq_blockParities (w : BitString (2 ^ b + b * m)) :
    andreevParities b m w = blockParities b (andreevBlockCount b m w) := funext fun j => by
  simp only [andreevParities, parity, parityOn, blockParities, card_filter, andreevBlockCount]
  exact congrArg (fun n => decide (n % 2 = 1)) <| sum_congr rfl fun t _ => by cases w _ <;> rfl

/-- Andreev's function reads the table at the parities of the block counts. -/
theorem andreev_eq_andreevTable (w : BitString (2 ^ b + b * m)) :
    andreev b m w = andreevTable b m w (blockParities b (andreevBlockCount b m w)) :=
  (andreev_eq_table_parities b m w).trans (congrArg _ (andreevParities_eq_blockParities w))

/-- Every block count is at most `m`. -/
theorem andreevBlockCount_le (w : BitString (2 ^ b + b * m)) (j : Fin b) :
    andreevBlockCount b m w j ≤ m :=
  (sum_le_sum (g := fun _ => 1) fun t _ => Bool.toNat_le _).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one])

/-- The integer weight vector on Andreev inputs with coefficient `a c` on table bit `c` and
coefficient `β j` on every bit of block `j`. -/
def andreevFormWeight (b m : ℕ) (a : BitString b → ℤ) (β : Fin b → ℤ) :
    Fin (2 ^ b + b * m) → ℤ :=
  Fin.addCases (fun idx => a ((BitString.equivFin b).symm idx))
    (fun u => β (finProdFinEquiv.symm u).1)

/-- The weight `andreevFormWeight` on a block bit is the block coefficient. -/
@[simp]
theorem andreevFormWeight_blockVar (a : BitString b → ℤ) (β : Fin b → ℤ) (j : Fin b)
    (t : Fin m) : andreevFormWeight b m a β (andreevBlockVar b m j t) = β j := by
  simp only [andreevFormWeight, andreevBlockVar, Fin.addCases_right, Equiv.symm_apply_apply]

/-- **The form of `andreevFormWeight`**: `∑_c a c x_c + ∑_j β j s_j`. -/
theorem sum_andreevFormWeight_mul (a : BitString b → ℤ) (β : Fin b → ℤ)
    (w : BitString (2 ^ b + b * m)) :
    ∑ i, andreevFormWeight b m a β i * (w i).toNat =
      ∑ c, a c * (andreevTable b m w c).toNat + ∑ j, β j * andreevBlockCount b m w j := by
  rw [Fin.sum_univ_add, ← (BitString.equivFin b).sum_comp, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  simp only [andreevFormWeight, andreevTable, andreevTableIndex, Fin.addCases_left,
    Fin.addCases_right, Equiv.symm_apply_apply, andreevBlockCount, Nat.cast_sum, mul_sum]
  rfl

/-- `andreevFormWeight` is sign-coherent for Andreev's blocks when every block coefficient is
`0` or `1`. -/
theorem isSignCoherent_andreevFormWeight (a : BitString b → ℤ) (β : Fin b → ℤ)
    (hβ : ∀ j, β j = 0 ∨ β j = 1) :
    IsSignCoherent (andreevBlockVar b m) fun i => (andreevFormWeight b m a β i : ℝ) :=
  IsSignCoherent.of_mem_zero_one fun j _ => by rcases hβ j with h | h <;> simp [h]

/-- **Gates on integer forms**: the gate with weights `andreevFormWeight b m a β` and threshold
`θ`, reading the inputs in order, compares `θ` with `∑_c a c x_c + ∑_j β j s_j`. -/
theorem interpretation_andreevFormWeight (a : BitString b → ℤ) (β : Fin b → ℤ) (θ : ℤ)
    (w : BitString (2 ^ b + b * m)) :
    interpretation (⟨2 ^ b + b * m, fun i => (andreevFormWeight b m a β i : ℝ), (θ : ℝ)⟩ : Op)
        (fun i => w (id i)) =
      decide (θ ≤ ∑ c, a c * (andreevTable b m w c).toNat +
        ∑ j, β j * andreevBlockCount b m w j) := by
  rw [interpretation, ← sum_andreevFormWeight_mul (a := a) (β := β) w]
  dsimp only
  exact decide_eq_decide.mpr (by norm_cast)

/-! ### Staircases -/

/-- Unit staircase: `∑_{j < L} [j + 1 ≤ q] = q` for `q ≤ L`. -/
theorem sum_decide_succ_le {q L : ℕ} (h : q ≤ L) :
    ∑ j : Fin L, ((decide ((j : ℤ) + 1 ≤ q)).toNat : ℤ) = q := by
  simpa only [zero_add, add_sub_cancel_left, one_mul, sub_zero] using
    sum_sub_mul_decide_le (fun v : ℤ => v) (ℓ := 0) (u := q) (L := L) (Nat.cast_nonneg q)
      (le_add_of_nonneg_of_le le_rfl (Nat.cast_le.mpr h))

/-- Unit staircase with natural-number guards. -/
theorem sum_decide_succ_le_nat {q L : ℕ} (h : q ≤ L) :
    ∑ j : Fin L, (decide (j.val + 1 ≤ q)).toNat = q := by
  exact_mod_cast (sum_congr rfl fun (j : Fin L) _ => congrArg (fun b : Bool => (b.toNat : ℤ)) <|
    decide_eq_decide.mpr (by omega : j.val + 1 ≤ q ↔ (j : ℤ) + 1 ≤ q)).trans (sum_decide_succ_le h)

/-- Square staircase: `∑_{j < L} (2 j + 1) [j + 1 ≤ u] = u ^ 2` for `u ≤ L`. -/
theorem sum_square_steps {u L : ℕ} (h : u ≤ L) :
    ∑ j : Fin L, (2 * (j : ℤ) + 1) * (decide ((j : ℤ) + 1 ≤ u)).toNat = (u : ℤ) ^ 2 := by
  have h0 := sum_sub_mul_decide_le (fun v : ℤ => v ^ 2) (Nat.cast_nonneg u)
    (le_add_of_nonneg_of_le le_rfl (Nat.cast_le.mpr h))
  simp only [zero_add, zero_pow two_ne_zero] at h0
  exact (sum_congr rfl fun _ _ => by ring).trans h0

/-- **Odd-threshold ridge staircase** (preprint, Appendix A): if `⌈u / 2⌉ ≤ L`, then
`r_κ(u) = ∑_{j < L} (κ - 8 (2 j + 1)) [2 j + 1 ≤ u]`; the ridge only changes at odd
thresholds. -/
theorem sum_ridge_steps (κ : ℤ) {u L : ℕ} (h : (u + 1) / 2 ≤ L) :
    ∑ j : Fin L, (κ - 8 * (2 * (j : ℤ) + 1)) *
      (decide (2 * (j : ℤ) + 1 ≤ u)).toNat = andreevRidge κ u := by
  have h1 := sum_sub_mul_decide_le (fun v : ℤ => -8 * v ^ 2 + κ * v)
    (by omega : (0 : ℤ) ≤ ((u : ℤ) + 1) / 2) (by omega : ((u : ℤ) + 1) / 2 ≤ 0 + (L : ℤ))
  simp only [zero_add, zero_pow two_ne_zero, mul_zero, add_zero] at h1
  exact (sum_congr rfl fun j _ => by
    rw [decide_eq_decide.mpr (by omega : 2 * (j : ℤ) + 1 ≤ u ↔ (j : ℤ) + 1 ≤ ((u : ℤ) + 1) / 2)]
    ring).trans h1

/-- **Gated staircase count.** Let `t < B` and `q ≤ L`, and let the levels `lev j ≥ 1` satisfy
`lev j ≤ t ↔ j + 1 ≤ q`. Then the gates `[B + lev j ≤ t + B x]`, `j < L`, count `x · q`: they are
all off when `x = false`, and when `x = true` exactly the first `q` of them are on. -/
theorem sum_decide_big_le_add_mul {B t : ℤ} (x : Bool) {q L : ℕ} (lev : ℕ → ℤ)
    (hlev : ∀ j, 1 ≤ lev j) (htB : t < B) (hq : q ≤ L) (hiff : ∀ j, lev j ≤ t ↔ j + 1 ≤ q) :
    ∑ j : Fin L, ((decide (B + lev j ≤ t + B * x.toNat)).toNat : ℝ) = x.toNat * q := by
  cases x
  · simp [show ∀ j : Fin L, ¬ B + lev j ≤ t from fun j => by linarith [hlev j]]
  · simpa only [Bool.toNat_true, Nat.cast_one, mul_one, one_mul, add_comm t B,
      add_le_add_iff_left, hiff] using
      (mod_cast sum_decide_succ_le_nat hq :
        ∑ j : Fin L, ((decide (j.val + 1 ≤ q)).toNat : ℝ) = q)

/-! ### The bottom gates -/

section Gates

variable (b m : ℕ)

/-- The number of odd thresholds of the ridge staircase of a nonempty `S`:
`⌈(N + 2 α |S| + |S| m) / 2⌉`, and `0` for `S = ∅`. -/
def andreevSharpRidgeLen (S : Finset (Fin b)) : ℕ :=
  if S = ∅ then 0 else (2 ^ b + (2 * andreevSharpAmp m + m) * #S + 1) / 2

/-- Index type of the bottom gates of the sharper circuit, in six families:
the odd-threshold ridge gates `[2 W_S + t_S ≥ 2 j + 1]`; the load gates `[w ≥ θ]`; the block
square gates `[s_i ≥ ℓ]`; the product gates `[s_i + B x_{e_i} ≥ B + ℓ]`; the odd zero-address
gates `[σ + B x_0 ≥ B + 2 j + 1]`; and the half gates `[t_S + B x_0 ≥ B + 2 j]`, whose instances
for `S = univ` are also the even zero-address gates. -/
abbrev AndreevSharpIndex : Type :=
  (Σ S : Finset (Fin b), Fin (andreevSharpRidgeLen b m S)) ⊕
    (Fin (andreevSharpRange b m) ⊕ ((Fin b × Fin m) ⊕ ((Fin b × Fin m) ⊕
      (Fin ((b * m + 1) / 2) ⊕ (Σ S : Finset (Fin b), Fin (#S * m / 2))))))

/-- The large weight `B = n + 2` switching gates on the table bits `x_0` and `x_{e_i}`. -/
def andreevSharpBig : ℤ :=
  2 ^ b + b * m + 2

/-- Table coefficients of the bottom gates. -/
def andreevSharpTable : AndreevSharpIndex b m → BitString b → ℤ
  | .inl ⟨S, _⟩ => fun c => 2 * andreevSharpMult b m c * (parityOn S c).toNat
  | .inr (.inl _) => fun c => 2 * andreevSharpMult b m c
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (.inl (i, _)))) => fun c =>
    if c = Pi.single i true then andreevSharpBig b m else 0
  | .inr (.inr (.inr (.inr _))) => fun c => if c = 0 then andreevSharpBig b m else 0

/-- Block coefficients of the bottom gates; all lie in `{0, 1}`. -/
def andreevSharpBlock : AndreevSharpIndex b m → Fin b → ℤ
  | .inl ⟨S, _⟩ => fun j => if j ∈ S then 1 else 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl (i, _))) => fun j => if j = i then 1 else 0
  | .inr (.inr (.inr (.inl (i, _)))) => fun j => if j = i then 1 else 0
  | .inr (.inr (.inr (.inr (.inl _)))) => 1
  | .inr (.inr (.inr (.inr (.inr ⟨S, _⟩)))) => fun j => if j ∈ S then 1 else 0

/-- Thresholds of the bottom gates. -/
def andreevSharpThreshold : AndreevSharpIndex b m → ℤ
  | .inl ⟨_, j⟩ => 2 * j + 1
  | .inr (.inl θ) => θ + 1
  | .inr (.inr (.inl (_, ℓ))) => ℓ + 1
  | .inr (.inr (.inr (.inl (_, ℓ)))) => andreevSharpBig b m + ℓ + 1
  | .inr (.inr (.inr (.inr (.inl j)))) => andreevSharpBig b m + 2 * j + 1
  | .inr (.inr (.inr (.inr (.inr ⟨_, j⟩)))) => andreevSharpBig b m + 2 * (j + 1)

/-- Top weights on the bottom gates: minus the coefficients of the gates in the score. -/
def andreevSharpTopWeight : AndreevSharpIndex b m → ℤ
  | .inl ⟨S, j⟩ => 8 * (2 * j + 1) - andreevSharpKappa b m S
  | .inr (.inl θ) => -(2 ^ (b - 1) * (2 * θ + 1))
  | .inr (.inr (.inl (_, ℓ))) => -(2 ^ (b - 1) * (2 * ℓ + 1))
  | .inr (.inr (.inr (.inl _))) => -(2 * 2 ^ b * (1 + andreevSharpAmp m))
  | .inr (.inr (.inr (.inr (.inl _)))) => -((andreevSharpRange b m + 4) * 2 ^ b)
  | .inr (.inr (.inr (.inr (.inr ⟨S, _⟩)))) =>
    4 * (andreevSharpRange b m + 4) - if S = univ then (andreevSharpRange b m + 4) * 2 ^ b else 0

/-- Top table coefficients: minus the affine table part `4 N z - 2 N (α² + 1) E - N (R + 4) x_0`
of the score. -/
def andreevSharpTopTable (c : BitString b) : ℤ :=
  (if c = 0 then ((andreevSharpRange b m : ℤ) + 4) * 2 ^ b else -(4 * 2 ^ b)) +
    if IsSingle c then 2 * 2 ^ b * ((andreevSharpAmp m : ℤ) ^ 2 + 1) else 0

/-- Top block coefficient: minus the affine block part `-2 α N σ` of the score. -/
def andreevSharpTopBlock : ℤ :=
  2 * (andreevSharpAmp m : ℤ) * 2 ^ b

variable {b m}

/-- The integer form read by a bottom gate. -/
def andreevSharpForm (idx : AndreevSharpIndex b m) (x : BitString b → Bool) (s : Fin b → ℕ) :
    ℤ :=
  ∑ c, andreevSharpTable b m idx c * (x c).toNat + ∑ j, andreevSharpBlock b m idx j * s j

/-- The value of a bottom gate. -/
def andreevSharpGate (idx : AndreevSharpIndex b m) (x : BitString b → Bool) (s : Fin b → ℕ) :
    Bool :=
  decide (andreevSharpThreshold b m idx ≤ andreevSharpForm idx x s)

variable (b m) in
/-- The weighted sum read by the top gate. -/
noncomputable def andreevSharpTopSum (x : BitString b → Bool) (s : Fin b → ℕ) : ℝ :=
  ∑ idx, (andreevSharpTopWeight b m idx : ℝ) * (andreevSharpGate idx x s).toNat +
    ((∑ c, andreevSharpTopTable b m c * (x c).toNat +
      ∑ j, andreevSharpTopBlock b m * s j : ℤ) : ℝ)

end Gates

/-! ### Values of the bottom forms -/

section Forms

variable {b m : ℕ} (x : BitString b → Bool) (s : Fin b → ℕ)

theorem andreevSharpForm_ridge (S : Finset (Fin b)) (j : Fin (andreevSharpRidgeLen b m S)) :
    andreevSharpForm (.inl ⟨S, j⟩) x s =
      ((2 * andreevSharpW b m x S + ∑ i ∈ S, s i : ℕ) : ℤ) := by
  simp only [andreevSharpForm, andreevSharpTable, andreevSharpBlock, ite_mul, one_mul, zero_mul,
    sum_ite_mem, univ_inter, andreevSharpW, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sum, mul_sum, mul_assoc, mul_comm ((parityOn S _).toNat : ℤ)]

theorem andreevSharpForm_load (θ : Fin (andreevSharpRange b m)) :
    andreevSharpForm (m := m) (.inr (.inl θ)) x s = andreevSharpLoad b m x s := by
  simp only [andreevSharpForm, andreevSharpTable, andreevSharpBlock, andreevSharpLoad,
    Pi.one_apply, one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, mul_sum,
    mul_assoc]

theorem andreevSharpForm_square (i : Fin b) (ℓ : Fin m) :
    andreevSharpForm (.inr (.inr (.inl (i, ℓ)))) x s = s i := by
  simp only [andreevSharpForm, andreevSharpTable, andreevSharpBlock, Pi.zero_apply, zero_mul,
    sum_const_zero, zero_add, ite_mul, one_mul, sum_ite_eq', mem_univ, ↓reduceIte]

theorem andreevSharpForm_product (i : Fin b) (ℓ : Fin m) :
    andreevSharpForm (.inr (.inr (.inr (.inl (i, ℓ))))) x s =
      s i + andreevSharpBig b m * (x (Pi.single i true)).toNat := by
  simp only [andreevSharpForm, andreevSharpTable, andreevSharpBlock, ite_mul,
    zero_mul, one_mul, sum_ite_eq', mem_univ, ↓reduceIte, add_comm]

theorem andreevSharpForm_zero (j : Fin ((b * m + 1) / 2)) :
    andreevSharpForm (.inr (.inr (.inr (.inr (.inl j))))) x s =
      ∑ i, (s i : ℤ) + andreevSharpBig b m * (x 0).toNat := by
  simp only [andreevSharpForm, andreevSharpTable, andreevSharpBlock, Pi.one_apply, one_mul,
    ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, add_comm]

theorem andreevSharpForm_half (S : Finset (Fin b)) (j : Fin (#S * m / 2)) :
    andreevSharpForm (.inr (.inr (.inr (.inr (.inr ⟨S, j⟩))))) x s =
      ∑ i ∈ S, (s i : ℤ) + andreevSharpBig b m * (x 0).toNat := by
  simp only [andreevSharpForm, andreevSharpTable, andreevSharpBlock, ite_mul,
    zero_mul, one_mul, sum_ite_eq', mem_univ, ↓reduceIte, sum_ite_mem, univ_inter, add_comm]

end Forms

/-! ### The top sum equals `2 N - P` -/

section TopSum

variable {b m : ℕ}

private theorem card_mul_le (S : Finset (Fin b)) (m : ℕ) : #S * m ≤ b * m :=
  Nat.mul_le_mul_right m ((card_le_univ S).trans_eq (Fintype.card_fin b))

private theorem sum_le_card_mul (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) (S : Finset (Fin b)) :
    ∑ i ∈ S, s i ≤ #S * m :=
  (sum_le_sum fun i _ => hs i).trans_eq (by rw [sum_const, smul_eq_mul])

/-- For nonempty `S`, `2 W_S ≤ N + 2 α |S|`: half of the nonzero addresses have `S · c` odd. -/
theorem two_mul_andreevSharpW_le (x : BitString b → Bool) {S : Finset (Fin b)} (hS : S ≠ ∅) :
    2 * andreevSharpW b m x S ≤ 2 ^ b + 2 * andreevSharpAmp m * #S := by
  have hpar : 2 * ∑ c : BitString b, ((parityOn S c).toNat : ℝ) = 2 ^ b := by
    simp only [mul_sum, two_mul_toNat_parityOn, sum_sub_distrib, sum_const, card_univ, BitString,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, sum_chi, hS,
      ↓reduceIte, sub_zero, Nat.cast_pow, Nat.cast_ofNat]
  have h1 : (andreevSharpW b m x S : ℝ) ≤
      ∑ c : BitString b, ((parityOn S c).toNat : ℝ) + andreevSharpAmp m * #S :=
    (mod_cast sum_le_sum fun c _ => by cases x c <;> simp :
      (andreevSharpW b m x S : ℝ) ≤
        ∑ c, (andreevSharpMult b m c : ℝ) * (parityOn S c).toNat).trans_eq <| by
      simpa only [cast_andreevSharpMult, add_mul, sum_add_distrib, ite_mul, zero_mul, one_mul,
        mul_assoc, ← mul_sum, oddForm, Pi.one_apply, sum_const, nsmul_eq_mul, mul_one,
        show ∀ c : BitString b, (if c = 0 then (0 : ℝ) else (parityOn S c).toNat) =
          (parityOn S c).toNat from fun c => by split_ifs with hc <;> simp [hc, parityOn]] using
        congrArg (∑ c : BitString b, ((parityOn S c).toNat : ℝ) + andreevSharpAmp m * ·)
          (oddForm_onSingles (1 : Fin b → ℝ) S)
  exact_mod_cast
    (by linarith : (2 * (andreevSharpW b m x S : ℝ)) ≤ 2 ^ b + 2 * andreevSharpAmp m * #S)

/-- The ridge family sums to `-∑_S r_S(2 W_S + t_S)`. -/
theorem sum_topWeight_ridge (x : BitString b → Bool) (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) :
    ∑ S, ∑ j : Fin (andreevSharpRidgeLen b m S),
      (andreevSharpTopWeight b m (.inl ⟨S, j⟩) : ℝ) * (andreevSharpGate (.inl ⟨S, j⟩) x s).toNat =
      -∑ S, (andreevRidge (andreevSharpKappa b m S)
        (2 * andreevSharpW b m x S + ∑ i ∈ S, s i) : ℝ) := by
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun S _ => ?_
  have hlen : (2 * andreevSharpW b m x S + ∑ i ∈ S, s i + 1) / 2 ≤ andreevSharpRidgeLen b m S :=
    if hS : S = ∅ then by simp [hS, andreevSharpRidgeLen, andreevSharpW, parityOn]
    else by
      simp only [andreevSharpRidgeLen, hS, ↓reduceIte, add_mul, mul_comm m]
      have := two_mul_andreevSharpW_le (m := m) x hS
      have := sum_le_card_mul s hs S
      omega
  simpa only [andreevSharpTopWeight, andreevSharpGate, andreevSharpThreshold,
    andreevSharpForm_ridge, ← sum_neg_distrib, Int.cast_sum, Int.cast_sub, Int.cast_mul,
    Int.cast_add, Int.cast_ofNat, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, ← neg_mul, neg_sub] using
    congrArg (fun z : ℤ => -(z : ℝ)) (sum_ridge_steps (andreevSharpKappa b m S) hlen)

private theorem sum_neg_pow_square {b u L : ℕ} (h : u ≤ L) :
    ∑ j : Fin L, ((-(2 ^ (b - 1) * (2 * (j : ℤ) + 1)) : ℤ) : ℝ) *
      (decide ((j : ℤ) + 1 ≤ u)).toNat = -(2 ^ (b - 1) * (u : ℝ) ^ 2) := by
  simpa only [Int.cast_sum, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_natCast, mul_sum, ← sum_neg_distrib, neg_mul, mul_assoc] using
    congrArg (fun z : ℤ => -(2 ^ (b - 1) * (z : ℝ))) (sum_square_steps h)

/-- The load family sums to `-2 ^ (b - 1) w ^ 2`. -/
theorem sum_topWeight_load (x : BitString b → Bool) (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) :
    ∑ θ : Fin (andreevSharpRange b m),
      (andreevSharpTopWeight b m (.inr (.inl θ)) : ℝ) *
        (andreevSharpGate (.inr (.inl θ)) x s).toNat =
      -(2 ^ (b - 1) * (andreevSharpLoad b m x s : ℝ) ^ 2) := by
  simpa only [andreevSharpTopWeight, andreevSharpGate, andreevSharpThreshold,
    andreevSharpForm_load] using sum_neg_pow_square (b := b) (andreevSharpLoad_le x s hs)

/-- The square family sums to `-2 ^ (b - 1) ∑_i s_i ^ 2`. -/
theorem sum_topWeight_square (x : BitString b → Bool) (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) :
    ∑ p : Fin b × Fin m,
      (andreevSharpTopWeight b m (.inr (.inr (.inl p))) : ℝ) *
        (andreevSharpGate (.inr (.inr (.inl p))) x s).toNat =
      -(2 ^ (b - 1) * ∑ i, (s i : ℝ) ^ 2) := by
  rw [Fintype.sum_prod_type, mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by
    simpa only [andreevSharpTopWeight, andreevSharpGate, andreevSharpThreshold,
      andreevSharpForm_square] using sum_neg_pow_square (b := b) (hs i)

private theorem sum_const_mul_gated {L : ℕ} (w : ℤ) {t : ℕ} (ht : t ≤ b * m)
    (x : Bool) (q : ℕ) (lev : ℕ → ℤ)
    (hlev : ∀ j, 1 ≤ lev j) (hq : q ≤ L) (hiff : ∀ j, lev j ≤ t ↔ j + 1 ≤ q) :
    ∑ j : Fin L, (w : ℝ) *
      (decide (andreevSharpBig b m + lev j ≤ (t : ℤ) + andreevSharpBig b m * x.toNat)).toNat =
      (w : ℝ) * x.toNat * q := by
  have htB : (t : ℤ) < andreevSharpBig b m := by
    rw [andreevSharpBig]
    exact_mod_cast (ht.trans (Nat.le_add_left _ (2 ^ b))).trans_lt (Nat.lt_add_of_pos_right two_pos)
  rw [← mul_sum, mul_assoc, sum_decide_big_le_add_mul x lev hlev htB hq hiff]

/-- The product family sums to `-2 N (1 + α) ∑_i x_{e_i} s_i`. -/
theorem sum_topWeight_product (x : BitString b → Bool) (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) :
    ∑ p : Fin b × Fin m,
      (andreevSharpTopWeight b m (.inr (.inr (.inr (.inl p)))) : ℝ) *
        (andreevSharpGate (.inr (.inr (.inr (.inl p)))) x s).toNat =
      -(2 * 2 ^ b * (1 + andreevSharpAmp m) *
        ∑ i, ((x (Pi.single i true)).toNat : ℝ) * s i) := by
  rw [Fintype.sum_prod_type, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [andreevSharpTopWeight, andreevSharpGate, andreevSharpThreshold,
    andreevSharpForm_product, add_assoc]
  rw [sum_const_mul_gated (b := b) (m := m) _ ((hs i).trans (Nat.le_mul_of_pos_left m i.pos))
    _ _ (fun j => (j : ℤ) + 1) (fun _ => by omega) (hs i) fun _ => by omega]
  push_cast
  ring

/-- The odd zero-address family sums to `-(R + 4) N x_0 ⌈σ / 2⌉`. -/
theorem sum_topWeight_zero (x : BitString b → Bool) (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) :
    ∑ j : Fin ((b * m + 1) / 2),
      (andreevSharpTopWeight b m (.inr (.inr (.inr (.inr (.inl j))))) : ℝ) *
        (andreevSharpGate (.inr (.inr (.inr (.inr (.inl j))))) x s).toNat =
      -((andreevSharpRange b m + 4) * 2 ^ b * ((x 0).toNat : ℝ) *
        (((∑ i, s i) + 1) / 2 : ℕ)) := by
  have hσ := (sum_le_card_mul s hs univ).trans_eq (by rw [card_univ, Fintype.card_fin])
  simp only [andreevSharpTopWeight, andreevSharpGate, andreevSharpThreshold, andreevSharpForm_zero,
    add_assoc, ← Nat.cast_sum]
  rw [sum_const_mul_gated (b := b) (m := m) _ hσ (x 0) (((∑ i, s i) + 1) / 2)
    (fun j => 2 * (j : ℤ) + 1) (fun _ => by omega) (Nat.div_le_div_right (by omega))
    fun _ => by omega]
  push_cast
  ring

/-- The half family sums to `∑_S (4 (R + 4) - [S = univ] (R + 4) N) x_0 ⌊t_S / 2⌋`. -/
theorem sum_topWeight_half (x : BitString b → Bool) (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) :
    ∑ S, ∑ j : Fin (#S * m / 2),
      (andreevSharpTopWeight b m (.inr (.inr (.inr (.inr (.inr ⟨S, j⟩))))) : ℝ) *
        (andreevSharpGate (.inr (.inr (.inr (.inr (.inr ⟨S, j⟩))))) x s).toNat =
      ∑ S, (4 * ((andreevSharpRange b m : ℝ) + 4) -
        if S = univ then ((andreevSharpRange b m : ℝ) + 4) * 2 ^ b else 0) *
          ((x 0).toNat : ℝ) * ((∑ i ∈ S, s i) / 2 : ℕ) :=
  sum_congr rfl fun S _ => by
    simp only [andreevSharpTopWeight, andreevSharpGate, andreevSharpThreshold,
      andreevSharpForm_half, ← Nat.cast_sum]
    rw [sum_const_mul_gated (b := b) (m := m) _ ((sum_le_card_mul s hs S).trans (card_mul_le S m))
      (x 0) ((∑ i ∈ S, s i) / 2) (fun j => 2 * ((j : ℤ) + 1)) (fun _ => by omega)
      (Nat.div_le_div_right (sum_le_card_mul s hs S)) fun _ => by omega]
    push_cast
    rfl

/-- **Half counts**: `4 ∑_S ⌊t_S / 2⌋ = N σ - N [p ≠ 0]`, the identity behind
`x_0 [p = 0] = x_0 - x_0 σ + (4 / N) ∑_S x_0 ⌊t_S / 2⌋` (preprint, Appendix A). -/
theorem four_mul_sum_half (s : Fin b → ℕ) :
    4 * ∑ S : Finset (Fin b), (((∑ i ∈ S, s i) / 2 : ℕ) : ℝ) =
      2 ^ b * ∑ i, (s i : ℝ) - 2 ^ b * (1 - if blockParities b s = 0 then 1 else 0) := by
  have hdiv (S : Finset (Fin b)) : 2 * (((∑ i ∈ S, s i) / 2 : ℕ) : ℝ) =
      oddForm (onSingles fun i => (s i : ℝ)) S -
        oddForm (fun c => if c = blockParities b s then 1 else 0) S := by
    rw [oddForm_onSingles]
    simp only [oddForm, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte,
      ← sum_mod_two_eq_toNat_parityOn, ← Nat.cast_sum]
    exact eq_sub_of_add_eq (mod_cast Nat.div_add_mod (∑ i ∈ S, s i) 2)
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc, mul_sum, sum_congr rfl fun S _ => hdiv S,
    sum_sub_distrib, mul_sub, two_mul_sum_oddForm, two_mul_sum_oddForm, Fintype.card_fin,
    onSingles_zero, sub_zero, show ∑ c, onSingles (fun i => (s i : ℝ)) c = ∑ i, (s i : ℝ) from by
      simpa only [mul_one] using sum_onSingles_mul (fun i => (s i : ℝ)) fun _ => 1]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, eq_comm (a := (0 : BitString b))]

/-- The affine part of the top sum. -/
theorem cast_andreevSharpTopAffine (x : BitString b → Bool) (s : Fin b → ℕ) :
    ((∑ c, andreevSharpTopTable b m c * (x c).toNat +
      ∑ j, andreevSharpTopBlock b m * s j : ℤ) : ℝ) =
      (andreevSharpRange b m + 4) * 2 ^ b * tableVal x 0 -
        4 * 2 ^ b * (∑ c, if c = 0 then 0 else tableVal x c) +
        2 * 2 ^ b * ((andreevSharpAmp m : ℝ) ^ 2 + 1) * (∑ i, tableVal x (Pi.single i true)) +
        2 * andreevSharpAmp m * 2 ^ b * ∑ i, (s i : ℝ) := by
  have h1 : ∑ i, tableVal x (Pi.single i true) =
      ∑ c, (if IsSingle c then (1 : ℝ) else 0) * tableVal x c := by
    simpa only [Pi.one_apply, one_mul, ite_isSingle_eq_onSingles] using
      (sum_onSingles_mul (1 : Fin b → ℝ) (tableVal x)).symm
  push_cast [andreevSharpTopTable, andreevSharpTopBlock]
  rw [h1, show ((andreevSharpRange b m : ℝ) + 4) * 2 ^ b * tableVal x 0 =
      ∑ c : BitString b,
        if c = 0 then ((andreevSharpRange b m : ℝ) + 4) * 2 ^ b * tableVal x c else 0 by
      simp only [sum_ite_eq', mem_univ, ↓reduceIte],
    mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← mul_sum]
  refine congrArg (· + _) (sum_congr rfl fun c _ => ?_)
  simp only [tableVal]
  split_ifs <;> ring

/-- **The top sum is `2 N - P`**: on block counts at most `m`, the weighted sum read by the top
gate equals `2 · 2 ^ b` minus the sharper score. -/
theorem andreevSharpTopSum_eq (x : BitString b → Bool) (s : Fin b → ℕ) (hs : ∀ i, s i ≤ m) :
    andreevSharpTopSum b m x s = 2 * 2 ^ b - andreevSharpScore b m x s := by
  rw [andreevSharpTopSum, cast_andreevSharpTopAffine]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, sum_topWeight_ridge x s hs,
    sum_topWeight_load x s hs, sum_topWeight_square x s hs, sum_topWeight_product x s hs,
    sum_topWeight_zero x s hs, sum_topWeight_half x s hs, sub_mul, ite_mul, zero_mul,
    sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← mul_sum]
  have hpow : (2 : ℝ) ^ (b - 1) * (andreevSharpLoad b m x s : ℝ) ^ 2 =
      2 ^ b / 2 * ((andreevSharpLoad b m x s : ℝ) ^ 2 + ∑ i, (s i : ℝ) ^ 2) -
        (2 : ℝ) ^ (b - 1) * ∑ i, (s i : ℝ) ^ 2 := eq_sub_of_add_eq <| by
    rw [← mul_add]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [Nat.eq_zero_of_le_zero (by simpa [andreevSharpRange] using andreevSharpLoad_le x s hs)]
    · rw [show (2 : ℝ) ^ (b - 1) = 2 ^ b / 2 from
        (eq_div_iff two_ne_zero).mpr (by rw [← pow_succ, Nat.sub_add_cancel hb])]
  have hσ : ((((∑ i, s i) + 1) / 2 : ℕ) : ℝ) =
      (∑ i, (s i : ℝ)) - (((∑ i, s i) / 2 : ℕ) : ℝ) :=
    eq_sub_of_add_eq (mod_cast (by omega : ((∑ i, s i) + 1) / 2 + (∑ i, s i) / 2 = ∑ i, s i))
  rw [mul_assoc (4 : ℝ), mul_assoc (4 : ℝ), mul_left_comm (4 : ℝ), four_mul_sum_half s,
    andreevSharpScore, hσ, hpow]
  simp only [tableVal]
  ring

end TopSum

/-! ### The explicit circuit -/

section Circuit

variable (b m : ℕ)

/-- The bottom gate with index `idx`: integer weights `andreevFormWeight` on all inputs and an
integer threshold. -/
noncomputable abbrev andreevSharpBottomOp (idx : AndreevSharpIndex b m) : Op :=
  ⟨2 ^ b + b * m,
    fun i => (andreevFormWeight b m (andreevSharpTable b m idx) (andreevSharpBlock b m idx) i : ℝ),
    (andreevSharpThreshold b m idx : ℝ)⟩

/-- The integer input weights of the top gate. -/
def andreevSharpTopInput : Fin (2 ^ b + b * m) → ℤ :=
  andreevFormWeight b m (andreevSharpTopTable b m) fun _ => andreevSharpTopBlock b m

/-- **The sharper depth-two circuit for Andreev's function** (preprint, Theorem 5): bottom gates
indexed by `AndreevSharpIndex b m`, and a top gate reading the bottom gates and the inputs with
threshold `2 N`. -/
noncomputable def andreevSharpCircuit : Circuit signature (2 ^ b + b * m) 1 :=
  depthTwoInputs (fun j => andreevSharpBottomOp b m ((Fintype.equivFin _).symm j)) (fun _ => id)
    (fun j => (andreevSharpTopWeight b m ((Fintype.equivFin _).symm j) : ℝ))
    (fun i => (andreevSharpTopInput b m i : ℝ)) (2 * 2 ^ b)

variable {b m}

/-- A bottom gate of the circuit evaluates as `andreevSharpGate` on the table bits and block
counts. -/
theorem interpretation_andreevSharpBottomOp (idx : AndreevSharpIndex b m)
    (w : BitString (2 ^ b + b * m)) :
    interpretation (andreevSharpBottomOp b m idx) (fun a => w (id a)) =
      andreevSharpGate idx (andreevTable b m w) (andreevBlockCount b m w) :=
  interpretation_andreevFormWeight _ _ _ w

/-- The circuit compares `2 N` with the top sum on the table bits and block counts. -/
theorem eval_andreevSharpCircuit (w : BitString (2 ^ b + b * m)) (o : Fin 1) :
    (andreevSharpCircuit b m).eval interpretation w o =
      decide (2 * 2 ^ b ≤
        andreevSharpTopSum b m (andreevTable b m w) (andreevBlockCount b m w)) := by
  rw [andreevSharpCircuit, eval_depthTwoInputs]
  simp only [interpretation_andreevSharpBottomOp, andreevSharpTopSum,
    ← (Fintype.equivFin (AndreevSharpIndex b m)).symm.sum_comp, andreevSharpTopInput]
  exact congrArg (decide <| 2 * 2 ^ b ≤ _ + ·) <|
    mod_cast sum_andreevFormWeight_mul _ _ w

/-- **`andreevSharpCircuit b m` computes Andreev's function** on every input (preprint,
Theorem 5). -/
theorem computes_andreevSharpCircuit (b m : ℕ) :
    (andreevSharpCircuit b m).Computes interpretation (single (andreev b m)) :=
  fun w => funext fun _ => by
    rw [eval_andreevSharpCircuit, single_apply, andreevSharpTopSum_eq _ _ (andreevBlockCount_le w),
      andreev_eq_andreevTable]
    have hm := andreevSharpScore_margin (andreevTable b m w) _ (andreevBlockCount_le w)
    cases hx : andreevTable b m w (blockParities b (andreevBlockCount b m w))
    · exact decide_eq_false (not_le.mpr (by linarith [hm.1 hx, (by positivity : (0 : ℝ) < 2 ^ b)]))
    · exact decide_eq_true (by linarith [hm.2 hx, (pow_nonneg zero_le_two b : (0 : ℝ) ≤ 2 ^ b)])

/-- The circuit has depth at most `2`. -/
theorem depth_andreevSharpCircuit_le (b m : ℕ) : (andreevSharpCircuit b m).depth ≤ 2 :=
  depth_depthTwoInputs_le ..

/-- The circuit has `|AndreevSharpIndex b m|` bottom gates and one top gate. -/
theorem size_andreevSharpCircuit_eq_card (b m : ℕ) :
    (andreevSharpCircuit b m).size = Fintype.card (AndreevSharpIndex b m) + 1 :=
  size_depthTwoInputs ..

end Circuit

/-! ### The exact gate count -/

section Count

private theorem two_mul_ridgeLen_add_half (b m : ℕ) (S : Finset (Fin b)) :
    2 * (andreevSharpRidgeLen b m S + #S * m / 2) =
      (if S = ∅ then 0 else 2 ^ b) + 2 * (andreevSharpAmp m + m) * #S := by
  by_cases hS : S = ∅
  · simp [hS, andreevSharpRidgeLen]
  · obtain ⟨i, -⟩ := ne_empty_iff_nonempty.mp hS
    have : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel i.pos]
    simp only [andreevSharpRidgeLen, hS, ↓reduceIte, add_mul, mul_add, mul_assoc, mul_comm m #S]
    omega

/-- The two halved terms of the gate count are even. -/
private theorem andreevSharp_count_even (b m : ℕ) :
    2 ^ b * (2 ^ b - 1) % 2 = 0 ∧ b * 2 ^ b * (m + andreevSharpAmp m) % 2 = 0 :=
  ⟨Nat.even_iff.mp (Nat.even_mul_pred_self _),
    b.eq_zero_or_pos.elim (fun hb => by simp [hb]) fun hb =>
      Nat.even_iff.mp (((Nat.even_pow.mpr ⟨even_two, hb.ne'⟩).mul_left b).mul_right _)⟩

/-- **Exact gate count** (preprint, Theorem 5, equation `eq:bestcount`): with `N = 2 ^ b` and
`α = ⌊(m - 1) / 2⌋`, the circuit has
`N (N - 1) / 2 + b N (m + α) / 2 + 2 (N - 1) + 2 α b + 3 b m + ⌈b m / 2⌉` bottom gates. -/
theorem card_andreevSharpIndex (b m : ℕ) :
    Fintype.card (AndreevSharpIndex b m) =
      2 ^ b * (2 ^ b - 1) / 2 + b * 2 ^ b * (m + andreevSharpAmp m) / 2 + 2 * (2 ^ b - 1) +
        2 * andreevSharpAmp m * b + 3 * (b * m) + (b * m + 1) / 2 := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Fintype.card_prod]
  have hsum : 2 * (∑ S : Finset (Fin b), andreevSharpRidgeLen b m S +
      ∑ S : Finset (Fin b), #S * m / 2) =
      2 ^ b * (2 ^ b - 1) + b * 2 ^ b * (m + andreevSharpAmp m) := by
    rw [← sum_add_distrib, mul_sum, sum_congr rfl fun S _ => two_mul_ridgeLen_add_half b m S,
      sum_add_distrib, sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul, filter_ne',
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin,
      ← mul_sum, mul_right_comm 2 (andreevSharpAmp m + m), two_mul_sum_card_finset]
    ring
  have := @Nat.one_le_two_pow b
  have := andreevSharp_count_even b m
  rw [andreevSharpRange]
  omega

/-- **Size of the sharper circuit**: the bottom gates of `card_andreevSharpIndex` and one top
gate. -/
theorem size_andreevSharpCircuit (b m : ℕ) :
    (andreevSharpCircuit b m).size =
      2 ^ b * (2 ^ b - 1) / 2 + b * 2 ^ b * (m + andreevSharpAmp m) / 2 + 2 * (2 ^ b - 1) +
        2 * andreevSharpAmp m * b + 3 * (b * m) + (b * m + 1) / 2 + 1 :=
  (size_andreevSharpCircuit_eq_card b m).trans (congrArg (· + 1) (card_andreevSharpIndex b m))

end Count

/-! ### Weights -/

section Weights

variable {b m : ℕ}

/-- Every block coefficient of a bottom gate is `0` or `1`. -/
theorem andreevSharpBlock_eq_zero_or_one (idx : AndreevSharpIndex b m) (j : Fin b) :
    andreevSharpBlock b m idx j = 0 ∨ andreevSharpBlock b m idx j = 1 := by
  rcases idx with ⟨S, _⟩ | _ | ⟨i, _⟩ | ⟨i, _⟩ | _ | ⟨S, _⟩ <;>
    simp only [andreevSharpBlock, Pi.one_apply] <;> (try split_ifs) <;> simp

/-- **Bottom address weights lie in `{0, 1}`** (preprint, Theorem 5 and Section 5): every bottom
gate gives each address bit weight `0` or `1`, constant on each block. -/
theorem weight_andreevSharpBottomOp_blockVar (idx : AndreevSharpIndex b m) (j : Fin b)
    (t : Fin m) :
    (andreevSharpBottomOp b m idx).weight (andreevBlockVar b m j t) = 0 ∨
      (andreevSharpBottomOp b m idx).weight (andreevBlockVar b m j t) = 1 := by
  simp only [andreevFormWeight_blockVar]
  rcases andreevSharpBlock_eq_zero_or_one idx j with h | h <;> simp [h]

/-- **Every bottom gate is sign-coherent** for Andreev's blocks. -/
theorem isSignCoherent_andreevSharpBottomOp (idx : AndreevSharpIndex b m) :
    IsSignCoherent (andreevBlockVar b m) (argWeight (andreevSharpBottomOp b m idx) id) :=
  argWeight_id _ _ ▸ isSignCoherent_andreevFormWeight _ _ (andreevSharpBlock_eq_zero_or_one idx)

/-- **The bottom gates of the circuit are sign-coherent**, in the form consumed by lower bounds
over the gates read by the output gate: every such gate of `andreevSharpCircuit b m` has
sign-coherent input weights `inputWeight` for Andreev's blocks. -/
theorem isSignCoherent_inputWeight_andreevSharpCircuit {top : Fin (andreevSharpCircuit b m).size}
    (htop : (andreevSharpCircuit b m).outputs 0 = .gate top)
    {k : Fin (andreevSharpCircuit b m).size}
    (hk : k ∈ gateSupport (andreevSharpCircuit b m).program top) :
    IsSignCoherent (andreevBlockVar b m) (inputWeight (andreevSharpCircuit b m).program k) :=
  isSignCoherent_inputWeight_depthTwoInputs _ _ _ _ _
    (fun _ => isSignCoherent_andreevSharpBottomOp _) htop hk

/-- **Integer weights**: the bottom weights and thresholds, the top weights on gates and inputs, and
the top threshold of `andreevSharpCircuit b m` are integers. -/
theorem andreevSharpCircuit_int_weights :
    (∀ idx i, ∃ z : ℤ, (andreevSharpBottomOp b m idx).weight i = z) ∧
      (∀ idx, ∃ z : ℤ, (andreevSharpBottomOp b m idx).threshold = z) ∧
      (∀ idx : AndreevSharpIndex b m, ∃ z : ℤ, (andreevSharpTopWeight b m idx : ℝ) = z) ∧
      (∀ i, ∃ z : ℤ, (andreevSharpTopInput b m i : ℝ) = z) ∧
      ∃ z : ℤ, (2 * 2 ^ b : ℝ) = z :=
  ⟨fun _ _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩,
    ⟨2 * 2 ^ b, by push_cast; rfl⟩⟩

end Weights

/-! ### Weight magnitudes -/

section Magnitudes

variable {b m : ℕ}

/-- `2 α ≤ m` for the amplification `α = ⌊(m - 1) / 2⌋`. -/
theorem two_mul_andreevSharpAmp_le (m : ℕ) : 2 * andreevSharpAmp m ≤ m := by
  rw [andreevSharpAmp]; omega

/-- The load range is at most `2 n - 2`: `R + 2 ≤ 2 n` with `n = 2 ^ b + b m`. -/
theorem andreevSharpRange_add_two_le (b m : ℕ) :
    andreevSharpRange b m + 2 ≤ 2 * (2 ^ b + b * m) := by
  have := Nat.one_le_two_pow (n := b)
  have := (Nat.mul_le_mul_right b (two_mul_andreevSharpAmp_le m)).trans_eq (mul_comm m b)
  rw [andreevSharpRange]
  omega

/-- A nonzero address exists only for `b ≥ 1`. -/
private theorem one_le_of_ne_zero {c : BitString b} (h : c ≠ 0) : 1 ≤ b :=
  Nat.pos_of_ne_zero fun hb => h (by subst hb; exact Subsingleton.elim c 0)

private theorem two_le_pow_and_le_mul {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    (2 : ℤ) ≤ 2 ^ b ∧ (m : ℤ) ≤ b * m :=
  ⟨mod_cast Nat.one_lt_two_pow (by omega : b ≠ 0), mod_cast Nat.le_mul_of_pos_left m hb⟩

private theorem one_le_of_fin {k : ℕ} (b : ℕ) (j : Fin k) (h : b = 0 → k = 0) : 1 ≤ b :=
  Nat.pos_of_ne_zero fun hb => Nat.not_lt_zero _ (j.isLt.trans_eq (h hb))

private theorem one_le_two_pow_int (b : ℕ) : (1 : ℤ) ≤ 2 ^ b :=
  mod_cast Nat.one_le_two_pow (n := b)

private theorem two_mul_amp_int_le (m : ℕ) : 2 * (andreevSharpAmp m : ℤ) ≤ m :=
  mod_cast two_mul_andreevSharpAmp_le m

/-- Twice a table multiplier is at most `n`: `2 μ_c ≤ 2 ^ b + b m`. -/
theorem two_mul_andreevSharpMult_le (c : BitString b) :
    2 * andreevSharpMult b m c ≤ 2 ^ b + b * m := by
  by_cases h0 : c = 0
  · simp [h0, andreevSharpMult]
  · have hb := one_le_of_ne_zero h0
    have := Nat.one_lt_two_pow (by omega : b ≠ 0)
    have := Nat.le_mul_of_pos_left m hb
    have := two_mul_andreevSharpAmp_le m
    simp only [andreevSharpMult, h0, ↓reduceIte]
    split_ifs <;> omega

/-- Every table coefficient of a bottom gate has absolute value at most `2 n`, with
`n = 2 ^ b + b m`. -/
theorem abs_andreevSharpTable_le (idx : AndreevSharpIndex b m) (c : BitString b) :
    |andreevSharpTable b m idx c| ≤ 2 * (2 ^ b + b * m : ℤ) := by
  have hμ : (2 * andreevSharpMult b m c : ℤ) ≤ 2 ^ b + b * m :=
    mod_cast two_mul_andreevSharpMult_le c
  have hbm0 : (0 : ℤ) ≤ b * m := by positivity
  have hB {p : Prop} [Decidable p] (hb : 1 ≤ b) :
      (if p then (2 : ℤ) ^ b + b * m + 2 else 0) ≤ 2 * (2 ^ b + b * m : ℤ) := by
    have := (two_le_pow_and_le_mul hb m).1
    split_ifs <;> omega
  rcases idx with ⟨S, _⟩ | _ | _ | ⟨i, _⟩ | j | ⟨S, j⟩ <;>
    simp only [andreevSharpTable, andreevSharpBig, Pi.zero_apply] <;>
    rw [abs_of_nonneg (by (try split_ifs) <;> positivity)]
  · have : (2 * andreevSharpMult b m c * (parityOn S c).toNat : ℤ) ≤ 2 * andreevSharpMult b m c :=
      mod_cast (Nat.mul_le_mul_left _ (Bool.toNat_le _)).trans_eq (mul_one _)
    omega
  · omega
  · positivity
  · exact hB i.pos
  · exact hB (one_le_of_fin b j fun hb => by simp [hb])
  · exact hB (one_le_of_fin b j fun hb => by subst hb; simp [Finset.eq_empty_of_isEmpty S])

/-- Every bottom threshold has absolute value at most `2 n`, with `n = 2 ^ b + b m`. -/
theorem abs_andreevSharpThreshold_le (idx : AndreevSharpIndex b m) :
    |andreevSharpThreshold b m idx| ≤ 2 * (2 ^ b + b * m : ℤ) := by
  have hR : (andreevSharpRange b m : ℤ) + 2 ≤ 2 * (2 ^ b + b * m) :=
    mod_cast andreevSharpRange_add_two_le b m
  have hN := one_le_two_pow_int b
  rcases idx with ⟨S, j⟩ | θ | ⟨i, ℓ⟩ | ⟨i, ℓ⟩ | j | ⟨S, j⟩ <;>
    simp only [andreevSharpThreshold, andreevSharpBig] <;>
    rw [abs_of_nonneg (by positivity)]
  · exact_mod_cast (show 2 * j.val + 1 ≤ 2 * (2 ^ b + b * m) by
      have hj := j.isLt
      have := Nat.one_le_two_pow (n := b)
      have := two_mul_andreevSharpAmp_le m
      have hS : (2 * andreevSharpAmp m + m) * #S ≤ 2 * (b * m) :=
        (Nat.mul_le_mul_right _ (by omega : 2 * andreevSharpAmp m + m ≤ 2 * m)).trans <|
          (mul_assoc 2 m #S).symm ▸ (mul_comm #S m).symm ▸ Nat.mul_le_mul_left 2 (card_mul_le S m)
      by_cases h0 : S = ∅ <;> simp only [andreevSharpRidgeLen, h0, ↓reduceIte] at hj <;> omega)
  · omega
  · have := (two_le_pow_and_le_mul i.pos m).2
    omega
  · have := two_le_pow_and_le_mul i.pos m
    omega
  · have := (two_le_pow_and_le_mul (one_le_of_fin b j fun hb => by simp [hb]) m).1
    omega
  · have := (two_le_pow_and_le_mul (one_le_of_fin b j fun hb => by
      subst hb
      simp [Finset.eq_empty_of_isEmpty S]) m).1
    have : (#S * m : ℤ) ≤ b * m := mod_cast card_mul_le S m
    omega

/-- A bound on the table and block coefficients bounds every weight of `andreevFormWeight`. -/
theorem abs_andreevFormWeight_le {a : BitString b → ℤ} {β : Fin b → ℤ} {W : ℤ}
    (ha : ∀ c, |a c| ≤ W) (hβ : ∀ j, |β j| ≤ W) (i : Fin (2 ^ b + b * m)) :
    |andreevFormWeight b m a β i| ≤ W :=
  Fin.addCases (fun _ => by simpa only [andreevFormWeight, Fin.addCases_left] using ha _)
    (fun _ => by simpa only [andreevFormWeight, Fin.addCases_right] using hβ _) i

/-- **Bottom weights are `O(n)`** (preprint, end of Appendix A): every input weight of every bottom
gate of `andreevSharpCircuit b m` has absolute value at most `2 n`, with `n = 2 ^ b + b m`. -/
theorem abs_weight_andreevSharpBottomOp_le (idx : AndreevSharpIndex b m)
    (i : Fin (2 ^ b + b * m)) :
    |(andreevSharpBottomOp b m idx).weight i| ≤ 2 * (2 ^ b + b * m : ℝ) := by
  dsimp only [andreevSharpBottomOp]
  exact_mod_cast abs_andreevFormWeight_le (abs_andreevSharpTable_le idx) (fun j => by
    have := one_le_two_pow_int b
    have : (0 : ℤ) ≤ b * m := by positivity
    rcases andreevSharpBlock_eq_zero_or_one idx j with h | h <;>
      simp only [h, abs_zero, abs_one] <;> omega) i

/-- **Bottom thresholds are `O(n)`** (preprint, end of Appendix A): every bottom threshold of
`andreevSharpCircuit b m` has absolute value at most `2 n`, with `n = 2 ^ b + b m`. -/
theorem abs_threshold_andreevSharpBottomOp_le (idx : AndreevSharpIndex b m) :
    |(andreevSharpBottomOp b m idx).threshold| ≤ 2 * (2 ^ b + b * m : ℝ) := by
  dsimp only [andreevSharpBottomOp]
  exact_mod_cast abs_andreevSharpThreshold_le idx

private theorem andreevSharpRange_add_four_le (b m : ℕ) :
    (andreevSharpRange b m : ℤ) + 4 ≤ 2 * ((2 ^ b + b * m : ℤ) + 1) := by
  have : (andreevSharpRange b m : ℤ) + 2 ≤ 2 * (2 ^ b + b * m) :=
    mod_cast andreevSharpRange_add_two_le b m
  omega

private theorem abs_andreevSharpTopWeight_ridge_le (S : Finset (Fin b))
    (j : Fin (andreevSharpRidgeLen b m S)) :
    |andreevSharpTopWeight b m (.inl ⟨S, j⟩)| ≤ 16 * (2 ^ b + b * m : ℤ) := by
  have hj := j.isLt
  have hα := two_mul_andreevSharpAmp_le m
  have h1 : (2 * andreevSharpAmp m + 1) * #S ≤ (2 * andreevSharpAmp m + 1) * b :=
    Nat.mul_le_mul_left _ ((card_le_univ S).trans_eq (Fintype.card_fin b))
  have h2 : (2 * andreevSharpAmp m + 1) * b ≤ b * m + 2 ^ b :=
    (Nat.mul_le_mul_right b (by omega : 2 * andreevSharpAmp m + 1 ≤ m + 1)).trans <| by
      rw [add_mul, one_mul, mul_comm m b]
      exact Nat.add_le_add_left Nat.lt_two_pow_self.le _
  have h4 := card_mul_le S m
  grind [andreevSharpTopWeight, andreevSharpKappa, andreevSharpRidgeLen, abs_le]

/-- **Top weights on the bottom gates are `O(n ^ 2)`**: each has absolute value at most
`2 (n + 1) (n + 4)`, with `n = 2 ^ b + b m`. The largest, such as `(R + 4) N` on the zero-address
gates, are `Θ(N n)`; the ridge weights are at most `16 n`. -/
theorem abs_andreevSharpTopWeight_le (idx : AndreevSharpIndex b m) :
    |andreevSharpTopWeight b m idx| ≤
      2 * ((2 ^ b + b * m : ℤ) + 1) * ((2 ^ b + b * m : ℤ) + 4) := by
  set n : ℤ := 2 ^ b + b * m
  have hbm0 : (0 : ℤ) ≤ b * m := by positivity
  have hN1 := one_le_two_pow_int b
  have hR4 := andreevSharpRange_add_four_le b m
  have hmul {x y : ℤ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * (n + 1)) (hy : |y| ≤ n + 4) :
      |x * y| ≤ 2 * (n + 1) * (n + 4) :=
    (abs_mul x y).trans_le <| (abs_of_nonneg hx0).symm ▸ mul_le_mul hx hy (abs_nonneg y) (by omega)
  have hsq {K : ℕ} (hb : 1 ≤ b) (j : Fin K) (hK : (K : ℤ) ≤ 2 * (n + 1)) :
      |-(2 ^ (b - 1) * (2 * (j : ℤ) + 1))| ≤ 2 * (n + 1) * (n + 4) := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact ((mul_le_mul_of_nonneg_left (by omega : 2 * (j : ℤ) + 1 ≤ 2 * K) (by positivity)).trans_eq
      (by rw [← mul_assoc, mul_comm ((2 : ℤ) ^ (b - 1)), ← pow_succ',
        Nat.sub_add_cancel hb])).trans <|
      (mul_le_mul (by omega : (2 : ℤ) ^ b ≤ n + 4) hK (by positivity) (by omega)).trans_eq
        (mul_comm _ _)
  rcases idx with ⟨S, j⟩ | θ | ⟨i, ℓ⟩ | ⟨i, ℓ⟩ | j | ⟨S, j⟩
  · exact (abs_andreevSharpTopWeight_ridge_le S j).trans (by linarith [sq_nonneg (n - 2)])
  · exact hsq (one_le_of_fin b θ fun hb => by simp [hb, andreevSharpRange]) θ (by omega)
  · exact hsq i.pos ℓ ((two_le_pow_and_le_mul i.pos m).2.trans (by omega))
  · have := two_mul_amp_int_le m
    have := (two_le_pow_and_le_mul i.pos m).2
    simpa only [andreevSharpTopWeight, abs_neg] using
      hmul (by omega) (by omega) (abs_le.mpr ⟨by omega, by omega⟩)
  · simpa only [andreevSharpTopWeight, abs_neg] using
      hmul (by omega) hR4 (abs_le.mpr ⟨by omega, by omega⟩)
  · rw [andreevSharpTopWeight, show 4 * ((andreevSharpRange b m : ℤ) + 4) -
        ↑(if S = univ then (andreevSharpRange b m + 4) * 2 ^ b else 0) =
        ((andreevSharpRange b m : ℤ) + 4) * (4 - if S = univ then (2 : ℤ) ^ b else 0) by
      split_ifs <;> push_cast <;> ring]
    exact hmul (by positivity) hR4 (abs_le.mpr (by split_ifs <;> omega))

/-- A top input weight is either at most `2 n (n + 1)`, or it sits on a weight-one address
(so `b ≥ 1`) and is at most `2 N α ^ 2 + 2 N`. -/
private theorem abs_andreevSharpTopInput_cases (i : Fin (2 ^ b + b * m)) :
    |andreevSharpTopInput b m i| ≤ 2 * (2 ^ b + b * m : ℤ) * ((2 ^ b + b * m : ℤ) + 1) ∨
      1 ≤ b ∧ |andreevSharpTopInput b m i| ≤
        2 * 2 ^ b * (andreevSharpAmp m : ℤ) ^ 2 + 2 * 2 ^ b := by
  set n : ℤ := 2 ^ b + b * m
  have hbm0 : (0 : ℤ) ≤ b * m := by positivity
  have hN1 := one_le_two_pow_int b
  have hmul {x : ℤ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * (n + 1)) : |x * 2 ^ b| ≤ 2 * n * (n + 1) :=
    (abs_of_nonneg (mul_nonneg hx0 (by positivity))).trans_le <|
      (mul_le_mul hx (by omega : (2 : ℤ) ^ b ≤ n) (by positivity) (by omega)).trans_eq
        (mul_right_comm 2 (n + 1) n)
  refine Fin.addCases (fun k => ?_) (fun k => .inl ?_) i <;>
    simp only [andreevSharpTopInput, andreevFormWeight, Fin.addCases_left, Fin.addCases_right]
  · set c := (BitString.equivFin b).symm k
    by_cases h0 : c = 0
    · simpa only [andreevSharpTopTable, h0, ↓reduceIte, not_isSingle_zero, add_zero] using
        Or.inl (hmul (by positivity) (andreevSharpRange_add_four_le b m))
    by_cases hu : IsSingle c
    · refine .inr ⟨one_le_of_ne_zero h0, ?_⟩
      have : (0 : ℤ) ≤ 2 * 2 ^ b * (andreevSharpAmp m : ℤ) ^ 2 := by positivity
      simp only [andreevSharpTopTable, h0, hu, ↓reduceIte, mul_add, mul_one, abs_le]
      constructor <;> omega
    · simpa only [andreevSharpTopTable, h0, hu, ↓reduceIte, add_zero, abs_neg] using
        Or.inl (hmul (by omega) (by omega))
  · have := (two_le_pow_and_le_mul (one_le_of_fin b k fun hb => by simp [hb]) m).2
    have := two_mul_amp_int_le m
    simpa only [andreevSharpTopBlock] using hmul (by omega) (by omega)

/-- The weight-one top input weights: `27 b ^ 2 (2 N α ^ 2) ≤ 2 n ^ 3`, since `4 α ^ 2 ≤ m ^ 2`
and `27 N (b m) ^ 2 ≤ 4 (N + b m) ^ 3`. -/
private theorem sq_mul_amp_sq_le (b m : ℕ) :
    27 * b ^ 2 * (2 * 2 ^ b * (andreevSharpAmp m : ℤ) ^ 2) ≤ 2 * (2 ^ b + b * m : ℤ) ^ 3 := by
  have hsq : (2 * (andreevSharpAmp m : ℤ)) ^ 2 ≤ m ^ 2 :=
    mod_cast Nat.pow_le_pow_left (two_mul_andreevSharpAmp_le m) 2
  have hcube : (0 : ℤ) ≤ ((b : ℤ) * m - 2 * 2 ^ b) ^ 2 * (2 ^ b + 4 * (b * m)) := by positivity
  have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℤ) ≤ 27 * (b : ℤ) ^ 2 * 2 ^ b)
  grind

/-- **Top input weights, sharp form**: `27 b ^ 2 |v_i| ≤ 2 n ^ 3 + 54 b ^ 2 n (n + 1)`, with
`n = 2 ^ b + b m`. Only the weights `2 N (α ^ 2 - 1)` on the weight-one table addresses exceed
`2 n (n + 1)`, and they are `O(N m ^ 2) = O(n ^ 3 / b ^ 2)`. -/
theorem sq_mul_abs_andreevSharpTopInput_le (i : Fin (2 ^ b + b * m)) :
    27 * b ^ 2 * |andreevSharpTopInput b m i| ≤
      2 * (2 ^ b + b * m : ℤ) ^ 3 +
        54 * b ^ 2 * ((2 ^ b + b * m : ℤ) * ((2 ^ b + b * m : ℤ) + 1)) := by
  set n : ℤ := 2 ^ b + b * m
  have hb2 : (0 : ℤ) ≤ 27 * b ^ 2 := by positivity
  rcases abs_andreevSharpTopInput_cases i with h | ⟨-, h⟩
  · exact ((mul_le_mul_of_nonneg_left h hb2).trans_eq (by ring)).trans
      (le_add_of_nonneg_left (by positivity))
  · have hN : (2 : ℤ) ^ b ≤ n * (n + 1) :=
      (le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))
    linarith [mul_le_mul_of_nonneg_left h hb2,
      mul_le_mul_of_nonneg_left hN hb2, sq_mul_amp_sq_le b m]

/-- **Top input weights are `O(n ^ 3)`** (preprint, end of Appendix A):
`27 |v_i| ≤ 2 n ^ 3 + 54 n (n + 1)`, with `n = 2 ^ b + b m`. -/
theorem abs_andreevSharpTopInput_le (i : Fin (2 ^ b + b * m)) :
    27 * |andreevSharpTopInput b m i| ≤
      2 * (2 ^ b + b * m : ℤ) ^ 3 + 54 * ((2 ^ b + b * m : ℤ) * ((2 ^ b + b * m : ℤ) + 1)) := by
  set n : ℤ := 2 ^ b + b * m
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rcases abs_andreevSharpTopInput_cases i with h | ⟨h0, _⟩
    · linarith [pow_nonneg (by positivity : (0 : ℤ) ≤ n) 3]
    · omega
  exact le_of_mul_le_mul_left (a := (b : ℤ) ^ 2) (by
    linarith [sq_mul_abs_andreevSharpTopInput_le i,
      le_mul_of_one_le_left (by positivity : (0 : ℤ) ≤ 2 * n ^ 3)
        (mod_cast Nat.one_le_pow 2 b hb : (1 : ℤ) ≤ (b : ℤ) ^ 2)]) (by positivity)

/-- The circuit-wide polynomial: `(2 n ^ 3 + 54 (n + 1) (n + 4)) / 27`. -/
private theorem andreevSharp_bounds_le {n : ℝ} (hn : 0 ≤ n) :
    2 * n ≤ (2 * n ^ 3 + 54 * ((n + 1) * (n + 4))) / 27 ∧
    2 * (n + 1) * (n + 4) ≤ (2 * n ^ 3 + 54 * ((n + 1) * (n + 4))) / 27 ∧
    (2 * n ^ 3 + 54 * (n * (n + 1))) / 27 ≤ (2 * n ^ 3 + 54 * ((n + 1) * (n + 4))) / 27 :=
  have hM := (le_div_iff₀ (by norm_num : (0 : ℝ) < 27)).mpr
    (by linarith [pow_nonneg hn 3] : 2 * (n + 1) * (n + 4) * 27 ≤ _)
  ⟨(by linarith [sq_nonneg n] : 2 * n ≤ _).trans hM, hM,
    div_le_div_of_nonneg_right (by linarith) (by norm_num)⟩

/-- **All weights of the circuit are polynomial in `n`** (preprint, Theorem 5): every weight of
every gate of `andreevSharpCircuit b m` satisfies `27 |w| ≤ 2 n ^ 3 + 54 (n + 1) (n + 4)`, with
`n = 2 ^ b + b m`. -/
theorem abs_weight_andreevSharpCircuit_le (k : Fin (andreevSharpCircuit b m).size)
    (a : Fin ((andreevSharpCircuit b m).program.lines k).op.arity) :
    27 * |((andreevSharpCircuit b m).program.lines k).op.weight a| ≤
      2 * (2 ^ b + b * m : ℝ) ^ 3 +
        54 * (((2 ^ b + b * m : ℝ) + 1) * ((2 ^ b + b * m : ℝ) + 4)) := by
  obtain ⟨h1, h2, h3⟩ := andreevSharp_bounds_le (n := (2 ^ b + b * m : ℝ)) (by positivity)
  rw [mul_comm, ← le_div_iff₀ (by norm_num)]
  dsimp only [andreevSharpCircuit] at k a ⊢
  exact abs_weight_lines_depthTwoInputs_le _ _ _ _ _
    (fun _ i => (abs_weight_andreevSharpBottomOp_le _ i).trans h1)
    (fun _ => (show |(andreevSharpTopWeight b m _ : ℝ)| ≤
      2 * ((2 ^ b + b * m : ℝ) + 1) * ((2 ^ b + b * m : ℝ) + 4) from
        mod_cast abs_andreevSharpTopWeight_le _).trans h2)
    (fun i => ((le_div_iff₀ (by norm_num)).mpr <|
      (mul_comm _ 27).trans_le (mod_cast abs_andreevSharpTopInput_le i)).trans h3) k a

/-- **All thresholds of the circuit are polynomial in `n`**: every threshold of
`andreevSharpCircuit b m` satisfies `27 |θ| ≤ 2 n ^ 3 + 54 (n + 1) (n + 4)`, with
`n = 2 ^ b + b m`. -/
theorem abs_threshold_andreevSharpCircuit_le (k : Fin (andreevSharpCircuit b m).size) :
    27 * |((andreevSharpCircuit b m).program.lines k).op.threshold| ≤
      2 * (2 ^ b + b * m : ℝ) ^ 3 +
        54 * (((2 ^ b + b * m : ℝ) + 1) * ((2 ^ b + b * m : ℝ) + 4)) := by
  obtain ⟨h1, -, -⟩ := andreevSharp_bounds_le (n := (2 ^ b + b * m : ℝ)) (by positivity)
  rw [mul_comm, ← le_div_iff₀ (by norm_num)]
  dsimp only [andreevSharpCircuit] at k ⊢
  exact abs_threshold_lines_depthTwoInputs_le _ _ _ _ _
    (fun _ => (abs_threshold_andreevSharpBottomOp_le _).trans h1)
    (((abs_of_nonneg (by positivity)).trans_le
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) zero_le_two)).trans h1) k

/-- **Bottom gates of the circuit have `O(n)` input weights**, in the program's `inputWeight`
form: every gate other than the output gate has input weights of absolute value at most `2 n`. -/
theorem abs_inputWeight_andreevSharpCircuit_le {k : Fin (andreevSharpCircuit b m).size}
    (hk : (andreevSharpCircuit b m).outputs 0 ≠ .gate k) (i : Fin (2 ^ b + b * m)) :
    |inputWeight (andreevSharpCircuit b m).program k i| ≤ 2 * (2 ^ b + b * m : ℝ) := by
  dsimp only [andreevSharpCircuit] at k hk ⊢
  obtain ⟨j, hj⟩ := inputWeight_depthTwoInputs_of_ne _ _ _ _ _ hk
  rw [congrFun hj i, argWeight_id]
  exact abs_weight_andreevSharpBottomOp_le _ i

end Magnitudes

/-! ### Size corollaries -/

section Corollaries

/-- Twice the gate count, without divisions. -/
theorem two_mul_size_andreevSharpCircuit (b m : ℕ) :
    2 * (andreevSharpCircuit b m).size =
      2 ^ b * (2 ^ b - 1) + b * 2 ^ b * (m + andreevSharpAmp m) + 4 * (2 ^ b - 1) +
        4 * andreevSharpAmp m * b + 6 * (b * m) + 2 * ((b * m + 1) / 2) + 2 := by
  have := andreevSharp_count_even b m
  rw [size_andreevSharpCircuit, mul_assoc 4, mul_assoc 2]
  omega

/-- **Exact size at balance** (preprint, Theorem 5): if `2 ^ b = b m` and `n = 2 ^ b + b m`, then
`16 · size = 5 n² - 4 n b + 48 n - 32 b - 16`, that is,
`size = (5/16) n² - (n/4) log₂(n/2) + 3 n - 2 log₂(n/2) - 1`. -/
theorem size_andreevSharpCircuit_of_balanced {b m : ℕ} (h : 2 ^ b = b * m) :
    16 * ((andreevSharpCircuit b m).size : ℤ) =
      5 * ((2 ^ b + b * m : ℕ) : ℤ) ^ 2 - 4 * ((2 ^ b + b * m : ℕ) : ℤ) * b +
        48 * ((2 ^ b + b * m : ℕ) : ℤ) - 32 * b - 16 := by
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨m, h⟩
  have hm : m = 2 ^ (2 ^ j - j) := Nat.eq_of_mul_eq_mul_left (by positivity)
    (h.symm.trans (by rw [← pow_add, Nat.add_sub_of_le Nat.lt_two_pow_self.le]))
  obtain ⟨k, rfl⟩ : 2 ∣ m := hm ▸ dvd_pow_self 2 (Nat.sub_ne_zero_of_lt Nat.lt_two_pow_self)
  have hk : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 =>
    (pow_ne_zero (2 ^ j - j) two_ne_zero) (by simpa [hk0] using hm.symm)
  have h2 := two_mul_size_andreevSharpCircuit (2 ^ j) (2 * k)
  rw [andreevSharpAmp, show (2 * k - 1) / 2 = k - 1 by omega,
    show (2 ^ j * (2 * k) + 1) / 2 = 2 ^ j * k from
      (Nat.mul_left_comm _ 2 k).symm ▸ (by omega : (2 * (2 ^ j * k) + 1) / 2 = 2 ^ j * k)] at h2
  zify [Nat.one_le_two_pow (n := 2 ^ j), hk] at h2
  have h' : (2 : ℤ) ^ 2 ^ j = 2 ^ j * (2 * k) := mod_cast h
  push_cast
  rw [show 16 * ((andreevSharpCircuit (2 ^ j) (2 * k)).size : ℤ) =
      8 * (2 * ((andreevSharpCircuit (2 ^ j) (2 * k)).size : ℤ)) by ring, h2, h']
  ring

/-- **Size for `m = ⌊2 ^ b / b⌋`** (preprint, Theorem 5): with `n = 2 ^ b + b m`,
`16 · size ≤ 5 (n + b)² + 52 (n + b) + 24`, so `size ≤ (5/16) n² + O(n log n)` since
`b ≤ log₂ n` (`le_log_two_andreev_length`). More generally this holds whenever
`2 ^ b < b (m + 1)` and `b m ≤ 2 ^ b`. -/
theorem size_andreevSharpCircuit_le_of_le {b m : ℕ} (hle : b * m ≤ 2 ^ b)
    (hlt : 2 ^ b < b * (m + 1)) :
    16 * (andreevSharpCircuit b m).size ≤
      5 * (2 ^ b + b * m + b) ^ 2 + 52 * (2 ^ b + b * m + b) + 24 := by
  have h2 := two_mul_size_andreevSharpCircuit b m
  have hα := (Nat.mul_le_mul_right b (two_mul_andreevSharpAmp_le m)).trans_eq (mul_comm m b)
  have hmid := Nat.mul_le_mul_left (2 ^ b)
    (by linarith : 2 * (b * (m + andreevSharpAmp m)) ≤ 3 * 2 ^ b)
  have hsq := Nat.pow_le_pow_left (by linarith : 2 * 2 ^ b ≤ 2 ^ b + b * m + b) 2
  have := Nat.mul_le_mul_left (2 ^ b) (Nat.sub_le (2 ^ b) 1)
  have := Nat.mul_div_le (b * m + 1) 2
  grind

/-- The block count `b` is at most `log₂ n` for `n = 2 ^ b + b m`. -/
theorem le_log_two_andreev_length (b m : ℕ) : b ≤ Nat.log 2 (2 ^ b + b * m) :=
  Nat.le_log_of_pow_le one_lt_two (Nat.le_add_right _ _)

/-- **The floor-balanced specialization** `m = ⌊2 ^ b / b⌋` (for `b ≥ 1`):
`16 · size ≤ 5 (n + b)² + 52 (n + b) + 24` with `n = 2 ^ b + b m`. -/
theorem size_andreevSharpCircuit_floor_le {b : ℕ} (hb : 1 ≤ b) :
    16 * (andreevSharpCircuit b (2 ^ b / b)).size ≤
      5 * (2 ^ b + b * (2 ^ b / b) + b) ^ 2 + 52 * (2 ^ b + b * (2 ^ b / b) + b) + 24 :=
  size_andreevSharpCircuit_le_of_le (Nat.mul_div_le _ _) (Nat.lt_mul_div_succ (2 ^ b) hb)

end Corollaries

end Cslib.Circuits.Boolean.WeightedThreshold
