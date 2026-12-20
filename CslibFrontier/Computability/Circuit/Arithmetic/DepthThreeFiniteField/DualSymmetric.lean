/-
Copyright (c) 2026 Karn Seth, Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeFiniteField.RankSplitting
import CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeFiniteField.DualBasis
import CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeFiniteField.PaleyZygmund
import CslibFrontier.Tactic.TotalDegree
import Mathlib.FieldTheory.Finite.Basic

/-!
# Dual symmetric polynomials, `MOD_3`, and depth-3 lower bounds over finite fields

Defines the Grigoriev–Karpinski / Grigoriev–Razborov dual symmetric polynomial `dualSymmPoly K m`
over an arbitrary finite field `K` and the Boolean `MOD_3` indicator polynomial `modThree K m`, and
proves exponential `4 ^ Ω_q(m)` lower bounds for functionally computing them with unrestricted
depth-3 circuits (`DepthThreeCircuit`) or `productDepth ≤ 1` arithmetic circuits (`SPCircuit`).

## Main definitions

* `Cslib.Circuits.Arithmetic.dualSymmPoly`: explicit symmetric polynomial
  `f₀(y₀, …, y_{m-1}) + y_m * f₁(y₀, …, y_{m-1})` encoding `∏_{i < m} dualChar K (y i)` in the
  quadratic extension basis `{1, quadAlpha K}`.
* `Cslib.Circuits.Arithmetic.modThree`: `MOD_3` indicator polynomial on `m` variables, evaluating
  over `F_2` to `0` iff `3 ∣ wt(x)` and `1` otherwise.
* `Cslib.Circuits.Arithmetic.DepthThreeFiniteField.lagrangeInd`,
  `Cslib.Circuits.Arithmetic.DepthThreeFiniteField.lagrangeInterpVar`,
  `Cslib.Circuits.Arithmetic.DepthThreeFiniteField.dualStateAux`: univariate Lagrange interpolation
  building blocks and prefix state recurrence used to compile `dualSymmPoly` into a width-2 ABP.

## Main results

* `Cslib.Circuits.Arithmetic.eval_dualSymmPoly_perm_invariant`: permutation invariance of
  `dualSymmPoly K m` in its first `m` variables.
* `Cslib.Circuits.Arithmetic.DepthThreeCircuit.lower_bound_dualSymmPoly`,
  `Cslib.Circuits.Arithmetic.SPCircuit.lower_bound_dualSymmPoly_productDepth_le_one`:
  exponential lower bounds for `dualSymmPoly K m` over every finite field `K`.
* `Cslib.Circuits.Arithmetic.eval_modThree_of_card_eq_two`,
  `Cslib.Circuits.Arithmetic.DepthThreeCircuit.lower_bound_modThree_of_card_eq_two`,
  `Cslib.Circuits.Arithmetic.SPCircuit.lower_bound_modThree_of_card_eq_two_productDepth_le_one`:
  `F_2` evaluation specification and Grigoriev–Razborov exponential lower bounds for `MOD_3`.

## Implementation notes

* `DualBasis` and `PaleyZygmund` are imported privately so `QuadExt K` and cube-tail combinatorics
  stay hidden from downstream clients of `DepthThreeFiniteField`.
* `exists_dualStateAux_step` exports the two-state transition of `dualStateAux` in terms of
  `lagrangeInterpVar` and abstract base-field constants `b, c : K`, allowing the width-2 ABP
  compiler to avoid referencing `QuadExt K` altogether.
* Both `dualSymmPoly` and `modThree` lower bounds factor through a single quadratic-extension
  rank-splitting driver (`exists_quad_totalDegree_approx`).

## References

* [D. Grigoriev and M. Karpinski, *An Exponential Lower Bound for Depth 3 Arithmetic
  Circuits*][GrigorievKarpinski1998]
* [D. Grigoriev and A. A. Razborov, *Exponential Lower Bounds for Depth 3 Arithmetic Circuits in
  Algebras of Functions over Finite Fields*][GrigorievRazborov2000]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset Fintype DepthThreeFiniteField

universe u

/-! ### Univariate Lagrange interpolation and two-state prefix recurrence -/

namespace DepthThreeFiniteField

private theorem finiteField_prod_univ_erase_sub {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    (a : K) : ∏ r ∈ Finset.univ.erase a, (a - r) = -1 := by
  have hbij : ∏ r ∈ Finset.univ.erase a, (a - r) = ∏ u : Kˣ, (u : K) :=
    (Finset.prod_bij (fun (u : Kˣ) _ => a - (u : K))
      (fun u _ => Finset.mem_erase.mpr ⟨by simp [u.ne_zero], Finset.mem_univ _⟩)
      (fun u₁ _ u₂ _ h => Units.ext (by linear_combination -h))
      (fun r hr => ⟨Units.mk0 (a - r) (sub_ne_zero.mpr (Finset.mem_erase.mp hr).1.symm),
        Finset.mem_univ _, by simp⟩)
      (fun u _ => by ring)).symm
  rw [hbij]
  simpa [Units.coeHom, map_prod] using
    congrArg (fun u : Kˣ => (u : K)) (FiniteField.prod_univ_units_id_eq_neg_one (K := K))

/-- Multivariate Lagrange indicator polynomial for `X i = a` over a finite field `K`:
`-(∏ r ≠ a, (X i - C r))`, evaluating to `1` when `y i = a` and `0` otherwise. -/
@[expose] noncomputable def lagrangeInd (K : Type u) [Field K] [Fintype K] [DecidableEq K]
    {m : ℕ} (i : Fin m) (a : K) : MvPolynomial (Fin m) K :=
  -(∏ r ∈ Finset.univ.erase a, (X i - C r))

private theorem eval_lagrangeInd (K : Type u) [Field K] [Fintype K] [DecidableEq K] {m : ℕ}
    (i : Fin m) (a : K) (y : Fin m → K) :
    eval y (lagrangeInd K i a) = if y i = a then 1 else 0 := by
  simp only [lagrangeInd, map_neg, map_prod, map_sub, eval_X, eval_C]
  split_ifs with hy
  · rw [hy, finiteField_prod_univ_erase_sub a, neg_neg]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩) (sub_self _), neg_zero]

/-- Interpolate a scalar function `α : K → K` on coordinate `i` via Lagrange indicators. -/
@[expose] noncomputable def lagrangeInterpVar (K : Type u) [Field K] [Fintype K] {m : ℕ}
    (α : K → K) (i : Fin m) : MvPolynomial (Fin m) K :=
  letI := Classical.decEq K
  ∑ a : K, C (α a) * lagrangeInd K i a

private theorem eval_lagrangeInterpVar (K : Type u) [Field K] [Fintype K] {m : ℕ}
    (α : K → K) (i : Fin m) (y : Fin m → K) :
    eval y (lagrangeInterpVar K α i) = α (y i) := by
  classical
  simp [lagrangeInterpVar, map_sum, map_mul, eval_C, eval_lagrangeInd]

private noncomputable def dualAlpha0 (K : Type u) [Field K] [Fintype K] (a : K) : K :=
  quadCoord0 K (dualChar K a : QuadExt K)

private noncomputable def dualAlpha1 (K : Type u) [Field K] [Fintype K] (a : K) : K :=
  quadCoord1 K (dualChar K a : QuadExt K)

/-- Two-state prefix polynomial pair `(f₀, f₁)` representing `∏_{i < k} dualChar K (y i)` in the
`K`-basis `{1, quadAlpha K}` of `QuadExt K`. -/
noncomputable def dualStateAux (K : Type u) [Field K] [Fintype K] (m : ℕ) :
    ℕ → MvPolynomial (Fin m) K × MvPolynomial (Fin m) K
  | 0 => (1, 0)
  | k + 1 =>
    if h : k < m then
      let p := dualStateAux K m k
      let a₀ := lagrangeInterpVar K (dualAlpha0 K) ⟨k, h⟩
      let a₁ := lagrangeInterpVar K (dualAlpha1 K) ⟨k, h⟩
      (p.1 * a₀ - C (quadC0 K) * p.2 * a₁,
        p.1 * a₁ + p.2 * (a₀ - C (quadB0 K) * a₁))
    else dualStateAux K m k

/-- Base case `k = 0` of the dual-state recurrence: `(1, 0)`. -/
theorem dualStateAux_zero (K : Type u) [Field K] [Fintype K] (m : ℕ) :
    dualStateAux K m 0 = (1, 0) := by
  simp [dualStateAux]

private theorem dualStateAux_succ (K : Type u) [Field K] [Fintype K] {m k : ℕ} (hk : k < m) :
    dualStateAux K m (k + 1) =
      ((dualStateAux K m k).1 * lagrangeInterpVar K (dualAlpha0 K) ⟨k, hk⟩ -
          C (quadC0 K) * (dualStateAux K m k).2 * lagrangeInterpVar K (dualAlpha1 K) ⟨k, hk⟩,
        (dualStateAux K m k).1 * lagrangeInterpVar K (dualAlpha1 K) ⟨k, hk⟩ +
          (dualStateAux K m k).2 *
            (lagrangeInterpVar K (dualAlpha0 K) ⟨k, hk⟩ -
              C (quadB0 K) * lagrangeInterpVar K (dualAlpha1 K) ⟨k, hk⟩)) := by
  simp [dualStateAux, hk]

/-- Existential step specification for `dualStateAux` over base-field constants and coordinate
interpolants, hiding `QuadExt K` from downstream ABP compilers. -/
theorem exists_dualStateAux_step (K : Type u) [Field K] [Fintype K] :
    ∃ (b c : K) (α₀ α₁ : K → K), ∀ {m k : ℕ} (hk : k < m),
      dualStateAux K m (k + 1) =
        ((dualStateAux K m k).1 * lagrangeInterpVar K α₀ ⟨k, hk⟩ -
            C c * (dualStateAux K m k).2 * lagrangeInterpVar K α₁ ⟨k, hk⟩,
          (dualStateAux K m k).1 * lagrangeInterpVar K α₁ ⟨k, hk⟩ +
            (dualStateAux K m k).2 *
              (lagrangeInterpVar K α₀ ⟨k, hk⟩ - C b * lagrangeInterpVar K α₁ ⟨k, hk⟩)) :=
  ⟨quadB0 K, quadC0 K, dualAlpha0 K, dualAlpha1 K, fun hk => dualStateAux_succ K hk⟩

private theorem eval_dualStateAux (K : Type u) [Field K] [Fintype K] (m k : ℕ)
    (hk : k ≤ m) (y : Fin m → K) :
    quadEmbed K (eval y (dualStateAux K m k).1) +
        quadAlpha K * quadEmbed K (eval y (dualStateAux K m k).2) =
      ∏ i : Fin m, if (i : ℕ) < k then (dualChar K (y i) : QuadExt K) else 1 := by
  have halg (a b c d : K) :
      quadEmbed K (a * c - quadC0 K * b * d) +
          quadAlpha K * quadEmbed K (a * d + b * (c - quadB0 K * d)) =
        (quadEmbed K a + quadAlpha K * quadEmbed K b) *
          (quadEmbed K c + quadAlpha K * quadEmbed K d) := by
    simp only [map_sub, map_add, map_mul]
    linear_combination -(quadEmbed K b * quadEmbed K d) * quadAlpha_sq K
  induction k with
  | zero => simp [dualStateAux]
  | succ k ih =>
    let i₀ : Fin m := ⟨k, hk⟩
    have hstate_mul :
        quadEmbed K (eval y (dualStateAux K m (k + 1)).1) +
          quadAlpha K * quadEmbed K (eval y (dualStateAux K m (k + 1)).2) =
        (quadEmbed K (eval y (dualStateAux K m k).1) +
            quadAlpha K * quadEmbed K (eval y (dualStateAux K m k).2)) *
          (dualChar K (y i₀) : QuadExt K) := by
      rw [dualStateAux_succ K hk]
      simp only [eval_sub, eval_add, eval_mul, eval_C, eval_lagrangeInterpVar]
      exact (halg _ _ _ _).trans (congrArg _ (quad_decomp K _).symm)
    rw [hstate_mul, ih (by omega), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [i₀, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false, one_mul]
    rw [mul_comm (dualChar K (y i₀) : QuadExt K)]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      have hne : (i : ℕ) ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [show (i : ℕ) < k + 1 ↔ (i : ℕ) < k by omega]

end DepthThreeFiniteField

/-! ### Dual symmetric polynomial and depth-3 lower bounds -/

section DualSymmetric

/-- The Grigoriev–Karpinski / Grigoriev–Razborov **dual symmetric polynomial**
`f₀(y₀, …, y_{m-1}) + y_m * f₁(y₀, …, y_{m-1})` over an arbitrary finite field `K`, where
`∏_{i < m} dualChar K (y i) = quadEmbed K (f₀ y) + quadAlpha K * quadEmbed K (f₁ y)`. -/
noncomputable def dualSymmPoly (K : Type u) [Field K] [Fintype K] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) K :=
  rename Fin.castSucc (dualStateAux K m m).1 +
    X (Fin.last m) * rename Fin.castSucc (dualStateAux K m m).2

/-- Unfolding equation for `dualSymmPoly` in terms of `dualStateAux`. -/
theorem DepthThreeFiniteField.dualSymmPoly_eq (K : Type u) [Field K] [Fintype K] (m : ℕ) :
    dualSymmPoly K m =
      rename Fin.castSucc (dualStateAux K m m).1 +
        X (Fin.last m) * rename Fin.castSucc (dualStateAux K m m).2 := by
  rw [dualSymmPoly]

@[simp] private theorem eval_dualSymmPoly (K : Type u) [Field K] [Fintype K] (m : ℕ)
    (y : Fin m → K) (z : K) :
    eval (Fin.snoc y z) (dualSymmPoly K m) =
      eval y (dualStateAux K m m).1 + z * eval y (dualStateAux K m m).2 := by
  simp [dualSymmPoly, eval_rename, Fin.snoc_comp_castSucc]

private theorem eval_dualSymmPoly_quad (K : Type u) [Field K] [Fintype K] (m : ℕ)
    (y : Fin m → K) :
    quadEmbed K (eval (Fin.snoc y 0) (dualSymmPoly K m)) +
        quadAlpha K * quadEmbed K (eval (Fin.snoc y 1) (dualSymmPoly K m) -
          eval (Fin.snoc y 0) (dualSymmPoly K m)) =
      ∏ i : Fin m, (dualChar K (y i) : QuadExt K) := by
  simpa [eval_dualSymmPoly] using eval_dualStateAux K m m le_rfl y

/-- `dualSymmPoly K m` is invariant under arbitrary permutations of its first `m` inputs. -/
theorem eval_dualSymmPoly_perm_invariant (K : Type u) [Field K] [Fintype K] (m : ℕ)
    (σ : Equiv.Perm (Fin m)) (y : Fin m → K) (z : K) :
    eval (Fin.snoc (y ∘ σ) z) (dualSymmPoly K m) = eval (Fin.snoc y z) (dualSymmPoly K m) := by
  have hprod :
      quadEmbed K (eval (y ∘ σ) (dualStateAux K m m).1) +
          quadAlpha K * quadEmbed K (eval (y ∘ σ) (dualStateAux K m m).2) =
        quadEmbed K (eval y (dualStateAux K m m).1) +
          quadAlpha K * quadEmbed K (eval y (dualStateAux K m m).2) := by
    have h1 := eval_dualStateAux K m m le_rfl (y ∘ σ)
    have h2 := eval_dualStateAux K m m le_rfl y
    simp only [Fin.isLt, ↓reduceIte] at h1 h2
    rw [h1, h2]
    exact Fintype.prod_equiv σ _ _ fun _ => rfl
  have h0 := congrArg (quadCoord0 K) hprod
  have h1 := congrArg (quadCoord1 K) hprod
  rw [(quad_coord_pair K _ _).1, (quad_coord_pair K _ _).1] at h0
  rw [(quad_coord_pair K _ _).2, (quad_coord_pair K _ _).2] at h1
  simp only [eval_dualSymmPoly, h0, h1]

private theorem exists_quad_totalDegree_approx (K : Type u) [Field K] [Fintype K]
    (m : ℕ) (hm : 10000 * (Fintype.card K) ^ 2 ≤ m)
    (D₀ D₁ : DepthThreeCircuit K (Fin m))
    (f₀ f₁ : (Fin m → K) → K)
    (c₀ α₁ : QuadExt K) (α₂ : K)
    (hD₀ : ∀ y, eval y D₀.polynomial = f₀ y)
    (hD₁ : ∀ y, eval y D₁.polynomial = f₁ y)
    (hprod : ∀ y, c₀ * (quadEmbed K (f₀ y) + α₁ * quadEmbed K (f₁ y - α₂ * f₀ y)) =
      ∏ i : Fin m, (dualChar K (y i) : QuadExt K)) :
    4 ^ (m / (10000 * (Fintype.card K) ^ 2)) ≤ 4 * max D₀.topFanIn D₁.topFanIn := by
  classical
  let q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  let t := m / (1600 * q)
  obtain ⟨E₀, Q₀, hE₀_card, hQ₀_deg, hQ₀_eq⟩ := D₀.exists_lowDegree_approx t
  obtain ⟨E₁, Q₁, hE₁_card, hQ₁_deg, hQ₁_eq⟩ := D₁.exists_lowDegree_approx t
  let G : Finset (Fin m → K) := Finset.univ \ (E₀ ∪ E₁)
  let Q : MvPolynomial (Fin m) (QuadExt K) :=
    C c₀ * (Q₀.map (quadEmbed K) +
      C α₁ * (Q₁.map (quadEmbed K) - C (quadEmbed K α₂) * Q₀.map (quadEmbed K)))
  have hQ_deg : Q.totalDegree ≤ (q - 1) * t := by
    have hle : (t - 1) * (Fintype.card K - 1) ≤ (q - 1) * t := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.sub_le t 1)
    total_degree
  have hQ_eq : ∀ y ∈ G, (∏ i : Fin m, (dualChar K (y i) : QuadExt K)) =
      eval (fun i => quadEmbed K (y i)) Q := fun y hy => by
    have hmem : y ∉ E₀ ∪ E₁ := (Finset.mem_sdiff.mp hy).2
    have hf₀ : eval y Q₀ = f₀ y :=
      (hQ₀_eq y fun h => hmem (Finset.mem_union_left _ h)).trans (hD₀ y)
    have hf₁ : eval y Q₁ = f₁ y :=
      (hQ₁_eq y fun h => hmem (Finset.mem_union_right _ h)).trans (hD₁ y)
    change _ = eval (quadEmbed K ∘ y) Q
    simp only [Q, map_mul, map_add, map_sub, eval_C, ← MvPolynomial.map_eval, hf₀, hf₁]
    rw [← map_mul (quadEmbed K), ← map_sub (quadEmbed K)]
    exact (hprod y).symm
  have hcover : q ^ m ≤ G.card + E₀.card + E₁.card := by
    have h1 := Finset.card_le_card_sdiff_add_card (s := (Finset.univ : Finset (Fin m → K)))
      (t := E₀ ∪ E₁)
    have h2 := Finset.card_union_le E₀ E₁
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1
    dsimp only [G, q]
    omega
  simp only [Fintype.card_fin] at hE₀_card hE₁_card
  refine four_pow_le_four_mul_of_cube_cover q m (max D₀.topFanIn D₁.topFanIn) G.card
    E₀.card E₁.card hq hm (card_good_le_bounded_degree_monoms K m ((q - 1) * t) G Q hQ_deg hQ_eq)
    hcover (hE₀_card.trans ?_) (hE₁_card.trans ?_)
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

/-- **Grigoriev–Karpinski / Grigoriev–Razborov exponential lower bound for `dualSymmPoly`**:
any unrestricted depth-3 circuit over a finite field `K` (`|K| = q`) functionally computing
`dualSymmPoly K m` on `K ^ (m + 1)` requires top fan-in at least
`4 ^ (m / (10000 * q ^ 2)) / 4`. -/
theorem DepthThreeCircuit.lower_bound_dualSymmPoly (K : Type u) [Field K] [Fintype K]
    {m : ℕ} (hm : 10000 * (Fintype.card K) ^ 2 ≤ m)
    (D : DepthThreeCircuit K (Fin (m + 1)))
    (hD : ∀ x : Fin (m + 1) → K, eval x D.polynomial = eval x (dualSymmPoly K m)) :
    4 ^ (m / (10000 * (Fintype.card K) ^ 2)) ≤ 4 * D.topFanIn := by
  have hmain := exists_quad_totalDegree_approx K m hm (D.restrictLast (0 : K))
    (D.restrictLast (1 : K)) (fun y => eval (Fin.snoc y 0) (dualSymmPoly K m))
    (fun y => eval (Fin.snoc y 1) (dualSymmPoly K m)) 1 (quadAlpha K) 1
    (fun y => (D.eval_restrictLast 0 y).trans (hD _))
    (fun y => (D.eval_restrictLast 1 y).trans (hD _))
    (fun y => by simpa using eval_dualSymmPoly_quad K m y)
  simpa [DepthThreeCircuit.topFanIn_restrictLast] using hmain

/-- Any `SPCircuit` of `productDepth ≤ 1` functionally computing `dualSymmPoly K m` requires
`4 ^ (m / (10000 * q ^ 2)) ≤ 4 * (C.size + 1)`. -/
theorem SPCircuit.lower_bound_dualSymmPoly_productDepth_le_one
    (K : Type u) [Field K] [Fintype K] {m : ℕ}
    (hm : 10000 * (Fintype.card K) ^ 2 ≤ m)
    (C : SPCircuit K (m + 1)) (hC : C.productDepth ≤ 1)
    (hC_eval : ∀ x : Fin (m + 1) → K, eval x C.polynomial = eval x (dualSymmPoly K m)) :
    4 ^ (m / (10000 * (Fintype.card K) ^ 2)) ≤ 4 * (C.size + 1) := by
  obtain ⟨D, hD_size, hD_poly⟩ := C.exists_depthThreeCircuit_of_productDepth_le_one hC
  exact (D.lower_bound_dualSymmPoly K hm fun x => hD_poly ▸ hC_eval x).trans
    (Nat.mul_le_mul_left 4 hD_size)

end DualSymmetric

/-! ### `MOD_3` over `F_2` and Grigoriev–Razborov lower bounds -/

section ModThree

/-- Two-state prefix polynomial computing `(mod3 ≡ 1 or 2, mod3 ≢ 0)` on `{0, 1} ^ m`. -/
private noncomputable def modThreeAux (K : Type u) [CommRing K] (m : ℕ) :
    ℕ → MvPolynomial (Fin m) K × MvPolynomial (Fin m) K
  | 0 => (1, 0)
  | k + 1 =>
    if h : k < m then
      let p := modThreeAux K m k
      let xi : MvPolynomial (Fin m) K := X ⟨k, h⟩
      (p.1 * (1 - xi) - p.2 * xi, p.2 * (1 - xi) + (p.1 - p.2) * xi)
    else modThreeAux K m k

/-- The Boolean `MOD_3` indicator polynomial on `m` variables over a ring `K`: over `F_2`
(`|K| = 2`), `eval x (modThree K m)` equals `0` if `3 ∣ wt(x)` and `1` otherwise. -/
noncomputable def modThree (K : Type u) [CommRing K] (m : ℕ) : MvPolynomial (Fin m) K :=
  (modThreeAux K m m).2

private def hammingWeight {K : Type u} [One K] [DecidableEq K] {n : ℕ}
    (x : Fin n → K) : ℕ :=
  ∑ i : Fin n, if x i = 1 then (1 : ℕ) else 0

private theorem hammingWeight_snoc {K : Type u} [One K] [DecidableEq K] {n : ℕ}
    (x : Fin n → K) (a : K) :
    hammingWeight (Fin.snoc x a) = hammingWeight x + (if a = 1 then 1 else 0) := by
  simp only [hammingWeight, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private theorem eq_zero_or_eq_one_of_card_eq_two {K : Type u} [CommRing K] [Fintype K]
    (hq : Fintype.card K = 2) (a : K) : a = 0 ∨ a = 1 := by
  classical
  have : Nontrivial K := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hu : ({0, 1} : Finset K) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hq])
  simpa using (hu ▸ Finset.mem_univ a : a ∈ ({0, 1} : Finset K))

private theorem two_eq_zero_of_card_eq_two {K : Type u} [CommRing K] [Fintype K]
    (hq : Fintype.card K = 2) : (2 : K) = 0 := by
  simpa [hq] using Nat.cast_card_eq_zero K

private def modThreePair {K : Type u} [Zero K] [One K] (w : ℕ) : K × K :=
  if w % 3 = 0 then (1, 0) else if w % 3 = 1 then (0, 1) else (1, 1)

private theorem modThreePair_succ {K : Type u} [CommRing K] [Fintype K]
    (hq : Fintype.card K = 2) (w : ℕ) :
    modThreePair (K := K) (w + 1) =
      (-(modThreePair (K := K) w).2,
        (modThreePair (K := K) w).1 - (modThreePair (K := K) w).2) := by
  have hneg1 : (-1 : K) = 1 := by linear_combination -(two_eq_zero_of_card_eq_two hq)
  dsimp only [modThreePair]
  rcases (by omega : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2) with h0 | h1 | h2
  · simp [h0, show (w + 1) % 3 = 1 by omega]
  · simp [h1, show (w + 1) % 3 = 2 by omega, hneg1]
  · simp [h2, show (w + 1) % 3 = 0 by omega, hneg1]

private theorem eval_modThreeAux_of_card_eq_two {K : Type u} [CommRing K] [Fintype K]
    [DecidableEq K]
    (hq : Fintype.card K = 2) (m k : ℕ) (hk : k ≤ m) (x : Fin m → K) :
    (eval x (modThreeAux K m k).1, eval x (modThreeAux K m k).2) =
      modThreePair (∑ i : Fin m, if (i : ℕ) < k then (if x i = 1 then (1 : ℕ) else 0) else 0) := by
  have : Nontrivial K := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  induction k with
  | zero => simp [modThreeAux, modThreePair]
  | succ k ih =>
    have hk_lt : k < m := hk
    let i₀ : Fin m := ⟨k, hk_lt⟩
    let w_prev := ∑ i : Fin m, if (i : ℕ) < k then (if x i = 1 then (1 : ℕ) else 0) else 0
    have hw_eq : (∑ i : Fin m, if (i : ℕ) < k + 1 then (if x i = 1 then (1 : ℕ) else 0) else 0) =
        w_prev + if x i₀ = 1 then 1 else 0 := by
      dsimp only [w_prev]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [i₀, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false, zero_add]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by
        have hne : (i : ℕ) ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp [show (i : ℕ) < k + 1 ↔ (i : ℕ) < k by omega]
    have ihk := ih (by omega)
    rw [hw_eq]
    simp only [modThreeAux, hk_lt, ↓reduceDIte, map_sub, map_add, map_mul, map_one, eval_X]
    rcases eq_zero_or_eq_one_of_card_eq_two hq (x i₀) with hx0 | hx1
    · simpa [i₀, hx0, zero_ne_one] using ihk
    · simp only [i₀, hx1, ↓reduceIte, modThreePair_succ hq w_prev, sub_self, mul_zero, zero_sub,
        mul_one, zero_add, Prod.mk.injEq]
      exact ⟨(Prod.ext_iff.mp ihk).2 ▸ rfl,
        (Prod.ext_iff.mp ihk).1 ▸ (Prod.ext_iff.mp ihk).2 ▸ rfl⟩

/-- Over a 2-element field `K`, `modThree K m` evaluates to `0` iff the Hamming weight of `x` is
divisible by `3`, and `1` otherwise. -/
theorem eval_modThree_of_card_eq_two {K : Type u} [CommRing K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K = 2) (m : ℕ) (x : Fin m → K) :
    eval x (modThree K m) =
      if (∑ i : Fin m, if x i = 1 then (1 : ℕ) else 0) % 3 = 0 then 0 else 1 := by
  have h := (Prod.ext_iff.mp (eval_modThreeAux_of_card_eq_two hq m m le_rfl x)).2
  simp only [Fin.isLt, ↓reduceIte] at h
  dsimp only [modThree, modThreePair] at h ⊢
  split_ifs at h ⊢ <;> exact h

private theorem eval_restrictLast_twice_modThree {K : Type u} [CommRing K] [Fintype K]
    [DecidableEq K] (hq : Fintype.card K = 2) {m : ℕ} (D : DepthThreeCircuit K (Fin (m + 1 + 1)))
    (hD : ∀ x : Fin (m + 1 + 1) → K, eval x D.polynomial = eval x (modThree K (m + 1 + 1)))
    (b : K) (y : Fin m → K) :
    eval y ((D.restrictLast b).restrictLast b).polynomial =
      if (hammingWeight y + (if b = 1 then 2 else 0)) % 3 = 0 then 0 else 1 := by
  rw [DepthThreeCircuit.eval_restrictLast, DepthThreeCircuit.eval_restrictLast, hD,
    eval_modThree_of_card_eq_two hq]
  have hwt : hammingWeight (Fin.snoc (Fin.snoc y b) b) =
      hammingWeight y + (if b = 1 then 2 else 0) := by
    rw [hammingWeight_snoc, hammingWeight_snoc]
    split_ifs <;> omega
  exact congrArg (fun w => if w % 3 = 0 then (0 : K) else 1) hwt

private noncomputable def dualCharRatio (K : Type u) [Field K] [Fintype K] : QuadExt K :=
  (dualChar K 1 : QuadExt K) * (dualChar K 0 : QuadExt K)⁻¹

private theorem dualChar_ratio_cube_root_of_card_eq_two {K : Type u} [Field K] [Fintype K]
    (hq : Fintype.card K = 2) :
    dualCharRatio K ^ 3 = 1 ∧ dualCharRatio K ^ 2 = 1 + dualCharRatio K := by
  set ζ := dualCharRatio K
  have hζ_ne0 : ζ ≠ 0 := mul_ne_zero (dualChar K 1).ne_zero (inv_ne_zero (dualChar K 0).ne_zero)
  have hζ_ne1 : ζ ≠ 1 := fun heq => dualChar_zero_ne_one_of_card_eq_two hq
    ((mul_inv_eq_one₀ (dualChar K 0).ne_zero).mp heq).symm
  have hζ_cube : ζ ^ 3 = 1 := by
    have hcard : Fintype.card (QuadExt K) - 1 = 3 := by
      rw [card_quadExt, hq]
      decide
    simpa [hcard] using FiniteField.pow_card_sub_one_eq_one ζ hζ_ne0
  have hζ_quad : ζ ^ 2 + ζ + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hζ_cube : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hζ_ne1)
  have h2_quad : (2 : QuadExt K) = 0 := by
    simpa [map_ofNat] using congrArg (quadEmbed K) (two_eq_zero_of_card_eq_two hq)
  exact ⟨hζ_cube, by linear_combination hζ_quad - (1 + ζ) * h2_quad⟩

private theorem dualChar_prod_eq_modThree_of_card_eq_two {K : Type u} [Field K] [Fintype K]
    (hq : Fintype.card K = 2) (m : ℕ) (y : Fin m → K) :
    ((dualChar K 0 : QuadExt K) ^ m) * (quadEmbed K (eval y (modThreeAux K m m).1) +
        dualCharRatio K *
          quadEmbed K (eval y (modThreeAux K m m).2 - 0 * eval y (modThreeAux K m m).1)) =
      ∏ i : Fin m, (dualChar K (y i) : QuadExt K) := by
  classical
  obtain ⟨hζ_cube, hζ_sq⟩ := dualChar_ratio_cube_root_of_card_eq_two hq
  have hprod_eq : (∏ i : Fin m, (dualChar K (y i) : QuadExt K)) =
      (dualChar K 0 : QuadExt K) ^ m * dualCharRatio K ^ (hammingWeight y % 3) := by
    have hterm (i : Fin m) : (dualChar K (y i) : QuadExt K) =
        (dualChar K 0 : QuadExt K) * dualCharRatio K ^ (if y i = 1 then 1 else 0) := by
      rcases eq_zero_or_eq_one_of_card_eq_two hq (y i) with h0 | h1
      · simp [h0, zero_ne_one]
      · simp only [h1, ↓reduceIte, pow_one, dualCharRatio]
        rw [mul_left_comm, mul_inv_cancel₀ (dualChar K 0).ne_zero, mul_one]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      Finset.prod_pow_eq_pow_sum]
    change _ = _ * dualCharRatio K ^ (hammingWeight y % 3)
    conv_lhs => rw [show (∑ i : Fin m, if y i = 1 then (1 : ℕ) else 0) = hammingWeight y from rfl,
      ← Nat.div_add_mod (hammingWeight y) 3, pow_add, pow_mul, hζ_cube, one_pow, one_mul]
  simp only [zero_mul, sub_zero]
  rw [hprod_eq]
  congr 1
  have haux := eval_modThreeAux_of_card_eq_two hq m m le_rfl y
  simp only [Fin.isLt, ↓reduceIte] at haux
  have haux1 : eval y (modThreeAux K m m).1 = (modThreePair (hammingWeight y)).1 :=
    congrArg Prod.fst haux
  have haux2 : eval y (modThreeAux K m m).2 = (modThreePair (hammingWeight y)).2 :=
    congrArg Prod.snd haux
  rw [haux1, haux2]
  rcases (by omega : hammingWeight y % 3 = 0 ∨ hammingWeight y % 3 = 1 ∨
      hammingWeight y % 3 = 2) with h | h | h
  · simp [modThreePair, h]
  · simp [modThreePair, h]
  · simp [modThreePair, h, hζ_sq]

/-- **Grigoriev–Razborov exponential lower bound for `MOD_3` over `F_2`**: any unrestricted
depth-3 arithmetic circuit over a 2-element field `K` (`|K| = 2`) functionally computing
`modThree K n` on `K ^ n` requires top fan-in at least `4 ^ ((n - 2) / 40000) / 4`. -/
theorem DepthThreeCircuit.lower_bound_modThree_of_card_eq_two {K : Type u} [Field K] [Fintype K]
    (hq : Fintype.card K = 2) {n : ℕ} (hn : 40002 ≤ n)
    (D : DepthThreeCircuit K (Fin n))
    (hD : ∀ x : Fin n → K, eval x D.polynomial = eval x (modThree K n)) :
    4 ^ ((n - 2) / 40000) ≤ 4 * D.topFanIn := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  have hm : 10000 * (Fintype.card K) ^ 2 ≤ m := by
    rw [hq]
    omega
  let D₀ : DepthThreeCircuit K (Fin m) := (D.restrictLast (1 : K)).restrictLast (1 : K)
  let D₁ : DepthThreeCircuit K (Fin m) := (D.restrictLast (0 : K)).restrictLast (0 : K)
  let f₀ : (Fin m → K) → K := fun y => eval y (modThreeAux K m m).1
  let f₁ : (Fin m → K) → K := fun y => eval y (modThreeAux K m m).2
  have haux_eq (y : Fin m → K) :
      f₀ y = (modThreePair (hammingWeight y)).1 ∧ f₁ y = (modThreePair (hammingWeight y)).2 := by
    have h := eval_modThreeAux_of_card_eq_two hq m m le_rfl y
    simp only [Fin.isLt, ↓reduceIte] at h
    exact Prod.ext_iff.mp h
  have hD₀ (y : Fin m → K) : eval y D₀.polynomial = f₀ y := by
    rw [eval_restrictLast_twice_modThree hq D hD 1 y, (haux_eq y).1]
    dsimp only [modThreePair]
    rcases (by omega : hammingWeight y % 3 = 0 ∨ hammingWeight y % 3 = 1 ∨
        hammingWeight y % 3 = 2) with h0 | h1 | h2
    · simp [h0, show (hammingWeight y + 2) % 3 ≠ 0 by omega]
    · simp [h1, show (hammingWeight y + 2) % 3 = 0 by omega]
    · simp [h2, show (hammingWeight y + 2) % 3 ≠ 0 by omega]
  have hD₁ (y : Fin m → K) : eval y D₁.polynomial = f₁ y := by
    rw [eval_restrictLast_twice_modThree hq D hD 0 y, (haux_eq y).2]
    simp only [zero_ne_one, ↓reduceIte, add_zero, modThreePair]
    split_ifs <;> rfl
  have hmain := exists_quad_totalDegree_approx K m hm D₀ D₁ f₀ f₁
    ((dualChar K 0 : QuadExt K) ^ m) (dualCharRatio K) 0 hD₀ hD₁
    (dualChar_prod_eq_modThree_of_card_eq_two hq m)
  simpa [D₀, D₁, DepthThreeCircuit.topFanIn_restrictLast, hq] using hmain

/-- Any `SPCircuit` of `productDepth ≤ 1` functionally computing `modThree K n` over `F_2`
requires `4 ^ ((n - 2) / 40000) ≤ 4 * (C.size + 1)`. -/
theorem SPCircuit.lower_bound_modThree_of_card_eq_two_productDepth_le_one
    {K : Type u} [Field K] [Fintype K] (hq : Fintype.card K = 2) {n : ℕ} (hn : 40002 ≤ n)
    (C : SPCircuit K n) (hC : C.productDepth ≤ 1)
    (hC_eval : ∀ x : Fin n → K, eval x C.polynomial = eval x (modThree K n)) :
    4 ^ ((n - 2) / 40000) ≤ 4 * (C.size + 1) := by
  obtain ⟨D, hD_size, hD_poly⟩ := C.exists_depthThreeCircuit_of_productDepth_le_one hC
  exact (D.lower_bound_modThree_of_card_eq_two hq hn fun x => hD_poly ▸ hC_eval x).trans
    (Nat.mul_le_mul_left 4 hD_size)

end ModThree

end Cslib.Circuits.Arithmetic
