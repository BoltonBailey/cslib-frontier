/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Loops
public import CslibFrontier.Foundations.Combinatorics.Expander.Tensor
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# The zig-zag product of rotation maps

The **zig-zag product** `G.zigzag H` of a `D`-regular graph `G` with a graph `H` on the labels `D`
of `G` is a graph on `V × D` with the square of the degree of `H`
[Reingold, Vadhan and Wigderson, Section 3][ReingoldVadhanWigderson2002]
[Arora and Barak, Section 21.3][AroraBarak09]
[Hoory, Linial and Wigderson, Section 9.3][HooryLinialWigderson2006]:
`λ(G ⓩ H) ≤ λ(G) + λ(H) + λ(H) ^ 2` and `λ(G ⓩ H) ≤ 1 - (1 - λ(G)) (1 - λ(H)) ^ 2`.

The zig-zag theorem is proved as in
[Reingold, Vadhan and Wigderson, Section 4.1][ReingoldVadhanWigderson2002]. The walk operator of
`G ⓩ H` is `B̃ Ã B̃`, where `B̃ = I ⊗ W_H` is the walk on the copies `{v} × D` of `H`, the walk
operator of `(loops V Unit).tensor H`, and `Ã` permutes the vertices by the rotation map of `G`. A
function on `V × D` splits into its averages over the copies of `H` and a part of average zero on
every copy; `B̃` fixes the first and shrinks the second by `λ(H)`, while on the first `Ã` acts as
the walk on `G`. This bounds `𝔼 h · W f` for every `h` and every `f` of expectation zero, and with
`h = W f` it bounds `W f`: as `λ` is an operator norm, no eigenvectors are needed.

## Main definitions

* `Cslib.RotationMap.zigzagRot`: the underlying functional rotation program, shared with its
  efficiency certificate.
* `Cslib.RotationMap.zigzag`: the zig-zag product `G ⓩ H`.

## Main results

* `Cslib.RotationMap.walk_zigzag`: the walk operator of `G ⓩ H` is `B̃ Ã B̃`.
* `Cslib.RotationMap.spectralExpansion_zigzag_le`: **the zig-zag theorem**,
  `λ(G ⓩ H) ≤ λ(G) + λ(H) + λ(H) ^ 2`.
* `Cslib.RotationMap.spectralExpansion_zigzag_le_one_sub`,
  `Cslib.RotationMap.spectralExpansion_zigzag_lt_one`: the zig-zag product of two expanders is an
  expander.

## References

* [O. Reingold, S. Vadhan, A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*][ReingoldVadhanWigderson2002]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
-/

@[expose] public section

namespace Cslib.RotationMap

open Finset
open Fintype (expect_comp_fst
  expect_add_sq_of_expect_fiber_eq_zero exists_eq_add_expect_fiber_eq_zero)
open Real (expect_mul_le_sqrt_mul_sqrt)
open scoped BigOperators

variable {V D E : Type*} (G : RotationMap V D) (H : RotationMap D E)

/-- Execute a zig-zag rotation, retaining the return labels of the zig and zag. -/
def zigzagRot (rotate : V × D → V × D) (cloud : D × E → D × E) :
    (V × D) × (E × E) → (V × D) × (E × E) :=
  Function.uncurry fun u e =>
    let a := cloud (u.2, e.1)
    let b := rotate (u.1, a.1)
    let c := cloud (b.2, e.2)
    ((b.1, c.1), (c.2, a.2))

/-- The **zig-zag product** `G ⓩ H`
[Reingold, Vadhan and Wigderson, Definition 3.1][ReingoldVadhanWigderson2002]
[Hoory, Linial and Wigderson, Section 9.3][HooryLinialWigderson2006] of a `D`-regular graph `G` on
`V` with a graph `H` on the labels `D` of `G`. Its vertices are the pairs `(v, k)`, the `k`-th edge
at `v`, grouped into the cloud `{v} × D` of `v`, and its labels are pairs of labels of `H`. The edge
`(i, j)` at `(v, k)` takes the edge `i` of `H` from `k` to `k'` inside the cloud ("zig"), crosses
the `k'`-th edge of `G` from `v` to `(w, ℓ')`, where it is the `ℓ'`-th edge at `w`, and takes the
edge `j` of `H` from `ℓ'` to `ℓ` inside the cloud of `w` ("zag"), ending at `(w, ℓ)`. -/
@[reducible]
def zigzag : RotationMap (V × D) (E × E) where
  rot := zigzagRot G.rot H.rot
  rot_involutive := fun ⟨_, _⟩ => by simp [zigzagRot]

/-- The rotation map of `G ⓩ H`
[Reingold, Vadhan and Wigderson, Definition 3.1][ReingoldVadhanWigderson2002]: with
`(k', i') = H.rot (k, i)`, `(w, ℓ') = G.rot (v, k')` and `(ℓ, j') = H.rot (ℓ', j)`, the edge
`(i, j)` at `(v, k)` is the edge `(j', i')` at `(w, ℓ)`. -/
@[simp]
theorem rot_zigzag (v : V) (k : D) (i j : E) :
    (G.zigzag H).rot ((v, k), (i, j)) =
      (((G.rot (v, (H.rot (k, i)).1)).1, (H.rot ((G.rot (v, (H.rot (k, i)).1)).2, j)).1),
        ((H.rot ((G.rot (v, (H.rot (k, i)).1)).2, j)).2, (H.rot (k, i)).2)) :=
  rfl

/-- The neighbors in `G ⓩ H`: a step in `H`, a step in `G`, and a step in `H`. -/
theorem neighbor_zigzag (p : V × D) (i : E × E) :
    (G.zigzag H).neighbor p i =
      ((G.rot (p.1, H.neighbor p.2 i.1)).1, H.neighbor (G.rot (p.1, H.neighbor p.2 i.1)).2 i.2) :=
  rfl

variable [Fintype E]

/-- The walk operator of `G ⓩ H` is `B̃ Ã B̃`
[Reingold, Vadhan and Wigderson, Section 4.1][ReingoldVadhanWigderson2002], where `B̃ = I ⊗ W_H` is
the walk operator of `H` on every cloud and `Ã` is the permutation of the vertices `V × D` by the
rotation map of `G`. -/
theorem walk_zigzag :
    (G.zigzag H).walk =
      ((loops V Unit).tensor H).walk ∘ₗ LinearMap.funLeft ℝ ℝ G.rot ∘ₗ
        ((loops V Unit).tensor H).walk :=
  LinearMap.ext fun f ↦ funext fun p ↦ by
    simp only [LinearMap.comp_apply, LinearMap.funLeft_apply, walk_loops_tensor_apply]
    simp only [walk_apply, neighbor_zigzag, Fintype.expect_prod_type]

variable [Fintype V] [Fintype D]

/-- Unified Rayleigh-quotient reduction for `λ(G ⓩ H)`: splitting `B̃ f` into `(1 - α) f₁` plus
`u = α f₁ + B̃ f₂` bounds `λ(G ⓩ H)` from a scalar inequality in `x = ‖f₁‖₂`, `y = ‖f₂‖₂`. -/
private theorem spectralExpansion_zigzag_le_of_quad {c α : ℝ} (hc : 0 ≤ c) (hα₁ : α ≤ 1)
    (hbound : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
      (1 - α) ^ 2 * (G.spectralExpansion * x ^ 2) +
        2 * (1 - α) * (x * √(α ^ 2 * x ^ 2 + H.spectralExpansion ^ 2 * y ^ 2)) +
        (α ^ 2 * x ^ 2 + H.spectralExpansion ^ 2 * y ^ 2) ≤
        c * (x ^ 2 + y ^ 2)) :
    (G.zigzag H).spectralExpansion ≤ c := by
  refine spectralExpansion_le_of_abs_expect_mul_walk_le hc fun f hf ↦ ?_
  rcases isEmpty_or_nonempty E with _ | _
  · simpa [walk_apply] using mul_nonneg hc (expect_nonneg fun _ _ ↦ sq_nonneg _)
  rcases isEmpty_or_nonempty D with _ | _
  · simp
  obtain ⟨f₁, f₂, rfl, hf₂, hf₁, hff⟩ := exists_eq_add_expect_fiber_eq_zero f
  rw [hff, walk_zigzag, LinearMap.comp_apply, LinearMap.comp_apply,
    ((loops V Unit).tensor H).expect_mul_walk_comm, walk_loops_tensor_add]
  set E₁ := 𝔼 v, f₁ v ^ 2
  set E₂ := 𝔼 p, f₂ p ^ 2
  set B := ((loops V Unit).tensor H).walk
  let u : V × D → ℝ := fun p ↦ α * f₁ p.fst + B f₂ p
  have hu : 𝔼 p, u p ^ 2 ≤ α ^ 2 * E₁ + H.spectralExpansion ^ 2 * E₂ := by
    rw [show 𝔼 p, u p ^ 2 = _ from expect_add_sq_of_expect_fiber_eq_zero (fun v ↦ α * f₁ v)
      (H.expect_walk_loops_tensor_eq_zero hf₂), expect_comp_fst (fun v ↦ (α * f₁ v) ^ 2)]
    simpa only [mul_pow, ← mul_expect] using
      add_le_add le_rfl (H.expect_walk_loops_tensor_sq_le hf₂)
  have hcs (a : V × D → ℝ) : |𝔼 p, a p * u (G.rot p)| ≤ √(𝔼 p, a p ^ 2) * √(𝔼 p, u p ^ 2) := by
    rw [← G.expect_comp_rot fun p ↦ u p ^ 2]
    exact abs_le.mpr ⟨neg_le.mp <| by simpa only [Pi.neg_apply, neg_mul, expect_neg_distrib,
      neg_sq] using expect_mul_le_sqrt_mul_sqrt univ (-a) fun p ↦ u (G.rot p),
      expect_mul_le_sqrt_mul_sqrt univ a fun p ↦ u (G.rot p)⟩
  have hrot : 𝔼 p, u p * f₁ (G.rot p).fst = 𝔼 p, f₁ p.fst * u (G.rot p) :=
    (G.expect_comp_rot _).symm.trans (expect_congr rfl fun p _ ↦ by rw [G.rot_rot, mul_comm])
  have hG : 𝔼 p, f₁ p.fst * f₁ (G.rot p).fst = 𝔼 v, f₁ v * G.walk f₁ v := by
    simp only [Fintype.expect_prod_type, ← mul_expect, walk_apply, neighbor]
  have hpt (p) : (f₁ p.fst + B f₂ p) * (f₁ (G.rot p).fst + B f₂ (G.rot p)) =
      (1 - α) ^ 2 * (f₁ p.fst * f₁ (G.rot p).fst) + (1 - α) * (f₁ p.fst * u (G.rot p)) +
        (1 - α) * (u p * f₁ (G.rot p).fst) + u p * u (G.rot p) := by
    simp only [u]
    ring
  simp only [LinearMap.funLeft_apply, hpt, expect_add_distrib, ← mul_expect, hrot, hG]
  rw [add_assoc ((1 - α) ^ 2 * _), ← two_mul, ← mul_assoc]
  have hb := hbound (Real.sqrt_nonneg E₁) (Real.sqrt_nonneg E₂)
  rw [Real.sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _)] at hb
  refine ((abs_add_three _ _ _).trans ?_).trans hb
  simp only [abs_mul, abs_of_nonneg (sq_nonneg (1 - α)), abs_of_nonneg (sub_nonneg.mpr hα₁),
    abs_two, mul_assoc]
  gcongr
  · exact G.abs_expect_mul_walk_le (hf₁.trans hf)
  · exact ((hcs fun p ↦ f₁ p.fst).trans_eq (by rw [expect_comp_fst (fun v ↦ f₁ v ^ 2)])).trans
      (by gcongr)
  · exact ((hcs u).trans_eq (Real.mul_self_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _))).trans hu

/-- **The zig-zag theorem**
[Reingold, Vadhan and Wigderson, Theorem 3.2][ReingoldVadhanWigderson2002]
[Hoory, Linial and Wigderson, Section 9.3][HooryLinialWigderson2006]: the spectral expansion of
`G ⓩ H` is at most `λ(G) + λ(H) + λ(H) ^ 2`. -/
theorem spectralExpansion_zigzag_le :
    (G.zigzag H).spectralExpansion ≤
      G.spectralExpansion + H.spectralExpansion + H.spectralExpansion ^ 2 :=
  G.spectralExpansion_zigzag_le_of_quad H (α := 0) (by positivity) zero_le_one
    fun {x y} _ hy ↦ by
      have hν := H.spectralExpansion_nonneg
      rw [zero_pow two_ne_zero, zero_mul, zero_add, ← mul_pow, Real.sqrt_sq (mul_nonneg hν hy)]
      nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y, G.spectralExpansion_nonneg]

/-- The spectral expansion of `G ⓩ H` is at most `1 - (1 - λ(G)) (1 - λ(H)) ^ 2`: the zig-zag
product of two expanders is an expander. This form of the bound is useful when `λ(G)` and
`λ(H)` are close to `1`. -/
theorem spectralExpansion_zigzag_le_one_sub :
    (G.zigzag H).spectralExpansion ≤
      1 - (1 - G.spectralExpansion) * (1 - H.spectralExpansion) ^ 2 :=
  G.spectralExpansion_zigzag_le_of_quad H (α := H.spectralExpansion)
    (by nlinarith [G.spectralExpansion_nonneg, H.spectralExpansion_nonneg,
      H.spectralExpansion_le_one, sq_nonneg (1 - H.spectralExpansion)])
    H.spectralExpansion_le_one fun {x y} _ _ ↦ by
    rw [← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq H.spectralExpansion_nonneg]
    have hsq : x * √(x ^ 2 + y ^ 2) ≤ x ^ 2 + y ^ 2 := by
      nlinarith [sq_nonneg (√(x ^ 2 + y ^ 2) - x), sq_nonneg y,
        Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2)]
    nlinarith [mul_nonneg (sq_nonneg (1 - H.spectralExpansion))
        (mul_nonneg G.spectralExpansion_nonneg (sq_nonneg y)),
      mul_nonneg (sub_nonneg.mpr H.spectralExpansion_le_one)
        (mul_nonneg H.spectralExpansion_nonneg (sub_nonneg.mpr hsq))]

/-- The zig-zag product of two graphs of spectral expansion less than `1` has spectral expansion
less than `1` [Reingold, Vadhan and Wigderson, Theorem 3.2][ReingoldVadhanWigderson2002]. -/
theorem spectralExpansion_zigzag_lt_one (hG : G.spectralExpansion < 1)
    (hH : H.spectralExpansion < 1) : (G.zigzag H).spectralExpansion < 1 :=
  (G.spectralExpansion_zigzag_le_one_sub H).trans_lt
    (sub_lt_self 1 (mul_pos (sub_pos.2 hG) (pow_pos (sub_pos.2 hH) 2)))

end Cslib.RotationMap
