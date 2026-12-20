/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Cayley
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteTanner
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct

/-!
# Tanner codes on small-bias Cayley graphs

A *Tanner code* [Tanner, Section II][Tanner1981] places bits on the edges of a regular graph and
requires the bits around every vertex, ordered by port, to lie in a fixed *local code*. Here the
graph is the bipartite double cover of a Cayley graph of the cube `Fin ℓ → Bool` with generators
`s₁, …, s_d` (`Cslib.RotationMap.cubeCayley`): left vertex `u` is joined by its port-`j` edge to
right vertex `u + sⱼ`, and edge words are bit strings on `(Fin ℓ → Bool) × Fin d`. The local code
is the kernel of a matrix `A` with `c` rows (`Cslib.BitString.Tanner.IsWord`).

* **Local codes** (`Cslib.BitString.exists_forall_weight_le`): if fewer than `2 ^ c` nonzero strings
  of length `d` have weight at most `h`, some `c × d` matrix rejects all of them, so its kernel has
  minimum distance more than `h`. A union bound: a nonzero string lies in the kernel of exactly
  `2 ^ ((d - 1) c)` of the `2 ^ (d c)` matrices (`Cslib.BitString.card_kernel`), since its inner
  product with a uniform row is a balanced parity.
* **Distance** (`Cslib.BitString.Tanner.le_weight_of_isWord`): if the local code has distance more
  than `h` and the generators are `ε`-biased with `ε ≥ 0`, every nonzero Tanner word `x` has
  `(h + 1) (h + 1 - ε d) 2 ^ ℓ ≤ d · weight x`. The vertices `U`, `V` touched by `x` on the two
  sides each see at least `h + 1` of its bits, while all its bits are edges between `U` and `V`,
  which the mixing estimate (`Cslib.RotationMap.card_interedges_cubeCayley_le`) bounds.
* **Shortening** (`Cslib.BitString.Tanner.le_weight_of_shortRow`): keeping `m` of the edges, by an
  embedding `Fin m ↪ (Fin ℓ → Bool) × Fin d`, gives `2 · 2 ^ ℓ · c` explicit rows on `Fin m`
  (`Cslib.BitString.Tanner.shortRow`), each with at most `d` ones
  (`Cslib.BitString.Tanner.weight_shortRow_le`), whose nonzero kernel strings obey the same bound,
  again for `ε ≥ 0`.

These are the local-code, distance and shortening steps in the proof of
[OpenAI2026ETH, Lemma 6.1], which builds the initial parity tests from such a code.

## Main definitions

* `Cslib.BitString.Tanner.IsWord`: the Tanner code of a local check matrix.
* `Cslib.BitString.Tanner.shortRow`: the rows of the shortened code.

## Main results

* `Cslib.BitString.exists_forall_weight_le`: local codes of given distance by the union bound.
* `Cslib.BitString.Tanner.le_weight_of_isWord`: the distance of the Tanner code.
* `Cslib.BitString.Tanner.weight_shortRow_le`: the rows of the shortened code are sparse.
* `Cslib.BitString.Tanner.le_weight_of_shortRow`: the distance of the shortened code.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §6.1
* [R. M. Tanner, *A recursive approach to low complexity codes*][Tanner1981]
-/

@[expose] public section

namespace Cslib.BitString

open Finset Cslib.RotationMap Cslib.Probability.PMF

section LocalCode

variable {c d : ℕ}

/-- **Local codes by the union bound**: if fewer than `2 ^ c` nonzero strings have weight at most
`h`, some matrix with `c` rows rejects them all. -/
theorem exists_forall_weight_le {h : ℕ}
    (hlt : #{w : Fin d → Bool | w ≠ 0 ∧ weight w ≤ h} < 2 ^ c) :
    ∃ A : Fin c → Fin d → Bool, ∀ w, w ≠ 0 → weight w ≤ h → ∃ i, A i ⬝ᵥ w = true := by
  by_contra hne
  simp only [not_exists, not_forall, exists_prop, Bool.not_eq_true] at hne
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (hne default).choose_spec.1 (Subsingleton.elim _ _)
  have h1 : (2 ^ d) ^ c ≤ #{w : Fin d → Bool | w ≠ 0 ∧ weight w ≤ h} * (2 ^ (d - 1)) ^ c := by
    simpa only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      (card_le_card (s := (univ : Finset (Fin c → Fin d → Bool))) fun A _ => by
        obtain ⟨w, hw, hwh, hA⟩ := hne A
        exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hw, hwh⟩,
          mem_filter.mpr ⟨mem_univ _, hA⟩⟩).trans
      (card_biUnion_le_card_mul ({w : Fin d → Bool | w ≠ 0 ∧ weight w ≤ h} : Finset _) _ _
        fun _ hw => (card_kernel (c := c) (mem_filter.mp hw).2.1).le)
  rw [show (2 ^ d) ^ c = 2 ^ c * (2 ^ (d - 1)) ^ c by
    rw [← mul_pow, ← pow_succ', Nat.sub_add_cancel hd]] at h1
  exact absurd (Nat.le_of_mul_le_mul_right h1 (by positivity)) hlt.not_ge

end LocalCode

namespace Tanner

variable {ℓ d c : ℕ}

/-- The edge word at the left vertex `u`: the bits of its `d` edges, by port. -/
def leftWord (x : (Fin ℓ → Bool) × Fin d → Bool) (u : Fin ℓ → Bool) : Fin d → Bool :=
  fun j => x (u, j)

/-- The edge word at the right vertex `v`: its port-`j` edge comes from `v + s j`. -/
def rightWord (s : Fin d → Fin ℓ → Bool) (x : (Fin ℓ → Bool) × Fin d → Bool)
    (v : Fin ℓ → Bool) : Fin d → Bool :=
  fun j => x (v + s j, j)

/-- The Tanner code: every vertex sees a local word in the kernel of `A`. -/
def IsWord (s : Fin d → Fin ℓ → Bool) (A : Fin c → Fin d → Bool)
    (x : (Fin ℓ → Bool) × Fin d → Bool) : Prop :=
  (∀ u i, A i ⬝ᵥ leftWord x u = false) ∧ ∀ v i, A i ⬝ᵥ rightWord s x v = false

/-- The weight of an edge word is the sum of the weights of its left words. -/
theorem weight_eq_sum_left (x : (Fin ℓ → Bool) × Fin d → Bool) :
    weight x = ∑ u, weight (leftWord x u) := by
  simp only [weight_eq_hammingNorm, BipartiteTanner.hammingNorm_eq_sum_left]
  rfl

/-- The weight of an edge word is the sum of the weights of its right words. -/
theorem weight_eq_sum_right (s : Fin d → Fin ℓ → Bool) (x : (Fin ℓ → Bool) × Fin d → Bool) :
    weight x = ∑ v, weight (rightWord s x v) := by
  rw [weight_eq_hammingNorm, BipartiteTanner.hammingNorm_eq_sum_right (cubeCayley s).doubleCover]
  exact Finset.sum_congr rfl fun _ _ => (weight_eq_hammingNorm _).symm

/-- **The distance of the Tanner code.** If every nonzero local word accepted by `A` has weight
more than `h`, and the generators are `ε`-biased with `ε ≥ 0`, then every nonzero Tanner word `x`
has `(h + 1) (h + 1 - ε d) 2 ^ ℓ ≤ d · weight x`. -/
theorem le_weight_of_isWord [NeZero d] (s : Fin d → Fin ℓ → Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : IsSmallBias ε ((uniformOfFintype (Fin d)).map s)) (A : Fin c → Fin d → Bool) {h : ℕ}
    (hA : ∀ w : Fin d → Bool, w ≠ 0 → (∀ i, A i ⬝ᵥ w = false) → h < weight w)
    {x : (Fin ℓ → Bool) × Fin d → Bool} (hx : IsWord s A x) (hx0 : x ≠ 0) :
    ((h + 1 : ℕ) : ℝ) * ((h + 1 : ℕ) - ε * d) * 2 ^ ℓ ≤ d * weight x := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  let C : Submodule Bool (Fin d → Bool) := Code.parityCheckCode (Matrix.of A)
  have hC : ∀ w₁ ∈ (C : Set (Fin d → Bool)), ∀ w₂ ∈ (C : Set (Fin d → Bool)), w₁ ≠ w₂ →
      ((h + 1 : ℕ) : ℝ) ≤ hammingDist w₁ w₂ := fun _ hw₁ _ hw₂ hne => by
    rw [hammingDist_eq_hammingNorm, ← weight_eq_hammingNorm]
    exact_mod_cast hA _ (sub_ne_zero.2 hne)
      (Code.mem_parityCheckCode_iff_forall_dotProduct.1 (C.sub_mem hw₁ hw₂))
  simpa [hammingDist_zero_right, ← weight_eq_hammingNorm] using
    BipartiteTanner.mul_sub_card_le_of_hammingDist (cubeCayley s).doubleCover (by positivity) hC hC
      ((BipartiteRotationMap.nontrivialSingularValue_doubleCover _).trans_le
        (spectralExpansion_cubeCayley_le s hε hs))
      ⟨fun u => Code.mem_parityCheckCode_iff_forall_dotProduct.2 (hx.1 u),
        fun v => Code.mem_parityCheckCode_iff_forall_dotProduct.2 (hx.2 v)⟩
      (BipartiteTanner.submodule _ C C).zero_mem hx0

/-! ### Shortening -/

variable {m : ℕ}

/-- The row of the shortened Tanner code for the check `i` at a vertex: on the left vertex `u`
(`side = false`) or the right vertex `u` (`side = true`), coordinate `e` reads the port of the
retained edge `emb e` if that edge is incident to the vertex. -/
def shortRow (s : Fin d → Fin ℓ → Bool) (A : Fin c → Fin d → Bool)
    (emb : Fin m ↪ (Fin ℓ → Bool) × Fin d) :
    Bool × (Fin ℓ → Bool) × Fin c → Fin m → Bool
  | (side, u, i), e =>
    if (if side then (emb e).1 + s (emb e).2 else (emb e).1) = u then
      A i (emb e).2 else false

/-- A left row of the shortened code checks the left word of the extension. -/
theorem shortRow_dotProduct_left (s : Fin d → Fin ℓ → Bool) (A : Fin c → Fin d → Bool)
    (emb : Fin m ↪ (Fin ℓ → Bool) × Fin d) (z : Fin m → Bool) (u : Fin ℓ → Bool) (i : Fin c) :
    shortRow s A emb (false, u, i) ⬝ᵥ z = A i ⬝ᵥ leftWord (Code.extend emb z) u := by
  have h : shortRow s A emb (false, u, i) ⬝ᵥ z = A i ⬝ᵥ leftWord (Code.extend emb z) u :=
    (congrFun (Code.mulVec_extend
      (BipartiteTanner.checkMatrix (cubeCayley s).doubleCover (Matrix.of A) (Matrix.of A))
      emb z).symm (.inl (u, i))).trans (BipartiteTanner.checkMatrix_mulVec_inl _ _ _ _ _ _)
  simpa only [dotProduct, shortRow] using h

/-- A right row of the shortened code checks the right word of the extension. -/
theorem shortRow_dotProduct_right (s : Fin d → Fin ℓ → Bool) (A : Fin c → Fin d → Bool)
    (emb : Fin m ↪ (Fin ℓ → Bool) × Fin d) (z : Fin m → Bool) (v : Fin ℓ → Bool) (i : Fin c) :
    shortRow s A emb (true, v, i) ⬝ᵥ z = A i ⬝ᵥ rightWord s (Code.extend emb z) v :=
  (congrFun (Code.mulVec_extend
    (BipartiteTanner.checkMatrix (cubeCayley s).doubleCover (Matrix.of A) (Matrix.of A))
    emb z).symm (.inr (v, i))).trans (BipartiteTanner.checkMatrix_mulVec_inr _ _ _ _ _ _)

/-- Each row of the shortened code has at most `d` ones: the retained edges at a vertex have
distinct ports. -/
theorem weight_shortRow_le (s : Fin d → Fin ℓ → Bool) (A : Fin c → Fin d → Bool)
    (emb : Fin m ↪ (Fin ℓ → Bool) × Fin d) (r : Bool × (Fin ℓ → Bool) × Fin c) :
    weight (shortRow s A emb r) ≤ d := by
  rw [weight_eq_hammingNorm]
  have h r' := ((BipartiteTanner.hammingNorm_submatrix_row_le
    (BipartiteTanner.checkMatrix (cubeCayley s).doubleCover (Matrix.of A) (Matrix.of A))
    emb r').trans (BipartiteTanner.hammingNorm_checkMatrix_row_le _ _ _ _)).trans_eq
    (Fintype.card_fin d)
  rcases r with ⟨false | true, u, i⟩
  · exact h (.inl (u, i))
  · exact h (.inr (u, i))

/-- **The shortened Tanner code.** Under the hypotheses of `le_weight_of_isWord`, including
`ε ≥ 0`, every nonzero `z` orthogonal to all the rows `shortRow` has
`(h + 1) (h + 1 - ε d) 2 ^ ℓ ≤ d · weight z`. -/
theorem le_weight_of_shortRow [NeZero d] (s : Fin d → Fin ℓ → Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : IsSmallBias ε ((uniformOfFintype (Fin d)).map s)) (A : Fin c → Fin d → Bool) {h : ℕ}
    (hA : ∀ w : Fin d → Bool, w ≠ 0 → (∀ i, A i ⬝ᵥ w = false) → h < weight w)
    (emb : Fin m ↪ (Fin ℓ → Bool) × Fin d) {z : Fin m → Bool}
    (hz : ∀ r, shortRow s A emb r ⬝ᵥ z = false) (hz0 : z ≠ 0) :
    ((h + 1 : ℕ) : ℝ) * ((h + 1 : ℕ) - ε * d) * 2 ^ ℓ ≤ d * weight z := by
  simpa only [weight_eq_hammingNorm, Code.hammingNorm_extend] using
    le_weight_of_isWord s hε hs A hA
      ⟨fun _ _ => (shortRow_dotProduct_left ..).symm.trans (hz _),
        fun _ _ => (shortRow_dotProduct_right ..).symm.trans (hz _)⟩
      fun h0 => hz0 (funext fun e => (Code.extend_emb emb z e).symm.trans (congrFun h0 (emb e)))

end Tanner

end Cslib.BitString
