/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.GroupTheory.Perm.Fin
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Random insertion without replacement

An *insertion space* (`Cslib.InsertionSpace`) is a metric space with a base point `0`, a binary
*insertion* `x ⊕ y` and a real *pairing* `⟨x, y⟩` such that

* inserting into the base point does nothing: `0 ⊕ x = x`;
* insertion is `1`-Lipschitz in each argument;
* the squared norm `‖x‖² = d(x, 0)²` of an insertion is `‖x ⊕ y‖² = ‖x‖² + ‖y‖² + 2 ⟨x, y⟩`;
* pairing with a fixed `z` is `‖z‖`-Lipschitz: `|⟨x, z⟩ - ⟨y, z⟩| ≤ ‖z‖ d(x, y)`.

Real inner product spaces, with addition and the inner product, are insertion spaces
(`Cslib.InsertionSpace.ofInnerProductSpace`). So are the spaces of threshold flags of
[OpenAI2026HamiltonianPermanent, §9], with insertion twice the midpoint of a geodesic; these are
the properties of flags used in the one-bias-per-site lemma
[Anonymous, Lemma 12][Anonymous2026MonotoneCNF] (Section 5.2).

**Random insertion.** Fix elements `X i g` of norm at most one, indexed by `d` sites `i` and the
points `g` of a finite grid. Insert them one at a time, in the order of a uniformly random
permutation `π` of the sites, each with an independent uniformly random grid point `ξ k`
(`Cslib.InsertionSpace.insertionSum`). If the elements are *centered*, in the sense that
`𝔼 i, 𝔼 g, ⟨Q, X i g⟩ ≤ ε ‖Q‖` for every `Q`, the sum has second moment at most
`(√(5 d) + ε d)²` (`Cslib.InsertionSpace.expect_norm_insertionSum_sq_le`), linear in `d` when
`ε ≤ 1 / √d`. This is the second-moment step of [OpenAI2026HamiltonianPermanent, §10.3].

The proof is an exchange argument. Exchanging, in the permutation, the site inserted at step `j`
with an independent uniform site `I` gives again a uniform permutation, whose step `j` inserts `I`.
It changes at most one earlier insertion, which moves the partial
sum by at most two. The partial sum before step `j` does not depend on the grid point of step `j`,
so centering bounds the pairing of the partial sum with the element inserted at step `j` by `2`
plus `ε` times the expected norm of the partial sum. The squared norm therefore grows by at most
`5 + 2 ε a` per step, where `a` is the root-mean-square norm so far.

## Main definitions

* `Cslib.InsertionSpace`: insertion spaces.
* `Cslib.InsertionSpace.ofInnerProductSpace`: real inner product spaces.
* `Cslib.InsertionSpace.insertionSum`: the partial sums of an insertion order.

## Main results

* `Cslib.InsertionSpace.expect_norm_insertionSum_sq_le`: the second moment of random insertion
  without replacement.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Lemma 12][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Proposition 9.3,
  §9.4 (insertion along a column curve) and §10.3 (controlling lost rank by random insertion)
  ][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib

open Finset
open scoped BigOperators

/-- An *insertion space*: a metric space with a base point, an *insertion* `ins` and a real
*pairing*, satisfying the identities of the insertion of threshold flags
[OpenAI2026HamiltonianPermanent, Proposition 9.3]. The *norm* of `x` is its distance to the base
point. -/
structure InsertionSpace (Φ : Type*) [MetricSpace Φ] where
  /-- The base point. -/
  base : Φ
  /-- Insertion. -/
  ins : Φ → Φ → Φ
  /-- The pairing. -/
  pair : Φ → Φ → ℝ
  /-- Inserting into the base point does nothing. -/
  base_ins : ∀ x, ins base x = x
  /-- Insertion is `1`-Lipschitz in its first argument. -/
  dist_ins_left : ∀ x y z, dist (ins x z) (ins y z) ≤ dist x y
  /-- Insertion is `1`-Lipschitz in its second argument. -/
  dist_ins_right : ∀ x y z, dist (ins z x) (ins z y) ≤ dist x y
  /-- The squared norm of an insertion. -/
  dist_ins_base_sq : ∀ x y, dist (ins x y) base ^ 2 =
    dist x base ^ 2 + dist y base ^ 2 + 2 * pair x y
  /-- Pairing with a fixed element is Lipschitz with constant its norm. -/
  abs_pair_sub_le : ∀ x y z, |pair x z - pair y z| ≤ dist z base * dist x y

namespace InsertionSpace

/-- A real inner product space is an insertion space: insertion is addition and the pairing is the
inner product. -/
@[expose]
noncomputable def ofInnerProductSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    InsertionSpace E where
  base := 0
  ins := (· + ·)
  pair x y := inner ℝ x y
  base_ins x := zero_add x
  dist_ins_left x y z := by rw [dist_add_right]
  dist_ins_right x y z := by rw [dist_add_left]
  dist_ins_base_sq x y := by
    simp only [dist_zero_right]
    rw [norm_add_sq_real]
    ring
  abs_pair_sub_le x y z := by
    rw [← inner_sub_left, dist_zero_right, dist_eq_norm, mul_comm]
    exact abs_real_inner_le_norm _ _

variable {Φ : Type*} [MetricSpace Φ] (S : InsertionSpace Φ)

variable {d : ℕ} {G : Type*}

/-- The partial sums of an insertion order: start at the base point and insert, at step `k < d`,
the element `X (π k) (ξ k)`. -/
@[expose]
def insertionSum (X : Fin d → G → Φ) (π : Equiv.Perm (Fin d)) (ξ : Fin d → G) : ℕ → Φ
  | 0 => S.base
  | j + 1 => if h : j < d then S.ins (insertionSum X π ξ j) (X (π ⟨j, h⟩) (ξ ⟨j, h⟩))
      else insertionSum X π ξ j

variable {S} {X : Fin d → G → Φ}

@[simp] theorem insertionSum_zero (π : Equiv.Perm (Fin d)) (ξ : Fin d → G) :
    S.insertionSum X π ξ 0 = S.base :=
  rfl

theorem insertionSum_succ (π : Equiv.Perm (Fin d)) (ξ : Fin d → G) (k : Fin d) :
    S.insertionSum X π ξ (k + 1) = S.ins (S.insertionSum X π ξ k) (X (π k) (ξ k)) := by
  simp [insertionSum, k.isLt]

theorem insertionSum_succ_of_le (π : Equiv.Perm (Fin d)) (ξ : Fin d → G) {j : ℕ} (hj : d ≤ j) :
    S.insertionSum X π ξ (j + 1) = S.insertionSum X π ξ j := by
  simp [insertionSum, not_lt.mpr hj]

/-- The partial sum before step `j` depends only on the grid points of the earlier steps. -/
theorem insertionSum_congr_grid (π : Equiv.Perm (Fin d)) {ξ ξ' : Fin d → G} :
    ∀ j : ℕ, (∀ k : Fin d, (k : ℕ) < j → ξ k = ξ' k) →
      S.insertionSum X π ξ j = S.insertionSum X π ξ' j
  | 0, _ => rfl
  | j + 1, h => by
    by_cases hj : j < d
    · have := insertionSum_succ (S := S) (X := X) π ξ ⟨j, hj⟩
      have := insertionSum_succ (S := S) (X := X) π ξ' ⟨j, hj⟩
      simp only at *
      rw [‹S.insertionSum X π ξ (j + 1) = _›, ‹S.insertionSum X π ξ' (j + 1) = _›,
        insertionSum_congr_grid π j fun k hk => h k (Nat.lt_succ_of_lt hk),
        h ⟨j, hj⟩ (Nat.lt_succ_self j)]
    · rw [insertionSum_succ_of_le π ξ (not_lt.mp hj), insertionSum_succ_of_le π ξ' (not_lt.mp hj)]
      exact insertionSum_congr_grid π j fun k hk => h k (Nat.lt_succ_of_lt hk)

/-- Two insertion orders that differ only at position `p` give partial sums that agree before
step `p` and are within distance two afterwards. -/
private theorem dist_insertionSum_le_of_eq_ne (hX : ∀ i g, dist (X i g) S.base ≤ 1)
    {σ τ : Equiv.Perm (Fin d)} (ξ : Fin d → G) (p : Fin d) {n : ℕ}
    (hστ : ∀ k : Fin d, (k : ℕ) < n → k ≠ p → σ k = τ k) :
    ∀ m ≤ n, dist (S.insertionSum X σ ξ m) (S.insertionSum X τ ξ m) ≤
      if m ≤ (p : ℕ) then 0 else 2
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := dist_insertionSum_le_of_eq_ne hX ξ p hστ m (Nat.le_of_succ_le hm)
    by_cases hmd : m < d
    · rw [insertionSum_succ (S := S) (X := X) σ ξ ⟨m, hmd⟩,
        insertionSum_succ (S := S) (X := X) τ ξ ⟨m, hmd⟩] at *
      by_cases hmp : (⟨m, hmd⟩ : Fin d) = p
      · subst hmp
        simp only [le_refl, ite_true] at ih
        simp only [Nat.not_succ_le_self, ite_false]
        calc _ ≤ dist (S.ins (S.insertionSum X σ ξ m) (X (σ ⟨m, hmd⟩) (ξ ⟨m, hmd⟩)))
                (S.ins (S.insertionSum X σ ξ m) (X (τ ⟨m, hmd⟩) (ξ ⟨m, hmd⟩))) +
              dist (S.ins (S.insertionSum X σ ξ m) (X (τ ⟨m, hmd⟩) (ξ ⟨m, hmd⟩)))
                (S.ins (S.insertionSum X τ ξ m) (X (τ ⟨m, hmd⟩) (ξ ⟨m, hmd⟩))) :=
              dist_triangle _ _ _
          _ ≤ dist (X (σ ⟨m, hmd⟩) (ξ ⟨m, hmd⟩)) (X (τ ⟨m, hmd⟩) (ξ ⟨m, hmd⟩)) +
              dist (S.insertionSum X σ ξ m) (S.insertionSum X τ ξ m) :=
              add_le_add (S.dist_ins_right _ _ _) (S.dist_ins_left _ _ _)
          _ ≤ (1 + 1) + 0 := add_le_add ((dist_triangle_right _ _ S.base).trans
              (add_le_add (hX _ _) (hX _ _))) ih
          _ = 2 := by norm_num
      · rw [hστ ⟨m, hmd⟩ hm hmp]
        refine (S.dist_ins_left _ _ _).trans (ih.trans ?_)
        have : m ≠ (p : ℕ) := fun h => hmp (Fin.ext h)
        split_ifs <;> norm_num
        omega
    · rw [insertionSum_succ_of_le σ ξ (not_lt.mp hmd), insertionSum_succ_of_le τ ξ (not_lt.mp hmd)]
      refine ih.trans ?_
      split_ifs <;> norm_num
      omega

/-! ### The exchange -/

/-- Exchange, in the permutation `π`, the site inserted at step `j` with the site `I`, and record
the site that step `j` inserted before. -/
private def exchange (j : Fin d) (x : Equiv.Perm (Fin d) × Fin d) : Equiv.Perm (Fin d) × Fin d :=
  (x.1 * Equiv.swap j (x.1.symm x.2), x.1 j)

/-- After the exchange, step `j` inserts the site `I`. -/
@[simp] private theorem exchange_fst_apply_self (j : Fin d) (x : Equiv.Perm (Fin d) × Fin d) :
    (exchange j x).1 j = x.2 := by
  simp [exchange]

/-- The exchange changes only steps `j` and `π⁻¹ I`. -/
private theorem exchange_fst_apply_of_ne {j k : Fin d} (x : Equiv.Perm (Fin d) × Fin d)
    (hkj : k ≠ j) (hkp : k ≠ x.1.symm x.2) : (exchange j x).1 k = x.1 k := by
  simp [exchange, Equiv.swap_apply_of_ne_of_ne hkj hkp]

/-- The exchange is an involution, so it preserves the uniform distribution on pairs of a
permutation and a site. -/
private theorem exchange_involutive (j : Fin d) : Function.Involutive (exchange j) := by
  rintro ⟨π, I⟩
  have hp : (π * Equiv.swap j (π.symm I)).symm (π j) = π.symm I := by
    rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
    rw [show π.symm (π j) = j from π.symm_apply_apply j, Equiv.swap_apply_left]
  simp only [exchange, hp]
  refine Prod.ext ?_ ?_
  · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  · simp

variable [Fintype G] [Nonempty G]

/-- **The exchange bound.** For centered elements of norm at most one, the partial sum before step
`j` has expected pairing with the element inserted at step `j` at most `2` plus `ε` times its
expected norm. -/
private theorem expect_pair_insertionSum_le (hX : ∀ i g, dist (X i g) S.base ≤ 1) {ε : ℝ}
    (hcenter : ∀ Q, 𝔼 i, 𝔼 g, S.pair Q (X i g) ≤ ε * dist Q S.base) (j : Fin d) :
    𝔼 π, 𝔼 ξ, S.pair (S.insertionSum X π ξ j) (X (π j) (ξ j)) ≤
      2 + ε * 𝔼 π, 𝔼 ξ, dist (S.insertionSum X π ξ j) S.base := by
  have : Nonempty (Fin d) := ⟨j⟩
  set F : Equiv.Perm (Fin d) → Fin d → ℝ :=
    fun π I => 𝔼 ξ, S.pair (S.insertionSum X π ξ j) (X I (ξ j)) with hF
  -- Exchanging moves the partial sum by at most two.
  have hmove (x : Equiv.Perm (Fin d) × Fin d) : F (exchange j x).1 x.2 ≤ F x.1 x.2 + 2 := by
    simp only [hF]
    calc 𝔼 ξ, S.pair (S.insertionSum X (exchange j x).1 ξ j) (X x.2 (ξ j))
        ≤ 𝔼 ξ, (S.pair (S.insertionSum X x.1 ξ j) (X x.2 (ξ j)) + 2) := by
          refine expect_le_expect fun ξ _ => ?_
          have hd := dist_insertionSum_le_of_eq_ne (S := S) hX ξ (x.1.symm x.2) (n := j)
            (σ := (exchange j x).1) (τ := x.1)
            (fun k hk hkp => exchange_fst_apply_of_ne x (fun h => by simp [h] at hk) hkp) j le_rfl
          have hd2 : dist (S.insertionSum X (exchange j x).1 ξ j) (S.insertionSum X x.1 ξ j) ≤ 2 :=
            hd.trans (by split_ifs <;> norm_num)
          have hl := S.abs_pair_sub_le (S.insertionSum X (exchange j x).1 ξ j)
            (S.insertionSum X x.1 ξ j) (X x.2 (ξ j))
          have hprod : dist (X x.2 (ξ j)) S.base *
              dist (S.insertionSum X (exchange j x).1 ξ j) (S.insertionSum X x.1 ξ j) ≤ 1 * 2 :=
            mul_le_mul (hX _ _) hd2 dist_nonneg zero_le_one
          have := (le_abs_self _).trans (hl.trans hprod)
          linarith
      _ = 𝔼 ξ, S.pair (S.insertionSum X x.1 ξ j) (X x.2 (ξ j)) + 2 := by
          rw [expect_add_distrib, Fintype.expect_const]
  -- Centering bounds the expected pairing with an independent element.
  have hcent (π : Equiv.Perm (Fin d)) :
      𝔼 I, F π I ≤ ε * 𝔼 ξ, dist (S.insertionSum X π ξ j) S.base := by
    have hres (I : Fin d) : F π I = 𝔼 ξ, 𝔼 g, S.pair (S.insertionSum X π ξ j) (X I g) := by
      simp only [hF]
      rw [← Fintype.expect_expect_update
        (fun ξ => S.pair (S.insertionSum X π ξ j) (X I (ξ j))) j]
      refine Finset.expect_congr rfl fun ξ _ => Finset.expect_congr rfl fun g _ => ?_
      simp only [Function.update_self]
      rw [insertionSum_congr_grid (S := S) π (j : ℕ) fun k hk => ?_]
      exact Function.update_of_ne (fun h => by simp [h] at hk) _ _
    simp only [hres]
    rw [Finset.expect_comm]
    rw [mul_expect]
    exact expect_le_expect fun ξ _ => hcenter _
  calc 𝔼 π, 𝔼 ξ, S.pair (S.insertionSum X π ξ j) (X (π j) (ξ j))
      = 𝔼 x : Equiv.Perm (Fin d) × Fin d, F x.1 (x.1 j) :=
        (Fintype.expect_comp_fst fun π => F π (π j)).symm
    _ = 𝔼 x : Equiv.Perm (Fin d) × Fin d, F (exchange j x).1 ((exchange j x).1 j) :=
        Fintype.expect_equiv (exchange_involutive j).toPerm _ _ fun x => by
          simp [Function.Involutive.coe_toPerm, exchange_involutive j x]
    _ = 𝔼 x : Equiv.Perm (Fin d) × Fin d, F (exchange j x).1 x.2 := by
        simp only [exchange_fst_apply_self]
    _ ≤ 𝔼 x : Equiv.Perm (Fin d) × Fin d, (F x.1 x.2 + 2) :=
        expect_le_expect fun x _ => hmove x
    _ = 𝔼 π, 𝔼 I, F π I + 2 := by
        rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_prod_type]
    _ ≤ ε * 𝔼 π, 𝔼 ξ, dist (S.insertionSum X π ξ j) S.base + 2 := by
        rw [mul_expect]
        gcongr with π
        exact hcent π
    _ = 2 + ε * 𝔼 π, 𝔼 ξ, dist (S.insertionSum X π ξ j) S.base := add_comm _ _

omit [Nonempty G] in
/-- The expected norm of a partial sum is at most the square root of its second moment. -/
private theorem expect_dist_insertionSum_le_sqrt (j : ℕ) :
    𝔼 π, 𝔼 ξ, dist (S.insertionSum X π ξ j) S.base ≤
      √(𝔼 π, 𝔼 ξ, dist (S.insertionSum X π ξ j) S.base ^ 2) := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact (sq_expect_le_expect_sq _ _).trans
    (expect_le_expect fun π _ => sq_expect_le_expect_sq _ _)

/-- **Random insertion without replacement** [OpenAI2026HamiltonianPermanent, §10.3]. Insert
centered elements of norm at most one in a uniformly random order of the sites, each at an
independent uniform grid point. The sum has second moment at most `(√(5 d) + ε d)²`. -/
theorem expect_norm_insertionSum_sq_le (hX : ∀ i g, dist (X i g) S.base ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hcenter : ∀ Q, 𝔼 i, 𝔼 g, S.pair Q (X i g) ≤ ε * dist Q S.base) :
    𝔼 π, 𝔼 ξ, dist (S.insertionSum X π ξ d) S.base ^ 2 ≤ (√(5 * d) + ε * d) ^ 2 := by
  suffices h : ∀ m ≤ d, 𝔼 π, 𝔼 ξ, dist (S.insertionSum X π ξ m) S.base ^ 2 ≤
      (√(5 * m) + ε * m) ^ 2 from h d le_rfl
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hmd : m < d := hm
    set j : Fin d := ⟨m, hmd⟩
    have hstep (π : Equiv.Perm (Fin d)) (ξ : Fin d → G) :
        dist (S.insertionSum X π ξ (m + 1)) S.base ^ 2 ≤
          dist (S.insertionSum X π ξ m) S.base ^ 2 + 1 +
            2 * S.pair (S.insertionSum X π ξ j) (X (π j) (ξ j)) := by
      have h1 := hX (π j) (ξ j)
      have h0 := dist_nonneg (x := X (π j) (ξ j)) (y := S.base)
      rw [show m + 1 = (j : ℕ) + 1 from rfl, insertionSum_succ, S.dist_ins_base_sq]
      nlinarith
    set A := 𝔼 π, 𝔼 ξ, dist (S.insertionSum X π ξ m) S.base ^ 2 with hA
    have hpair := expect_pair_insertionSum_le hX hcenter j
    have hroot : √A ≤ √(5 * m) + ε * m := by
      rw [Real.sqrt_le_left (by positivity)]
      exact ih hmd.le
    have hA0 : 0 ≤ A := expect_nonneg fun π _ => expect_nonneg fun ξ _ => sq_nonneg _
    have hu : √(5 * (m : ℝ)) ≤ √(5 * (m + 1 : ℕ)) := Real.sqrt_le_sqrt (by push_cast; linarith)
    have hu2 : √(5 * (m : ℝ)) ^ 2 = 5 * m := Real.sq_sqrt (by positivity)
    have hv2 : √(5 * ((m + 1 : ℕ) : ℝ)) ^ 2 = 5 * m + 5 := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have hs2 : √A ^ 2 = A := Real.sq_sqrt hA0
    have hs0 : 0 ≤ √A := Real.sqrt_nonneg _
    have hmε : 0 ≤ ε * m := by positivity
    calc 𝔼 π, 𝔼 ξ, dist (S.insertionSum X π ξ (m + 1)) S.base ^ 2
        ≤ 𝔼 π, 𝔼 ξ, (dist (S.insertionSum X π ξ m) S.base ^ 2 + 1 +
            2 * S.pair (S.insertionSum X π ξ j) (X (π j) (ξ j))) :=
          expect_le_expect fun π _ => expect_le_expect fun ξ _ => hstep π ξ
      _ = A + 1 + 2 * 𝔼 π, 𝔼 ξ, S.pair (S.insertionSum X π ξ j) (X (π j) (ξ j)) := by
          have : Nonempty (Fin d) := ⟨j⟩
          simp only [hA, expect_add_distrib, Fintype.expect_const, mul_expect]
      _ ≤ A + 1 + 2 * (2 + ε * √A) := by
          gcongr
          exact hpair.trans (by gcongr; exact expect_dist_insertionSum_le_sqrt m)
      _ = √A ^ 2 + 5 + 2 * ε * √A := by rw [hs2]; ring
      _ ≤ (√(5 * m) + ε * m) ^ 2 + 5 + 2 * ε * (√(5 * m) + ε * m) := by gcongr
      _ ≤ (√(5 * (m + 1 : ℕ)) + ε * (m + 1 : ℕ)) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ε * (m + 1))
          push_cast at this hv2 ⊢
          nlinarith

end InsertionSpace

end Cslib
