/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Leaves
public import Mathlib.Basic.Real.Basic

/-!
# Affine leaf scores for decision trees

Every structural leaf `p ∈ t.paths` of a decision tree `t` of depth at most `d` has a linear score
`leafScore B d q t p` in the real query margins `q : ι → ℝ`, summing `B ^ (d - 1 - depth) * q i`
over the nodes along `p` where `p` takes the `true` branch.

When every query margin has magnitude at most `M` and the Boolean oracle `x : ι → Bool` agrees
with the sign of `q` with margin at least `1` (`x i = true → 1 ≤ q i` and `x i = false → q i ≤ -1`),
choosing base `B = 2 * M + 1` ensures that the score of the reached leaf `t.path x` exceeds the
score of every other structural leaf `p ∈ t.paths` by at least `1` (Theorem 2.9).

## Main definitions

* `Cslib.DecisionTree.paths`: the structural list of root-to-leaf paths in a decision tree.
* `Cslib.DecisionTree.leafScore`: the weighted sum of `true`-branch query margins along a path.

## Main results

* `Cslib.DecisionTree.length_paths`, `Cslib.DecisionTree.path_mem_paths`,
  `Cslib.DecisionTree.nodup_paths`: structural properties of `paths`.
* `Cslib.DecisionTree.leafScore_zero`, `Cslib.DecisionTree.leafScore_add`,
  `Cslib.DecisionTree.leafScore_smul`: linearity of `leafScore` in the query margins.
* `Cslib.DecisionTree.two_mul_abs_leafScore_le`: uniform magnitude bound
  `2 * |leafScore (2 * M + 1) d q t p| ≤ (2 * M + 1) ^ d - 1`.
* `Cslib.DecisionTree.leafScore_add_one_le_leafScore_path`,
  `Cslib.DecisionTree.leafScore_add_one_le_leafScore_path_decide`: Theorem 2.9, strict unit-margin
  separation of the reached leaf from all other structural leaves.

## References

* [*Threshold Circuits as Decision Trees and Finite-State Programs*, Theorem 2.9]
  [ThresholdCircuitRepresentations2026]
-/

@[expose] public section

namespace Cslib.DecisionTree

variable {ι β : Type*}

/-! ### Structural root-to-leaf paths -/

/-- The structural list of root-to-leaf paths in a decision tree. -/
def paths : DecisionTree ι β → List (List Bool)
  | .leaf _ => [[]]
  | .node _ left right => left.paths.map (false :: ·) ++ right.paths.map (true :: ·)

@[simp]
theorem paths_leaf (b : β) : (leaf b : DecisionTree ι β).paths = [[]] :=
  rfl

@[simp]
theorem paths_node (i : ι) (left right : DecisionTree ι β) :
    (node i left right).paths = left.paths.map (false :: ·) ++ right.paths.map (true :: ·) :=
  rfl

/-- The number of structural root-to-leaf paths equals `leafCount`. -/
@[simp]
theorem length_paths (t : DecisionTree ι β) : t.paths.length = t.leafCount := by
  induction t <;> simp [paths, leafCount, *]

/-- The path followed by any input belongs to `t.paths`. -/
theorem path_mem_paths (t : DecisionTree ι β) (x : ι → Bool) : t.path x ∈ t.paths := by
  induction t with
  | leaf => simp [path, paths]
  | node i _ _ ihl ihr => cases hx : x i <;> simp [path, paths, hx, ihl, ihr]

/-- The structural paths of a decision tree are pairwise distinct. -/
theorem nodup_paths (t : DecisionTree ι β) : t.paths.Nodup := by
  induction t <;> simp_all [paths, List.nodup_append, List.nodup_map_iff List.cons_injective]

/-- Relabelling queries preserves the structural path list. -/
@[simp]
theorem paths_mapQueries {κ : Type*} (f : ι → κ) (t : DecisionTree ι β) :
    (t.mapQueries f).paths = t.paths := by
  induction t <;> simp [mapQueries, paths, *]

/-! ### Affine leaf scores and separation -/

/-- Score of a root-to-leaf path `p` in `t` at depth budget `d` with base `B` and real query
margins `q : ι → ℝ`, summing `B ^ (d - 1 - depth) * q i` over nodes along `p` where `p`
takes the `true` branch. -/
def leafScore (B : ℝ) : ℕ → (ι → ℝ) → DecisionTree ι β → List Bool → ℝ
  | _, _, .leaf _, _ => 0
  | _, _, .node _ _ _, [] => 0
  | d, q, .node _ left _, false :: p => leafScore B (d - 1) q left p
  | d, q, .node i _ right, true :: p => B ^ (d - 1) * q i + leafScore B (d - 1) q right p

/-- `leafScore` is linear in the query margins. -/
private theorem leafScore_linear (B a b : ℝ) (d : ℕ) (q₁ q₂ : ι → ℝ) (t : DecisionTree ι β)
    (p : List Bool) :
    leafScore B d (a • q₁ + b • q₂) t p = a * leafScore B d q₁ t p + b * leafScore B d q₂ t p := by
  induction t generalizing d p with
  | leaf => simp [leafScore]
  | node _ _ _ ihl ihr =>
    rcases p with _ | ⟨_ | _, p⟩ <;> grind [leafScore, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

@[simp]
theorem leafScore_zero (B : ℝ) (d : ℕ) (t : DecisionTree ι β) (p : List Bool) :
    leafScore B d 0 t p = 0 := by
  simpa using leafScore_linear B 0 0 d 0 0 t p

theorem leafScore_add (B : ℝ) (d : ℕ) (q₁ q₂ : ι → ℝ) (t : DecisionTree ι β) (p : List Bool) :
    leafScore B d (q₁ + q₂) t p = leafScore B d q₁ t p + leafScore B d q₂ t p := by
  simpa using leafScore_linear B 1 1 d q₁ q₂ t p

theorem leafScore_smul (B c : ℝ) (d : ℕ) (q : ι → ℝ) (t : DecisionTree ι β) (p : List Bool) :
    leafScore B d (c • q) t p = c * leafScore B d q t p := by
  simpa using leafScore_linear B c 0 d q q t p

theorem leafScore_mapQueries {κ : Type*} (f : ι → κ) (B : ℝ) (d : ℕ) (q : κ → ℝ)
    (t : DecisionTree ι β) (p : List Bool) :
    leafScore B d q (t.mapQueries f) p = leafScore B d (q ∘ f) t p := by
  induction t generalizing d p with
  | leaf => rfl
  | node _ _ _ ihl ihr => rcases p with _ | ⟨_ | _, p⟩ <;> simp [mapQueries, leafScore, ihl, ihr]

/-- For base `B = 2 * M + 1` and query margins bounded in magnitude by `M ≥ 0`, every leaf score at
depth budget `d ≥ t.depth` has magnitude at most `((2 * M + 1) ^ d - 1) / 2`. -/
theorem two_mul_abs_leafScore_le {M : ℝ} {d : ℕ} {q : ι → ℝ} (t : DecisionTree ι β)
    (p : List Bool) (ht : t.depth ≤ d) (hM : 0 ≤ M) (hq : ∀ i, |q i| ≤ M) :
    2 * |leafScore (2 * M + 1) d q t p| ≤ (2 * M + 1) ^ d - 1 := by
  induction t generalizing d p with
  | leaf => simpa [leafScore, sub_nonneg] using one_le_pow₀ (by grind : 1 ≤ 2 * M + 1) (n := d)
  | node i left right ihl ihr =>
    have hpow : (0 : ℝ) ≤ (2 * M + 1) ^ (d - 1) := pow_nonneg (by grind) _
    have hpow_eq : (2 * M + 1) ^ d = (2 * M + 1) ^ (d - 1) * (2 * M + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel (by grind [depth_node])]
    rcases p with _ | ⟨_ | _, p⟩
    · simpa [leafScore, sub_nonneg] using one_le_pow₀ (by grind : (1 : ℝ) ≤ 2 * M + 1) (n := d)
    · grind [ihl (d := d - 1) p (by grind [depth_node]), mul_nonneg hpow hM, leafScore]
    · grind [ihr (d := d - 1) p (by grind [depth_node]),
        mul_le_mul_of_nonneg_left (hq i) hpow,
        abs_add_le ((2 * M + 1) ^ (d - 1) * q i) (leafScore (2 * M + 1) (d - 1) q right p),
        abs_of_nonneg hpow, leafScore]

/-- When two subtrees `t₀` and `t₁` have depth at most `d - 1` and all query margins have magnitude
at most `M` (`0 ≤ M`), a root shift of at least `(2 * M + 1) ^ (d - 1)` dominates the difference of
their leaf scores by at least `1`. -/
private theorem leafScore_add_one_le_add_of_le {M δ : ℝ} {d : ℕ} {q : ι → ℝ}
    (t₀ t₁ : DecisionTree ι β) (p₀ p₁ : List Bool) (ht₀ : t₀.depth ≤ d - 1)
    (ht₁ : t₁.depth ≤ d - 1) (hM : 0 ≤ M) (hq : ∀ i, |q i| ≤ M) (hδ : 1 ≤ δ) :
    leafScore (2 * M + 1) (d - 1) q t₀ p₀ + 1 ≤
      (2 * M + 1) ^ (d - 1) * δ + leafScore (2 * M + 1) (d - 1) q t₁ p₁ := by
  grind [two_mul_abs_leafScore_le t₀ p₀ ht₀ hM hq, two_mul_abs_leafScore_le t₁ p₁ ht₁ hM hq,
    le_abs_self (leafScore (2 * M + 1) (d - 1) q t₀ p₀),
    neg_le_abs (leafScore (2 * M + 1) (d - 1) q t₁ p₁),
    mul_le_mul_of_nonneg_left hδ (pow_nonneg (by grind : (0 : ℝ) ≤ 2 * M + 1) (d - 1))]

/-- **Affine leaf scores** (Theorem 2.9): if `t` has depth at most `d`, every query margin `q i`
has magnitude at most `M`, and `x : ι → Bool` agrees with the sign of `q` with margin at
least `1` (`x i = true → 1 ≤ q i` and `x i = false → q i ≤ -1`), then with base `B = 2 * M + 1`,
the score of the reached leaf `t.path x` exceeds the score of every other structural leaf
`p ∈ t.paths` (`p ≠ t.path x`) by at least `1`. -/
theorem leafScore_add_one_le_leafScore_path {M : ℝ} {d : ℕ} {q : ι → ℝ} {x : ι → Bool}
    (t : DecisionTree ι β) {p : List Bool} (ht : t.depth ≤ d)
    (hq : ∀ i, |q i| ≤ M) (htrue : ∀ i, x i = true → 1 ≤ q i)
    (hfalse : ∀ i, x i = false → q i ≤ -1) (hp : p ∈ t.paths) (hne : p ≠ t.path x) :
    leafScore (2 * M + 1) d q t p + 1 ≤ leafScore (2 * M + 1) d q t (t.path x) := by
  induction t generalizing d p with
  | leaf => simp_all [paths, path]
  | node i left right ihl ihr =>
    have hleft : left.depth ≤ d - 1 := by grind [depth_node]
    have hright : right.depth ≤ d - 1 := by grind [depth_node]
    have hM : 0 ≤ M := by
      cases hx : x i <;> grind [htrue i, hfalse i, hq i, le_abs_self (q i), neg_le_abs (q i)]
    simp only [paths_node, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨p', hp', rfl⟩ | ⟨p', hp', rfl⟩ <;> cases hx : x i
    · grind [ihl hleft hp' (by grind [path]), path, leafScore]
    · grind [leafScore_add_one_le_add_of_le left right p' (right.path x) hleft hright hM hq
        (htrue i hx), path, leafScore]
    · grind [leafScore_add_one_le_add_of_le right left p' (left.path x) hright hleft hM hq
        (δ := -q i) (by grind [hfalse i hx]), path, leafScore]
    · grind [ihr hright hp' (by grind [path]), path, leafScore]

/-- Specialization of `leafScore_add_one_le_leafScore_path` to the threshold query oracle
`fun i => decide (0 ≤ q i)` when every query margin has magnitude between `1` and `M`. -/
theorem leafScore_add_one_le_leafScore_path_decide {M : ℝ} {d : ℕ} {q : ι → ℝ}
    (t : DecisionTree ι β) {p : List Bool} (ht : t.depth ≤ d)
    (hq_min : ∀ i, 1 ≤ |q i|) (hq_max : ∀ i, |q i| ≤ M) (hp : p ∈ t.paths)
    (hne : p ≠ t.path (fun i => decide (0 ≤ q i))) :
    leafScore (2 * M + 1) d q t p + 1 ≤
      leafScore (2 * M + 1) d q t (t.path (fun i => decide (0 ≤ q i))) :=
  leafScore_add_one_le_leafScore_path t ht hq_max
    (fun i hi => abs_of_nonneg (of_decide_eq_true hi) ▸ hq_min i)
    (fun i hi => by grind [abs_of_neg (not_le.mp (of_decide_eq_false hi)), hq_min i])
    hp hne

end Cslib.DecisionTree
