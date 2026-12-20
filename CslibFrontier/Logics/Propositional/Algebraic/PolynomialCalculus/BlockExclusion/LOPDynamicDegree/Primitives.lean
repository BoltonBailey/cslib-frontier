/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BlockExclusion.ProofExt
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BlockExclusion.LOPDynamicDegree.LowerBounds
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.TotalDegree

/-!
# Shared Degree-3 `LOP_n` / `E-LOP_n` Primitives and DAG Utilities

This module collects the embedded directed-edge polynomials (`embEx`, `embT`, `embCyc`, `embQ`,
`embS3`), prefix vertex sets (`lopPrefixSet`, `lopPrefixA`), and zero-`boolAxiom` Polynomial
Calculus extension steps shared between the `LOP_n` dynamic-degree refutation and the `E-LOP_n`
constant-degree refutation.

## Main definitions

* `Cslib.Logic.PL.PC.BlockExclusion.lopPrefixSet`: subset `U_{k, a} = {0, ..., k - 2} ∪ {a}`.
* `Cslib.Logic.PL.PC.BlockExclusion.lopPrefixA`: prefix set `{0, ..., k - 3}`.
* `Cslib.Logic.PL.PC.BlockExclusion.embEx`: embedded directed-edge variable `x_{ij}`.
* `Cslib.Logic.PL.PC.BlockExclusion.embT`: complementarity polynomial `x_{ij} + x_{ji} - 1`.
* `Cslib.Logic.PL.PC.BlockExclusion.embCyc`: directed 3-cycle monomial `x_{ab} x_{bc} x_{ca}`.
* `Cslib.Logic.PL.PC.BlockExclusion.embQ`: triangle polynomial `Q(x; u, v)`.
* `Cslib.Logic.PL.PC.BlockExclusion.embS3`: triple polynomial `S_{a, b, c}`.

## Main results

* `Cslib.Logic.PL.PC.BlockExclusion.extend_load_embT`: loads all `C(n, 2)` complementarity axioms.
* `Cslib.Logic.PL.PC.BlockExclusion.extend_embQ`: derives `embQ emb x u v` in 12 lines
  (degree `≤ 3`).
* `Cslib.Logic.PL.PC.BlockExclusion.extend_embS3`: derives `embS3 emb a b c` in 18 lines
  (degree `≤ 3`).
* `Cslib.Logic.PL.PC.BlockExclusion.extend_cancel_sum`: cancels a sum of unit axioms to derive `1`.
* `Cslib.Logic.PL.PC.BlockExclusion.sum_weighted_sq_le`: closed-form bound on
  `∑ (n + 1 - k) * k ^ 2`.

## Implementation notes

Parameterizing the edge polynomials by a literal embedding `emb : Literal (OrderedPair n) → W`
allows the same degree-3 primitives to run directly on `LOP_n` (`emb = id`) and on Tseitin-extended
`E-LOP_n` (`emb = Sum.inl`). The 18-line `extend_embS3` derivation is packaged via the private
record `EmbS3Ctx` so proof validity, monomial size, and degree accounting stay separated.
-/

public section

namespace Cslib.Logic.PL.PC.BlockExclusion

open MvPolynomial Algebraic

/-! ### Support, degree, and `Finset` utilities -/

section PolynomialBounds

variable {W R : Type*} [CommRing R]

/-- The constant polynomial `1` has support cardinality at most `1`. -/
theorem card_support_one_le_one : (1 : MvPolynomial W R).support.card ≤ 1 := by
  simpa only [show (1 : MvPolynomial W R) = monomial 0 1 from rfl] using
    card_support_monomial_le_one (0 : W →₀ ℕ) (1 : R)

/-- Multiplying a polynomial by `X w` raises its total degree by at most `1`. -/
theorem totalDegree_X_mul_le (w : W) (p : MvPolynomial W R) :
    (X w * p).totalDegree ≤ p.totalDegree + 1 := by
  total_degree

/-- Consing a line of degree `≤ d` onto a proof of degree `≤ d` preserves degree `≤ d`. -/
theorem pc_degree_cons_le {p : MvPolynomial W R} {ls : List (MvPolynomial W R)} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hls : PC.degree ls ≤ d) : PC.degree (p :: ls) ≤ d := by
  rw [PC.degree_cons]
  exact max_le hp hls

/-- Support bound for the sum of a mapped list of polynomials. -/
theorem card_support_listMap_sum_le {α : Type*} (f : α → MvPolynomial W R) (c : ℕ)
    (xs : List α) (h : ∀ a ∈ xs, (f a).support.card ≤ c) :
    ((xs.map f).sum).support.card ≤ c * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have := card_support_add_le (f a) (xs.map f).sum
    have := h a List.mem_cons_self
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

/-- Total-degree bound for the sum of a mapped list of polynomials. -/
theorem totalDegree_listMap_sum_le {α : Type*} (f : α → MvPolynomial W R) (d : ℕ)
    (xs : List α) (h : ∀ a ∈ xs, (f a).totalDegree ≤ d) :
    ((xs.map f).sum).totalDegree ≤ d := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    total_degree

/-- Erasing the middle element of `{a, b, c}` leaves `{a, c}`. -/
theorem erase_triple_mid {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase b = {a, c} := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  grind

/-- Erasing the last element of `{a, b, c}` leaves `{a, b}`. -/
theorem erase_triple_last {α : Type*} [DecidableEq α] {a b c : α} (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase c = {a, b} := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  grind

/-- Support bound for a four-fold subtraction `p₀ - p₁ - p₂ - p₃ - p₄`. -/
theorem card_support_sub4_le (p₀ p₁ p₂ p₃ p₄ : MvPolynomial W R) :
    (p₀ - p₁ - p₂ - p₃ - p₄).support.card ≤
      p₀.support.card + p₁.support.card + p₂.support.card + p₃.support.card + p₄.support.card := by
  have := card_support_sub_le (p₀ - p₁ - p₂ - p₃) p₄
  have := card_support_sub_le (p₀ - p₁ - p₂) p₃
  have := card_support_sub_le (p₀ - p₁) p₂
  have := card_support_sub_le p₀ p₁
  omega

/-- Total-degree bound for a four-fold subtraction `p₀ - p₁ - p₂ - p₃ - p₄`. -/
theorem totalDegree_sub4_le (p₀ p₁ p₂ p₃ p₄ : MvPolynomial W R) (d : ℕ)
    (h0 : p₀.totalDegree ≤ d) (h1 : p₁.totalDegree ≤ d) (h2 : p₂.totalDegree ≤ d)
    (h3 : p₃.totalDegree ≤ d) (h4 : p₄.totalDegree ≤ d) :
    (p₀ - p₁ - p₂ - p₃ - p₄).totalDegree ≤ d := by
  total_degree

end PolynomialBounds

/-! ### Prefix vertex sets and peeling helpers -/

section PrefixSets

variable {n : ℕ}

/-- Subset `U_{k, a} = {0, ..., k - 2} ∪ {a}` of size `k` (for `1 ≤ k`, `k - 1 ≤ a`). -/
@[expose] def lopPrefixSet (n k : ℕ) (a : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n => i.val < k - 1) ∪ {a}

/-- Membership characterization for `lopPrefixSet`. -/
theorem mem_lopPrefixSet {k : ℕ} {a i : Fin n} :
    i ∈ lopPrefixSet n k a ↔ i.val < k - 1 ∨ i = a := by
  simp [lopPrefixSet, or_comm]

/-- Prefix vertex set `{i : Fin n | i.val < k - 2}` used in the LOP/E-LOP inductive step. -/
abbrev lopPrefixA (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val < k - 2

/-- Explicit triple form of `lopPrefixSet n 3 a`. -/
theorem lopPrefixSet_three (hn : 3 ≤ n) (a : Fin n) :
    lopPrefixSet n 3 a = {⟨0, by omega⟩, ⟨1, by omega⟩, a} := by
  ext i
  simp only [mem_lopPrefixSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- Cardinality of `lopPrefixSet n k a` when `1 ≤ k` and `k - 1 ≤ a.val`. -/
theorem card_lopPrefixSet {k : ℕ} {a : Fin n} (hk : 1 ≤ k) (ha : k - 1 ≤ a.val) :
    (lopPrefixSet n k a).card = k := by
  have hnot : a ∉ Finset.univ.filter fun i : Fin n => i.val < k - 1 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [lopPrefixSet, Finset.union_comm, ← Finset.insert_eq, Finset.card_insert_of_notMem hnot,
    Fin.card_filter_val_lt_of_le (by omega)]
  omega

/-- Length of the suffix of `List.finRange n` with values at least `m`. -/
theorem length_filter_ge_finRange (n m : ℕ) (hm : m ≤ n) :
    ((List.finRange n).filter fun a => decide (m ≤ a.val)).length = n - m := by
  have hnd : ((List.finRange n).filter fun a => decide (m ≤ a.val)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun a : Fin n => a.val < m)
  have hlt_c : (Finset.univ.filter fun a : Fin n => a.val < m).card = m :=
    Fin.card_filter_val_lt_of_le hm
  have hge_eq : ((List.finRange n).filter fun a => decide (m ≤ a.val)).toFinset =
      Finset.univ.filter fun a : Fin n => ¬ a.val < m := by
    ext a
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [hge_eq]
  simp only [Finset.card_univ, Fintype.card_fin, hlt_c] at hpart
  omega

/-- Distinctness of `0`, `1`, and any `a` with `2 ≤ a.val` in `Fin n` (`n ≥ 3`). -/
theorem lopThree_ne (hn : 3 ≤ n) {a : Fin n} (ha : 2 ≤ a.val) :
    (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ ∧
    (⟨0, by omega⟩ : Fin n) ≠ a ∧
    (⟨1, by omega⟩ : Fin n) ≠ a :=
  ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega),
    Fin.ne_of_val_ne (by dsimp; omega)⟩

/-- Decomposition of `lopPrefixSet` at step `k ≥ 4` around `lopPrefixA n k` and `u = k - 2`. -/
theorem lopPrefixSet_step_decomp {k : ℕ} (hk4 : 4 ≤ k)
    {u a : Fin n} (hu : u.val = k - 2) (ha : k - 1 ≤ a.val) :
    u ≠ a ∧ u ∉ lopPrefixA n k ∧ a ∉ lopPrefixA n k ∧
    lopPrefixSet n (k - 1) u = insert u (lopPrefixA n k) ∧
    lopPrefixSet n (k - 1) a = insert a (lopPrefixA n k) ∧
    lopPrefixSet n k a = insert a (insert u (lopPrefixA n k)) ∧
    (lopPrefixA n k).card = k - 2 := by
  refine ⟨Fin.ne_of_val_ne (by omega), by simp [hu],
    by simp only [lopPrefixA, Finset.mem_filter, Finset.mem_univ, true_and]; omega, ?_, ?_, ?_,
    Fin.card_filter_val_lt_of_le (by omega)⟩
  · ext i
    simp only [mem_lopPrefixSet, Finset.mem_insert, lopPrefixA, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff]
    omega
  · ext i
    simp only [mem_lopPrefixSet, Finset.mem_insert, lopPrefixA, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
  · ext i
    simp only [mem_lopPrefixSet, Finset.mem_insert, lopPrefixA, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff]
    omega

/-- Shared induction-step hypotheses when moving `x` from `rem` into `done` in a peeling proof. -/
theorem lopPeel_cons_hyps {α β : Type*} {A : Finset α} {x : α} {rem done : List α}
    {k : ℕ} {ls ls₀ ls₁ ls₂ : List β} {nxt : β}
    (hrem : ∀ y ∈ x :: rem, y ∈ A) (hdone : ∀ y ∈ done, y ∈ A)
    (hlen : (x :: rem).length + done.length = k)
    (hsub₀ : ls ⊆ ls₀) (hsub₁ : ls₀ ⊆ ls₁) (hsub₂ : ls₁ ⊆ ls₂) :
    (∀ y ∈ rem, y ∈ A) ∧ (∀ y ∈ x :: done, y ∈ A) ∧
    rem.length + (x :: done).length = k ∧ ls ⊆ nxt :: ls₂ :=
  ⟨fun y hy => hrem y (List.mem_cons_of_mem _ hy),
   fun y hy => by
     rcases List.mem_cons.mp hy with rfl | hy'
     · exact hrem _ List.mem_cons_self
     · exact hdone y hy',
   by
     simp only [List.length_cons] at hlen ⊢
     omega,
   List.Subset.trans hsub₀ (List.Subset.trans hsub₁ (List.Subset.trans hsub₂
     (List.subset_cons_self _ _)))⟩

end PrefixSets

/-! ### Embedded edge polynomials and degree/support bounds -/

section EmbeddedPolynomials

variable {n : ℕ} {W R : Type*} [CommRing R]

/-- Embedded directed-edge variable `X (emb (lopEdgeLit i j hij))` (`0` if `i = j`). -/
@[expose] noncomputable def embEx (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    MvPolynomial W R :=
  if h : i = j then 0 else X (emb (lopEdgeLit i j h))

/-- Unfolding `embEx` on distinct vertices `i ≠ j` to a variable monomial `X`. -/
theorem embEx_eq_X (emb : Literal (OrderedPair n) → W) {i j : Fin n} (hij : i ≠ j) :
    embEx (R := R) emb i j = X (emb (lopEdgeLit i j hij)) := by
  unfold embEx
  simp only [hij, ↓reduceDIte]

/-- Every embedded edge variable `embEx emb i j` has total degree at most `1`. -/
theorem totalDegree_embEx_le (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    (embEx (R := R) emb i j).totalDegree ≤ 1 := by
  unfold embEx
  split_ifs
  · simp
  · exact totalDegree_X_le _

/-- Every embedded edge variable `embEx emb i j` has support size at most `1`. -/
theorem card_support_embEx_le (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    (embEx (R := R) emb i j).support.card ≤ 1 := by
  unfold embEx
  split_ifs
  · simp
  · exact card_support_X_le_one _

/-- Multiplying by `embEx emb i j` (`i ≠ j`) does not increase support size. -/
theorem card_support_embEx_mul_le (emb : Literal (OrderedPair n) → W) {i j : Fin n} (hij : i ≠ j)
    {p : MvPolynomial W R} {c : ℕ} (hp : p.support.card ≤ c) :
    (embEx (R := R) emb i j * p).support.card ≤ c := by
  rw [embEx_eq_X emb hij]
  exact (card_support_X_mul_le _ _).trans hp

/-- Multiplying by `embEx emb i j` (`i ≠ j`) increases total degree by at most `1`. -/
theorem totalDegree_embEx_mul_le (emb : Literal (OrderedPair n) → W) {i j : Fin n} (hij : i ≠ j)
    {p : MvPolynomial W R} {d : ℕ} (hp : p.totalDegree ≤ d) :
    (embEx (R := R) emb i j * p).totalDegree ≤ d + 1 := by
  rw [embEx_eq_X emb hij]
  total_degree

/-- Extend `ls` with `embEx emb i j * p` (`i ≠ j`, `p ∈ ls`) in one `PC.IsProof.mulVar` step. -/
theorem isProof_embEx_mul_cons {F ls : List (MvPolynomial W R)}
    (hls : PC.IsProof F ls) (emb : Literal (OrderedPair n) → W)
    {i j : Fin n} (hij : i ≠ j) {p : MvPolynomial W R} (hp : p ∈ ls) :
    PC.IsProof F ((embEx (R := R) emb i j * p) :: ls) := by
  rw [embEx_eq_X emb hij]
  exact hls.mulVar _ hp

/-- Embedded complementarity polynomial `x_{ij} + x_{ji} - 1`. -/
@[expose] noncomputable def embT (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    MvPolynomial W R :=
  embEx emb i j + embEx emb j i - 1

/-- Symmetry of the complementarity polynomial `embT emb i j`. -/
theorem embT_comm (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    embT (R := R) emb i j = embT emb j i := by
  simp only [embT, add_comm]

/-- `embT emb i j` has total degree at most `1`. -/
theorem totalDegree_embT_le (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    (embT (R := R) emb i j).totalDegree ≤ 1 := by
  total_degree [embT, totalDegree_embEx_le]

/-- `embT emb i j` has support size at most `3`. -/
theorem card_support_embT_le (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    (embT (R := R) emb i j).support.card ≤ 3 := by
  dsimp only [embT]
  have := card_support_sub_le (embEx (R := R) emb i j + embEx emb j i) 1
  have := card_support_add_le (embEx (R := R) emb i j) (embEx emb j i)
  have := card_support_embEx_le (R := R) emb i j
  have := card_support_embEx_le (R := R) emb j i
  have := card_support_one_le_one (W := W) (R := R)
  omega

/-- Embedded 3-cycle monomial `x_{ab} x_{bc} x_{ca}`. -/
@[expose] noncomputable def embCyc (emb : Literal (OrderedPair n) → W) (a b c : Fin n) :
    MvPolynomial W R :=
  embEx emb a b * embEx emb b c * embEx emb c a

/-- `embCyc emb a b c` has total degree at most `3`. -/
theorem totalDegree_embCyc_le (emb : Literal (OrderedPair n) → W) (a b c : Fin n) :
    (embCyc (R := R) emb a b c).totalDegree ≤ 3 := by
  total_degree [embCyc, totalDegree_embEx_le]

/-- `embCyc emb a b c` is a single monomial (support size at most `1`). -/
theorem card_support_embCyc_le (emb : Literal (OrderedPair n) → W) {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (embCyc (R := R) emb a b c).support.card ≤ 1 := by
  rw [embCyc, mul_assoc]
  exact card_support_embEx_mul_le emb hab
    (card_support_embEx_mul_le emb hbc
      ((embEx_eq_X (R := R) emb hca).symm ▸ card_support_X_le_one _))

/-- Any oriented 3-cycle monomial belongs to `F` once `F` contains both orientations on all
strictly ordered triples `p < q < r`. -/
theorem embCyc_mem_of_ord {F : List (MvPolynomial W R)} (emb : Literal (OrderedPair n) → W)
    (hord : ∀ {p q r : Fin n}, p < q → q < r →
      embCyc (R := R) emb p q r ∈ F ∧ embCyc (R := R) emb p r q ∈ F)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    embCyc (R := R) emb a b c ∈ F := by
  have hrot : ∀ x y z : Fin n, embCyc (R := R) emb x y z = embCyc emb y z x := by
    intro x y z
    simp only [embCyc]
    ring
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
  rcases lt_or_gt_of_ne hca with h3 | h3
  · exact absurd (h1.trans h2) (not_lt.mpr h3.le)
  · exact (hord h1 h2).1
  · rw [hrot, hrot]
    exact (hord h3 h1).1
  · exact (hord h3 h2).2
  · rw [hrot]
    exact (hord h2 h3).1
  · rw [hrot]
    exact (hord h1 h3).2
  · rw [hrot, hrot]
    exact (hord h2 h1).2
  · exact absurd (h2.trans h1) (not_lt.mpr h3.le)

/-- Embedded triangle polynomial `Q(x; u, v) = x_{uv} x_{xu} + x_{vu} x_{xv} - x_{xu} x_{xv}`. -/
@[expose] noncomputable def embQ (emb : Literal (OrderedPair n) → W) (x u v : Fin n) :
    MvPolynomial W R :=
  embEx emb u v * embEx emb x u + embEx emb v u * embEx emb x v - embEx emb x u * embEx emb x v

/-- `embQ emb x u v` has total degree at most `2`. -/
theorem totalDegree_embQ_le (emb : Literal (OrderedPair n) → W) (x u v : Fin n) :
    (embQ (R := R) emb x u v).totalDegree ≤ 2 := by
  total_degree [embQ, totalDegree_embEx_le]

/-- `embQ emb x u v` has support size at most `3`. -/
theorem card_support_embQ_le (emb : Literal (OrderedPair n) → W) {x u v : Fin n}
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v) :
    (embQ (R := R) emb x u v).support.card ≤ 3 := by
  dsimp only [embQ]
  have := card_support_sub_le (embEx (R := R) emb u v * embEx emb x u +
    embEx emb v u * embEx emb x v) (embEx emb x u * embEx emb x v)
  have := card_support_add_le (embEx (R := R) emb u v * embEx emb x u)
    (embEx emb v u * embEx emb x v)
  have := card_support_embEx_mul_le (R := R) emb huv (card_support_embEx_le emb x u)
  have := card_support_embEx_mul_le (R := R) emb huv.symm (card_support_embEx_le emb x v)
  have := card_support_embEx_mul_le (R := R) emb hxu
    ((embEx_eq_X (R := R) emb hxv).symm ▸ card_support_X_le_one _)
  omega

/-- Embedded triple polynomial `S_{a,b,c} = 1 - x_{ab} x_{ac} - x_{ba} x_{bc} - x_{ca} x_{cb}`. -/
@[expose] noncomputable def embS3 (emb : Literal (OrderedPair n) → W) (a b c : Fin n) :
    MvPolynomial W R :=
  1 - embEx emb a b * embEx emb a c - embEx emb b a * embEx emb b c -
    embEx emb c a * embEx emb c b

/-- `embS3 emb a b c` has support size at most `4`. -/
private theorem card_support_embS3_le (emb : Literal (OrderedPair n) → W) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) :
    (embS3 (R := R) emb a b c).support.card ≤ 4 := by
  dsimp only [embS3]
  have h4 := card_support_sub4_le (1 : MvPolynomial W R) (embEx emb a b * embEx emb a c)
    (embEx emb b a * embEx emb b c) (embEx emb c a * embEx emb c b) 0
  have := card_support_one_le_one (W := W) (R := R)
  have := card_support_embEx_mul_le (R := R) emb hab (card_support_embEx_le emb a c)
  have := card_support_embEx_mul_le (R := R) emb hab.symm (card_support_embEx_le emb b c)
  have := card_support_embEx_mul_le (R := R) emb hac.symm (card_support_embEx_le emb c b)
  simp only [sub_zero, support_zero, Finset.card_empty] at h4
  omega

end EmbeddedPolynomials

/-! ### Bounded proof-extension combinators (`PCExt`) -/

section PCExtCombinators

variable {W R : Type*} [CommRing R]

/-- Specification that `ls` extends `ls₀` as a valid `PC.IsProof` from `F`, adding `len` lines,
at most `sz` monomials, and keeping degree at most `max (PC.degree ls₀) deg`. -/
@[expose] def PCExt (F ls₀ ls : List (MvPolynomial W R)) (len sz deg : ℕ) : Prop :=
  ls₀ ⊆ ls ∧ PC.IsProof F ls ∧ ls.length = ls₀.length + len ∧
    PC.size ls ≤ PC.size ls₀ + sz ∧ PC.degree ls ≤ max (PC.degree ls₀) deg

/-- Reflexive zero-line extension. -/
theorem PCExt.refl {F ls₀ : List (MvPolynomial W R)} (hls : PC.IsProof F ls₀) (deg : ℕ) :
    PCExt F ls₀ ls₀ 0 0 deg :=
  ⟨List.Subset.refl _, hls, rfl, by simp, le_max_left _ _⟩

/-- Append one valid proof line `p` with support size `≤ c` and degree `≤ deg`. -/
private theorem PCExt.cons {F ls₀ ls : List (MvPolynomial W R)} {len sz deg c : ℕ}
    (h : PCExt F ls₀ ls len sz deg) {p : MvPolynomial W R} (hp : PC.IsProof F (p :: ls))
    (hc : p.support.card ≤ c) (hd : p.totalDegree ≤ deg) :
    PCExt F ls₀ (p :: ls) (len + 1) (sz + c) deg :=
  ⟨List.Subset.trans h.1 (List.subset_cons_self _ _), hp, by simp [h.2.2.1]; omega,
    by rw [PC.size_cons]; have := h.2.2.2.1; omega,
    by rw [PC.degree_cons]; exact max_le (hd.trans (le_max_right _ _)) h.2.2.2.2⟩

/-- Download an axiom `p ∈ F` into a `PCExt`. -/
theorem PCExt.mem {F ls₀ ls : List (MvPolynomial W R)} {len sz deg c : ℕ}
    (h : PCExt F ls₀ ls len sz deg) {p : MvPolynomial W R} (hp : p ∈ F)
    (hc : p.support.card ≤ c) (hd : p.totalDegree ≤ deg) :
    PCExt F ls₀ (p :: ls) (len + 1) (sz + c) deg :=
  h.cons (h.2.1.mem hp) hc hd

/-- Negate a derived line `p ∈ ls` inside a `PCExt`. -/
private theorem PCExt.neg {F ls₀ ls : List (MvPolynomial W R)} {len sz deg c : ℕ}
    (h : PCExt F ls₀ ls len sz deg) {p : MvPolynomial W R} (hp : p ∈ ls)
    (hc : p.support.card ≤ c) (hd : p.totalDegree ≤ deg) :
    PCExt F ls₀ ((-p) :: ls) (len + 1) (sz + c) deg :=
  h.cons (isProof_neg_cons h.2.1 hp) (support_neg (p := p) ▸ hc) (totalDegree_neg (a := p) ▸ hd)

/-- Add two derived lines `p, q ∈ ls` inside a `PCExt`. -/
theorem PCExt.add {F ls₀ ls : List (MvPolynomial W R)} {len sz deg c : ℕ}
    (h : PCExt F ls₀ ls len sz deg) {p q : MvPolynomial W R} (hp : p ∈ ls) (hq : q ∈ ls)
    (hc : (p + q).support.card ≤ c) (hd : (p + q).totalDegree ≤ deg) :
    PCExt F ls₀ ((p + q) :: ls) (len + 1) (sz + c) deg :=
  h.cons (isProof_add_cons h.2.1 hp hq) hc hd

/-- Subtract two derived lines `p, q ∈ ls` inside a `PCExt`. -/
theorem PCExt.sub {F ls₀ ls : List (MvPolynomial W R)} {len sz deg c : ℕ}
    (h : PCExt F ls₀ ls len sz deg) {p q : MvPolynomial W R} (hp : p ∈ ls) (hq : q ∈ ls)
    (hc : (p - q).support.card ≤ c) (hd : (p - q).totalDegree ≤ deg) :
    PCExt F ls₀ ((p - q) :: ls) (len + 1) (sz + c) deg :=
  h.cons (isProof_sub_cons h.2.1 hp hq) hc hd

/-- Multiply a derived line `p ∈ ls` by a variable `X w` inside a `PCExt`. -/
theorem PCExt.mulX {F ls₀ ls : List (MvPolynomial W R)} {len sz deg c : ℕ}
    (h : PCExt F ls₀ ls len sz deg) (w : W) {p : MvPolynomial W R} (hp : p ∈ ls)
    (hc : p.support.card ≤ c) (hd : p.totalDegree + 1 ≤ deg) :
    PCExt F ls₀ ((X w * p) :: ls) (len + 1) (sz + c) deg :=
  h.cons (h.2.1.mulVar w hp) ((card_support_X_mul_le w p).trans hc)
    ((totalDegree_X_mul_le w p).trans hd)

/-- Multiply a derived line `p ∈ ls` by `embEx emb i j` (`i ≠ j`) inside a `PCExt`. -/
theorem PCExt.mulEmbEx {n : ℕ} {F ls₀ ls : List (MvPolynomial W R)} {len sz deg c : ℕ}
    (h : PCExt F ls₀ ls len sz deg) (emb : Literal (OrderedPair n) → W)
    {i j : Fin n} (hij : i ≠ j) {p : MvPolynomial W R} (hp : p ∈ ls)
    (hc : p.support.card ≤ c) (hd : p.totalDegree + 1 ≤ deg) :
    PCExt F ls₀ ((embEx (R := R) emb i j * p) :: ls) (len + 1) (sz + c) deg :=
  h.cons (isProof_embEx_mul_cons h.2.1 emb hij hp) (card_support_embEx_mul_le emb hij hc)
    ((totalDegree_embEx_mul_le emb hij le_rfl).trans hd)

/-- Derive `embEx emb a b * (embEx emb c d * embT emb u v)` in 2 lines, size `+ 6`, degree `≤ deg`
(`3 ≤ deg`). -/
private theorem PCExt.mulEmbEx2_embT {n : ℕ} {F ls₀ ls : List (MvPolynomial W R)} {len sz deg : ℕ}
    (h : PCExt F ls₀ ls len sz deg) (emb : Literal (OrderedPair n) → W)
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) (u v : Fin n)
    (ht : embT (R := R) emb u v ∈ ls₀) (hdeg : 3 ≤ deg) :
    PCExt F ls₀
      ((embEx (R := R) emb a b * (embEx emb c d * embT emb u v)) ::
        (embEx emb c d * embT emb u v) :: ls)
      (len + 2) (sz + 6) deg := by
  have h1 := h.mulEmbEx emb hcd (h.1 ht) (card_support_embT_le emb u v)
    (by have := totalDegree_embT_le (R := R) emb u v; omega)
  have h2 := h1.mulEmbEx emb hab List.mem_cons_self
    (card_support_embEx_mul_le emb hcd (card_support_embT_le emb u v))
    (by have := totalDegree_embEx_mul_le (R := R) emb hcd (totalDegree_embT_le emb u v); omega)
  simpa only [Nat.add_assoc] using h2

/-- Derive `-embT emb u v + embEx emb u v * pu + embEx emb v u * pv` in 5 lines and size
`+ (5 * c + 9)`, shared by the `LOP_n` and `E-LOP_n` inductive steps. -/
theorem PCExt.combineEmbT {n : ℕ} {F ls₀ ls : List (MvPolynomial W R)} {len sz deg c : ℕ}
    (h : PCExt F ls₀ ls len sz deg) (emb : Literal (OrderedPair n) → W)
    {u v : Fin n} (huv : u ≠ v) {pu pv : MvPolynomial W R}
    (ht : embT (R := R) emb u v ∈ ls) (hpu : pu ∈ ls) (hpv : pv ∈ ls)
    (hcu : pu.support.card ≤ c) (hcv : pv.support.card ≤ c)
    (hdu : pu.totalDegree + 1 ≤ deg) (hdv : pv.totalDegree + 1 ≤ deg) (hd1 : 1 ≤ deg) :
    PCExt F ls₀
      (((-embT (R := R) emb u v + embEx emb u v * pu) + embEx emb v u * pv) ::
        (embEx emb v u * pv) :: (-embT emb u v + embEx emb u v * pu) ::
        (embEx emb u v * pu) :: (-embT emb u v) :: ls)
      (len + 5) (sz + (5 * c + 9)) deg := by
  have h0 := h.neg ht (card_support_embT_le emb u v)
    ((totalDegree_embT_le (R := R) emb u v).trans hd1)
  have h1 := h0.mulEmbEx emb huv (List.mem_cons_of_mem _ hpu) hcu hdu
  have hc0 : (-embT (R := R) emb u v).support.card ≤ 3 :=
    support_neg (p := embT (R := R) emb u v) ▸ card_support_embT_le emb u v
  have hc1 : (embEx (R := R) emb u v * pu).support.card ≤ c := card_support_embEx_mul_le emb huv hcu
  have hc3 : (embEx (R := R) emb v u * pv).support.card ≤ c :=
    card_support_embEx_mul_le emb huv.symm hcv
  have hd0 : (-embT (R := R) emb u v).totalDegree ≤ deg :=
    (totalDegree_neg (a := embT (R := R) emb u v) ▸ totalDegree_embT_le emb u v).trans hd1
  have hd1' : (embEx (R := R) emb u v * pu).totalDegree ≤ deg :=
    (totalDegree_embEx_mul_le emb huv le_rfl).trans hdu
  have hd3' : (embEx (R := R) emb v u * pv).totalDegree ≤ deg :=
    (totalDegree_embEx_mul_le emb huv.symm le_rfl).trans hdv
  have h2 := h1.add (p := -embT emb u v) (q := embEx emb u v * pu)
    (by simp) List.mem_cons_self (c := c + 3)
    ((card_support_add_le _ _).trans (by omega)) (by total_degree)
  have h3 := h2.mulEmbEx emb huv.symm (by simp [hpv]) hcv hdv
  have hc2 : (-embT (R := R) emb u v + embEx emb u v * pu).support.card ≤ c + 3 :=
    (card_support_add_le _ _).trans (by omega)
  have hd2 : (-embT (R := R) emb u v + embEx emb u v * pu).totalDegree ≤ deg := by total_degree
  have h4 := h3.add (p := -embT emb u v + embEx emb u v * pu) (q := embEx emb v u * pv)
    (by simp) List.mem_cons_self (c := 2 * c + 3)
    ((card_support_add_le _ _).trans (by omega)) (by total_degree)
  exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1.trans (by omega), h4.2.2.2.2⟩

/-- Unpack a `PCExt` witnessing `p ∈ ls` into the standard existential proof-extension tuple. -/
theorem PCExt.toExists {F ls₀ ls : List (MvPolynomial W R)} {len sz deg : ℕ}
    (h : PCExt F ls₀ ls len sz deg) {p : MvPolynomial W R} (hp : p ∈ ls) :
    ∃ ls', ls₀ ⊆ ls' ∧ PC.IsProof F ls' ∧ p ∈ ls' ∧
      ls'.length = ls₀.length + len ∧
      PC.size ls' ≤ PC.size ls₀ + sz ∧
      PC.degree ls' ≤ max (PC.degree ls₀) deg :=
  ⟨ls, h.1, h.2.1, hp, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Iterate a constant-cost proof-extension step over all `a : Fin n` with `m ≤ a.val`, accumulating
the predicate `Q a` with total line budget `(n - m) * l`, size budget `(n - m) * c`, and degree cap
`max (PC.degree ls₀) d`. -/
theorem extend_for_finRange_ge {n m l c d : ℕ} {F : List (MvPolynomial W R)} (hm : m ≤ n)
    (Q : Fin n → List (MvPolynomial W R) → Prop)
    (hQ_mono : ∀ {a ls₁ ls₂}, ls₁ ⊆ ls₂ → Q a ls₁ → Q a ls₂)
    {ls₀ : List (MvPolynomial W R)} (hls₀ : PC.IsProof F ls₀)
    (hstep : ∀ (a : Fin n), m ≤ a.val → ∀ (ls : List (MvPolynomial W R)),
      ls₀ ⊆ ls → PC.IsProof F ls → PC.degree ls ≤ max (PC.degree ls₀) d →
      ∃ ls', ls ⊆ ls' ∧ PC.IsProof F ls' ∧ Q a ls' ∧
        ls'.length ≤ ls.length + l ∧
        PC.size ls' ≤ PC.size ls + c ∧
        PC.degree ls' ≤ max (PC.degree ls) d) :
    ∃ ls', ls₀ ⊆ ls' ∧ PC.IsProof F ls' ∧ (∀ a : Fin n, m ≤ a.val → Q a ls') ∧
      ls'.length ≤ ls₀.length + (n - m) * l ∧
      PC.size ls' ≤ PC.size ls₀ + (n - m) * c ∧
      PC.degree ls' ≤ max (PC.degree ls₀) d := by
  have hlist : ∀ (xs : List (Fin n)), (∀ a ∈ xs, m ≤ a.val) →
      ∃ ls', ls₀ ⊆ ls' ∧ PC.IsProof F ls' ∧ (∀ a ∈ xs, Q a ls') ∧
        ls'.length ≤ ls₀.length + xs.length * l ∧
        PC.size ls' ≤ PC.size ls₀ + xs.length * c ∧
        PC.degree ls' ≤ max (PC.degree ls₀) d := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨ls₀, List.Subset.refl _, hls₀, (fun _ h => by cases h), by simp, by simp,
        le_max_left _ _⟩
    | cons a xs ih =>
      intro hxs
      obtain ⟨ls₁, hsub₁, hpf₁, hm₁, hlen₁, hs₁, hd₁⟩ :=
        ih fun b hb => hxs b (List.mem_cons_of_mem _ hb)
      obtain ⟨ls₂, hsub₂, hpf₂, hm₂, hlen₂, hs₂, hd₂⟩ :=
        hstep a (hxs a List.mem_cons_self) ls₁ hsub₁ hpf₁ hd₁
      refine ⟨ls₂, List.Subset.trans hsub₁ hsub₂, hpf₂, fun b hb => ?_, ?_, ?_, by omega⟩
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact hm₂
        · exact hQ_mono hsub₂ (hm₁ b hb')
      · simp only [List.length_cons, Nat.add_mul, one_mul]
        omega
      · simp only [List.length_cons, Nat.add_mul, one_mul]
        omega
  let xs : List (Fin n) := (List.finRange n).filter fun a => decide (m ≤ a.val)
  obtain ⟨ls', hsub, hpf, hm', hlen, hs, hd⟩ := hlist xs
    fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2
  rw [length_filter_ge_finRange n m hm] at hlen hs
  exact ⟨ls', hsub, hpf, fun a ha => hm' a (by simp [xs, ha]), hlen, hs, hd⟩

end PCExtCombinators

/-! ### Shared degree-3 proof-extension steps -/

section ProofExtensions

variable {n : ℕ} {W R : Type*} [CommRing R]

/-- Counting bound `2 * |{(i, j) : Fin m × Fin n | i < j}| ≤ m * (2 * n - m)`. -/
private theorem two_mul_length_strictPairs_le (n : ℕ) :
    ∀ m : ℕ, m ≤ n →
      2 * ((List.finRange m).flatMap fun i =>
        ((List.finRange n).filter (fun j : Fin n => decide (i.val < j.val))).map
          fun j => (i, j)).length ≤ m * (2 * n - m) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ihm =>
    intro hmn
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, List.length_map]
    have hpref : (((List.finRange m).map Fin.castSucc).flatMap fun i =>
        ((List.finRange n).filter (fun j : Fin n => decide (i.val < j.val))).map
          fun j => (i, j)).length =
        ((List.finRange m).flatMap fun i =>
          ((List.finRange n).filter (fun j : Fin n => decide (i.val < j.val))).map
            fun j => (i, j)).length := by
      simp only [List.length_flatMap, List.map_map, Function.comp_def, Fin.val_castSucc,
        List.length_map]
    have hlast : ((List.finRange n).filter
        (fun j : Fin n => decide (m < j.val))).length = n - (m + 1) := by
      simpa only [Nat.lt_iff_add_one_le] using length_filter_ge_finRange n (m + 1) hmn
    have hih := ihm (by omega)
    rw [hpref, Fin.val_last, hlast, mul_add]
    have hsq : m * (2 * n - m) + 2 * (n - (m + 1)) + 1 = (m + 1) * (2 * n - (m + 1)) := by
      zify [show m ≤ 2 * n by omega, hmn, show m + 1 ≤ 2 * n by omega]
      ring
    omega

/-- Load all `C(n, 2)` complementarity axioms `embT emb i j` (`i < j`) in `≤ n ^ 2 / 2` lines,
size `≤ 2 * n ^ 2`, and degree `≤ 1`. -/
theorem extend_load_embT {F : List (MvPolynomial W R)} (emb : Literal (OrderedPair n) → W)
    (hmem : ∀ i j : Fin n, i ≠ j → embT (R := R) emb i j ∈ F) :
    ∃ ls₀, PC.IsProof F ls₀ ∧ (∀ i j : Fin n, i ≠ j → embT (R := R) emb i j ∈ ls₀) ∧
      ls₀.length ≤ n ^ 2 ∧ PC.size ls₀ ≤ 2 * n ^ 2 ∧ PC.degree ls₀ ≤ 1 := by
  let epairs : List (Fin n × Fin n) := (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (i < ·)).map fun j => (i, j)
  obtain ⟨ls₀, _, hpf₀, hm₀, hlen₀, hs₀, hd₀⟩ := extend_for_list
    (Q := fun (p : Fin n × Fin n) ls => p.1 < p.2 → embT (R := R) emb p.1 p.2 ∈ ls)
    (fun hsub h hlt => hsub (h hlt)) (fun _ => 3) (fun _ => 1) 1
    (fun p ls hls => by
      by_cases hlt : p.1 < p.2
      · have h := (PCExt.refl hls 1).mem (hmem p.1 p.2 hlt.ne)
          (card_support_embT_le emb p.1 p.2) (totalDegree_embT_le emb p.1 p.2)
        exact ⟨_, h.1, h.2.1, fun _ => List.mem_cons_self, by simp [h.2.2.1], h.2.2.2.1, h.2.2.2.2⟩
      · exact ⟨ls, List.Subset.refl _, hls, fun h => (hlt h).elim, by simp, by simp,
          le_max_left _ _⟩)
    epairs PC.IsProof.nil
  have hlen : 2 * epairs.length ≤ n ^ 2 := by
    have h1 := two_mul_length_strictPairs_le n n le_rfl
    have heq : epairs.length = ((List.finRange n).flatMap fun i =>
        ((List.finRange n).filter (fun j : Fin n => decide (i.val < j.val))).map
          fun j => (i, j)).length := by
      simp only [epairs, List.length_flatMap, List.length_map]
      rfl
    rw [heq]
    calc 2 * _ ≤ n * (2 * n - n) := h1
      _ = n ^ 2 := by rw [Nat.two_mul, Nat.add_sub_cancel, sq]
  simp only [List.length_nil, zero_add, PC.size_nil, PC.degree_nil, List.map_const',
    List.sum_replicate, smul_eq_mul, mul_one, Nat.zero_max] at hlen₀ hs₀ hd₀
  refine ⟨ls₀, hpf₀, fun i j hij => ?_, by omega, by omega, hd₀⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hm₀ (i, j) (by simp [epairs, hlt]) hlt
  · rw [embT_comm]
    exact hm₀ (j, i) (by simp [epairs, hlt]) hlt

/-- **Shared primitive `DeriveQ`:** derives `embQ emb x u v` in 12 lines, degree `≤ 3`, and
monomial size `≤ 38`. -/
theorem extend_embQ {F ls : List (MvPolynomial W R)} (hls : PC.IsProof F ls)
    (emb : Literal (OrderedPair n) → W) {x u v : Fin n}
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (ht_uv : embT (R := R) emb u v ∈ ls)
    (ht_xv : embT (R := R) emb x v ∈ ls)
    (ht_xu : embT (R := R) emb x u ∈ ls)
    (hc1 : embCyc (R := R) emb x u v ∈ F)
    (hc2 : embCyc (R := R) emb x v u ∈ F) :
    ∃ ls', ls ⊆ ls' ∧ PC.IsProof F ls' ∧ embQ (R := R) emb x u v ∈ ls' ∧
      ls'.length = ls.length + 12 ∧
      PC.size ls' ≤ PC.size ls + 38 ∧
      PC.degree ls' ≤ max (PC.degree ls) 3 := by
  let t1 := embCyc (R := R) emb x u v
  let t2 := embCyc (R := R) emb x v u
  let t3 := embEx (R := R) emb x u * (embEx emb x v * embT emb u v)
  let t4 := embEx (R := R) emb u v * (embEx emb x u * embT emb x v)
  let t5 := embEx (R := R) emb v u * (embEx emb x v * embT emb x u)
  let c1 := t1 + t2
  let c2 := c1 + t3
  let c3 := c2 - t4
  have hc4 : c3 - t5 = embQ (R := R) emb x u v := by
    simp only [c3, c2, c1, t5, t4, t3, t2, t1, embCyc, embT, embQ]
    ring
  have st1 : t1.support.card ≤ 1 := card_support_embCyc_le emb hxu huv hxv.symm
  have st2 : t2.support.card ≤ 1 := card_support_embCyc_le emb hxv huv.symm hxu.symm
  have st3 : t3.support.card ≤ 3 :=
    card_support_embEx_mul_le emb hxu
      (card_support_embEx_mul_le emb hxv (card_support_embT_le emb u v))
  have st4 : t4.support.card ≤ 3 :=
    card_support_embEx_mul_le emb huv
      (card_support_embEx_mul_le emb hxu (card_support_embT_le emb x v))
  have sc1 : c1.support.card ≤ 2 := (card_support_add_le t1 t2).trans (by omega)
  have sc2 : c2.support.card ≤ 5 := (card_support_add_le c1 t3).trans (by omega)
  have sc3 : c3.support.card ≤ 8 := (card_support_sub_le c2 t4).trans (by omega)
  have dt1 : t1.totalDegree ≤ 3 := totalDegree_embCyc_le emb x u v
  have dt2 : t2.totalDegree ≤ 3 := totalDegree_embCyc_le emb x v u
  have dt3 : t3.totalDegree ≤ 3 :=
    totalDegree_embEx_mul_le emb hxu
      (totalDegree_embEx_mul_le emb hxv (totalDegree_embT_le emb u v))
  have dt4 : t4.totalDegree ≤ 3 :=
    totalDegree_embEx_mul_le emb huv
      (totalDegree_embEx_mul_le emb hxu (totalDegree_embT_le emb x v))
  have dt5 : t5.totalDegree ≤ 3 :=
    totalDegree_embEx_mul_le emb huv.symm
      (totalDegree_embEx_mul_le emb hxv (totalDegree_embT_le emb x u))
  have e := (PCExt.refl hls 3)
    |>.mem hc1 st1 dt1
    |>.mem hc2 st2 dt2
    |>.mulEmbEx2_embT emb hxu hxv u v ht_uv le_rfl
    |>.mulEmbEx2_embT emb huv hxu x v ht_xv le_rfl
    |>.mulEmbEx2_embT emb huv.symm hxv x u ht_xu le_rfl
    |>.add (p := t1) (q := t2) (by simp [t1]) (by simp [t2]) sc1 (by total_degree)
    |>.add (p := c1) (q := t3) List.mem_cons_self (by simp [t3]) sc2 (by total_degree)
    |>.sub (p := c2) (q := t4) List.mem_cons_self (by simp [t4]) sc3 (by total_degree)
    |>.sub (p := c3) (q := t5) List.mem_cons_self (by simp [t5])
      (hc4 ▸ card_support_embQ_le emb hxu hxv huv)
      ((hc4 ▸ totalDegree_embQ_le (R := R) emb x u v).trans (by omega))
  exact e.toExists (hc4 ▸ List.mem_cons_self)

private theorem card_support_subEmbEx12_le (emb : Literal (OrderedPair n) → W)
    {p q r s : Fin n} (hpq : p ≠ q) (hrs : r ≠ s) (z w x y : Fin n) {g : MvPolynomial W R} {m : ℕ}
    (hgc : g.support.card ≤ m) :
    (g - embEx (R := R) emb p q * embT emb z w -
      embEx emb p q * (embEx emb r s * embT emb x y)).support.card ≤ m + 6 :=
  have := card_support_sub_le (g - embEx (R := R) emb p q * embT emb z w)
    (embEx emb p q * (embEx emb r s * embT emb x y))
  have := card_support_sub_le g (embEx (R := R) emb p q * embT emb z w)
  have := card_support_embEx_mul_le (R := R) emb hpq (card_support_embT_le emb z w)
  have := card_support_embEx_mul_le (R := R) emb hpq
    (card_support_embEx_mul_le emb hrs (card_support_embT_le emb x y))
  by omega

private theorem totalDegree_subEmbEx12_le (emb : Literal (OrderedPair n) → W)
    {p q r s : Fin n} (hpq : p ≠ q) (hrs : r ≠ s) (z w x y : Fin n) {g : MvPolynomial W R}
    (hgd : g.totalDegree ≤ 3) :
    (g - embEx (R := R) emb p q * embT emb z w -
      embEx emb p q * (embEx emb r s * embT emb x y)).totalDegree ≤ 3 :=
  have : (embEx (R := R) emb p q * embT emb z w).totalDegree ≤ 3 :=
    (totalDegree_embEx_mul_le emb hpq (totalDegree_embT_le emb z w)).trans (by omega)
  have : (embEx (R := R) emb p q * (embEx emb r s * embT emb x y)).totalDegree ≤ 3 :=
    totalDegree_embEx_mul_le emb hpq
      (totalDegree_embEx_mul_le emb hrs (totalDegree_embT_le emb x y))
  by total_degree

/-- Subtract `embEx emb p q * embT emb z w` and `embEx emb p q * (embEx emb r s * embT emb x y)`
from a line `g ∈ ls` in 5 lines, size `+ (2 * m + 18)`, degree `≤ 3`. -/
private theorem PCExt.subEmbEx12_embT {F ls₀ ls : List (MvPolynomial W R)} {len sz m : ℕ}
    (h : PCExt F ls₀ ls len sz 3) (emb : Literal (OrderedPair n) → W)
    {p q r s : Fin n} (hpq : p ≠ q) (hrs : r ≠ s) (z w x y : Fin n) {g : MvPolynomial W R}
    (hg : g ∈ ls) (ht1 : embT (R := R) emb z w ∈ ls₀) (ht2 : embT (R := R) emb x y ∈ ls₀)
    (hgc : g.support.card ≤ m) (hgd : g.totalDegree ≤ 3) :
    PCExt F ls₀
      ((g - embEx (R := R) emb p q * embT emb z w -
          embEx emb p q * (embEx emb r s * embT emb x y)) ::
        (embEx emb p q * (embEx emb r s * embT emb x y)) ::
        (embEx emb r s * embT emb x y) ::
        (g - embEx emb p q * embT emb z w) ::
        (embEx emb p q * embT emb z w) :: ls)
      (len + 5) (sz + (2 * m + 18)) 3 := by
  have c1 := card_support_embEx_mul_le (R := R) emb hpq (card_support_embT_le emb z w)
  have cs1 : (g - embEx (R := R) emb p q * embT emb z w).support.card ≤ m + 3 :=
    (card_support_sub_le g _).trans (by omega)
  have d1 : (embEx (R := R) emb p q * embT emb z w).totalDegree ≤ 3 :=
    (totalDegree_embEx_mul_le emb hpq (totalDegree_embT_le emb z w)).trans (by omega)
  have e := h
    |>.mulEmbEx emb hpq (h.1 ht1) (card_support_embT_le emb z w)
      (by have := totalDegree_embT_le (R := R) emb z w; omega)
    |>.sub (p := g) (q := embEx emb p q * embT emb z w)
      (List.mem_cons_of_mem _ hg) List.mem_cons_self cs1 (by total_degree)
    |>.mulEmbEx2_embT emb hpq hrs x y ht2 le_rfl
    |>.sub (p := g - embEx emb p q * embT emb z w)
      (q := embEx emb p q * (embEx emb r s * embT emb x y))
      (by simp) List.mem_cons_self
      (card_support_subEmbEx12_le emb hpq hrs z w x y hgc)
      (totalDegree_subEmbEx12_le emb hpq hrs z w x y hgd)
  exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1.trans (by omega), e.2.2.2.2⟩

/-- **Shared primitive `DeriveS3`:** derives `embS3 emb a b c` in 18 lines, degree `≤ 3`, and
monomial size `≤ 86`. -/
theorem extend_embS3 {F ls : List (MvPolynomial W R)} (hls : PC.IsProof F ls)
    (emb : Literal (OrderedPair n) → W) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht_ab : embT (R := R) emb a b ∈ ls)
    (ht_ac : embT (R := R) emb a c ∈ ls)
    (ht_bc : embT (R := R) emb b c ∈ ls)
    (hc1 : embCyc (R := R) emb a b c ∈ F)
    (hc2 : embCyc (R := R) emb a c b ∈ F) :
    ∃ ls', ls ⊆ ls' ∧ PC.IsProof F ls' ∧ embS3 (R := R) emb a b c ∈ ls' ∧
      ls'.length = ls.length + 18 ∧
      PC.size ls' ≤ PC.size ls + 86 ∧
      PC.degree ls' ≤ max (PC.degree ls) 3 := by
  let u0 := -embT (R := R) emb a b
  let s2 := u0 - embEx emb a b * embT emb a c -
    embEx emb a b * (embEx emb c a * embT emb b c)
  let s4 := s2 - embEx emb b a * embT emb b c -
    embEx emb b a * (embEx emb c b * embT emb a c)
  let m5 := embEx (R := R) emb c a * (embEx emb c b * embT emb a b)
  let s5 := s4 + m5
  let k1 := embCyc (R := R) emb a b c
  let s6 := s5 + k1
  let k2 := embCyc (R := R) emb a c b
  let s7 := s6 + k2
  have hs7 : s7 = embS3 (R := R) emb a b c := by
    simp only [s7, k2, s6, k1, s5, m5, s4, s2, u0, embT, embCyc, embS3]
    ring
  have cu0 : u0.support.card ≤ 3 :=
    support_neg (p := embT (R := R) emb a b) ▸ card_support_embT_le emb a b
  have du0 : u0.totalDegree ≤ 3 :=
    (totalDegree_neg (a := embT (R := R) emb a b) ▸ totalDegree_embT_le emb a b).trans (by omega)
  have cs2 : s2.support.card ≤ 9 := card_support_subEmbEx12_le emb hab hac.symm a c b c cu0
  have ds2 : s2.totalDegree ≤ 3 := totalDegree_subEmbEx12_le emb hab hac.symm a c b c du0
  have ds4 : s4.totalDegree ≤ 3 := totalDegree_subEmbEx12_le emb hab.symm hbc.symm b c a c ds2
  have dm5 : m5.totalDegree ≤ 3 :=
    totalDegree_embEx_mul_le emb hac.symm
      (totalDegree_embEx_mul_le emb hbc.symm (totalDegree_embT_le emb a b))
  have dk1 : k1.totalDegree ≤ 3 := totalDegree_embCyc_le emb a b c
  have dk2 : k2.totalDegree ≤ 3 := totalDegree_embCyc_le emb a c b
  have cs7 : s7.support.card ≤ 4 := hs7 ▸ card_support_embS3_le emb hab hac
  have ck1 : k1.support.card ≤ 1 := card_support_embCyc_le emb hab hbc hac.symm
  have ck2 : k2.support.card ≤ 1 := card_support_embCyc_le emb hac hbc.symm hab.symm
  have cs6 : s6.support.card ≤ 5 :=
    add_sub_cancel_right s6 k2 ▸ (card_support_sub_le s7 k2).trans (by omega)
  have cs5 : s5.support.card ≤ 6 :=
    add_sub_cancel_right s5 k1 ▸ (card_support_sub_le s6 k1).trans (by omega)
  have e := (PCExt.refl hls 3)
    |>.neg ht_ab (card_support_embT_le emb a b) ((totalDegree_embT_le emb a b).trans (by omega))
    |>.subEmbEx12_embT emb hab hac.symm a c b c List.mem_cons_self ht_ac ht_bc cu0 du0
    |>.subEmbEx12_embT emb hab.symm hbc.symm b c a c List.mem_cons_self ht_bc ht_ac cs2 ds2
    |>.mulEmbEx2_embT emb hac.symm hbc.symm a b ht_ab le_rfl
    |>.add (p := s4) (q := m5) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self cs5 (by total_degree)
    |>.mem hc1 ck1 dk1
    |>.add (p := s5) (q := k1) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      cs6 (by total_degree)
    |>.mem hc2 ck2 dk2
    |>.add (p := s6) (q := k2) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      cs7 (by total_degree)
  exact e.toExists (hs7 ▸ List.mem_cons_self)

/-- Shared final cancellation step: given `1 - (rem.map f).sum ∈ ls_c` where each `f i ∈ F` is a
single-monomial axiom of degree `≤ d`, derives `1` in `2 * rem.length` lines and size
`≤ rem.length * (rem.length + 2)`. -/
theorem extend_cancel_sum {α : Type*} {F : List (MvPolynomial W R)} {d : ℕ}
    (f : α → MvPolynomial W R) (hf_mem : ∀ a, f a ∈ F)
    (hf_card : ∀ a, (f a).support.card ≤ 1) (hf_deg : ∀ a, (f a).totalDegree ≤ d)
    (rem : List α) {ls_c : List (MvPolynomial W R)} (hpf_c : PC.IsProof F ls_c)
    (hm_c : (1 - (rem.map f).sum) ∈ ls_c) :
    ∃ ls', ls_c ⊆ ls' ∧ PC.IsProof F ls' ∧ (1 : MvPolynomial W R) ∈ ls' ∧
      ls'.length = ls_c.length + 2 * rem.length ∧
      PC.size ls' ≤ PC.size ls_c + rem.length * (rem.length + 2) ∧
      PC.degree ls' ≤ max (PC.degree ls_c) d := by
  induction rem generalizing ls_c with
  | nil =>
    exact ⟨ls_c, List.Subset.refl _, hpf_c, by simpa using hm_c, by simp, by simp, by omega⟩
  | cons a rem ih =>
    let nxt := (1 - ((a :: rem).map f).sum) + f a
    have hnxt_eq : nxt = 1 - (rem.map f).sum := by
      simp only [nxt, List.map_cons, List.sum_cons]
      ring
    have p1 : PC.IsProof F (f a :: ls_c) := hpf_c.mem (hf_mem a)
    have p2 : PC.IsProof F (nxt :: f a :: ls_c) :=
      isProof_add_cons p1 (List.mem_cons_of_mem _ hm_c) List.mem_cons_self
    have hsum_c : ((rem.map f).sum).support.card ≤ rem.length :=
      (card_support_listMap_sum_le f 1 rem fun b _ => hf_card b).trans (by rw [one_mul])
    have cnxt : nxt.support.card ≤ rem.length + 1 :=
      hnxt_eq ▸ (card_support_sub_le (1 : MvPolynomial W R) (rem.map f).sum).trans
        ((Nat.add_le_add (card_support_one_le_one (W := W) (R := R)) hsum_c).trans
          (Nat.add_comm 1 rem.length).le)
    have hsum_d : ((rem.map f).sum).totalDegree ≤ d :=
      totalDegree_listMap_sum_le f d rem fun b _ => hf_deg b
    have dnxt : nxt.totalDegree ≤ d := by
      rw [hnxt_eq]
      total_degree
    obtain ⟨ls', hsub', hpf', h1', hlen', hs', hd'⟩ := ih p2 (hnxt_eq ▸ List.mem_cons_self)
    refine ⟨ls', List.Subset.trans (fun y hy => by simp [hy]) hsub', hpf', h1', ?_, ?_, ?_⟩
    · simp only [List.length_cons] at hlen' ⊢
      omega
    · simp only [PC.size_cons, List.length_cons] at hs' ⊢
      have := hf_card a
      nlinarith
    · simp only [PC.degree_cons] at hd' ⊢
      have := hf_deg a
      omega

/-- Closed-form upper bound on the weighted sum of squares arising in `LOP_n` / `E-LOP_n` DAG
size accounting. -/
theorem sum_weighted_sq_le (n : ℕ) :
    12 * (∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k) * k ^ 2) ≤ n * (n + 1) ^ 2 * (n + 2) := by
  have hfull : ∀ m : ℕ,
      12 * (∑ k ∈ Finset.range (m + 1), (m + 1 - k) * k ^ 2) = m * (m + 1) ^ 2 * (m + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsq : 6 * (∑ k ∈ Finset.range (m + 2), k ^ 2) = (m + 1) * (m + 2) * (2 * m + 3) := by
        clear ih
        induction m with
        | zero => decide
        | succ r ihr => rw [Finset.sum_range_succ, mul_add, ihr]; ring
      have hstep : (∑ k ∈ Finset.range (m + 2), (m + 2 - k) * k ^ 2) =
          (∑ k ∈ Finset.range (m + 1), (m + 1 - k) * k ^ 2) +
            ∑ k ∈ Finset.range (m + 2), k ^ 2 := by
        rw [Finset.sum_range_succ (f := fun k => (m + 2 - k) * k ^ 2),
          Finset.sum_range_succ (f := fun k => k ^ 2), show m + 2 - (m + 1) = 1 by omega, one_mul,
          ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have := Finset.mem_range.mp hk
        rw [show m + 2 - k = (m + 1 - k) + 1 by omega, add_mul, one_mul]
      rw [hstep, mul_add, ih, show 12 * ∑ k ∈ Finset.range (m + 2), k ^ 2 =
        2 * (6 * ∑ k ∈ Finset.range (m + 2), k ^ 2) by ring, hsq]
      ring
  exact (Nat.mul_le_mul_left 12 (Finset.sum_le_sum_of_subset fun _ hk =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)).trans_eq (hfull n)

end ProofExtensions

end Cslib.Logic.PL.PC.BlockExclusion
