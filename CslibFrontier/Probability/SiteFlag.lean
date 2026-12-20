/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Flag
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Atom
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.FlagPairing
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Softplus
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierDilate
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierRank

/-!
# Site flags, pair masses and single-site dimensions

At a fixed site, a supplier at a lower bias adds no rank to the same supplier at a higher
bias. Successive intersections therefore give universally nested representatives of the
threshold atoms on any finite grid, with the same dimensions after intersection with any
test expression. This constructs the finite filtrations used for the site flags of
[OpenAI2026HamiltonianPermanent, Section 10.2].

## Main definitions

* `siteThreshold` intersects the first cuts at a site, starting with the whole space.
* `siteFlag` gives that filtration arbitrary increasing display levels.

## Main results

* `siteThreshold_le` proves nesting for every cut sequence.
* `AdditiveSupplierValue.dim_siteFlag_thr` computes the dimension at a positive threshold.
* `AdditiveSupplierValue.dim_siteFlag_inf` identifies a positive threshold in dimension
  after intersection with any test expression, for monotone cuts.
* `AdditiveSupplierValue.pairDim_siteFlag_eq_dim_inf` computes the joint upper tail.
  `AdditiveSupplierValue.pairDim_siteFlag_same_site` reduces it to one cut at a common site.
* `AdditiveSupplierValue.sum_pairMass_either_site` identifies the mass of the union of
  the two upper tails with the two-supplier rank.
* `AdditiveSupplierValue.dim_atom_of_root_price` gives the logistic marginal assuming the
  root price formula at nonnegative bias and a positive scale.
* `AdditiveSupplierValue.dim_atom_tip` gives the strict threshold law at the cone tip.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.SubspaceExpr

universe u

variable {K : Type u} [Field K] {Y : Type*}

/-- The threshold at index zero is unrestricted. Each later threshold also enforces
the site event at the corresponding grid point. -/
@[expose] def siteThreshold (y : Y) (a : ℕ → ℝ) : ℕ → PPExpr K (Y × ℝ) Unit
  | 0 => PPExpr.top
  | k + 1 => (siteThreshold y a k).inf (PPExpr.atom (y, -a (k + 1)))

/-- Successive cuts give nested subspaces, regardless of the order of the cuts. -/
theorem siteThreshold_le (y : Y) (a : ℕ → ℝ) {k l : ℕ} (hkl : k ≤ l) :
    (siteThreshold (K := K) y a l).Le (siteThreshold y a k) := by
  induction hkl with
  | refl => exact PPExpr.Le.refl _
  | step h ih =>
    refine PPExpr.Le.trans (T' := siteThreshold y a _) ?_ ih
    intro M _ _ S
    rw [siteThreshold, PPExpr.eval_inf]
    exact inf_le_left

private theorem siteThreshold_le_atom (y : Y) (a : ℕ → ℝ) (k : ℕ) :
    (siteThreshold (K := K) y a (k + 1)).Le (PPExpr.atom (y, -a (k + 1))) := by
  intro M _ _ S
  rw [siteThreshold, PPExpr.eval_inf]
  exact inf_le_right

/-- The cuts `a` define the filtration. The separate increasing `levels` give its displayed
values, so a cell may use a midpoint as its cut and an endpoint as its displayed value. -/
@[expose] def siteFlag (y : Y) (a : ℕ → ℝ) (n : ℕ) (levels : ℕ →o ℝ) : Flag K (Y × ℝ) where
  n := n + 1
  a i := levels i
  T i := siteThreshold y a i
  a_mono _ _ h := levels.monotone h
  T_anti _ _ h := siteThreshold_le y a h
  pos := Nat.zero_lt_succ _
  T_zero := PPExpr.Le.refl _

namespace AdditiveSupplierValue

open Cslib.SubspaceExpr.SupplierValue

variable [TopologicalSpace Y] {C : SiteCone Y} (V : AdditiveSupplierValue.{u, 0} K C)

/-- Taking the intersection with the higher-bias atom at the same site preserves dimension. -/
private theorem dim_inf_atom_of_bias_le (y : Y) {t u : ℝ} (htu : t ≤ u) :
    V.toDimCalculus.dim ((PPExpr.atom (y, u)).inf (PPExpr.atom (y, t))) =
      V.toDimCalculus.dim (PPExpr.atom (y, t)) := by
  let U := PPExpr.atom (K := K) (y, u)
  let T := PPExpr.atom (K := K) (y, t)
  have hsum : V.toDimCalculus.dim (U.add T) = V.toDimCalculus.dim U := by
    rw [V.dim_add_atom_atom, V.rank_add_lower (fun _ : Unit => ⊤) (fun _ => (y, t))
      (fun _ => (y, u)) (fun _ => ⟨rfl, htu⟩), V.dim_atom]
  have hmod := V.toDimCalculus.dim_add_add_dim_inf U T
  change V.toDimCalculus.dim (U.inf T) = V.toDimCalculus.dim T
  linarith

private theorem dim_siteThreshold_succ (y : Y) {a : ℕ → ℝ} (ha : Monotone a) (k : ℕ) :
    V.toDimCalculus.dim (siteThreshold y a (k + 1)) =
      V.toDimCalculus.dim (PPExpr.atom (y, -a (k + 1))) := by
  induction k with
  | zero =>
    refine V.toDimCalculus.dim_eq_of_eval_eq fun M _ _ S => ?_
    simp only [siteThreshold, PPExpr.eval_inf, PPExpr.eval_top, top_inf_eq]
  | succ k ih =>
    rw [siteThreshold, V.toDimCalculus.dim_inf_eq_of_le_of_dim_eq (siteThreshold_le_atom y a k) ih]
    exact V.dim_inf_atom_of_bias_le y (neg_le_neg (ha (Nat.le_succ _)))

/-- A positive threshold on a monotone grid has the dimension of the corresponding atom. -/
theorem dim_siteFlag_thr (y : Y) {a : ℕ → ℝ} (ha : Monotone a)
    {levels : ℕ →o ℝ} {k n : ℕ} (hk : k < n) :
    V.toDimCalculus.dim ((siteFlag y a n levels).thr (k + 1)) =
      V.toDimCalculus.dim (PPExpr.atom (y, -a (k + 1))) := by
  rw [Flag.thr_of_lt _ (Nat.succ_lt_succ hk)]
  exact V.dim_siteThreshold_succ y ha k

/-- Every positive-index threshold of the finite site flag agrees in all pair dimensions with
the atom at that grid point. In particular these representatives may be tested against
thresholds from another site or another grid. -/
theorem dim_siteFlag_inf (y : Y) {a : ℕ → ℝ} (ha : Monotone a)
    {levels : ℕ →o ℝ} {k n : ℕ} (hk : k < n)
    (Q : PPExpr K (Y × ℝ) Unit) :
    V.toDimCalculus.dim (((siteFlag y a n levels).thr (k + 1)).inf Q) =
      V.toDimCalculus.dim ((PPExpr.atom (y, -a (k + 1))).inf Q) := by
  rw [Flag.thr_of_lt _ (show k + 1 < n + 1 by omega)]
  exact V.toDimCalculus.dim_inf_eq_of_le_of_dim_eq (siteThreshold_le_atom y a k)
    (V.dim_siteThreshold_succ y ha k) Q

/-- The joint upper tail for two sites is the intersection dimension of the two raw atoms. -/
theorem pairDim_siteFlag_eq_dim_inf (y z : Y) {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    {u v : ℕ →o ℝ} {k l m n : ℕ} (hk : k < m) (hl : l < n) :
    (siteFlag y a m u).pairDim (siteFlag z b n v) V.toDimCalculus (k + 1) (l + 1) =
      V.toDimCalculus.dim ((PPExpr.atom (y, -a (k + 1))).inf (PPExpr.atom (z, -b (l + 1)))) := by
  rw [Flag.pairDim, V.dim_siteFlag_inf y ha hk, V.toDimCalculus.dim_inf_comm,
    V.dim_siteFlag_inf z hb hl, V.toDimCalculus.dim_inf_comm]

/-- The mass where either site exceeds its grid threshold is the two-supplier rank.
Thus the finite pair law directly samples the ranks in the value recovery formula (10.1). -/
theorem sum_pairMass_either_site (y z : Y) {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    {u v : ℕ →o ℝ} {k l m n : ℕ} (hk : k < m) (hl : l < n) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (n + 1) =>
      k + 1 ≤ (p.1 : ℕ) ∨ l + 1 ≤ (p.2 : ℕ)),
        (siteFlag y a m u).pairMass (siteFlag z b n v) V.toDimCalculus p.1 p.2 =
        V.rank (Sum.elim (fun _ : Unit => (⊤ : Submodule K (Unit → K))) (fun _ : Unit => ⊤))
          (Sum.elim (fun _ => (y, -a (k + 1))) (fun _ => (z, -b (l + 1)))) := by
  let F := siteFlag (K := K) y a m u
  let G := siteFlag (K := K) z b n v
  let R := F.rowSet G (k + 1)
  let S := F.colSet G (l + 1)
  have hR := Flag.isUpperSet_rows (F := F) (G := G) (k + 1)
  have hS := Flag.isUpperSet_cols (F := F) (G := G) (l + 1)
  have hgrid : F.gridDim G V.toDimCalculus (R ∪ S) =
      V.toDimCalculus.dim ((F.thr (k + 1)).add (G.thr (l + 1))) :=
    V.toDimCalculus.dim_eq_of_eval_eq fun M _ _ sub => by
      unfold R S Flag.rowSet Flag.colSet
      rw [Flag.eval_gridExpr_union hR hS, Flag.eval_gridExpr_rows (k + 1),
        Flag.eval_gridExpr_cols (l + 1), PPExpr.eval_add]
  have hu : IsUpperSet (↑(R ∪ S) : Set (Fin F.n × Fin G.n)) := by
    rw [Finset.coe_union]
    exact hR.union hS
  rw [Finset.filter_or]
  change ∑ p ∈ R ∪ S, F.pairMass G V.toDimCalculus p.1 p.2 = _
  rw [Flag.sum_pairMass_of_isUpperSet _ hu, hgrid, ← V.dim_add_atom_atom]
  have hF := V.dim_siteFlag_thr y ha (levels := u) hk
  have hG := V.dim_siteFlag_thr z hb (levels := v) hl
  have hFG := V.pairDim_siteFlag_eq_dim_inf (u := u) (v := v) y z ha hb hk hl
  change V.toDimCalculus.dim ((F.thr (k + 1)).inf (G.thr (l + 1))) = _ at hFG
  linarith [V.toDimCalculus.dim_add_add_dim_inf (F.thr (k + 1)) (G.thr (l + 1)),
    V.toDimCalculus.dim_add_add_dim_inf (PPExpr.atom (y, -a (k + 1))) (PPExpr.atom (z, -b (l + 1)))]

/-- On two grids at one site, the joint upper tail is the upper tail at the larger threshold. -/
theorem pairDim_siteFlag_same_site (y : Y) {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    {u v : ℕ →o ℝ} {k l m n : ℕ} (hk : k < m) (hl : l < n) :
    (siteFlag y a m u).pairDim (siteFlag y b n v) V.toDimCalculus (k + 1) (l + 1) =
      V.toDimCalculus.dim (PPExpr.atom (y, -max (a (k + 1)) (b (l + 1)))) := by
  rw [V.pairDim_siteFlag_eq_dim_inf y y ha hb hk hl]
  rcases le_total (a (k + 1)) (b (l + 1)) with h | h
  · rw [max_eq_right h, V.dim_inf_atom_of_bias_le y (neg_le_neg h)]
  · rw [max_eq_left h, V.toDimCalculus.dim_inf_comm, V.dim_inf_atom_of_bias_le y (neg_le_neg h)]

/-- The single-site perfect-pairing price gives the logistic upper tail by a one-sided
derivative in the root bias. The price formula uses a positive scale `r`. -/
theorem dim_atom_of_root_price (y : Y) (t : ℝ) {r : ℝ} (hr : 0 < r)
    (hprice : ∀ s, 0 ≤ s → V.rootVal (fun _ : Unit => (⊤ : Submodule K (Unit → K)))
      (fun _ => (y, t)) s = s + r * Real.log (1 + Real.exp ((t - s) / r))) :
    V.toDimCalculus.dim (PPExpr.atom (y, t)) = Real.sigmoid (t / r) := by
  let f := fun s : ℝ => (t - s) / r
  have hf : HasDerivAt f (-1 / r) 0 := by
    simpa [f] using ((hasDerivAt_id (0 : ℝ)).const_sub t).div_const r
  have he := (Real.hasDerivAt_softplus (f 0)).comp (0 : ℝ) hf
  have hd := (hasDerivAt_id (0 : ℝ)).add (he.const_mul r)
  change HasDerivAt (fun s => s + r * Real.log (1 + Real.exp ((t - s) / r))) _ 0 at hd
  rw [V.dim_atom, rank,
    derivWithin_congr (s := Set.Ioi 0) (fun s hs => hprice s hs.le) (hprice 0 le_rfl),
    hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0),
    Module.finrank_fintype_fun_eq_card, Fintype.card_unit, Nat.cast_one]
  simp only [f, sub_zero]
  field_simp
  ring

/-- At the tip the site law is concentrated at zero, including the strict threshold at zero. -/
theorem dim_atom_tip (t : ℝ) :
    V.toDimCalculus.dim (PPExpr.atom (C.tip, t)) = if 0 < t then 1 else 0 := by
  let A := fun _ : Unit => (⊤ : Submodule K (Unit → K))
  have hA : ⨆ i, A i = ⊤ := iSup_const
  have hdim : Module.finrank K (Unit → K) = 1 := by simp
  rw [V.dim_atom]
  change V.rank A _ = _
  by_cases ht : 0 < t
  · rw [ite_eq_left ht, V.rank_tip_of_spans A ht hA, hdim, Nat.cast_one]
  · have hv (s : ℝ) (hs : 0 ≤ s) : V.rootVal A (fun _ => (C.tip, t)) s = s := by
      rw [rootVal]
      have hswap := V.val_congr (Sum.elim A A)
        (Sum.elim (fun _ => (C.tip, t)) fun _ => (C.tip, s)) (Sum.elim A A)
        (Sum.elim (fun _ => (C.tip, s)) fun _ => (C.tip, t))
        (fun ℓ => by simp only [labSum_sumElim, sup_comm])
      rw [hswap, V.val_add_redundant A _ hA ⊤ C.tip ((le_of_not_gt ht).trans hs)
        (le_labSum A (fun _ => (C.tip, s)) ()), V.val_root, hdim, Nat.cast_one, mul_one]
    rw [ite_eq_right ht, rank, derivWithin_congr (f := id) (s := Set.Ioi 0)
      (fun s hs => hv s hs.le) (hv 0 le_rfl),
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0), hdim]
    norm_num

end AdditiveSupplierValue

end Cslib.SubspaceExpr
