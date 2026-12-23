/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import CslibFrontier.Algorithms.Lean.Query.Submodular.ValueQuery
public import CslibFrontier.Algorithms.Lean.Query.SumQuery
public import CslibFrontier.Probability.PMF.Coin
public import Cslib.Algorithms.Lean.Query.Bounds
public import Cslib.Foundations.Control.Monad.IsMonadHom
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.LinarithCast

/-!
# Double Greedy for Unconstrained Non-Monotone Submodular Maximization

This module formalizes the deterministic (`1/3`-approximation) and randomized (`1/2`-approximation
in expectation) Double Greedy algorithms of Buchbinder, Feldman, Naor, and Schwartz
([BuchbinderFeldmanNaorSchwartz2015], Theorems 1.1–1.2 and 2.3, Algorithms 1–2) for maximizing a
**non-monotone**, nonnegative submodular set function `f : Finset α → β` over a finite ground list
`xs : List α`.

## Algorithm design, query model, and source mapping

Starting from `X₀ = ∅` and `Y₀ = U` (`U = xs.eraseDups.toFinset`), the algorithm sweeps once over
the `n = xs.toFinset.card` distinct ground elements `e₁, …, eₙ`:
1. At element `e`, let `a = f (insert e X) - f X` and `b = f (Y.erase e) - f Y` (`0 ≤ a + b` by
   submodularity; [BuchbinderFeldmanNaorSchwartz2015], Lemma 2.1, p. 1387).
2. **Deterministic Double Greedy (`doubleGreedyDet`; Algorithm 1, §2, p. 1387):** inserts `e` into
   `X` when `b ≤ a`, and erases `e` from `Y` otherwise. Works over any linearly ordered additive
   group (`ℤ`, `ℚ`, `ℝ`).
3. **Randomized Double Greedy (`doubleGreedyRand`; Algorithm 2, §3, p. 1390):** over `ℝ`, sets
   `a' = max a 0`, `b' = max b 0`, and inserts `e` into `X` with exact real probability
   `p = a' / (a' + b')` (`1` when `a' + b' = 0`, matching footnote `*` on p. 1390) via
   `Cslib.Probability.PMF.coin`, erasing `e` from `Y` otherwise.
4. **Exact `2n` value-oracle query count (§1.1, p. 1386):** the monadic loops cache `(f X, f Y)`
   and exploit the last-element identity `insert eₙ X = Y`, `Y.erase eₙ = X` so the final element
   needs no new oracle calls. Both `doubleGreedyDetQuery` and `doubleGreedyRandQuery` make
   **exactly** `2 * xs.toFinset.card` value-oracle queries on every oracle and every sample path
   (with `doubleGreedyRandQuery` charging `xs.toFinset.card` element-indexed independent coin flips
   `CoinQuery α` separately via `SumQuery`, so sample-path evaluation and query counts quantify over
   arbitrary independent per-element Bernoulli outcomes even when distinct steps share the same
   bias).
   *Scope note:* [BuchbinderFeldmanNaorSchwartz2015] Theorems 1.1–1.2 define linear time on p. 1386
   as `O(n)` value-oracle queries and `O(n)` other operations; this module formalizes the
   approximation guarantees (under the weaker boundary nonnegativity hypotheses `0 ≤ f ∅` and
   `0 ≤ f xs.toFinset` rather than global `f ≥ 0`) and exact `2n` value-oracle query bounds in
   `Cslib.FreeM`, without claiming a Word-RAM or Turing-machine bound for non-oracle operations.

## Main definitions

* `Cslib.Algorithms.Lean.Submodular.doubleGreedyDet`, `doubleGreedyDetM`: pure and monadic
  deterministic Double Greedy algorithms (Algorithm 1).
* `Cslib.Algorithms.Lean.Submodular.doubleGreedyRandM`, `doubleGreedyRand`: monadic randomized
  Double Greedy and its `PMF (Finset α)` law (Algorithm 2).
* `Cslib.Query.doubleGreedyDetQuery`, `Cslib.Query.CoinQuery`, `Cslib.Query.CoinQuery.oracleOf`,
  `Cslib.Query.doubleGreedyRandQuery`, `Cslib.Query.doubleGreedyRandHandler`: `FreeM` oracle
  programs (with element-indexed coin flips `CoinQuery α`) and `PMF` interpreter for exact
  value-query and coin-flip counting.

## Main results

* `doubleGreedyDet_subset_toFinset`, `add_add_le_three_nsmul_doubleGreedyDet`,
  `le_three_nsmul_doubleGreedyDet`, `div_three_le_doubleGreedyDet`: deterministic `1/3`
  approximation (`f OPT + f ∅ + f U ≤ 3 • f (doubleGreedyDet f xs)` without monotonicity;
  [BuchbinderFeldmanNaorSchwartz2015], §2 Lemma 2.2 and Proof of Theorem 1.1, pp. 1387–1388).
* `doubleGreedyRand_support_subset`, `doubleGreedyRand_apply_toReal`,
  `two_mul_add_add_le_four_mul_expected_doubleGreedyRand`, `div_two_le_expected_doubleGreedyRand`:
  randomized `1/2` approximation in expectation (`2 * f OPT + f ∅ + f U ≤ 4 * E[f(S)]` without
  monotonicity; [BuchbinderFeldmanNaorSchwartz2015], §3 Lemma 3.1 and Proof of Theorem 1.2,
  pp. 1389–1392) and exact conditional-Bernoulli product formula for the distribution law.
* `eval_doubleGreedyDetQuery`, `countQueries_doubleGreedyDetQuery_eq`,
  `doubleGreedyDetQuery_upperBound`: exact `2 * xs.toFinset.card` deterministic value-query count.
* `liftM_doubleGreedyRandQuery`, `eval_doubleGreedyRandQuery_combine`,
  `countInl_doubleGreedyRandQuery_eq`, `countInr_doubleGreedyRandQuery_eq`: distributional
  soundness, arbitrary per-element sample-path realization, and exact `2 * xs.toFinset.card`
  per-sample-path value-query count (and `xs.toFinset.card` indexed coin flips) for randomized
  Double Greedy.
* `exists_tight_doubleGreedyDet`, `exists_doubleGreedyRand_beats_det_and_third`: asymptotic
  `1/3` tightness of deterministic Double Greedy ([BuchbinderFeldmanNaorSchwartz2015], §2.1
  Theorem 2.3, pp. 1388–1389, realized by a 3-vertex weighted digraph) and a concrete non-monotone
  directed-cut witness where randomized Double Greedy strictly beats both `1/3` and deterministic
  Double Greedy (achieving exact expected value `11 / 3` vs optimum `5` and deterministic `2`).

## References

* [BuchbinderFeldmanNaorSchwartz2015] Niv Buchbinder, Moran Feldman, Joseph (Seffi) Naor, and
  Roy Schwartz, *A Tight Linear Time (1/2)-Approximation for Unconstrained Submodular
  Maximization*, SIAM J. Comput. 44(5), 1384–1402, 2015 (Theorems 1.1–1.2, p. 1385; oracle-query
  model, §1.1, p. 1386; Algorithm 1 and Lemmas 2.1–2.2, §2, pp. 1387–1388; Theorem 2.3, §2.1,
  pp. 1388–1389; Algorithm 2 and Lemma 3.1, §3, pp. 1389–1392).
-/

public section

open Cslib (IsMonadHom)
open Cslib.Probability.PMF
  (coin coin_apply_toReal monad_pure_eq_pure monad_bind_eq_bind tsum_pure_toReal_mul)
open scoped unitInterval

namespace Cslib.Algorithms.Lean.Submodular

/-! ## Shared `Finset` and submodularity step invariants -/

section Invariants

variable {α : Type*} [DecidableEq α]

/-- Loop invariant shared by all Double Greedy passes: `X ⊆ Y`, `Y \ X = es.toFinset`, and
`es.Nodup`. -/
private structure LoopInv (X Y : Finset α) (es : List α) : Prop where
  sub : X ⊆ Y
  sdiff : Y \ X = es.toFinset
  nodup : es.Nodup

private theorem LoopInv.init (xs : List α) : LoopInv ∅ xs.toFinset xs.eraseDups :=
  ⟨Finset.empty_subset _, by simp [List.toFinset_eraseDups], List.nodup_eraseDups⟩

private theorem LoopInv.eq_of_nil {X Y : Finset α} (h : LoopInv X Y []) : Y = X :=
  Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (by simpa using h.sdiff)) h.sub

private theorem LoopInv.mem_sdiff {X Y : Finset α} {e : α} {es : List α}
    (h : LoopInv X Y (e :: es)) : e ∉ X ∧ e ∈ Y :=
  let ⟨heY, heX⟩ := Finset.mem_sdiff.mp (h.sdiff.symm ▸ List.mem_toFinset.mpr List.mem_cons_self)
  ⟨heX, heY⟩

private theorem LoopInv.insert_and_erase_singleton {X Y : Finset α} {e : α}
    (h : LoopInv X Y [e]) : insert e X = Y ∧ Y.erase e = X := by
  have hs : Y \ X = {e} := by simpa using h.sdiff
  exact ⟨by rw [← Finset.singleton_union, ← hs, Finset.sdiff_union_of_subset h.sub],
    by rw [← Finset.sdiff_singleton_eq_erase, ← hs, Finset.sdiff_sdiff_eq_self h.sub]⟩

private theorem LoopInv.step_insert {X Y : Finset α} {e : α} {es : List α}
    (h : LoopInv X Y (e :: es)) : LoopInv (insert e X) Y es :=
  ⟨Finset.insert_subset h.mem_sdiff.2 h.sub, by
    rw [Finset.sdiff_insert, h.sdiff, List.toFinset_cons,
      Finset.erase_insert (by simp [(List.nodup_cons.mp h.nodup).1])],
    (List.nodup_cons.mp h.nodup).2⟩

private theorem LoopInv.step_erase {X Y : Finset α} {e : α} {es : List α}
    (h : LoopInv X Y (e :: es)) : LoopInv X (Y.erase e) es :=
  ⟨Finset.subset_erase.mpr ⟨h.sub, h.mem_sdiff.1⟩, by
    rw [← Finset.sdiff_singleton_eq_erase, sdiff_right_comm, h.sdiff,
      Finset.sdiff_singleton_eq_erase, List.toFinset_cons,
      Finset.erase_insert (by simp [(List.nodup_cons.mp h.nodup).1])],
    (List.nodup_cons.mp h.nodup).2⟩

variable {β : Type*} [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]

/-- Submodularity implies `0 ≤ a + b` at every Double Greedy step, where
`a = f (insert e X) - f X` and `b = f (Y.erase e) - f Y`. -/
private theorem add_gains_nonneg {f : Finset α → β} (hf : IsSubmodular f)
    {X Y : Finset α} {e : α} (hXY : X ⊆ Y) (heX : e ∉ X) (heY : e ∈ Y) :
    0 ≤ (f (insert e X) - f X) + (f (Y.erase e) - f Y) := by
  have hmg := hf.marginalGain_le e (Finset.subset_erase.mpr ⟨hXY, heX⟩) (Finset.notMem_erase e Y)
  simp only [marginalGain, Finset.insert_erase heY] at hmg
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using sub_nonneg.mpr hmg

/-- At each Double Greedy step (`e ∈ Y \ X`), one of the two branches leaves
`OPT_cur = (OPT ∪ X) ∩ Y` unchanged and the other drops `f` by at most the opposite gain. -/
private theorem opt_step_drop {f : Finset α → β} (hf : IsSubmodular f)
    {OPT X Y : Finset α} {e : α} (hXY : X ⊆ Y) (heX : e ∉ X) (heY : e ∈ Y) :
    ((OPT ∪ insert e X) ∩ Y = (OPT ∪ X) ∩ Y ∧
        f ((OPT ∪ X) ∩ Y) - f ((OPT ∪ X) ∩ Y.erase e) ≤ f (insert e X) - f X) ∨
      ((OPT ∪ X) ∩ Y.erase e = (OPT ∪ X) ∩ Y ∧
        f ((OPT ∪ X) ∩ Y) - f ((OPT ∪ insert e X) ∩ Y) ≤ f (Y.erase e) - f Y) := by
  by_cases heOPT : e ∈ OPT
  · exact .inl ⟨by rw [Finset.union_insert, ← Finset.insert_union, Finset.insert_eq_of_mem heOPT],
      by
        simpa only [Finset.inter_erase, marginalGain, Finset.insert_erase
          (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ heOPT, heY⟩)] using
          hf.marginalGain_le (B := ((OPT ∪ X) ∩ Y).erase e) e
            (Finset.subset_erase.mpr ⟨Finset.subset_inter Finset.subset_union_right hXY, heX⟩)
            (Finset.notMem_erase e _)⟩
  · exact .inr ⟨by rw [Finset.inter_erase, Finset.erase_eq_of_notMem (by simp [heOPT, heX])], by
      simpa only [Finset.union_insert, Finset.insert_inter_of_mem heY, marginalGain,
        Finset.insert_erase heY, neg_sub] using neg_le_neg (hf.marginalGain_le (A := (OPT ∪ X) ∩ Y)
        e (Finset.subset_erase.mpr ⟨Finset.inter_subset_right, by simp [heOPT, heX]⟩)
        (Finset.notMem_erase e Y))⟩

end Invariants

/-! ## Generic cached monadic Double Greedy loop -/

section GenericLoop

/-- Monadic cached Double Greedy loop parameterized by value-oracle callback `evalSet` and
step-decision callback `choose e a b`, issuing `2` oracle calls per non-final element and `0` on the
final element via `insert e X = Y`, `Y.erase e = X`. -/
private def doubleGreedyLoopM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α] [Sub β]
    (evalSet : Finset α → m β) (choose : α → β → β → m Bool)
    (X Y : Finset α) (valX valY : β) : List α → m (Finset α)
  | [] => return X
  | [e] => do
    let take ← choose e (valY - valX) (valX - valY)
    return if take then insert e X else X
  | e :: e' :: es => do
    let vX' ← evalSet (insert e X)
    let vY' ← evalSet (Y.erase e)
    let take ← choose e (vX' - valX) (vY' - valY)
    if take then
      doubleGreedyLoopM evalSet choose (insert e X) Y vX' valY (e' :: es)
    else
      doubleGreedyLoopM evalSet choose X (Y.erase e) valX vY' (e' :: es)

/-- Generic cached monadic Double Greedy entry point on `xs.eraseDups`. -/
private def doubleGreedyRunM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α] [Sub β]
    (evalSet : Finset α → m β) (choose : α → β → β → m Bool) (xs : List α) : m (Finset α) :=
  match xs.eraseDups with
  | [] => return ∅
  | e :: es => do
    let U := (e :: es).toFinset
    let vX ← evalSet ∅
    let vY ← evalSet U
    doubleGreedyLoopM evalSet choose ∅ U vX vY (e :: es)

/-- Uncached monadic Double Greedy loop used as the analysis specification. -/
private def doubleGreedyRawM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α] [Sub β]
    (f : Finset α → β) (choose : α → β → β → m Bool) :
    Finset α → Finset α → List α → m (Finset α)
  | X, _, [] => return X
  | X, Y, e :: es => do
    let take ← choose e (f (insert e X) - f X) (f (Y.erase e) - f Y)
    if take then
      doubleGreedyRawM f choose (insert e X) Y es
    else
      doubleGreedyRawM f choose X (Y.erase e) es

variable {α β : Type} [DecidableEq α] [Sub β] {m n : Type → Type*} [Monad m] [Monad n]

private theorem map_doubleGreedyLoopM {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (choose : α → β → β → m Bool)
    (X Y : Finset α) (valX valY : β) (es : List α) :
    φ (doubleGreedyLoopM evalSet choose X Y valX valY es) =
      doubleGreedyLoopM (fun T => φ (evalSet T)) (fun e a b => φ (choose e a b))
        X Y valX valY es := by
  match es with
  | [] => exact hφ.map_pure _
  | [e] => simp [doubleGreedyLoopM, hφ.map_pure, hφ.map_bind]
  | e :: e' :: es =>
    simp [doubleGreedyLoopM, hφ.map_bind, apply_ite φ,
      map_doubleGreedyLoopM hφ evalSet choose _ _ _ _ (e' :: es)]

private theorem map_doubleGreedyRunM {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (choose : α → β → β → m Bool) (xs : List α) :
    φ (doubleGreedyRunM evalSet choose xs) =
      doubleGreedyRunM (fun T => φ (evalSet T)) (fun e a b => φ (choose e a b)) xs := by
  unfold doubleGreedyRunM
  cases xs.eraseDups <;> simp [hφ.map_pure, hφ.map_bind, map_doubleGreedyLoopM hφ]

private theorem doubleGreedyLoopM_eq_raw [LawfulMonad m] (f : Finset α → β)
    (choose : α → β → β → m Bool) (X Y : Finset α) (es : List α) (h : LoopInv X Y es) :
    doubleGreedyLoopM (fun S => pure (f S)) choose X Y (f X) (f Y) es =
      doubleGreedyRawM f choose X Y es := by
  match es with
  | [] => rfl
  | [e] =>
    simp only [doubleGreedyLoopM, doubleGreedyRawM, h.insert_and_erase_singleton]
    exact congrArg _ (funext fun | false => rfl | true => rfl)
  | e :: e' :: rest =>
    simp only [doubleGreedyLoopM, doubleGreedyRawM, pure_bind]
    exact congrArg _ (funext fun
      | false => doubleGreedyLoopM_eq_raw f choose X (Y.erase e) (e' :: rest) h.step_erase
      | true => doubleGreedyLoopM_eq_raw f choose (insert e X) Y (e' :: rest) h.step_insert)

private theorem doubleGreedyRunM_eq_raw [LawfulMonad m] (f : Finset α → β)
    (choose : α → β → β → m Bool) (xs : List α) :
    doubleGreedyRunM (fun S => pure (f S)) choose xs =
      doubleGreedyRawM f choose ∅ xs.toFinset xs.eraseDups := by
  unfold doubleGreedyRunM
  rcases h : xs.eraseDups with _ | ⟨e, es⟩
  · rfl
  · simpa only [pure_bind,
      show (e :: es).toFinset = xs.toFinset by rw [← h, List.toFinset_eraseDups]] using
      doubleGreedyLoopM_eq_raw f choose ∅ xs.toFinset (e :: es) (h ▸ LoopInv.init xs)

end GenericLoop

/-! ## Deterministic Double Greedy (`1/3`-approximation) -/

section Deterministic

private def doubleGreedyDetRaw {α β : Type*} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
    (f : Finset α → β) : Finset α → Finset α → List α → Finset α
  | X, _, [] => X
  | X, Y, e :: es =>
    let a := f (insert e X) - f X
    let b := f (Y.erase e) - f Y
    if b ≤ a then
      doubleGreedyDetRaw f (insert e X) Y es
    else
      doubleGreedyDetRaw f X (Y.erase e) es

/-- Pure deterministic Double Greedy algorithm ([BuchbinderFeldmanNaorSchwartz2015]) on ground
list `xs`. -/
def doubleGreedyDet {α β : Type*} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
    (f : Finset α → β) (xs : List α) : Finset α :=
  doubleGreedyDetRaw f ∅ xs.toFinset xs.eraseDups

@[simp] theorem doubleGreedyDet_nil {α β : Type*} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
    (f : Finset α → β) : doubleGreedyDet f [] = ∅ := by
  simp [doubleGreedyDet, doubleGreedyDetRaw]

/-- Monadic deterministic Double Greedy algorithm with value-oracle callback `evalSet`. -/
def doubleGreedyDetM {α β : Type} {m : Type → Type*} [Monad m] [DecidableEq α]
    [Sub β] [LE β] [DecidableLE β]
    (evalSet : Finset α → m β) (xs : List α) : m (Finset α) :=
  doubleGreedyRunM evalSet (fun _ a b => return decide (b ≤ a)) xs

/-! ### Monad homomorphism and `pure`/`Id.run` bridges -/

section DetBridges

variable {α β : Type} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
  {m n : Type → Type*} [Monad m] [Monad n]

private theorem doubleGreedyRawM_det [LawfulMonad m] (f : Finset α → β)
    (X Y : Finset α) (es : List α) :
    doubleGreedyRawM f (fun _ a b => (pure (decide (b ≤ a)) : m Bool)) X Y es =
      pure (doubleGreedyDetRaw f X Y es) := by
  induction es generalizing X Y <;>
    simp [doubleGreedyRawM, doubleGreedyDetRaw, apply_ite pure, *]

@[simp] theorem doubleGreedyDetM_pure [LawfulMonad m] (f : Finset α → β) (xs : List α) :
    doubleGreedyDetM (fun T => (pure (f T) : m β)) xs = pure (doubleGreedyDet f xs) := by
  rw [doubleGreedyDetM, doubleGreedyRunM_eq_raw, doubleGreedyRawM_det, doubleGreedyDet]

@[simp] theorem idRun_doubleGreedyDetM (evalSet : Finset α → Id β) (xs : List α) :
    Id.run (doubleGreedyDetM evalSet xs) =
      doubleGreedyDet (fun T => Id.run (evalSet T)) xs :=
  doubleGreedyDetM_pure (m := Id) (fun T => Id.run (evalSet T)) xs

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_doubleGreedyDetM
    {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m β) (xs : List α) :
    φ (doubleGreedyDetM evalSet xs) =
      doubleGreedyDetM (fun T => φ (evalSet T)) xs := by
  simpa only [doubleGreedyDetM, hφ.map_pure] using
    map_doubleGreedyRunM hφ evalSet (fun _ a b => return decide (b ≤ a)) xs

end DetBridges

/-! ### Feasibility and `1/3` approximation -/

section DetAnalysis

private theorem doubleGreedyDetRaw_subset {α β : Type*} [DecidableEq α] [Sub β] [LE β]
    [DecidableLE β] (f : Finset α → β) (X Y : Finset α) (es : List α) (h : LoopInv X Y es) :
    doubleGreedyDetRaw f X Y es ⊆ Y := by
  fun_induction doubleGreedyDetRaw f X Y es with
  | case1 => exact h.sub
  | case2 _ _ _ _ _ _ _ ih => exact ih h.step_insert
  | case3 _ _ _ _ _ _ _ ih => exact (ih h.step_erase).trans (Finset.erase_subset _ _)

/-- The output of `doubleGreedyDet` is a subset of the ground list `xs`. -/
theorem doubleGreedyDet_subset_toFinset {α β : Type*} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
    (f : Finset α → β) (xs : List α) :
    doubleGreedyDet f xs ⊆ xs.toFinset :=
  doubleGreedyDetRaw_subset f ∅ xs.toFinset xs.eraseDups (LoopInv.init xs)

private theorem doubleGreedyDetRaw_potential {α β : Type*} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {f : Finset α → β} (hf : IsSubmodular f) (OPT : Finset α)
    (X Y : Finset α) (es : List α) (h : LoopInv X Y es) :
    f ((OPT ∪ X) ∩ Y) + f X + f Y ≤ 3 • f (doubleGreedyDetRaw f X Y es) := by
  induction es generalizing X Y with
  | nil =>
    rw [h.eq_of_nil, Finset.inter_eq_right.mpr Finset.subset_union_right, doubleGreedyDetRaw,
      three_nsmul, add_assoc]
  | cons e es ih =>
    obtain ⟨heX, heY⟩ := h.mem_sdiff
    have hab := add_gains_nonneg hf h.sub heX heY
    have h1 := ih _ _ h.step_insert
    have h2 := ih _ _ h.step_erase
    simp only [doubleGreedyDetRaw]
    rcases opt_step_drop hf (OPT := OPT) h.sub heX heY with ⟨hO, hdrop⟩ | ⟨hO, hdrop⟩ <;>
      split_ifs <;> grind

/-- **Deterministic Double Greedy Exact Potential Bound**
([BuchbinderFeldmanNaorSchwartz2015], §2, Proof of Theorem 1.1 via Lemma 2.2, p. 1388):
for any submodular function `f : Finset α → β` (not necessarily monotone or nonnegative) over a
linearly ordered additive group and any subset `OPT ⊆ xs.toFinset`,
`f OPT + f ∅ + f xs.toFinset ≤ 3 • f (doubleGreedyDet f xs)`. -/
theorem add_add_le_three_nsmul_doubleGreedyDet {α β : Type*} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {f : Finset α → β} (hf : IsSubmodular f) (xs : List α)
    {OPT : Finset α} (hOPT : OPT ⊆ xs.toFinset) :
    f OPT + f ∅ + f xs.toFinset ≤ 3 • f (doubleGreedyDet f xs) := by
  simpa [doubleGreedyDet, Finset.inter_eq_left.mpr hOPT] using
    doubleGreedyDetRaw_potential hf OPT ∅ xs.toFinset xs.eraseDups (LoopInv.init xs)

/-- **Deterministic Double Greedy `1/3`-Approximation**
([BuchbinderFeldmanNaorSchwartz2015], Theorem 1.1, p. 1385; §2, Algorithm 1, pp. 1387–1388):
for any submodular `f` with `0 ≤ f ∅` and `0 ≤ f xs.toFinset` (weaker than global nonnegativity,
and no monotonicity assumed) and any `OPT ⊆ xs.toFinset`,
`f OPT ≤ 3 • f (doubleGreedyDet f xs)`. The `O(n)` value-oracle query complexity is proved
separately in `Cslib.Query.countQueries_doubleGreedyDetQuery_eq` (no Word-RAM/TM bound is claimed
for non-oracle operations). -/
theorem le_three_nsmul_doubleGreedyDet {α β : Type*} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {f : Finset α → β} (hf : IsSubmodular f)
    {xs : List α} (hf0 : 0 ≤ f ∅) (hfU : 0 ≤ f xs.toFinset)
    {OPT : Finset α} (hOPT : OPT ⊆ xs.toFinset) :
    f OPT ≤ 3 • f (doubleGreedyDet f xs) :=
  (le_add_of_nonneg_right (add_nonneg hf0 hfU)).trans <| by
    simpa only [add_assoc] using add_add_le_three_nsmul_doubleGreedyDet hf xs hOPT

/-- Ordered-field `1/3`-approximation form of [BuchbinderFeldmanNaorSchwartz2015], Theorem 1.1
(pp. 1385, 1387–1388): `f OPT / 3 ≤ f (doubleGreedyDet f xs)`. -/
theorem div_three_le_doubleGreedyDet {α β : Type*} [DecidableEq α]
    [Field β] [LinearOrder β] [IsStrictOrderedRing β]
    {f : Finset α → β} (hf : IsSubmodular f)
    {xs : List α} (hf0 : 0 ≤ f ∅) (hfU : 0 ≤ f xs.toFinset)
    {OPT : Finset α} (hOPT : OPT ⊆ xs.toFinset) :
    f OPT / 3 ≤ f (doubleGreedyDet f xs) :=
  (div_le_iff₀ (by positivity)).mpr <| by
    simpa [nsmul_eq_mul, mul_comm] using le_three_nsmul_doubleGreedyDet hf hf0 hfU hOPT

end DetAnalysis

end Deterministic

/-! ## Randomized Double Greedy (`1/2`-approximation in expectation) -/

section Randomized

/-- Branch probability `a' / (a' + b')` (`1` when `a' + b' = 0`, matching footnote `*` of
Algorithm 2 in [BuchbinderFeldmanNaorSchwartz2015], p. 1390) where `a' = max a 0`, `b' = max b 0`.
-/
@[expose] noncomputable def doubleGreedyProb (a b : ℝ) : unitInterval :=
  let a' := max a 0
  let b' := max b 0
  if a' + b' = 0 then 1
  else
    ⟨a' / (a' + b'),
      div_nonneg (le_max_right a 0) (add_nonneg (le_max_right a 0) (le_max_right b 0)),
      div_le_one_of_le₀ (le_add_of_nonneg_right (le_max_right b 0))
        (add_nonneg (le_max_right a 0) (le_max_right b 0))⟩

private theorem doubleGreedyProb_one_step {a b : ℝ} (hab : 0 ≤ a + b) :
    let p : ℝ := doubleGreedyProb a b
    2 * (1 - p) * a ≤ p * a + (1 - p) * b ∧ 2 * p * b ≤ p * a + (1 - p) * b := by
  dsimp only [doubleGreedyProb]
  split_ifs with h0
  · simp only [Set.Icc.coe_one]
    constructor <;>
      linarith [le_max_left a 0, le_max_left b 0, le_max_right a 0, le_max_right b 0]
  · have hpos : 0 < max a 0 + max b 0 :=
      lt_of_le_of_ne (add_nonneg (le_max_right a 0) (le_max_right b 0)) (Ne.symm h0)
    constructor <;> rw [← sub_nonneg] <;> dsimp only <;> field_simp [hpos.ne'] <;>
      rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
      simp only [max_eq_right, max_eq_left, ha, hb] <;> nlinarith [sq_nonneg (a - b)]

/-- Monadic randomized Double Greedy algorithm with value-oracle callback `evalSet` and
element-indexed coin-flip callback `flip e p`. -/
noncomputable def doubleGreedyRandM {α : Type} {m : Type → Type*} [Monad m]
    [DecidableEq α] (evalSet : Finset α → m ℝ) (flip : α → unitInterval → m Bool)
    (xs : List α) : m (Finset α) :=
  doubleGreedyRunM evalSet (fun e a b => flip e (doubleGreedyProb a b)) xs

/-- Randomized Double Greedy algorithm ([BuchbinderFeldmanNaorSchwartz2015]) as a `PMF (Finset α)`
distribution over subsets of `xs.toFinset`. -/
@[expose] noncomputable def doubleGreedyRand {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (xs : List α) : PMF (Finset α) :=
  doubleGreedyRandM (fun S => PMF.pure (f S)) (fun _ p => coin p) xs

@[simp] theorem doubleGreedyRand_nil {α : Type} [DecidableEq α] (f : Finset α → ℝ) :
    doubleGreedyRand f [] = PMF.pure ∅ := by
  simp [doubleGreedyRand, doubleGreedyRandM, doubleGreedyRunM]

@[grind .]
theorem _root_.Cslib.IsMonadHom.map_doubleGreedyRandM {α : Type} {m n : Type → Type*}
    [Monad m] [Monad n] [DecidableEq α] {φ : {γ : Type} → m γ → n γ} (hφ : IsMonadHom m n φ)
    (evalSet : Finset α → m ℝ) (flip : α → unitInterval → m Bool) (xs : List α) :
    φ (doubleGreedyRandM evalSet flip xs) =
      doubleGreedyRandM (fun T => φ (evalSet T)) (fun e p => φ (flip e p)) xs :=
  map_doubleGreedyRunM hφ evalSet (fun e a b => flip e (doubleGreedyProb a b)) xs

private theorem doubleGreedyRawM_coins {α β : Type} {m : Type → Type*} [Monad m] [LawfulMonad m]
    [DecidableEq α] [Sub β] (f : Finset α → β) (coins : α → Bool)
    (X Y : Finset α) (es : List α) :
    doubleGreedyRawM f (fun e _ _ => (pure (coins e) : m Bool)) X Y es =
      pure (X ∪ es.toFinset.filter (fun e => coins e = true)) := by
  induction es generalizing X Y with
  | nil => simp [doubleGreedyRawM]
  | cons e es ih =>
    simp only [doubleGreedyRawM, pure_bind]
    cases hc : coins e <;>
      simp [ih, hc, Finset.filter_insert, Finset.insert_union, Finset.union_insert]

@[simp] theorem doubleGreedyRandM_pure_coins {α : Type} {m : Type → Type*}
    [Monad m] [LawfulMonad m] [DecidableEq α]
    (f : Finset α → ℝ) (coins : α → Bool) (xs : List α) :
    doubleGreedyRandM (fun T => (pure (f T) : m ℝ)) (fun e _ => pure (coins e)) xs =
      pure (xs.toFinset.filter (fun e => coins e = true)) := by
  rw [doubleGreedyRandM, doubleGreedyRunM_eq_raw, doubleGreedyRawM_coins]
  simp [List.toFinset_eraseDups]

/-! ### Uncached `PMF` specification, support finiteness, and `1/2` approximation -/

private noncomputable abbrev doubleGreedyRandRaw {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) : Finset α → Finset α → List α → PMF (Finset α) :=
  doubleGreedyRawM f (fun _ a b => coin (doubleGreedyProb a b))

private theorem doubleGreedyRand_eq_raw {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (xs : List α) :
    doubleGreedyRand f xs = doubleGreedyRandRaw f ∅ xs.toFinset xs.eraseDups :=
  doubleGreedyRunM_eq_raw (m := PMF) f (fun _ a b => coin (doubleGreedyProb a b)) xs

private theorem doubleGreedyRandRaw_support_subset {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (X Y : Finset α) (es : List α) (h : LoopInv X Y es) :
    ∀ S ∈ (doubleGreedyRandRaw f X Y es).support, S ⊆ Y := by
  induction es generalizing X Y with
  | nil => simp [doubleGreedyRandRaw, doubleGreedyRawM, monad_pure_eq_pure, h.sub]
  | cons e es ih =>
    intro S hS
    rw [doubleGreedyRandRaw, doubleGreedyRawM, monad_bind_eq_bind, PMF.mem_support_bind_iff] at hS
    exact hS.elim fun
      | false, ⟨_, hSb⟩ => (ih _ _ h.step_erase S hSb).trans (Finset.erase_subset e Y)
      | true, ⟨_, hSb⟩ => ih _ _ h.step_insert S hSb

/-- Every subset in the support of `doubleGreedyRand f xs` is a subset of `xs.toFinset`. -/
theorem doubleGreedyRand_support_subset {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (xs : List α) {S : Finset α}
    (hS : S ∈ (doubleGreedyRand f xs).support) :
    S ⊆ xs.toFinset :=
  doubleGreedyRandRaw_support_subset f ∅ xs.toFinset xs.eraseDups (LoopInv.init xs) S
    (doubleGreedyRand_eq_raw f xs ▸ hS)

private theorem doubleGreedyRandRaw_subset_support {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (X Y : Finset α) (es : List α) :
    ∀ S ∈ (doubleGreedyRandRaw f X Y es).support, X ⊆ S := by
  induction es generalizing X Y with
  | nil => simp [doubleGreedyRandRaw, doubleGreedyRawM, monad_pure_eq_pure]
  | cons e es ih =>
    intro S hS
    rw [doubleGreedyRandRaw, doubleGreedyRawM, monad_bind_eq_bind, PMF.mem_support_bind_iff] at hS
    exact hS.elim fun
      | false, ⟨_, hSb⟩ => ih _ _ S hSb
      | true, ⟨_, hSb⟩ => (Finset.subset_insert e X).trans (ih _ _ S hSb)

/-- Product of independent conditional Bernoulli step probabilities along the unique sample path of
`doubleGreedyRand` producing subset `S`. -/
@[expose] noncomputable def doubleGreedyPathProb {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (S : Finset α) : Finset α → Finset α → List α → ℝ
  | _, _, [] => 1
  | X, Y, e :: es =>
    let p : ℝ := doubleGreedyProb (f (insert e X) - f X) (f (Y.erase e) - f Y)
    if e ∈ S then p * doubleGreedyPathProb f S (insert e X) Y es
    else (1 - p) * doubleGreedyPathProb f S X (Y.erase e) es

private theorem doubleGreedyRandRaw_apply_toReal {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (X Y : Finset α) (es : List α) (h : LoopInv X Y es)
    {S : Finset α} (hXS : X ⊆ S) (hSY : S ⊆ Y) :
    (doubleGreedyRandRaw f X Y es S).toReal = doubleGreedyPathProb f S X Y es := by
  induction es generalizing X Y with
  | nil =>
    have hSX : S = X := Finset.Subset.antisymm (h.eq_of_nil ▸ hSY) hXS
    simp [doubleGreedyRandRaw, doubleGreedyRawM, doubleGreedyPathProb, monad_pure_eq_pure, hSX]
  | cons e es ih =>
    rw [doubleGreedyRandRaw, doubleGreedyRawM, monad_bind_eq_bind,
      Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
    simp only [coin_apply_toReal, ↓reduceIte, Bool.false_eq_true, doubleGreedyPathProb]
    by_cases heS : e ∈ S
    · have h0 : doubleGreedyRandRaw f X (Y.erase e) es S = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hmem =>
          (Finset.notMem_erase e Y)
            (doubleGreedyRandRaw_support_subset f X _ es h.step_erase S hmem heS)
      simp only [heS, ↓reduceIte, h0, ENNReal.toReal_zero, mul_zero, add_zero]
      rw [ih _ _ h.step_insert (Finset.insert_subset heS hXS) hSY]
    · have h0 : doubleGreedyRandRaw f (insert e X) Y es S = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hmem =>
          heS (doubleGreedyRandRaw_subset_support f _ Y es S hmem (Finset.mem_insert_self e X))
      simp only [heS, ↓reduceIte, h0, ENNReal.toReal_zero, mul_zero, zero_add]
      rw [ih _ _ h.step_erase hXS (Finset.subset_erase.mpr ⟨hSY, heS⟩)]

/-- Exact probability mass of any subset `S ⊆ xs.toFinset` under `doubleGreedyRand f xs`: equals
the product of the independent per-element conditional Bernoulli probabilities along the unique
sample path producing `S`. -/
theorem doubleGreedyRand_apply_toReal {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (xs : List α) {S : Finset α} (hS : S ⊆ xs.toFinset) :
    (doubleGreedyRand f xs S).toReal =
      doubleGreedyPathProb f S ∅ xs.toFinset xs.eraseDups := by
  rw [doubleGreedyRand_eq_raw]
  exact doubleGreedyRandRaw_apply_toReal f ∅ xs.toFinset xs.eraseDups (LoopInv.init xs)
    (Finset.empty_subset S) hS

private theorem doubleGreedyRandRaw_support_finite {α : Type} [DecidableEq α]
    (f : Finset α → ℝ) (X Y : Finset α) (es : List α) (h : LoopInv X Y es) :
    (doubleGreedyRandRaw f X Y es).support.Finite :=
  Y.powerset.finite_toSet.subset fun S hS =>
    Finset.mem_powerset.mpr (doubleGreedyRandRaw_support_subset f X Y es h S hS)

private theorem tsum_coin_bind_toReal_mul {γ : Type*} (p : unitInterval) {μ₁ μ₂ : PMF γ}
    (h₁ : μ₁.support.Finite) (h₂ : μ₂.support.Finite) (g : γ → ℝ) :
    ∑' x, (((coin p).bind fun b => if b then μ₁ else μ₂) x).toReal * g x =
      (p : ℝ) * (∑' x, (μ₁ x).toReal * g x) +
        (1 - (p : ℝ)) * (∑' x, (μ₂ x).toReal * g x) := by
  rw [Cslib.Probability.PMF.tsum_bind_toReal_mul (coin p) (Set.toFinite _) _
    (fun b _ => by cases b <;> assumption), tsum_fintype, Fintype.sum_bool]
  simp [coin_apply_toReal]

private theorem doubleGreedyRandRaw_potential {α : Type} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (OPT : Finset α)
    (X Y : Finset α) (es : List α) (h : LoopInv X Y es) :
    2 * f ((OPT ∪ X) ∩ Y) + f X + f Y ≤
      4 * ∑' S, (doubleGreedyRandRaw f X Y es S).toReal * f S := by
  induction es generalizing X Y with
  | nil =>
    rw [h.eq_of_nil, Finset.inter_eq_right.mpr Finset.subset_union_right, doubleGreedyRandRaw,
      doubleGreedyRawM, monad_pure_eq_pure, tsum_pure_toReal_mul]
    linarith
  | cons e es ih =>
    obtain ⟨heX, heY⟩ := h.mem_sdiff
    have hprob := doubleGreedyProb_one_step (add_gains_nonneg hf h.sub heX heY)
    set pI := doubleGreedyProb (f (insert e X) - f X) (f (Y.erase e) - f Y)
    rw [doubleGreedyRandRaw, doubleGreedyRawM, monad_bind_eq_bind, tsum_coin_bind_toReal_mul pI
      (doubleGreedyRandRaw_support_finite f _ Y es h.step_insert)
      (doubleGreedyRandRaw_support_finite f X _ es h.step_erase) f]
    have hcomb := add_le_add
      (mul_le_mul_of_nonneg_left (ih _ _ h.step_insert) pI.property.1)
      (mul_le_mul_of_nonneg_left (ih _ _ h.step_erase) (sub_nonneg.mpr pI.property.2))
    rcases opt_step_drop hf h.sub heX heY with ⟨hO, hdrop⟩ | ⟨hO, hdrop⟩ <;>
      rw [hO] at hcomb <;>
      nlinarith [hprob.1, hprob.2, pI.property.1, pI.property.2]

/-- **Randomized Double Greedy Exact Potential Bound**
([BuchbinderFeldmanNaorSchwartz2015], §3, Proof of Theorem 1.2 via Lemma 3.1, p. 1390):
for any submodular `f : Finset α → ℝ` (not necessarily monotone or nonnegative) and any
`OPT ⊆ xs.toFinset`,
`2 * f OPT + f ∅ + f xs.toFinset ≤ 4 * E[f (doubleGreedyRand f xs)]`. -/
theorem two_mul_add_add_le_four_mul_expected_doubleGreedyRand {α : Type} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f) (xs : List α)
    {OPT : Finset α} (hOPT : OPT ⊆ xs.toFinset) :
    2 * f OPT + f ∅ + f xs.toFinset ≤
      4 * ∑' S, (doubleGreedyRand f xs S).toReal * f S := by
  simpa [doubleGreedyRand_eq_raw, Finset.inter_eq_left.mpr hOPT] using
    doubleGreedyRandRaw_potential hf OPT ∅ xs.toFinset xs.eraseDups (LoopInv.init xs)

/-- **Randomized Double Greedy `1/2`-Approximation in Expectation**
([BuchbinderFeldmanNaorSchwartz2015], Theorem 1.2, p. 1385; §3, Algorithm 2 and Lemma 3.1,
pp. 1389–1392): for any submodular `f : Finset α → ℝ` with `0 ≤ f ∅` and `0 ≤ f xs.toFinset`
(weaker than global nonnegativity, and no monotonicity assumed) and any `OPT ⊆ xs.toFinset`,
`f OPT / 2 ≤ ∑' S, (doubleGreedyRand f xs S).toReal * f S`. Randomness is exact real-valued
`Cslib.Probability.PMF.coin` over `PMF (Finset α)`; the `O(n)` per-sample-path value-oracle query
count is proved separately in `Cslib.Query.countInl_doubleGreedyRandQuery_eq` (no Word-RAM/TM
bound is claimed for non-oracle operations). -/
theorem div_two_le_expected_doubleGreedyRand {α : Type} [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsSubmodular f)
    {xs : List α} (hf0 : 0 ≤ f ∅) (hfU : 0 ≤ f xs.toFinset)
    {OPT : Finset α} (hOPT : OPT ⊆ xs.toFinset) :
    f OPT / 2 ≤ ∑' S, (doubleGreedyRand f xs S).toReal * f S := by
  linarith [two_mul_add_add_le_four_mul_expected_doubleGreedyRand hf xs hOPT]

end Randomized

/-! ## Tightness (`1/3` deterministic) and non-monotone separation (`1/2` randomized) -/

section Tightness

/-- Real-valued non-monotone directed-cut witness objective on `Fin 3` parameterized by `k : ℕ`
(edges `0 ↔ 1` of weight `k` and `1 → 2` of weight `2k - 1`). -/
private def doubleGreedyTightReal (k : ℕ) (S : Finset (Fin 3)) : ℝ :=
  (if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∉ S then (k : ℝ) else 0) +
  (if (1 : Fin 3) ∈ S ∧ (0 : Fin 3) ∉ S then (k : ℝ) else 0) +
  (if (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∉ S then 2 * (k : ℝ) - 1 else 0)

/-- Shared properties of the 3-vertex directed-cut witness `doubleGreedyTightReal k` for `k ≥ 1`:
submodularity, nonnegativity, non-monotonicity, and `doubleGreedyDet` selecting `{0, 2}`. -/
private theorem doubleGreedyTightReal_spec {k : ℕ} (hk : 1 ≤ k) :
    IsSubmodular (doubleGreedyTightReal k) ∧
    (∀ S, 0 ≤ doubleGreedyTightReal k S) ∧
    ¬ Monotone (doubleGreedyTightReal k) ∧
    doubleGreedyDet (doubleGreedyTightReal k) [0, 1, 2] = {0, 2} := by
  have hedge {u v : Fin 3} {w : ℝ} (hw : 0 ≤ w) :
      IsSubmodular (fun S : Finset (Fin 3) => if u ∈ S ∧ v ∉ S then w else 0) := fun A B => by
    by_cases u ∈ A <;> by_cases u ∈ B <;> by_cases v ∈ A <;> by_cases v ∈ B <;> simp_all
  refine ⟨((hedge (Nat.cast_nonneg k)).add (hedge (Nat.cast_nonneg k))).add
      (hedge (by cast_linarith)),
    fun S => add_nonneg (add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))
      (by split_ifs <;> cast_linarith),
    fun hm => ?_, ?_⟩
  · have hle := hm (by decide : ({1} : Finset (Fin 3)) ⊆ {0, 1, 2})
    norm_num [doubleGreedyTightReal] at hle
    cast_linarith
  · rw [doubleGreedyDet, show ([0, 1, 2] : List (Fin 3)).toFinset = {0, 1, 2} by decide,
      show ([0, 1, 2] : List (Fin 3)).eraseDups = [0, 1, 2] by decide]
    norm_num [doubleGreedyDetRaw, doubleGreedyTightReal,
      show ¬ ((k : ℝ) ≤ (2 * (k : ℝ) - 1) - (k : ℝ)) by cast_linarith]
    decide

/-- **Asymptotic `1/3` tightness of deterministic Double Greedy**
([BuchbinderFeldmanNaorSchwartz2015], §2.1, Theorem 2.3, pp. 1388–1389): for every `ε > 0`, there
exist a nonnegative submodular function `f : Finset (Fin 3) → ℝ` (realized here by a 3-vertex
weighted digraph rather than the 5-vertex digraph of Fig. 1, p. 1389) and `OPT ⊆ [0, 1, 2].toFinset`
with `0 < f OPT` and `f (doubleGreedyDet f [0, 1, 2]) < (1 / 3 + ε) * f OPT`. -/
theorem exists_tight_doubleGreedyDet {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : Finset (Fin 3) → ℝ) (OPT : Finset (Fin 3)),
      IsSubmodular f ∧ (∀ S, 0 ≤ f S) ∧ OPT ⊆ ([0, 1, 2] : List (Fin 3)).toFinset ∧
      0 < f OPT ∧ f (doubleGreedyDet f [0, 1, 2]) < (1 / 3 + ε) * f OPT := by
  obtain ⟨k, hk_gt⟩ := exists_nat_gt ((1 + 3 * ε) / (9 * ε))
  obtain ⟨hf_sub, hf_nn, _, hdet⟩ :=
    doubleGreedyTightReal_spec (k := k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  refine ⟨doubleGreedyTightReal (k + 1), {1}, hf_sub, hf_nn, by decide, ?_, ?_⟩
  · norm_num [doubleGreedyTightReal]
    positivity
  · norm_num [hdet, doubleGreedyTightReal]
    nlinarith [(div_lt_iff₀ (by positivity)).mp hk_gt]

/-- **Concrete non-monotone separation witness (`doubleGreedyRand` beats `1/3` and
`doubleGreedyDet`)**: on a 3-vertex directed cut (`0 ↔ 1` of weight `2`, `1 → 2` of weight `3`),
`f` is submodular, nonnegative, and **not monotone**, with `f {1} = 5`, deterministic Double Greedy
outputting `{0, 2}` of value `2 < (1 / 2) * 5`, and randomized Double Greedy achieving exact
expected value `11 / 3`, strictly exceeding both `(1 / 2) * f {1}` and `f (doubleGreedyDet)`. -/
theorem exists_doubleGreedyRand_beats_det_and_third :
    ∃ (f : Finset (Fin 3) → ℝ) (OPT : Finset (Fin 3)),
      IsSubmodular f ∧ (∀ S, 0 ≤ f S) ∧ ¬ Monotone f ∧
      OPT ⊆ ([0, 1, 2] : List (Fin 3)).toFinset ∧
      f OPT = 5 ∧ f (doubleGreedyDet f [0, 1, 2]) = 2 ∧
      ∑' S, (doubleGreedyRand f [0, 1, 2] S).toReal * f S = 11 / 3 := by
  obtain ⟨hf_sub, hf_nn, hnotmono, hdet⟩ := doubleGreedyTightReal_spec (k := 2) (by decide)
  refine ⟨doubleGreedyTightReal 2, {1}, hf_sub, hf_nn, hnotmono, by decide,
    by norm_num [doubleGreedyTightReal], by norm_num [hdet, doubleGreedyTightReal], ?_⟩
  rw [doubleGreedyRand_eq_raw, show ([0, 1, 2] : List (Fin 3)).eraseDups = [0, 1, 2] by decide,
    show ([0, 1, 2] : List (Fin 3)).toFinset = {0, 1, 2} by decide]
  simp only [doubleGreedyRandRaw, doubleGreedyRawM, monad_bind_eq_bind, monad_pure_eq_pure]
  repeat rw [tsum_coin_bind_toReal_mul _ (Set.toFinite _) (Set.toFinite _)]
  simp only [tsum_pure_toReal_mul, doubleGreedyTightReal, doubleGreedyProb]
  norm_num

end Tightness

end Cslib.Algorithms.Lean.Submodular

/-! ## Value-oracle and coin-flip query complexity -/

namespace Cslib.Query

open Cslib.Algorithms.Lean.Submodular

/-- Indexed query signature for independent biased coin flips: `.flip idx p` draws a `Bool`
coin of bias `p ∈ [0, 1]` at draw index `idx : ι`, so a deterministic sample-path oracle can
assign independent outcomes to equal-bias flips at distinct indices. -/
inductive CoinQuery (ι : Type) : Type → Type where
  | flip (idx : ι) (p : unitInterval) : CoinQuery ι Bool

/-- Turn a per-index coin realization `coins : ι → Bool` into a sample-path `CoinQuery ι` oracle. -/
@[expose] def CoinQuery.oracleOf {ι : Type} (coins : ι → Bool) :
    {γ : Type} → CoinQuery ι γ → γ
  | _, .flip idx _ => coins idx

@[simp] theorem CoinQuery.oracleOf_flip {ι : Type} (coins : ι → Bool) (idx : ι)
    (p : unitInterval) :
    CoinQuery.oracleOf coins (.flip idx p) = coins idx := rfl

/-- Deterministic Double Greedy as a `FreeM (ValueQuery α β)` query program. -/
@[expose] def doubleGreedyDetQuery {α β : Type} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]
    (xs : List α) : FreeM (ValueQuery α β) (Finset α) :=
  doubleGreedyDetM ValueQuery.ask xs

/-- Randomized Double Greedy as a `FreeM (SumQuery (ValueQuery α ℝ) (CoinQuery α))` query program
charging value-oracle queries (`.inl`) and per-element indexed coin flips (`.inr`) separately. -/
@[expose] noncomputable def doubleGreedyRandQuery {α : Type} [DecidableEq α]
    (xs : List α) : FreeM (SumQuery (ValueQuery α ℝ) (CoinQuery α)) (Finset α) :=
  doubleGreedyRandM (fun S => SumQuery.liftInl (.value S))
    (fun e p => SumQuery.liftInr (.flip e p)) xs

private theorem cost_doubleGreedyLoopM {α β : Type} {F : Type → Type} [DecidableEq α] [Sub β]
    (oracle : {ι : Type} → F ι → ι) (weight : {ι : Type} → F ι → ℕ)
    (evalSet : Finset α → FreeM F β) (choose : α → β → β → FreeM F Bool)
    {cEval cChoose : ℕ}
    (hEval : ∀ S, (evalSet S).cost oracle weight = cEval)
    (hChoose : ∀ e a b, (choose e a b).cost oracle weight = cChoose)
    (X Y : Finset α) (valX valY : β) (es : List α) :
    (doubleGreedyLoopM evalSet choose X Y valX valY es).cost oracle weight =
      2 * cEval * (es.length - 1) + cChoose * es.length := by
  match es with
  | [] => simp [doubleGreedyLoopM]
  | [e] => simp [doubleGreedyLoopM, hChoose]
  | e :: e' :: rest =>
    simp only [doubleGreedyLoopM, FreeM.cost_bind, hEval, hChoose,
      apply_ite (FreeM.cost oracle weight),
      cost_doubleGreedyLoopM oracle weight evalSet choose hEval hChoose _ _ _ _ (e' :: rest),
      ite_self, List.length_cons, Nat.add_sub_cancel]
    ring

private theorem cost_doubleGreedyRunM {α β : Type} {F : Type → Type} [DecidableEq α] [Sub β]
    (oracle : {ι : Type} → F ι → ι) (weight : {ι : Type} → F ι → ℕ)
    (evalSet : Finset α → FreeM F β) (choose : α → β → β → FreeM F Bool)
    {cEval cChoose : ℕ}
    (hEval : ∀ S, (evalSet S).cost oracle weight = cEval)
    (hChoose : ∀ e a b, (choose e a b).cost oracle weight = cChoose)
    (xs : List α) :
    (doubleGreedyRunM evalSet choose xs).cost oracle weight =
      (2 * cEval + cChoose) * xs.toFinset.card := by
  unfold doubleGreedyRunM
  rw [← List.length_eraseDups xs]
  cases xs.eraseDups with
  | nil => simp
  | cons e es =>
    simp only [FreeM.cost_bind, hEval,
      cost_doubleGreedyLoopM oracle weight evalSet choose hEval hChoose,
      List.length_cons, Nat.add_sub_cancel]
    ring

section DetQuery

variable {α β : Type} [DecidableEq α] [Sub β] [LE β] [DecidableLE β]

/-- Evaluating `doubleGreedyDetQuery` against any oracle agrees with `doubleGreedyDet`. -/
@[simp] theorem eval_doubleGreedyDetQuery
    (oracle : {ι : Type} → ValueQuery α β ι → ι) (xs : List α) :
    (doubleGreedyDetQuery xs).eval oracle =
      doubleGreedyDet (fun S => oracle (.value S)) xs :=
  Id.pure_injective <| by
    simp [doubleGreedyDetQuery,
      FreeM.isMonadHom_pure_eval oracle |>.map_doubleGreedyDetM _ xs]

/-- **Exact `2n` value-oracle query count** ([BuchbinderFeldmanNaorSchwartz2015], §1.1, p. 1386;
Algorithm 1, p. 1387): `doubleGreedyDetQuery xs` makes **exact** query count `2 * xs.toFinset.card`
against every oracle (no Word-RAM/TM bound is claimed for non-oracle operations). -/
theorem countQueries_doubleGreedyDetQuery_eq
    (oracle : {ι : Type} → ValueQuery α β ι → ι) (xs : List α) :
    (doubleGreedyDetQuery xs).countQueries oracle = 2 * xs.toFinset.card :=
  cost_doubleGreedyRunM oracle (fun _ => 1) ValueQuery.ask (fun _ a b => return decide (b ≤ a))
    (ValueQuery.countQueries_ask oracle) (fun _ _ _ => rfl) xs

/-- Uniform `Cslib.Query.UpperBound`: `doubleGreedyDetQuery` uses at most `2 * n` value queries
on inputs of length at most `n`. -/
theorem doubleGreedyDetQuery_upperBound :
    UpperBound (fun xs : List α => doubleGreedyDetQuery (β := β) xs) List.length (2 * ·) :=
  UpperBound.of_pointwise (fun _ _ h => Nat.mul_le_mul_left 2 h) fun oracle xs =>
    countQueries_doubleGreedyDetQuery_eq oracle xs ▸
      Nat.mul_le_mul_left 2 (List.toFinset_card_le xs)

end DetQuery

section RandQuery

variable {α : Type} [DecidableEq α]

/-- Distributional interpreter of `SumQuery (ValueQuery α ℝ) (CoinQuery α)` into `PMF`: answers
value queries deterministically with `f` and each indexed coin query with an independent
`Cslib.Probability.PMF.coin`. -/
@[expose] noncomputable def doubleGreedyRandHandler (f : Finset α → ℝ) :
    {ι : Type} → SumQuery (ValueQuery α ℝ) (CoinQuery α) ι → PMF ι
  | _, .inl (.value S) => PMF.pure (f S)
  | _, .inr (.flip _ p) => coin p

/-- Interpreting `doubleGreedyRandQuery xs` into `PMF` recovers `doubleGreedyRand f xs`. -/
theorem liftM_doubleGreedyRandQuery (f : Finset α → ℝ) (xs : List α) :
    (doubleGreedyRandQuery xs).liftM (doubleGreedyRandHandler f) = doubleGreedyRand f xs := by
  simpa [doubleGreedyRandQuery, doubleGreedyRand, doubleGreedyRandHandler] using
    (FreeM.isMonadHom_liftM (m := PMF) (doubleGreedyRandHandler f)).map_doubleGreedyRandM
      (fun S => SumQuery.liftInl (.value S)) (fun e p => SumQuery.liftInr (.flip e p)) xs

/-- Evaluating `doubleGreedyRandQuery xs` along an arbitrary per-element coin realization
`coins : α → Bool` selects exactly the elements with `coins e = true` (even when distinct elements
share the same flip bias). -/
@[simp] theorem eval_doubleGreedyRandQuery_combine
    (f : Finset α → ℝ) (coins : α → Bool) (xs : List α) :
    (doubleGreedyRandQuery xs).eval
        (SumQuery.combine (ValueQuery.oracleOf f) (CoinQuery.oracleOf coins)) =
      xs.toFinset.filter (fun e => coins e = true) :=
  Id.pure_injective <| by
    simpa [doubleGreedyRandQuery, SumQuery.combine, ValueQuery.oracleOf, CoinQuery.oracleOf] using
      (FreeM.isMonadHom_pure_eval
        (SumQuery.combine (ValueQuery.oracleOf f) (CoinQuery.oracleOf coins))).map_doubleGreedyRandM
        (fun S => SumQuery.liftInl (.value S)) (fun e p => SumQuery.liftInr (.flip e p)) xs

/-- **Exact `2n` per-sample-path value-oracle query count** ([BuchbinderFeldmanNaorSchwartz2015],
§1.1, p. 1386; Algorithm 2, p. 1390): along every sample path (for every value oracle and every
independent per-element coin assignment), `doubleGreedyRandQuery xs` makes **exact** value-query
count `2 * xs.toFinset.card` (no Word-RAM/TM bound is claimed for non-oracle operations). -/
theorem countInl_doubleGreedyRandQuery_eq
    (oracle : {ι : Type} → SumQuery (ValueQuery α ℝ) (CoinQuery α) ι → ι) (xs : List α) :
    SumQuery.countInl oracle (doubleGreedyRandQuery xs) = 2 * xs.toFinset.card :=
  cost_doubleGreedyRunM oracle SumQuery.weightInl _ _
    (fun S => SumQuery.countInl_liftInl oracle (.value S))
    (fun e a b => SumQuery.countInl_liftInr oracle (.flip e (doubleGreedyProb a b))) xs

/-- Along every sample path (for every independent per-element coin assignment),
`doubleGreedyRandQuery xs` performs **exact** coin-flip count `xs.toFinset.card`. -/
theorem countInr_doubleGreedyRandQuery_eq
    (oracle : {ι : Type} → SumQuery (ValueQuery α ℝ) (CoinQuery α) ι → ι) (xs : List α) :
    SumQuery.countInr oracle (doubleGreedyRandQuery xs) = xs.toFinset.card := by
  simpa [doubleGreedyRandQuery, doubleGreedyRandM, SumQuery.countInr] using
    cost_doubleGreedyRunM oracle SumQuery.weightInr _ _
      (fun S => SumQuery.countInr_liftInl oracle (.value S))
      (fun e a b => SumQuery.countInr_liftInr oracle (.flip e (doubleGreedyProb a b))) xs

end RandQuery

end Cslib.Query
