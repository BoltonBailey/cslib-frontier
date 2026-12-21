/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Arborescence.Table
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Foundations.Data.List.Fold
import Mathlib.Tactic.Linarith

/-!
# Edmonds §4 reduced exit costs and row-potential equivalence (internal)

Pure table-level lemmas proving row-potential equivalence (`RowPotEq`) between unreduced
`edmondsTableAux` costs and the reduced exit-cost contraction (`contractReducedCostTable`), plus
weight magnitude bounds (`[-M₀, (k + 1) * M₀]`).
-/

namespace Cslib.Algorithms.WordRAM.Arborescence.Internal

open Cslib.Algorithms.Lean.Arborescence

/-! ### Edmonds §4 reduced exit costs and row-potential equivalence -/

public theorem argMinFin_of_lt_iff {β γ : Type*} [LinearOrder β] [LinearOrder γ] {n : ℕ}
    (pred : Fin n → Bool) (f : Fin n → β) (g : Fin n → γ)
    (h : ∀ x y, pred x = true → pred y = true → (f x < f y ↔ g x < g y)) :
    argMinFin n pred f = argMinFin n pred g := by
  suffices ∀ (l : List (Fin n)) (acc : Option (Fin n)), (∀ y, acc = some y → pred y = true) →
      l.foldl (fun a i => if pred i then List.argAux (f · < f ·) a i else a) acc =
        l.foldl (fun a i => if pred i then List.argAux (g · < g ·) a i else a) acc from
    this (List.finRange n) none (by nofun)
  intro l acc hacc
  induction l generalizing acc with
  | nil => rfl
  | cons i ls ih =>
    simp only [List.foldl_cons]
    split_ifs with hp
    · rcases acc with _ | z
      · exact ih _ fun _ e => Option.some.inj e ▸ hp
      · simp only [List.argAux, h i z hp (hacc z rfl)]
        split_ifs <;>
          exact ih _ fun _ e => Option.some.inj e ▸ (by first | exact hp | exact hacc z rfl)
    · exact ih acc hacc

private theorem argMinFin_spec {β : Type*} [LinearOrder β] {n : ℕ} (pred : Fin n → Bool)
    (val : Fin n → β) {x : Fin n} (hx : argMinFin n pred val = some x) :
    pred x = true ∧ ∀ y : Fin n, pred y = true → val x ≤ val y := by
  have hfilt (l : List (Fin n)) (acc : Option (Fin n)) :
      l.foldl (fun a i => if pred i then List.argAux (val · < val ·) a i else a) acc =
        (l.filter pred).foldl (List.argAux (val · < val ·)) acc := by
    induction l generalizing acc with
    | nil => rfl
    | cons i l ih => cases hp : pred i <;> simp [hp, ih]
  rw [argMinFin, hfilt] at hx
  exact ⟨(List.mem_filter.mp (List.argmin_mem hx)).2, fun y hy =>
    List.le_of_mem_argmin (List.mem_filter.mpr ⟨List.mem_finRange y, hy⟩) hx⟩

public theorem selectParents_feasible_spec {n : ℕ} (a : AdjTable n) (c : CostTable ℤ n)
    (r : Fin n) (hfeas : (selectParents a c r).feasible = true) :
    let f := (selectParents a c r).parents
    f[r.val] = r ∧
      ∀ v : Fin n, v ≠ r →
        a[v.val][(f[v.val]).val] = true ∧ f[v.val] ≠ v ∧
          ∀ w : Fin n, a[v.val][w.val] = true → w ≠ v →
            c[v.val][(f[v.val]).val] ≤ c[v.val][w.val] := by
  simp only [selectParents, foldl_and_eq_and_all, Bool.true_and, List.all_eq_true] at hfeas ⊢
  refine ⟨by simp, fun v hvr => ?_⟩
  have hsome := hfeas v (List.mem_finRange v)
  simp only [Vector.getElem_ofFn, Fin.eta, hvr, ↓reduceIte] at hsome ⊢
  obtain ⟨fv, harg⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hpred, hmin⟩ := argMinFin_spec _ _ harg
  simp only [Bool.and_eq_true, bne_iff_ne] at hpred
  simpa only [harg, Option.getD_some] using
    ⟨hpred.1, hpred.2, fun w haw hne => hmin w (by simp [haw, hne])⟩

public theorem not_inCycle_root {n : ℕ} (r : Fin n) (f : ParentTable n) {x0 : Fin n}
    (hfr : f[r.val] = r) (hx0 : findCycleTable r f = some x0) :
    (cycleMask f x0)[x0.val] = true ∧ ∀ x : Fin n, (cycleMask f x0)[x.val] = true → x ≠ r := by
  refine ⟨(getElem_cycleMask f x0 x0).mpr ⟨0, r.pos, rfl⟩, ?_⟩
  have ⟨hx0_ne, hcy⟩ : x0 ≠ r ∧ hasCycleFrom x0 f = true :=
    (List.foldlRecOn (motive := fun acc => ∀ y, acc = some y → y ≠ r ∧ hasCycleFrom y f = true)
      (List.finRange n) _ (by nofun) fun acc hacc x _ => by
        rcases acc with _ | _
        · split_ifs <;> simp_all
        · exact hacc) x0 hx0
  obtain ⟨t, _, ht⟩ := by simpa only [hasCycleFrom_eq, List.any_eq_true, List.mem_range,
    beq_iff_eq] using hcy
  rintro x hx rfl
  obtain ⟨j, _, hj⟩ := (getElem_cycleMask f x0 x).mp hx
  have h1 : (fun i : Fin n => f[i.val])^[((j + 1) * (t + 1) - j) + j] x0 = x0 := by
    rw [Nat.sub_add_cancel (by nlinarith), Nat.mul_comm, Function.iterate_mul]
    exact Function.IsFixedPt.iterate ht (j + 1)
  rw [Function.iterate_add_apply, hj,
    Function.IsFixedPt.iterate (f := fun i : Fin n => f[i.val]) hfr] at h1
  exact hx0_ne h1.symm

/-- Row-potential equivalence between an unreduced cost table `cUnred` and a reduced cost table
`cRed` on active arcs of `a`. -/
@[expose] public def RowPotEq {n : ℕ} (a : AdjTable n) (cUnred cRed : CostTable ℤ n) : Prop :=
  ∃ φ : Fin n → ℤ, ∀ u w : Fin n, a[u.val][w.val] = true →
    cUnred[u.val][w.val] = cRed[u.val][w.val] + φ u

private def cycleSum {n : ℕ} (c : CostTable ℤ n) (f : ParentTable n)
    (inCycle : Vector Bool n) : ℤ :=
  ∑ y ∈ Finset.univ.filter fun y : Fin n => inCycle[y.val] = true, c[y.val][f[y.val].val]

/-- For each target column `w`, selects a cycle vertex `x` minimizing reduced exit cost
`c[x][w] - c[x][f[x]]` among active arcs `a[x][w]`. -/
@[expose] public def reducedBestExitTable {n : ℕ} (a : AdjTable n) (c : CostTable ℤ n)
    (f : ParentTable n) (inCycle : Vector Bool n) : Vector (Option (Fin n)) n :=
  Vector.ofFn fun w : Fin n =>
    argMinFin n (fun x => inCycle[x.val] && a[x.val][w.val])
      (fun x => c[x.val][w.val] - c[x.val][f[x.val].val])

/-- Contracted cost matrix storing reduced exit costs `c[x][w] - c[x][f[x]]` out of `x0` and zeroing
inactive cells. -/
@[expose] public def contractReducedCostTable {n : ℕ} (a : AdjTable n) (c : CostTable ℤ n)
    (f : ParentTable n) (inCycle : Vector Bool n)
    (bEntry bExit : Vector (Option (Fin n)) n) (x0 : Fin n) : CostTable ℤ n :=
  Vector.ofFn fun u : Fin n => Vector.ofFn fun w : Fin n =>
    if inCycle[u.val] then
      if u == x0 then
        if !(inCycle[w.val]) then
          match bExit[w.val] with
          | some x => c[x.val][w.val] - c[x.val][f[x.val].val]
          | none => 0
        else 0
      else 0
    else
      if inCycle[w.val] then
        if w == x0 then
          match bEntry[u.val] with
          | some y => c[u.val][y.val]
          | none => 0
        else 0
      else if a[u.val][w.val] then c[u.val][w.val]
      else 0

public theorem getElem_contractReducedCostTable {n : ℕ} (a : AdjTable n) (c : CostTable ℤ n)
    (f : ParentTable n) (inCycle : Vector Bool n)
    (bEntry bExit : Vector (Option (Fin n)) n) (x0 u w : Fin n) :
    (contractReducedCostTable a c f inCycle bEntry bExit x0)[u.val][w.val] =
      if inCycle[u.val] then
        if u == x0 then
          if !(inCycle[w.val]) then
            match bExit[w.val] with
            | some x => c[x.val][w.val] - c[x.val][f[x.val].val]
            | none => 0
          else 0
        else 0
      else
        if inCycle[w.val] then
          if w == x0 then
            match bEntry[u.val] with
            | some y => c[u.val][y.val]
            | none => 0
          else 0
        else if a[u.val][w.val] then c[u.val][w.val]
        else 0 := by
  simp [contractReducedCostTable]

private theorem otherCycleCost_add_self {n : ℕ} (c : CostTable ℤ n) (f : ParentTable n)
    (inCycle : Vector Bool n) {x : Fin n} (hx : inCycle[x.val] = true) :
    c[x.val][f[x.val].val] + (otherCycleCost c f inCycle)[x.val] = cycleSum c f inCycle := by
  have hfold (l : List (Fin n)) (init : ℤ) :
      l.foldl (fun a y => if inCycle[y.val] && y != x then a + c[y.val][f[y.val].val] else a) init =
        init + ((l.filter fun y => inCycle[y.val] && y != x).map
          fun y => c[y.val][f[y.val].val]).sum := by
    induction l generalizing init with
    | nil => simp
    | cons y ls ih =>
      cases hp : (inCycle[y.val] && y != x) <;>
        simp only [List.foldl_cons, List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.sum_cons, ih, add_assoc]
  simp only [otherCycleCost, cycleSum, Vector.getElem_ofFn, hx, ↓reduceIte, hfold, zero_add]
  rw [((List.nodup_finRange n).filter _).sum_map_eq_sum_of_mem_iff
    (s := (Finset.univ.filter fun y : Fin n => inCycle[y.val] = true).erase x) fun y => by
      simp [and_comm]]
  exact Finset.add_sum_erase _ (fun y : Fin n => c[y.val][f[y.val].val]) (by simp [hx])

public theorem selectParents_of_rowPotEq {n : ℕ} {a : AdjTable n} {cUnred cRed : CostTable ℤ n}
    (r : Fin n) (hpot : RowPotEq a cUnred cRed) :
    selectParents a cRed r = selectParents a cUnred r := by
  obtain ⟨φ, hφ⟩ := hpot
  have hstep (v : Fin n) := argMinFin_of_lt_iff (fun w => a[v.val][w.val] && w != v)
    (fun w => cRed[v.val][w.val]) (fun w => cUnred[v.val][w.val]) fun x y hx hy => by
      have := hφ v x (Bool.and_eq_true _ _ |>.mp hx).1
      have := hφ v y (Bool.and_eq_true _ _ |>.mp hy).1
      omega
  simp only [selectParents, hstep]

public theorem bestEntryTable_of_rowPotEq {n : ℕ} {a : AdjTable n} {cUnred cRed : CostTable ℤ n}
    (inCycle : Vector Bool n) (hpot : RowPotEq a cUnred cRed) :
    bestEntryTable a cRed inCycle = bestEntryTable a cUnred inCycle := by
  obtain ⟨φ, hφ⟩ := hpot
  exact Vector.ext fun u hu => by
    simpa only [bestEntryTable, Vector.getElem_ofFn] using
      argMinFin_of_lt_iff _ _ _ fun x y hx hy => by
        have := hφ ⟨u, hu⟩ x (Bool.and_eq_true _ _ |>.mp hx).2
        have := hφ ⟨u, hu⟩ y (Bool.and_eq_true _ _ |>.mp hy).2
        grind

private theorem exitCost_eq_reduced_add_cycleSum {n : ℕ} {a : AdjTable n}
    {cUnred cRed : CostTable ℤ n} {f : ParentTable n} {inCycle : Vector Bool n}
    (hpot : RowPotEq a cUnred cRed)
    (hact : ∀ x : Fin n, inCycle[x.val] = true → a[x.val][f[x.val].val] = true)
    {x w : Fin n} (hx : inCycle[x.val] = true) (haw : a[x.val][w.val] = true) :
    cUnred[x.val][w.val] + (otherCycleCost cUnred f inCycle)[x.val] =
      (cRed[x.val][w.val] - cRed[x.val][f[x.val].val]) + cycleSum cUnred f inCycle := by
  obtain ⟨φ, hφ⟩ := hpot
  have := otherCycleCost_add_self cUnred f inCycle hx
  have := hφ x w haw
  have := hφ x f[x.val] (hact x hx)
  omega

public theorem reducedBestExitTable_eq_bestExitTable {n : ℕ} {a : AdjTable n}
    {cUnred cRed : CostTable ℤ n} {f : ParentTable n} {inCycle : Vector Bool n}
    (hpot : RowPotEq a cUnred cRed)
    (hact : ∀ x : Fin n, inCycle[x.val] = true → a[x.val][f[x.val].val] = true) :
    reducedBestExitTable a cRed f inCycle =
      bestExitTable a cUnred inCycle (otherCycleCost cUnred f inCycle) :=
  Vector.ext fun w hw => by
    simpa only [reducedBestExitTable, bestExitTable, Vector.getElem_ofFn] using
      argMinFin_of_lt_iff _ _ _ fun x y hx hy => by
        have := exitCost_eq_reduced_add_cycleSum hpot hact (w := ⟨w, hw⟩)
          (Bool.and_eq_true _ _ |>.mp hx).1 (Bool.and_eq_true _ _ |>.mp hx).2
        have := exitCost_eq_reduced_add_cycleSum hpot hact (w := ⟨w, hw⟩)
          (Bool.and_eq_true _ _ |>.mp hy).1 (Bool.and_eq_true _ _ |>.mp hy).2
        grind

public theorem rowPotEq_contractReduced {n : ℕ} {a : AdjTable n}
    {cUnred cRed : CostTable ℤ n} {f : ParentTable n} {inCycle : Vector Bool n}
    {x0 r : Fin n} (hpot : RowPotEq a cUnred cRed) (hx0_in : inCycle[x0.val] = true)
    (hact : ∀ x : Fin n, inCycle[x.val] = true → a[x.val][f[x.val].val] = true) :
    let other := otherCycleCost cUnred f inCycle
    let bEntry := bestEntryTable a cRed inCycle
    let bExit := reducedBestExitTable a cRed f inCycle
    RowPotEq (contractAdjTable a inCycle bEntry bExit x0 r)
      (contractCostTable cUnred inCycle other bEntry bExit x0)
      (contractReducedCostTable a cRed f inCycle bEntry bExit x0) := by
  obtain ⟨φ, hφ⟩ := hpot
  refine ⟨fun u =>
      if inCycle[u.val] then (if u == x0 then cycleSum cUnred f inCycle else 0) else φ u,
    fun u w ha' => ?_⟩
  simp only [getElem_contractAdjTable, getElem_contractCostTable,
    getElem_contractReducedCostTable] at ha' ⊢
  by_cases hu : inCycle[u.val] = true
  · by_cases hux : u = x0
    · subst hux
      simp only [hu, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at ha' ⊢
      rcases hbx : (reducedBestExitTable a cRed f inCycle)[w.val] with _ | x
      · simp [hbx] at ha'
      · obtain ⟨hpred, _⟩ := argMinFin_spec _ _ (by simpa [reducedBestExitTable] using hbx)
        simpa [ha'.1] using exitCost_eq_reduced_add_cycleSum ⟨φ, hφ⟩ hact
          (Bool.and_eq_true _ _ |>.mp hpred).1 (Bool.and_eq_true _ _ |>.mp hpred).2
    · simp [hu, beq_false_of_ne hux]
  · by_cases hw : inCycle[w.val] = true
    · simp only [hu, hw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at ha' ⊢
      rcases ha' with ⟨rfl, hbe_some⟩
      rcases hbe : (bestEntryTable a cRed inCycle)[u.val] with _ | y
      · simp [hbe] at hbe_some
      · obtain ⟨hpred, _⟩ := argMinFin_spec _ _ (by simpa [bestEntryTable] using hbe)
        simpa using hφ u y (Bool.and_eq_true _ _ |>.mp hpred).2
    · simp only [hu, hw, Bool.false_eq_true,
        beq_false_of_ne (fun h : w = x0 => hw (h ▸ hx0_in)), ↓reduceIte] at ha' ⊢
      simpa [ha'] using hφ u w ha'

public theorem contractReducedCostTable_bounds {n k M₀ : ℕ} {a : AdjTable n}
    {c : CostTable ℤ n} {f : ParentTable n} {inCycle : Vector Bool n}
    {bEntry : Vector (Option (Fin n)) n} {x0 : Fin n}
    (hbnd : ∀ u w : Fin n, -(M₀ : ℤ) ≤ c[u.val][w.val] ∧ c[u.val][w.val] ≤ (k + 1 : ℤ) * M₀)
    (hopt : ∀ x : Fin n, inCycle[x.val] = true →
      ∀ w : Fin n, a[x.val][w.val] = true → w ≠ x → c[x.val][f[x.val].val] ≤ c[x.val][w.val])
    (u w : Fin n) :
    let bExit := reducedBestExitTable a c f inCycle
    let c' := contractReducedCostTable a c f inCycle bEntry bExit x0
    (-(M₀ : ℤ) ≤ c'[u.val][w.val] ∧ c'[u.val][w.val] ≤ (k + 2 : ℤ) * M₀) := by
  simp only [getElem_contractReducedCostTable]
  have hzero : -(M₀ : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ (k + 2 : ℤ) * M₀ := ⟨by omega, by positivity⟩
  have hle_step (x y : Fin n) : -(M₀ : ℤ) ≤ c[x.val][y.val] ∧ c[x.val][y.val] ≤ (k + 2 : ℤ) * M₀ :=
    ⟨(hbnd x y).1, by nlinarith only [(hbnd x y).2]⟩
  split_ifs with hu hux hw_out hw hwx haw
  · rcases hbx : (reducedBestExitTable a c f inCycle)[w.val] with _ | x
    · exact hzero
    · obtain ⟨hpred, _⟩ := argMinFin_spec _ _ (by simpa [reducedBestExitTable] using hbx)
      simp only [Bool.and_eq_true] at hpred
      have hnonneg := hopt x hpred.1 w hpred.2 fun heq => by simp [heq, hpred.1] at hw_out
      exact ⟨by linarith only [Int.natCast_nonneg M₀, hnonneg],
        by linarith only [(hbnd x w).2, (hbnd x f[x.val]).1]⟩
  all_goals first
    | exact hzero
    | exact hle_step u w
    | cases bEntry[u.val] <;> first | exact hzero | exact hle_step u ‹_›

public theorem contractReducedCostTable_natAbs_le {n B_k : ℕ} (a : AdjTable n) (c : CostTable ℤ n)
    (f : ParentTable n) (inCycle : Vector Bool n) (bEntry bExit : Vector (Option (Fin n)) n)
    (x0 : Fin n) (hB : ∀ u col : Fin n, (c[u.val][col.val]).natAbs ≤ B_k) (u col : Fin n) :
    ((contractReducedCostTable a c f inCycle bEntry bExit x0)[u.val][col.val]).natAbs ≤
      2 * B_k := by
  simp only [getElem_contractReducedCostTable]
  split_ifs
  all_goals first
    | exact Nat.zero_le _
    | linarith only [hB u col]
    | cases bEntry[u.val] <;> first | exact Nat.zero_le _ | linarith only [hB u ‹_›]
    | cases bExit[col.val] <;> first
        | exact Nat.zero_le _
        | exact (Int.natAbs_sub_le _ _).trans
            (by linarith only [hB ‹_› col, hB ‹_› f[(‹_› : Fin n).val]])

end Cslib.Algorithms.WordRAM.Arborescence.Internal
